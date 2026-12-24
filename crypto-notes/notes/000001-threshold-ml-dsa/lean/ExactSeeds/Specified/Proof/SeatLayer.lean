import SeedEngine.Specified.Statement.Layer
import SeedEngine.Keyed.Proof.Base
import Common.Tools.Coupled
import Common.Tools.Calls
import Common.Tools.OracleTable
import Common.Tools.CoupledDist
/-! The forms in which the layer hands a call on, if strings hold no private replies, and tools for couplings. -/
noncomputable section
namespace ExactSeeds.Joined.Specified.Proof.Seat
open Finset Function Classical Common SeedEngine SeedEngine.Setting SeedEngine.Specified SeedEngine.Specified.Streaming
open scoped ENNReal
set_option linter.unusedSectionVars false

section Tools
variable {Q α β σ τ : Type} {R : Q → Type}
theorem couple_right {Rel : α → β → Prop} {P : β → Prop} {p : PMF α} {p' : PMF β} (c : Coupled Rel 1 0 p p')
    (hP : ∀ b ∈ p'.support, P b) : Coupled (fun a b => Rel a b ∧ P b) 1 0 p p' := fun F F' h1 hF => by
  rw [mean_congr p' (g' := fun b => if P b then F' b else 1) fun b hb => (if_pos (hP b hb)).symm]
  exact c F _ h1 fun a b r => by split; exacts [hF a b ⟨r, ‹_›⟩, h1 a]
theorem couple_bind {α' β' : Type} {Rel : α → β → Prop} {Rel' : α' → β' → Prop} {p p'} {f : α → PMF α'} {f' : β → PMF β'}
    (c : Coupled Rel 1 0 p p') (c' : ∀ a b, Rel a b → Coupled Rel' 1 0 (f a) (f' b)) : Coupled Rel' 1 0 (p.bind f) (p'.bind f') := by
  simpa only [one_mul, add_zero] using c.bind c'
theorem couple_same {γ : Type} {Rel : α → β → Prop} (p : PMF γ) {f : γ → α} {f' : γ → β} (h : ∀ a, Rel (f a) (f' a)) :
    Coupled Rel 1 0 (p.map f) (p.map f') := ((Coupled.refl p).mono (fun a _ e => e ▸ h a) le_rfl le_rfl).map
/-- A program that makes no marked call, under two hosts that keep a relation. -/
theorem couple_calm {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {o : Q → Bool} {Rel : σ → τ → Prop}
    (steps : ∀ x s t, o x = false → Rel s t → Coupled (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) 1 0 (h x s) (h' x t))
    {P : α → Prop} {p : Prog Q R α} (hp : p.Calls o 0) (l : Leaves P p) {s : σ} {t : τ} (hs : Rel s t) :
    Coupled (fun r r' => r.1 = r'.1 ∧ P r.1 ∧ Rel r.2 r'.2) 1 0 (lawWith h p s) (lawWith h' p t) := by
  induction p generalizing s t with
  | ret a => exact .pure ⟨rfl, l, hs⟩
  | draw d k ih => exact couple_bind (Coupled.refl d) fun a b e => by subst e; exact ih a (hp a) (l a) hs
  | ask x k ih =>
    have e : o x = false := by have := hp.1; cases ox : o x <;> simp_all
    exact couple_bind (steps x s t e hs) fun r r' e => by rw [← e.1]; exact ih r.1 (by simpa using hp.2 r.1) (l r.1) e.2
/-- Two hosts that agree on the calls of a program. -/
theorem law_calm {h h' : (x : Q) → σ → PMF (R x × σ)} {o : Q → Bool} (e : ∀ x s, o x = false → h x s = h' x s)
    {p : Prog Q R α} (hp : p.Calls o 0) (s : σ) : lawWith h p s = lawWith h' p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw d k ih => exact congrArg d.bind (funext fun b => ih b (hp b) s)
  | ask x k ih =>
    have q : o x = false := by have := hp.1; cases ox : o x <;> simp_all
    simp only [lawWith, e x s q]
    exact congrArg _ (funext fun r => ih r.1 (by simpa using hp.2 r.1) r.2)
end Tools

variable {E : Setting} [E.Chosen] {Y : Hashing E} {K : Streaming Y} {X : E.Profile} {I : Intake E} {C : Finset E.Sets} {F : K.short.Fn}
  {d : E.Dg × E.K.Λ → Fin Y.first.keys → E.Dg} {g : K.long.Streams} (n : Notes K)

/-- All calls but those of the hash. -/
def notHash : E.Call → Bool
  | .hash _ => false
  | _ => true
/-- The named keys and the numbers of salts stay. -/
def Stays (n n' : Notes K) : Prop := n'.2.2 = n.2.2 ∧ n'.1.1.count = n.1.1.count

theorem layer_draw (j z) : ∃ k : Option E.Dg → Notes K, layer X I C F d g (.draw j z) n = (fun a => (a, k a)) <$> call (Call.draw j) ∧
    k none = n ∧ ∀ v, (k (some v)).2.2 = n.2.2 ∧ (k (some v)).1.1.count = update n.1.1.count j (n.1.1.count j + 1) := by
  refine ⟨fun a => ((if a.isSome then { n.1.1 with count := update n.1.1.count j (n.1.1.count j + 1) } else n.1.1,
    if a.isSome then { n.1.2 with count := update n.1.2.count j (n.1.2.count j + 1) } else n.1.2), n.2), ?_, rfl, fun _ => ⟨rfl, rfl⟩⟩
  simp only [layer, intake, desk, serve_map, serve_call, watch, Functor.map_map]
theorem layer_start (j x p) : ∃ k : Call.Ans E (.start j x p) → Notes K,
    layer X I C F d g (.run (.start j x p)) n = (fun a => (a, k a)) <$> call (Call.start j x p) ∧ k none = n ∧ ∀ a, Stays n (k a) := by
  refine ⟨fun a => ((if a.isSome then { n.1.1 with runs := put n.1.1.runs j (n.1.1.count j) ((X.parse x).map fun y => (y.prog, 0, 0)) }
    else n.1.1, match a, X.parse x with
      | some a, some y => { n.1.2 with runs := put n.1.2.runs j (n.1.2.count j) (some ⟨⟨y.prog, a.1, a.1⟩, 0, false, ∅⟩) }
      | _, _ => n.1.2), n.2), ?_, rfl, fun a => ⟨rfl, ?_⟩⟩
  · simp only [layer, intake, desk, serve_map, serve_call, watch, Functor.map_map]
    rfl
  · dsimp only
    split <;> rfl
theorem count_sent (t : E.Desk) (j m a) : (t.sent j m a).count = t.count := by cases a <;> rfl
theorem layer_join (j m y p) : ∃ k : E.Sent → Notes K,
    layer X I C F d g (.run (.join j m y p)) n = (fun a => (a, k a)) <$> call (Call.join j m y p) ∧ ∀ a, Stays n (k a) :=
  ⟨fun a => ((n.1.1.sent j m a, n.1.2.move j m false fun t => if a = .stop then none else some { t with live := true }), n.2),
    by simp only [layer, intake, desk, serve_map, serve_call, watch, Functor.map_map], fun a => ⟨rfl, count_sent ..⟩⟩
theorem layer_verdict (j m y) : ∃ n' : Notes K,
    layer X I C F d g (.run (.verdict j m y)) n = (·, n') <$> call (Call.verdict j m y) ∧ Stays n n' :=
  ⟨((n.1.1, n.1.2.move j m true fun _ => none), n.2),
    by simp only [layer, intake, desk, serve_map, serve_call, watch, Functor.map_map], rfl, rfl⟩
theorem layer_result (j m) : layer X I C F d g (.run (.result j m)) n = (·, n) <$> call (Call.result j m) := by
  simp only [layer, intake, desk, serve_map, serve_call, watch, Functor.map_map]
theorem layer_reply (hI : ∀ P i r e, I.split P i r e = []) (j m e p) :
    ∃ (e' : E.Str) (post : E.Sent → Prog E.Call (Call.Ans E) (E.Sent × Notes K)),
      layer X I C F d g (.run (.reply j m e p)) n = call (Call.reply j m e' p) >>= post ∧ (∀ a, (post a).Calls notHash 0) ∧
      (∀ a, Leaves (fun r => r.1 = a ∧ Stays n r.2) (post a)) ∧ ∃ n', post .stop = pure (.stop, n') := by
  have none : ((n.1.1.runs j m).elim [] fun y => I.split y.1 j y.2.1 e) = [] := by cases n.1.1.runs j m <;> simp [hI]
  let e' := ((n.1.1.runs j m).map fun y => I.fill y.1 j y.2.1 y.2.2 e).getD e
  let rest (a : E.Sent) : Prog E.Call (Call.Ans E) (E.Sent × Watch E) :=
    match n.1.2.runs j m with
    | some t =>
      if t.live ∧ a ≠ .stop then
        (fun h : E.Dg × E.Coins × E.Tail => (a, n.1.2.move j m true fun t => some { t with stage.now := h.1, len := t.len + 1 })) <$>
          call (Call.hash (.chain (t.len + 1) t.stage.now e'))
      else pure (a, n.1.2.move j m true fun _ => .none)
    | .none => pure (a, n.1.2)
  have one (a) : (rest a).Calls notHash 0 ∧ Leaves (fun r => r.1 = a) (rest a) := by
    simp only [rest]
    split
    · split
      exacts [⟨(Prog.Calls.call_zero rfl _).map, fun _ => rfl⟩, ⟨trivial, rfl⟩]
    · exact ⟨trivial, rfl⟩
  refine ⟨e', fun a => (fun r => (r.1, (n.1.1.sent j m r.1, r.2), n.2)) <$> rest a, ?_, fun a => (one a).1.map,
    fun a => Keyed.Proof.Ends.map' (one a).2 fun r h => ⟨h, rfl, count_sent ..⟩, ?_⟩
  · have a : intake X I (.reply j m e p) n.1.1 = (fun a => (a, n.1.1.sent j m a)) <$> call (Call.reply j m e' p) := by
      simp only [intake, none]
      rfl
    simp only [layer, a, serve_map, serve_call, watch, Functor.map_map, map_bind]
    rfl
  · simp only [rest]
    split
    · rw [if_neg (by simp)]; exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
theorem layer_hash (z) : (layer X I C F d g (.hash z) n).Calls notHash 0 ∧ Leaves (fun r => Stays n r.2) (layer X I C F d g (.hash z) n) :=
  ⟨(Prog.Calls.via (o := fun _ => false) (k := 0) (m := 0) (fun _ => Prog.Calls.call_zero rfl _) (Prog.Calls.none _ 0)).map,
    Keyed.Proof.Ends.map _ fun _ => ⟨rfl, rfl⟩⟩
theorem layer_clock (j m u) : ∃ a, layer X I C F d g (.clock j m u) n = pure (a, n) := by
  simp only [layer, clocked]
  split
  · split <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
/-- Only reads under labels of other steps read their streams. -/
theorem layer_congr {g' : K.long.Streams} (h : ∀ u, g (.inl u) = g' (.inl u)) {c : K.Act} (hc : ∀ a x, c ≠ .read a x) :
    layer X I C F d g c n = layer X I C F d g' c n := by
  have e (τ k u) : Specified.given C F τ g k (.inl u) = Specified.given C F τ g' k (.inl u) := by
    unfold Specified.given; exact if_congr Iff.rfl (h u) rfl
  cases c with
  | run c => cases c <;> rfl
  | read => exact absurd rfl (hc _ _)
  | fix k => exact congrArg (fun t => _ <$> call (Call.fix t)) (funext fun P => congrArg _ (funext fun u => congrArg _ (e ..)))
  | clock => simp only [layer, e]
  | _ => rfl

/-! ## Values that are read from uniform streams -/

section Near
variable {L α : Type} {V W : L → Type} [∀ l, Fintype (V l)] [∀ l, Nonempty (V l)] [∀ l, Fintype (W l)] [∀ l, Nonempty (W l)]
  (read : (l : L) → W l → V l) {δ : ℝ}
theorem lazy_near (near : ∀ l, statDist ((unif (W l)).map (read l)) (unif (V l)) ≤ δ) {p : Prog L V α} {m : ℕ}
    (hp : p.Calls (fun _ => true) m) {φ : α → ℝ≥0∞} (hφ : ∀ a, φ a ≤ 1) :
    mean (lawWith (fun l T => (ro (fun l => unif (W l)) l T).map fun r => (read l r.1, r.2)) p fun _ => none) (fun r => φ r.1) ≤
      mean (lawWith (ro fun l => unif (V l)) p fun _ => none) (fun r => φ r.1) + m * .ofReal δ := by
  have c := Coupled.run (Inv := fun _ (T : Tab W) (T' : Tab V) => ∀ l, T' l = (T l).map (read l)) (κ := 1) (δ := .ofReal δ)
    (h := fun l T => (ro (fun l => unif (W l)) l T).map fun r => (read l r.1, r.2)) (h' := ro fun l => unif (V l)) le_rfl
    (fun l T T' _ _ b => by
      simp only [Bool.toNat_true, pow_one, Nat.cast_one, one_mul]
      cases hg : T l with
      | some r =>
        rw [ro_some _ hg, ro_some _ ((b l).trans (by rw [hg]; rfl)), PMF.pure_map]
        exact (Coupled.pure (Rel := fun r r' => r.1 = r'.1 ∧ ∀ l, r'.2 l = (r.2 l).map (read l)) ⟨rfl, b⟩).mono (fun _ _ => id) le_rfl zero_le
      | none =>
        rw [ro_none _ hg, ro_none _ ((b l).trans (by rw [hg]; rfl)), PMF.map_comp]
        have c := (Coupled.of_statDist (near l)).mono (Rel' := Eq) (fun _ _ => id) le_rfl le_rfl
        rw [← PMF.map_id (unif (V l))] at c
        refine (c.of_map.mono (fun r a e => ⟨e, fun l' => ?_⟩) le_rfl le_rfl).map
        obtain rfl : read l r = a := e
        by_cases q : l' = l
        · subst q; simp
        · simp only [comp_apply, ne_eq, q, not_false_eq_true, update_of_ne]
          exact b l') (.of_calls hp) (s := fun _ => none) (t := fun _ => none) fun _ => rfl
  have := c (fun r => φ r.1) (fun r => φ r.1) (fun _ => hφ _) fun a b e => by rw [e.1]
  rwa [one_pow, one_mul] at this
theorem fixed_read (t : (l : L) → W l) (p : Prog L V α) :
    fixed t (p.via fun l => read l <$> call (R := W) l) = fixed (fun l => read l (t l)) p := by
  induction p with
  | ret a => rfl
  | draw d k ih => exact congrArg d.bind (funext ih)
  | ask l k ih => exact ih _
end Near
/-- The entries of a uniform table at some places may be drawn apart. -/
theorem mean_patch {I J : Type} {V : I → Type} {f : J → I} (hf : Injective f) [Fintype ((i : I) → V i)] [Nonempty ((i : I) → V i)]
    [Fintype ((j : J) → V (f j))] [Nonempty ((j : J) → V (f j))] : ∃ put : ((i : I) → V i) → ((j : J) → V (f j)) → (i : I) → V i,
      (∀ g t j, put g t (f j) = t j) ∧ (∀ g t i, (∀ j, f j ≠ i) → put g t i = g i) ∧
      ∀ φ : ((i : I) → V i) → ℝ≥0∞, mean (unif _) φ = mean (unif _) fun g => mean (unif _) fun t => φ (put g t) := by
  let put (g : (i : I) → V i) (t : (j : J) → V (f j)) (i : I) : V i := if h : ∃ j, f j = i then h.choose_spec ▸ t h.choose else g i
  have here (g t j) : put g t (f j) = t j := by
    have h : ∃ j', f j' = f j := ⟨j, rfl⟩
    have key (j') (e : f j' = f j) : (e ▸ t j' : V (f j)) = t j := by cases hf e; rfl
    exact (dif_pos h).trans (key _ _)
  have away (g t i) (h : ∀ j, f j ≠ i) : put g t i = g i := dif_neg fun ⟨j, e⟩ => h j e
  have back (z : ((i : I) → V i) × ((j : J) → V (f j))) : (put (put z.1 z.2) fun j => z.1 (f j), fun j => put z.1 z.2 (f j)) = z := by
    refine Prod.ext (funext fun i => ?_) (funext (here _ _))
    by_cases h : ∃ j, f j = i
    · obtain ⟨j, rfl⟩ := h; exact here (put z.1 z.2) (fun j => z.1 (f j)) j
    · exact (away (put z.1 z.2) (fun j => z.1 (f j)) i fun j e => h ⟨j, e⟩).trans (away z.1 z.2 i fun j e => h ⟨j, e⟩)
  refine ⟨put, here, away, fun φ => ?_⟩
  have h := mean_unif_equiv (⟨fun z => (put z.1 z.2, fun j => z.1 (f j)), fun z => (put z.1 z.2, fun j => z.1 (f j)), back, back⟩ :
    Equiv.Perm (((i : I) → V i) × ((j : J) → V (f j)))) fun z => φ z.1
  simp only [mean_unif_prod, mean_const] at h
  exact h.symm
end ExactSeeds.Joined.Specified.Proof.Seat
