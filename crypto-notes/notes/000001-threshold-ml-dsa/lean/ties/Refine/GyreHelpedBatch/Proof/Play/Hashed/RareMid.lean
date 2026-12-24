import Refine.GyreHelpedBatch.Proof.Play.Hashed.RareSafe
/-! # The parts of the game between keep the potential -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open scoped ENNReal
variable {c : Scene} {α β σ : Type} {K : Caps} {ε ε' : ℝ≥0∞}

instance rareLawful : LawfulMonad (Traced c) := inferInstanceAs (LawfulMonad (StateT (Trace c) (Reads c)))
theorem safe_serveT {Q : Type} {R : Q → Type} {h : (x : Q) → σ → Traced c (R x × σ)} (hh : ∀ x s, Safe K (h x s) 0) (p : Prog Q R α) (s : σ) :
    Safe K (serveT h p s) 0 := by
  induction p generalizing s with
  | ret a => exact .pure _
  | draw l k ih => exact (safe_draw l).seq fun b => ih b s
  | ask x k ih => exact (hh x s).seq fun r => ih r.1 r.2
theorem safe_each {n : ℕ} {f : Fin n → Traced c α} (h : ∀ i, Safe K (f i) 0) : Safe K (each n f) 0 := by
  induction n with
  | zero => exact .pure _
  | succ n ih => exact (h 0).seq fun _ => (ih fun i => h i.succ).seq fun _ => .pure _
theorem safe_mapM {f : β → Traced c α} (h : ∀ x, Safe K (f x) 0) (l : List β) : Safe K (l.mapM f) 0 := by
  rw [← List.mapM'_eq_mapM]
  induction l with
  | nil => exact .pure _
  | cons x l ih => exact (h x).seq fun _ => ih.seq fun _ => .pure _
theorem safe_foldlM {f : α → β → Traced c α} (h : ∀ a x, Safe K (f a x) 0) (l : List β) (a : α) : Safe K (l.foldlM f a) 0 := by
  induction l generalizing a with
  | nil => exact .pure _
  | cons x l ih => exact (h a x).seq fun b => ih b
theorem safe_hidden (r : Option (Run c.p)) (z) : Safe K (hidden r z) 0 := by
  cases r
  exacts [safe_draw _, safe_fresh _]
theorem safe_pairsAt {Γ : Type} [Fintype Γ] [Nonempty Γ] (r P d) (f : Stream → Γ) : Safe K (pairsAt (c := c) r P d f) 0 :=
  safe_each fun _ => safe_each fun _ => .ite ((safe_hidden _ _).map _) (safe_draw _)
theorem safe_frontAt (n z) : Safe K (frontAt (c := c) n z) 0 := by
  unfold frontAt
  split_ifs
  exacts [(safe_fresh _).map _, safe_draw _]
/-- The parts of a place keep the potential. -/
structure Where.Safe (K : Caps) (w : Where c) : Prop where
  coin : ∀ V t, Hashed.Safe K (w.coinIn V t) 0
  lock : ∀ y, Hashed.Safe K (w.lockIn y) 0
  label : Hashed.Safe K w.labelIn 0
  link : Hashed.Safe K w.link 0
  rid : Hashed.Safe K w.rid 0
variable {w : Where c}
theorem safe_raw (h : w.Safe K) (x) : Safe K (w.raw x) 0 := by
  rcases x with ⟨y | y, t⟩ | y | _ | _ | _ | _
  · exact (h.coin _ _).seq fun _ => safe_frontAt _ _
  · exact safe_draw _
  · exact (h.lock _).seq fun _ => safe_frontAt _ _
  · refine h.label.seq fun l => ?_
    cases l
    exacts [safe_draw _, (safe_hidden _ _).map _]
  all_goals exact h.link.seq fun _ => safe_pairsAt _ _ _ _
theorem safe_cached (h : w.Safe K) (x T) : Safe K (cached w x T) 0 := by
  rcases x with y | x
  · exact y.elim
  · simp only [cached]
    split
    exacts [.pure _, (safe_raw h x).map _]

/-- The seed that a stream gives is uniform. -/
theorem rare_seed : (unif Stream).map (fun s => elem fun b : Fin 11 => flat s b) = unif F11 := by
  have add (x y : Stream) : (elem fun b : Fin 11 => flat (x + y) b) = (elem fun b : Fin 11 => flat x b) + elem fun b : Fin 11 => flat y b := by
    rw [← elem_add]; congr 1; funext b
    simp only [flat, dif_pos (show b.val < 2 ^ 30 by omega), Pi.add_apply]
  have onto : Surjective fun s : Stream => elem fun b : Fin 11 => flat s b := fun y =>
    ⟨fun i => if h : i.val < 11 then coords y ⟨i, h⟩ else 0, (congrArg elem (funext fun b => by
      simp only [flat, dif_pos (show b.val < 2 ^ 30 by omega), dif_pos b.2])).trans (elem_coords y)⟩
  exact Layer.map_unif_onto (A := Stream) (AddMonoidHom.mk' (fun s : Stream => elem fun b : Fin 11 => flat s b) add) onto
theorem rare_three {x y : List Fq} (l : x.length = y.length) (h : three x = three y) : x = y := by
  induction x generalizing y with
  | nil => cases y <;> first | rfl | cases l
  | cons a x ih =>
    rcases y with _ | ⟨b, y⟩
    · cases l
    obtain ⟨h1, h2⟩ := List.append_inj (show le 3 a.val ++ three x = le 3 b.val ++ three y from h) (by simp)
    rw [ih (by simpa using l) h2, ZMod.val_injective _ (show a.val = b.val by
      have := congrArg number h1
      rwa [number_le, number_le, Nat.mod_eq_of_lt (a.val_lt.trans (by decide)), Nat.mod_eq_of_lt (b.val_lt.trans (by decide))] at this)]
theorem lock_inj {N : ℕ} {d : Bytes} {j : Fin N} : Injective (lockInp d j) := fun a b h => by
  simp only [lockInp, Prod.mk.injEq, List.cons.injEq, true_and, and_true] at h
  rw [← elem_coords a, ← elem_coords b, List.ofFn_injective (rare_three (by simp) h)]
/-- The seed of round 3 meets an input of `G` that was read at the cost of the inputs that it closes. -/
theorem safe_seed (run : Option (Run c.p)) (d : Bytes) (j : Fin c.N) : Safe K (do
    let s ← hidden run (label "draw", [zeroKey, d, le 4 j])
    let g := elem fun b => flat s b
    flag fun t => run.isSome ∧ ¬ t.twice ∧ Spot.front (lockInp d j g) ∈ t.read
    pure g : Traced c F11) 0 := by
  rcases run with _ | r
  · exact (safe_draw _).seq fun _ => (safe_flag fun _ h => by simp at h).seq fun _ => .pure _
  intro t T k
  let z : Spot c := .hid r (.val (label "draw", [zeroKey, d, le 4 j]))
  let t' : Trace c := { t with fresh := z :: t.fresh, twice := t.twice ∨ z ∈ t.fresh ∨ z ∈ t.read ∨ t.astray z }
  let seed (s : Stream) : F11 := elem fun b => flat s b
  let hit (g : F11) : Prop := ¬ t'.twice ∧ Spot.front (c := c) (lockInp d j g) ∈ t.read
  have e : lawTwo ((do
      let s ← hidden (some r) (label "draw", [zeroKey, d, le 4 j])
      let g := elem fun b => flat s b
      flag fun t => (some r).isSome ∧ ¬ t.twice ∧ Spot.front (lockInp d j g) ∈ t.read
      pure g : Traced c F11) t) T = (unif Stream).bind fun s =>
      .pure ((seed s, { t' with bad := t.bad ∨ (some r).isSome ∧ hit (seed s) }), T) := by
    rw [rare_bind, lawTwo, lawWith_seq]
    show (lawTwo (fresh z t) T).bind _ = _
    rw [two_fresh, PMF.bind_bind]
    exact congrArg _ (funext fun s => PMF.pure_bind _ _)
  rw [e]
  refine ⟨fun y hy => ?_, ?_⟩
  · obtain ⟨a, -, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
    cases (PMF.mem_support_pure_iff _ _).1 hy; exact k
  simp only [mean_bind, mean_pure, add_zero]
  by_cases tw : t'.twice
  · exact mean_le _ fun s _ => pot_le rfl (fun _ h => h) (List.subset_cons_self _ _) fun b => b.resolve_right fun h => h.2.1 tw
  by_cases h0 : K.Hold t
  swap
  · exact mean_le _ fun s _ => (if_neg h0).le.trans zero_le
  obtain ⟨A, hA⟩ : ∃ A : Finset F11, ∀ g, g ∈ A ↔ Spot.front (c := c) (lockInp d j g) ∈ t.read :=
    ⟨(Set.toFinite {g | Spot.front (c := c) (lockInp d j g) ∈ t.read}).toFinset, fun g => Set.Finite.mem_toFinset _⟩
  have room : pend t' + #A ≤ pend t := by
    rw [← card_image_of_injective A (f := fun g => Spot.front (c := c) (lockInp d j g)) fun _ _ h => lock_inj (Spot.front.inj h),
      pend, ← card_union_of_disjoint]
    · refine card_le_card fun s hs => ?_
      simp only [mem_union, mem_filter, mem_image, hA, List.mem_toFinset] at hs ⊢
      rcases hs with ⟨m, y, e1, e2, e3⟩ | ⟨g, hg, rfl⟩
      · exact ⟨m, y, e1, e2, fun r' h => e3 r' (List.mem_cons_of_mem _ h)⟩
      · refine ⟨hg, _, rfl, rfl, fun r' h => tw ?_⟩
        by_cases e : r' = r
        · subst e; exact .inr (.inl h)
        · exact .inr (.inr (.inr (.inr ⟨r', e, List.mem_append_right _ h⟩)))
    · refine disjoint_right.2 fun s hs h => ?_
      obtain ⟨g, -, e0⟩ := mem_image.1 hs
      obtain ⟨-, y, e1, -, e3⟩ := mem_filter.1 h
      have : seedInp y = (label "draw", [zeroKey, d, le 4 j]) := by rw [← Spot.front.inj (e0.trans e1)]; rfl
      exact e3 r (this ▸ List.mem_cons_self)
  have chance : mean (unif Stream) (fun s => ind (seed s ∈ (A : Set F11))) ≤ #A * εq := by
    have := mean_unif_set (A : Set F11) #A (by rw [Set.encard_coe_eq_coe_finsetCard])
    rwa [← rare_seed, mean_map, show (Fintype.card F11 : ℝ≥0∞) = (q : ℝ≥0∞) ^ 11 by rw [card_F11, Nat.cast_pow], div_eq_mul_inv] at this
  refine (mean_mono (g' := fun s => ind (seed s ∈ (A : Set F11)) + (ind t.bad + K.rest t')) _ fun s _ => ?_).trans ?_
  · refine (if_pos h0).le.trans ?_
    rw [← add_assoc, add_comm (ind _) (ind t.bad)]
    exact add_le_add ((ind_or_le _ _).trans (add_le_add le_rfl (ind_mono fun h => (hA _).2 h.2.2))) le_rfl
  · rw [mean_add_const, Caps.pot, if_pos h0, Caps.rest, Caps.rest]
    grw [chance]
    have : ((#A : ℕ) : ℝ≥0∞) * εq + (K.L - locks t' + pend t' : ℕ) * εq ≤ (K.L - locks t + pend t : ℕ) * εq := by
      rw [← add_mul]; gcongr
      exact_mod_cast (show #A + (K.L - locks t + pend t') ≤ _ by omega)
    calc _ = ind t.bad + ((K.D - digs t : ℕ) * (K.N * (2 ^ 512)⁻¹) + (#A * εq + (K.L - locks t' + pend t' : ℕ) * εq)) := by
          rw [show digs t' = digs t from rfl]; ring
      _ ≤ _ := by gcongr

variable (ω : Table c.p lock)
theorem safe_back (h : w.Safe K) (mv B) : Safe K (back ω w mv B) 0 := by
  have plain {γ : Type} (p : Act c.p lock W.Q W.R γ) (T) : Safe K (serveT (cached w) p T) 0 := safe_serveT (safe_cached h) p T
  cases mv with
  | join n ns =>
    refine (plain _ _).seq fun y => ?_
    split
    · exact h.rid.seq fun _ => (safe_foldlM (fun _ _ => .ite (.pure _) ((safe_hidden _ _).map _)) _ _).seq fun _ => .pure _
    · exact .pure _
  | round3 a j psi psi' =>
    simp only [back]
    split_ifs
    · exact h.link.seq fun d => by
        have := (safe_seed (K := K) w.run d j).seq (f := fun g => do
          let y ← serveT (cached w) (answerAt g (tableOf ω B.C) (.round3 a j psi psi') B.s) B.T
          pure (y.1.1, (⟨y.1.2, y.2, B.C⟩ : Back c))) fun _ => (plain _ _).seq fun _ => .pure _
        simpa only [LawfulMonad.bind_assoc] using this
    · exact (Safe.pure _).seq fun _ => (plain _ _).seq fun _ => .pure _
  | _ => exact (plain _ _).seq fun _ => .pure _
theorem safe_own (x) : Safe K (own (c := c) x) 0 := by
  rcases x with (z | z | z) | x
  · exact safe_use _
  · exact safe_use _
  · exact (safe_use _).seq fun _ => (safe_use _).map _
  · exact safe_use _
theorem safe_serve (h : w.Safe K) (x B) : Safe K (serve ω w x B) 0 := by
  rcases x with mv | x
  exacts [safe_back ω h mv B, (safe_own x).map _]
theorem safe_digAt (z) : Safe K (digAt (c := c) z) 0 := (safe_use _).map _
theorem safe_linkAt (n msg l) : Safe K (linkAt (c := c) n msg l) 0 := by
  induction l with
  | nil => exact safe_digAt _
  | cons x l ih => exact ih.seq fun _ => safe_digAt _
theorem safe_none : (Where.none : Where c).Safe K := ⟨fun _ _ => .pure _, fun _ => .pure _, .pure _, .pure _, .pure _⟩
variable (key : Keys c) (k : Notes c)
theorem safe_where (q) : (whereOf key k q).Safe K := by
  unfold whereOf
  split
  · exact { safe_none with lock := fun _ => .pure _, coin := fun _ _ => .pure _ }
  · split
    · refine { safe_none with rid := safe_digAt _, coin := fun _ _ => ?_ }
      dsimp only
      split <;> first | exact (safe_digAt _).seq fun _ => .pure _ | exact (Safe.pure _).seq fun _ => .pure _
    · exact safe_none
  · split
    · exact { safe_none with label := (safe_use _).map _ }
    · exact safe_none
  · split
    · exact { safe_none with link := safe_linkAt _ _ _ }
    · exact safe_none
  · split
    · split
      · exact { safe_none with link := safe_linkAt _ _ _ }
      · exact safe_none
    · exact safe_none
  · split
    · split
      · exact { safe_none with link := safe_linkAt _ _ _, lock := fun _ => (safe_linkAt _ _ _).map _ }
      · exact safe_none
    · exact safe_none
  · exact safe_none
/-- A MAC that was not read meets a given string with chance `2^-256`. -/
theorem safe_probe (r z v) : Safe K (probe (c := c) r z v) (2 ^ 256)⁻¹ := fun t T k => by
  unfold probe
  split_ifs with m
  · exact ((Safe.step (g := fun t => ((), { t with twice := True })) fun _ => ⟨rfl, pot_le rfl (fun _ h => h) (fun _ h => h) id⟩).mono zero_le) t T k
  let s : Spot c := .hid r (.mac z)
  have e : lawTwo ((do let u : Fin 32 → Fin 256 ← use s; flag fun _ => ofFn u = v : Traced c Unit) t) T =
      (ro Spot.law s T).bind fun y => .pure (((), { t.after s y.1 with bad := (t.after s y.1).bad ∨ ofFn y.1 = v }), y.2) := by
    rw [rare_bind, lawTwo, lawWith_seq]
    show (lawTwo (use s t) T).bind _ = _
    rw [two_use, PMF.bind_bind]
    exact congrArg _ (funext fun s => PMF.pure_bind _ _)
  have u := safe_use (K := K) s t T k
  rw [two_use] at u
  rw [e]
  refine ⟨fun y hy => ?_, ?_⟩
  · obtain ⟨a, ha, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
    cases (PMF.mem_support_pure_iff _ _).1 hy
    exact u.1 _ ((PMF.mem_support_bind_iff _ _ _).2 ⟨a, ha, (PMF.mem_support_pure_iff _ _).2 rfl⟩)
  replace u := u.2
  simp only [mean_bind, mean_pure, add_zero] at u ⊢
  refine (mean_mono (g' := fun y => K.pot (t.after s y.1) + ind (ofFn y.1 = v)) _ fun y _ => ?_).trans ?_
  · unfold Caps.pot
    split_ifs with h1 h2
    · rw [add_right_comm]; gcongr; exacts [ind_or_le _ _, le_rfl]
    · exact absurd h1 h2
    all_goals exact zero_le
  · rw [mean_add]
    gcongr
    rw [ro_none _ (by_contra fun h => m (k s h)), mean_map]
    have := mean_unif_set {u : Fin 32 → Fin 256 | ofFn u = v} 1 (Set.encard_le_one_iff.2 fun a b ha hb => List.ofFn_injective (ha.trans hb.symm))
    rw [Nat.cast_one, one_div, show (Fintype.card (Fin 32 → Fin 256) : ℝ≥0∞) = 2 ^ 256 by
      rw [show Fintype.card (Fin 32 → Fin 256) = 256 ^ 32 by simp, Nat.cast_pow, show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]] at this
    exact this
theorem safe_macOf (r x) : Safe K (macOf (c := c) r x) 0 := by
  unfold macOf
  split
  exacts [(safe_use _).map _, (safe_use _).map _, .pure _]
/-- A request to the crate. -/
def isCode : Query c → Bool | .inl ⟨.model _, _⟩ | .inr _ => false | _ => true
theorem safe_probes (q) : Safe K (probes key k q) ((isCode q).toNat * (2 ^ 256)⁻¹) := by
  have none : Safe K (pure () : Traced c Unit) ((isCode q).toNat * (2 ^ 256)⁻¹) := (Safe.pure _).mono zero_le
  unfold probes
  split
  · have one : ((isCode (c := c) (.inl ⟨.round ‹_› ‹_›, ‹_›⟩)).toNat : ℝ≥0∞) * (2 ^ 256)⁻¹ = (2 ^ 256)⁻¹ := by simp [isCode]
    split
    · split_ifs
      · split
        · split
          · rw [one]; exact safe_probe _ _ _
          · exact none
        · exact none
      · exact none
    · exact none
  · split
    · dsimp only
      split_ifs
      · split
        · exact (safe_use _).seq fun _ => (safe_mapM (fun _ => safe_macOf _ _) _).seq fun _ => (safe_probe _ _ _).mono (by simp [isCode])
        · exact none
      · exact none
    · exact none
  · exact none
theorem safe_served (q B) : Safe K (served ω key k q B) 0 := by
  unfold served
  split
  · unfold streamAt
    dsimp only
    split
    · exact (safe_back ω (safe_where key k _) _ _).seq fun _ => (safe_use _).seq fun _ => .pure _
    · refine (safe_serveT (safe_serve ω (safe_where key k _)) _ _).seq fun _ => (safe_use _).seq fun _ => ?_
      split
      exacts [.pure _, (safe_use _).map _]
  · exact safe_serveT (safe_serve ω (safe_where key k _)) _ _
end Refine.GyreHelpedBatch.Play.Hashed
