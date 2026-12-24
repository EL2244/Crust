import Common.Channels.Proof.Apart.Fixed
import Common.Channels.Proof.SoundCode
/-! # Streams under fixed functions, where some peers are read from a table -/
noncomputable section
namespace Common.Channels.Apart
open Classical Finset Function Common.Threshold Suite
open scoped ENNReal
attribute [-instance] instDecidableEqProd instDecidableEqSum

section
variable {ι X Y M β Q σ : Type} {R : Q → Type} [Fintype Y] [Nonempty Y] (al : ι → Prop) (pt : ι → X) (v : ι → Y)
/-- The values for a list of peers: from the table where `al` holds, and else fixed. -/
def reads : List ι → (X → Option Y) → PMF (List Y × (X → Option Y))
  | [], T => .pure ([], T)
  | j :: L, T => (if al j then peek T (pt j) else .pure (v j, T)).bind fun r => (reads L r.2).map fun z => (r.1 :: z.1, z.2)
def fresh : List ι → PMF (List Y)
  | [] => .pure []
  | j :: L => (if al j then unif Y else .pure (v j)).bind fun y => (fresh L).map (y :: ·)
variable {al pt v}
theorem reads_none : ∀ {L : List ι} (T), (∀ j ∈ L, ¬ al j) → reads al pt v L T = .pure (L.map v, T)
  | [], _, _ => rfl
  | j :: L, T, h => by
    rw [reads, if_neg (h j List.mem_cons_self), PMF.pure_bind, reads_none T fun k hk => h k (List.mem_cons_of_mem _ hk), PMF.pure_map]; rfl
theorem reads_frame : ∀ (L : List ι) (T), ∀ r ∈ (reads al pt v L T).support, ∀ y, (∀ j ∈ L, y ≠ pt j) → r.2 y = T y
  | [], _, r, hr, _, _ => by cases (PMF.mem_support_pure_iff _ _).1 hr; rfl
  | j :: L, T, r, hr, y, hy => by
    obtain ⟨a, ha, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    refine (reads_frame L a.2 z hz y fun k hk => hy k (List.mem_cons_of_mem _ hk)).trans ?_
    split_ifs at ha
    · rw [(mem_peek ha).1, update_of_ne (hy j List.mem_cons_self)]
    · cases (PMF.mem_support_pure_iff _ _).1 ha; rfl
theorem reads_fresh (hp : Injective pt) : ∀ {L : List ι} (T), L.Nodup → (∀ j ∈ L, al j → T (pt j) = none) →
    (reads al pt v L T).map Prod.fst = fresh al v L
  | [], _, _, _ => PMF.pure_map ..
  | j :: L, T, nd, h => by
    have more (T') (e : ∀ k ∈ L, T' (pt k) = T (pt k)) (y : Y) :
        ((reads al pt v L T').map fun z => (y :: z.1, z.2)).map Prod.fst = (fresh al v L).map (y :: ·) := by
      rw [← reads_fresh hp T' (List.nodup_cons.1 nd).2 fun k hk a => (e k hk).trans (h k (List.mem_cons_of_mem _ hk) a), PMF.map_comp,
        PMF.map_comp]; rfl
    rw [reads, fresh, PMF.map_bind]
    split_ifs with a
    · rw [peek_none (h j List.mem_cons_self a), PMF.bind_map]
      exact congrArg _ (funext fun y => more _ (fun k hk => update_of_ne (fun e => (List.nodup_cons.1 nd).1 (by rw [← hp e]; exact hk)) ..) y)
    · rw [PMF.pure_bind, PMF.pure_bind]; exact more T (fun _ _ => rfl) _
/-- One fresh term makes a sum uniform. -/
theorem fresh_sum [AddCommGroup M] [Fintype M] {f : ι → Y → M} (hf : ∀ j, (unif Y).map (f j) = unif M) :
    ∀ {L : List ι} (c : M), (∃ j ∈ L, al j) → (fresh al v L).map (fun ys => c + (L.zipWith f ys).sum) = unif M
  | [], _, h => by simp at h
  | j :: L, c, h => by
    rw [fresh, PMF.map_bind]
    simp only [PMF.map_comp]
    split_ifs with a
    · refine ext_mean fun φ => ?_
      simp only [mean_bind, mean_map, comp_apply, List.zipWith_cons_cons, List.sum_cons]
      rw [mean_comm]
      refine (mean_congr _ fun ys _ => ?_).trans (mean_const ..)
      rw [← unif_map_add (c + (L.zipWith f ys).sum), ← hf j, mean_map, mean_map]
      exact mean_congr _ fun y _ => congrArg φ (by abel)
    · rw [PMF.pure_bind, ← fresh_sum hf (L := L) (c + f j (v j)) (by simpa [a] using h)]
      exact congrArg (PMF.map · _) (funext fun ys => by simp [add_assoc])
theorem fresh_draws [Fintype β] [Nonempty β] {f : Y → β} (hf : (unif Y).map f = unif β) (H : (x : Q) → σ → PMF (R x × σ)) (u : σ) :
    ∀ L : List ι, lawWith H ((L.zip (L.map (f ∘ v))).mapM fun y => if al y.1 then sample (unif β) else pure y.2) u =
      (fresh al v L).map fun ys => (L.zipWith (fun _ => f) ys, u)
  | [] => by rw [fresh, PMF.pure_map]; rfl
  | j :: L => by
    have ih := fresh_draws hf H u L
    rw [List.map_cons, List.zip_cons_cons, List.mapM_cons, lawWith_seq, fresh, PMF.map_bind]
    generalize (L.zip (L.map (f ∘ v))).mapM (fun y => if al y.1 then sample (unif β) else pure y.2 : _ → Prog Q R β) = q at ih ⊢
    simp only [bind_pure_comp, lawWith_map, PMF.map_comp]
    split_ifs
    · rw [lawWith_sample, ← hf, PMF.map_comp, PMF.bind_map]
      exact congrArg _ (funext fun y => by simp only [comp_apply, ih, PMF.map_comp]; rfl)
    · erw [PMF.pure_bind, PMF.pure_bind, ih, PMF.map_comp]; rfl
/-- A value at a new point is guessed with a small chance. -/
theorem reads_guess [Fintype β] [Nonempty β] {f : Y → β} (hf : (unif Y).map f = unif β) (hp : Injective pt) (t : ι → β) {k} (a : al k) :
    ∀ {L : List ι} (T), k ∈ L → T (pt k) = none → mean (reads al pt v L T) (fun r => ind (L.zipWith (fun _ => f) r.1 = L.map t)) ≤
      (Fintype.card β : ℝ≥0∞)⁻¹
  | j :: L, T, m, h => by
    rw [reads, mean_bind]
    simp only [mean_map, List.zipWith_cons_cons, List.map_cons, List.cons.injEq]
    by_cases e : j = k
    · subst e
      rw [if_pos a, peek_none h, mean_map, ← unif_apply (t j), ← mean_ind_eq, ← hf, mean_map]
      exact mean_mono _ fun y _ => mean_le _ fun _ _ => ind_mono And.left
    · refine mean_le _ fun r hr => (mean_mono _ fun _ _ => ind_mono And.right).trans
        (reads_guess hf hp t a r.2 ((List.mem_cons.1 m).resolve_left (Ne.symm e)) ?_)
      split_ifs at hr
      · rw [(mem_peek hr).1, update_of_ne fun c => e (hp c).symm, h]
      · cases (PMF.mem_support_pure_iff _ _).1 hr; exact h
end

variable {τ : Types} [LinearOrder τ.Id] {β : Type} {ρ : Rounds τ.Id} {Γ : Suite ρ} (bad : τ.Id → Prop) (g : (z : Fix Γ) → z.Ans)
def prims (cut : Cut Γ) (c : Option τ.Id) (y : Γ.Prim) (z : Γ.Net × Points Γ) : PMF (y.Ans × Γ.Net × Points Γ) := fixed g (opens bad cut c y z)
/-- The stream that a party reads where it is not cut. -/
def val (k : Γ.Net) (i j : τ.Id) (x : Γ.Input) : Γ.Stream :=
  if bad j then Γ.F (k.named (Γ.keyOf x.2.2.2.1.1) i j) (Γ.hashed x) else g (.inl (Γ.handle i j x, x))
theorem fixed_run {γ : Type} (s : SplitSt Γ) (c) (p : Γ.Code β) (f : β × SplitSt Γ → γ) : fixed g (f <$> openRun bad s c p) =
    (lawWith (prims bad g s.cut c) p (s.net, s.tab)).map fun r => f (r.1, { s with net := r.2.1, tab := r.2.2 }) := by
  rw [fixed_map, openRun, fixed_map, fixed_serve, PMF.map_comp]; rfl
variable {bad} {i : τ.Id} {cut : Cut Γ}
theorem prims_stream (hi : ¬ bad i) (j x) (z : Γ.Net × Points Γ) : prims bad g cut (some i) (.stream j x) z =
    (if Alone bad cut i x.2.2.2.1 j then peek z.2 (some i, Γ.handle i j x, x) else .pure (val bad g z.1 i j x, z.2)).map
      fun r => (r.1, z.1, r.2) := by
  simp only [prims, opens, if_neg hi, val]
  by_cases h : bad j
  · rw [if_pos h, if_neg fun c : Alone bad cut i x.2.2.2.1 j => c.1 h, if_pos h, PMF.pure_map]; rfl
  · rw [if_neg h, if_neg h]
    by_cases h' : cut i (Γ.handle i j x)
    · rw [if_pos h', if_pos (show Alone bad cut i x.2.2.2.1 j from ⟨h, h'⟩), fixed_map, fixed_eq_lawWith]
      erw [lawWith_lookup, PMF.map_comp, PMF.map_comp]; rfl
    · rw [if_neg h', if_neg fun c : Alone bad cut i x.2.2.2.1 j => h' c.2, PMF.pure_map]; rfl
theorem prims_hash (c a j r) (z : Γ.Net × Points Γ) : prims bad g cut c (.G a j r) z = .pure (g (.inr (a, j, r)), z) := rfl
theorem law_streams (hi : ¬ bad i) (f : τ.Id → Γ.Stream → β) (x : τ.Id → Γ.Input) (a : ρ.At) (hx : ∀ j, (x j).2.2.2.1 = a) :
    ∀ (L : List τ.Id) (z : Γ.Net × Points Γ), lawWith (prims bad g cut (some i)) (L.mapM fun j => f j <$> stream j (x j)) z =
      (reads (Alone bad cut i a) (fun j => (some i, Γ.handle i j (x j), x j)) (fun j => val bad g z.1 i j (x j)) L z.2).map
        fun r => (L.zipWith f r.1, z.1, r.2)
  | [], _ => by rw [reads, PMF.pure_map]; rfl
  | j :: L, z => by
    rw [List.mapM_cons, bind_map_left, lawWith_seq, stream, show lawWith (prims bad g cut (some i)) (.ask (.stream j _) .ret) z = _ from
      lawWith_call .., prims_stream g hi, hx, reads, PMF.bind_map, PMF.map_bind]
    refine congrArg _ (funext fun r => ?_)
    simp only [comp_apply, bind_pure_comp, lawWith_map, law_streams hi f x a hx L, PMF.map_comp]; rfl
def Like (l : Γ.Local) (e : Γ.Proof) (l' : Γ.Local) : Prop := l'.own = l.own ∧ l'.got = l.got ∧ ∀ a ∈ place e, (l'.dead a ↔ l.dead a)
/-- The normal form of a test: nothing runs, or the tags of one place are tested first. -/
theorem hear_cases (i : τ.Id) (l : Γ.Local) (e : Γ.Proof) :
    (∀ l', Like l e l' → hear i l' e = pure (False, l')) ∨ ∃ a ∈ place e, ¬ l.dead a ∧
      ∃ (lab : τ.Id → Label Γ.Fp Γ.W Γ.Rnd) (h : Γ.Hist) (tags : _) (rest : Prop → Γ.Code Prop), (∀ j, lab j ≠ .pad ∧ lab j ≠ .check) ∧
        (∀ ok, Only (· matches .G ..) (rest ok) ∧ Leaves (· → ok) (rest ok)) ∧ 
        ((∀ r t, e = .openings a r t → (l.basis i a r).isSome) ∧ ∀ t p, e = .passed a t p → i ∉ a.2) ∧
        ∀ l', Like l e l' → hear i l' e = (fun ok => (ok, { l' with dead := fun b => l'.dead b ∨ b = a ∧ ¬ ok })) <$>
          (tagged i lab (a, h) tags >>= rest) := by
  cases e with
  | none => exact .inl fun _ _ => rfl
  | commitments a L tags =>
    rcases o : l.own a with _ | ⟨h, c, r⟩
    · exact .inl fun l' k => by simp only [hear, k.1, o]
    by_cases d : l.dead a ∨ (l.got a).isSome
    · exact .inl fun l' k => by simp only [hear, k.1, o, k.2.1, k.2.2 a rfl, if_pos d]
    · refine .inr ⟨a, rfl, fun q => d (.inl q), fun j => .commitment (L j), h, tags, fun ok => pure (ok ∧ L i = c), fun _ => ⟨nofun, nofun⟩,
        fun _ => ⟨trivial, And.left⟩, ⟨nofun, nofun⟩, fun l' k => ?_⟩
      simp only [hear, k.1, o, k.2.1, k.2.2 a rfl, if_neg d, map_bind, map_pure]
  | openings a r tags =>
    have same (l') (k : Like l (.openings a r tags) l') : l'.basis i a r = l.basis i a r := by simp only [Local.basis, k.1, k.2.1]
    rcases o : l.basis i a r with _ | ⟨h, L⟩
    · exact .inl fun l' k => by simp only [hear, same l' k, o]
    by_cases d : l.dead a
    · exact .inl fun l' k => by simp only [hear, same l' k, o, k.2.2 a rfl, if_pos d]
    · refine .inr ⟨a, rfl, d, fun j => .opening (r j), h ++ [.inl (listOf a.2 L)], tags, fun ok => (fun xs : List (Option ρ.D) =>
        ok ∧ (∀ x ∈ xs, x.isSome) ∧ (xs.map (·.getD 0)).sum = 0) <$> (a.2.sort (· ≤ ·)).mapM fun j => opened a j (L j) (r j),
        fun _ => ⟨nofun, nofun⟩, fun _ => ⟨.map _ (.mapM fun _ _ => .map _ ⟨rfl, fun _ => trivial⟩), leaves_bind _ fun _ => And.left⟩,
        ⟨fun _ _ q => by cases q; rw [o]; rfl, nofun⟩, fun l' k => ?_⟩
      simp only [hear, same l' k, o, k.2.2 a rfl, if_neg d, map_bind, Functor.map_map, bind_pure_comp]
  | passed a tags past =>
    by_cases d : i ∈ a.2 ∨ i ∉ ρ.watchers a.1 ∨ ρ.N < #(a.2 ∪ ρ.watchers a.1) ∨ l.dead a
    · exact .inl fun l' k => by simp only [hear, k.2.2 a rfl, if_pos d]
    · refine .inr ⟨a, rfl, fun q => d (.inr (.inr (.inr q))), fun _ => .passed, past, tags, pure, fun _ => ⟨nofun, nofun⟩,
        fun _ => ⟨trivial, id⟩, ⟨nofun, fun _ _ _ q => d (.inl q)⟩, fun l' k => ?_⟩
      simp only [hear, k.2.2 a rfl, if_neg d, bind_pure]
/-- Calls of the hash leave the state as it is, and their answers do not depend on it. -/
theorem law_hashes {p : Γ.Code β} (hp : Only (· matches .G ..) p) : ∃ μ : PMF β, ∀ (cut : Cut Γ) c z,
    lawWith (prims bad g cut c) p z = μ.map (·, z) := by
  induction p with
  | ret a => exact ⟨.pure a, fun _ _ _ => by rw [PMF.pure_map]; rfl⟩
  | draw d k ih =>
    choose μ h using fun b => ih b (hp b)
    exact ⟨d.bind μ, fun _ _ _ => by simp only [lawWith, h, PMF.map_bind]⟩
  | ask y k ih =>
    rcases y with _ | ⟨a, j, r⟩ | _
    · cases hp.1
    · obtain ⟨μ, h⟩ := ih (g (.inr (a, j, r))) (hp.2 _)
      exact ⟨μ, fun _ _ _ => by rw [lawWith, prims_hash, PMF.pure_bind, h]⟩
    · cases hp.1
/-- The test of tags, as reads. -/
theorem law_tagged (hi : ¬ bad i) (lab : τ.Id → Label Γ.Fp Γ.W Γ.Rnd) (v : Γ.View) (tags) (z : Γ.Net × Points Γ) :
    let L := (v.1.2.erase i).sort (· ≤ ·); let x (j) : Γ.Input := (lab j, j, i, v)
    lawWith (prims bad g cut (some i)) (tagged i lab v tags) z =
      (reads (Alone bad cut i v.1) (fun j => (some i, Γ.handle i j (x j), x j)) (fun j => val bad g z.1 i j (x j)) L z.2).map
        fun r => (L.zipWith (fun _ y => y.2.2) r.1 = L.map tags, z.1, r.2) := by
  intro L x
  rw [tagged, lawWith_map, law_streams g hi (fun _ y => y.2.2) x v.1 fun _ => rfl, PMF.map_comp]; rfl
end Common.Channels.Apart
