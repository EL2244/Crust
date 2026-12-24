import Glaze.Finer.Game.Proof.Generated.RunsTools
-- A copy of `Glaze.Game.Proof.Generated.RunsDeal` for cells of 11 bits and more signers.
/-! # Honest key generation: the draws under the salt are those of one deal -/
noncomputable section
namespace Glaze.Game.Generated.Runs
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical
open Finset hiding image
open scoped ENNReal
variable {ρ : Row} {α : Type} {T : Tab (Ora₅.Ans (ρ := ρ))}

/-- A program that does not call the points of `P` leaves them empty. -/
theorem sat_off {Z : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {T : Tab V} {p : Prog Z V α} (P : Z → Prop) (hp : Only (¬ P ·) p)
    (hT : ∀ z, P z → T z = none) : Sat (ro ν) p T fun _ T' => ∀ z, P z → T' z = none :=
  (sat_only (G := fun T T' : Tab V => (∀ z, P z → T z = none) → ∀ z, P z → T' z = none) (fun _ => id) (fun _ _ _ a b c => b (a c))
    (fun _ _ n _ hr f z d => ((ro_keeps hr).2.2 z fun e => n (e ▸ d)).trans (f z d)) hp).mono fun _ _ a => a hT
def look (z : Ora₅ ρ) : Prog (Ora₅ ρ) Ora₅.Ans z.Ans := call z
theorem sat_look (z : Ora₅ ρ) : Sat (ro Ora₅.law) (look z) T fun v T' => T' z = some v := sat_call.2 fun _ hr => (ro_keeps hr).2.1
theorem mean_look {z : Ora₅ ρ} (h : T z = none) (φ) : mean (lawWith (ro Ora₅.law) (look z) T) (fun r => φ r.1) = mean z.law φ := by
  rw [look, lawWith_call, ro_none _ h, mean_map]
/-- Salt, matrix, deal and pair keys. -/
structure Made (ρ : Row) where (salt : Dig) (a : Rho × Mat) (d : Deal ρ) (K : PairKeys ρ)
abbrev Made.drawn (m : Made ρ) : Drawn ρ := (m.a, m.d, m.K)
variable (v : Entries ρ) (c : Party ρ → B32) (x : PieceSet ρ → B32)
/-- The estimate of the group `G`, whose pieces sum to `t`. -/
def group (salt : Dig) (t : Pair) (G : Finset (Party ρ)) : Prog (Ora₅ ρ) Ora₅.Ans Pair :=
  if ρ.noise G = none then pure 0 else do (t + ·) <$> look (.noise (← look (.noiseKey G (common x G))) salt G)
/-- Reads all that the coins `c` and the seeds `x` fix. -/
def ahead : Prog (Ora₅ ρ) Ora₅.Ans (Made ρ) := do
  let s ← look (.salt v c); let A ← look (.matrix s.2)
  let K ← across fun p : Party ρ × Party ρ => look (.pairKey p.1 p.2 (common x {p.1, p.2}) s.1)
  let p ← across fun U => look (.piece (x U) s.1 U)
  let e ← across fun G => group x s.1 (∑ U with Disjoint U.1 G, p U) G
  pure ⟨s.1, (s.2, A), ⟨p, e⟩, fun a b => K (a, b)⟩
def Group (salt : Dig) (t : Pair) (G : Finset (Party ρ)) (e : Pair) (T : Tab (Ora₅.Ans (ρ := ρ))) : Prop :=
  if ρ.noise G = none then e = 0 else ∃ key ζ, T (.noiseKey G (common x G)) = some key ∧ T (.noise key salt G) = some ζ ∧ e = t + ζ
/-- The table holds all these values. -/
structure Holds (m : Made ρ) (T : Tab (Ora₅.Ans (ρ := ρ))) : Prop where
  salt : T (.salt v c) = some (m.salt, m.a.1)
  matrix : T (.matrix m.a.1) = some m.a.2
  pair : ∀ a b, T (.pairKey a b (common x {a, b}) m.salt) = some (m.K a b)
  piece : ∀ U, T (.piece (x U) m.salt U) = some (m.d.piece U)
  group : ∀ G, Group x m.salt (∑ U with Disjoint U.1 G, m.d.piece U) G (m.d.estimate G) T
variable {v c x}
theorem Group.mono {salt t G e} {T' : Tab Ora₅.Ans} (k : Keeps T T') (h : Group x salt t G e T) : Group x salt t G e T' := by
  unfold Group at *; split
  · next c => rwa [if_pos c] at h
  · next c => rw [if_neg c] at h; exact let ⟨key, ζ, a, b, c⟩ := h; ⟨key, ζ, k _ _ a, k _ _ b, c⟩
theorem Holds.mono {m} {T' : Tab Ora₅.Ans} (h : Holds v c x m T) (k : Keeps T T') : Holds v c x m T' :=
  ⟨k _ _ h.salt, k _ _ h.matrix, fun a b => k _ _ (h.pair a b), fun U => k _ _ (h.piece U), fun G => (h.group G).mono k⟩
theorem sat_all {ι β : Type} [Fintype ι] {f : ι → Prog (Ora₅ ρ) Ora₅.Ans β} (P : ι → β → Tab (Ora₅.Ans (ρ := ρ)) → Prop)
    (mono : ∀ k b T T', Keeps T T' → P k b T → P k b T') (h : ∀ k T, Sat (ro Ora₅.law) (f k) T (P k)) :
    Sat (ro Ora₅.law) (across f) T fun b T' => Keeps T T' ∧ ∀ k, P k (b k) T' :=
  (keeps_run _).and ((sat_across (fun _ => True) P (fun k T _ => ((h k T).and (keeps_run _)).mono fun _ _ e =>
    ⟨trivial, e.1, fun _ _ _ => mono _ _ _ _ e.2⟩) trivial).mono fun _ _ e => e.2)
theorem sat_group (salt t G) (T) : Sat (ro Ora₅.law) (group x salt t G) T (Group x salt t G) := by
  unfold group Group; split
  · exact sat_pure.2 rfl
  · exact (sat_look _).bind fun key _ a => sat_map.2 (((sat_look _).and (keeps_run _)).mono fun ζ _ b => ⟨key, ζ, b.2 _ _ a, b.1, rfl⟩)
theorem sat_groups (salt) (t : Finset (Party ρ) → Pair) (T) : Sat (ro Ora₅.law) (across fun G => group x salt (t G) G) T
    fun e T' => Keeps T T' ∧ ∀ G, Group x salt (t G) G (e G) T' :=
  sat_all (fun G => Group x salt (t G) G) (fun _ _ _ _ => Group.mono) fun G => sat_group salt (t G) G
theorem holds_ahead : Sat (ro Ora₅.law) (ahead v c x) T (Holds v c x) := by
  unfold ahead
  refine (sat_look _).bind fun s _ h₁ => ?_
  refine ((sat_look _).and (keeps_run _)).bind fun A _ ⟨h₂, k₂⟩ => ?_
  refine Sat.bind (sat_all (fun p y T => T (.pairKey p.1 p.2 (common x {p.1, p.2}) s.1) = some y) (fun _ _ _ _ k => k _ _)
    fun _ _ => sat_look _) fun K _ ⟨k₃, h₃⟩ => ?_
  refine Sat.bind (sat_all (fun U y T => T (.piece (x U) s.1 U) = some y) (fun _ _ _ _ k => k _ _) fun _ _ => sat_look _)
    fun p T' ⟨k₄, h₄⟩ => ?_
  have := sat_groups (x := x) s.1 (fun G : Finset (Party ρ) => ∑ U with Disjoint U.1 G, p U) T'
  refine Sat.bind this fun e _ ⟨k₅, h₅⟩ => sat_pure.2 ?_
  exact ⟨k₅ _ _ (k₄ _ _ (k₃ _ _ (k₂ _ _ h₁))), k₅ _ _ (k₄ _ _ (k₃ _ _ h₂)), fun a b => k₅ _ _ (k₄ _ _ (h₃ (a, b))),
    fun U => k₅ _ _ (h₄ U), h₅⟩
theorem mean_sat {β σ Q : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {p : Prog Q R α} {f : α → Prog Q R β} {s φ y} {P : α → σ → Prop}
    (a : Sat h p s P) (b : ∀ x t, P x t → mean (lawWith h (f x) t) φ = y) : mean (lawWith h (p >>= f) s) φ = y := by
  rw [mean_lawWith_seq]; exact (mean_congr _ fun r hr => b _ _ (a r hr)).trans (mean_const ..)
theorem law_group (salt t G) (T : Tab (Ora₅.Ans (ρ := ρ))) (φ) (h : ∀ z, (∃ k s, z = .noise k s G) → T z = none) :
    mean (lawWith (ro Ora₅.law) (group x salt t G) T) (fun r => φ r.1) = mean ((ρ.noise G).elim (pure 0) fun a => (t + ·) <$> wide ρ a) φ := by
  unfold group
  rcases e : ρ.noise G with _ | a
  · simp only [if_true, mean_lawWith_pure, Option.elim_none, mean_pure']
  · rw [if_neg (by simp)]
    refine mean_sat (sat_off _ (only_call (by simp)) h) fun key T' n => ?_
    rw [mean_lawWith_map, Option.elim_some, mean_map']
    exact (mean_look (n _ ⟨_, _, rfl⟩) fun y => φ (t + y)).trans (by simp only [Ora₅.law, e, Option.elim_some])
theorem law_groups (salt) (t : Finset (Party ρ) → Pair) (h : ∀ k s G, T (.noise k s G) = none) (φ) :
    mean (lawWith (ro Ora₅.law) (across fun G => group x salt (t G) G) T) (fun r => φ r.1) =
      mean (indep fun G => (ρ.noise G).elim (pure 0) fun a => (t G + ·) <$> wide ρ a) φ :=
  law_across (fun G T => ∀ z, (∃ k s, z = .noise k s G) → T z = none) (fun G => law_group salt (t G) G)
    (fun j k T ne n => sat_off _ (only_ite only_pure (only_bind (only_call (by simp)) fun _ => only_map (only_call (by simpa using ne)))) n)
    (fun G z ⟨_, _, e⟩ => e ▸ h ..) φ
theorem law_pieces (salt) (h : ∀ s a U, T (.piece s a U) = none) (φ) :
    mean (lawWith (ro Ora₅.law) (across fun U => look (.piece (x U) salt U)) T) (fun r => φ r.1) = mean (indep fun _ => wide ρ ρ.α) φ :=
  law_across (f := fun U => look (.piece (x U) salt U)) (fun U T => ∀ z, (∃ s a, z = .piece s a U) → T z = none)
    (fun U T φ n => mean_look (n _ ⟨_, _, rfl⟩) φ)
    (fun j k T ne n => sat_off _ (only_call (x := Ora₅.piece (x j) salt j) (by simpa using ne)) n) (fun U z ⟨_, _, e⟩ => e ▸ h ..) φ
theorem law_pairs (salt) (h : ∀ a b c d, T (.pairKey a b c d) = none) (φ) :
    mean (lawWith (ro Ora₅.law) (across fun p : Party ρ × Party ρ => look (.pairKey p.1 p.2 (common x {p.1, p.2}) salt)) T)
      (fun r => φ r.1) = mean (Common.unif (Party ρ × Party ρ → B32)) φ := by
  have e : indep (fun _ : Party ρ × Party ρ => Common.unif B32) = Common.unif _ := by
    ext y; simp [indep_apply, ENNReal.inv_pow]
  exact e ▸ law_across (f := fun p : Party ρ × Party ρ => look (.pairKey p.1 p.2 (common x {p.1, p.2}) salt)) (L := fun _ => Common.unif B32)
    (fun p T => ∀ z, (∃ c d, z = .pairKey p.1 p.2 c d) → T z = none) (fun p T φ n => mean_look (n _ ⟨_, _, rfl⟩) φ)
    (fun j k T ne n => sat_off _ (only_call (x := Ora₅.pairKey j.1 j.2 (common x {j.1, j.2}) salt)
      fun ⟨_, _, e⟩ => ne (by injection e with a b; exact Prod.ext a b)) n) (fun U z ⟨_, _, e⟩ => e ▸ h ..) φ
/-- The order in which the points are read. -/
def rank : Ora₅ ρ → ℕ | .salt .. => 1 | .matrix _ => 2 | .pairKey .. => 3 | .piece .. => 4 | .noise .. => 5 | _ => 0
theorem mean_next {β} {p : Prog (Ora₅ ρ) Ora₅.Ans α} {f : α → Prog (Ora₅ ρ) Ora₅.Ans β} {k φ L} {G : α → ℝ≥0∞}
    (law : ∀ ψ, mean (lawWith (ro Ora₅.law) p T) (fun r => ψ r.1) = mean L ψ) (only : Only (¬ k + 1 ≤ rank ·) p) (h : ∀ z, k ≤ rank z → T z = none)
    (b : ∀ a T, (∀ z, k + 1 ≤ rank z → T z = none) → mean (lawWith (ro Ora₅.law) (f a) T) φ = G a) :
    mean (lawWith (ro Ora₅.law) (p >>= f) T) φ = mean L G := by
  rw [mean_lawWith_seq, ← law]
  exact mean_congr _ fun r hr => b _ _ (sat_off _ only (fun z e => h z (by omega)) r hr)
/-- **The draws are those of a deal**, with a uniform matrix and uniform pair keys. -/
theorem law_ahead (h : ∀ z, 1 ≤ rank z → T z = none) (φ) :
    mean (lawWith (ro Ora₅.law) (ahead v c x) T) (fun r => φ r.1.drawn) = mean (drawing (deal ρ)) φ := by
  have e : mean (drawing (deal ρ)) φ = mean (Common.unif (Dig × Rho)) fun s => mean (Common.unif Mat) fun A =>
      mean (Common.unif (Party ρ × Party ρ → B32)) fun K => mean (deal ρ) fun d => φ ((s.2, A), d, fun a b => K (a, b)) := by
    simp only [drawing, mean_bind', mean_pure', mean_unif_prod, mean_const]
    exact congrArg _ (funext fun r => congrArg _ (funext fun A => (mean_comm ..).trans
      (mean_unif_congr (Equiv.curry ..) fun K => mean (deal ρ) fun d => φ ((r, A), d, K)).symm))
  unfold ahead
  rw [e]
  refine mean_next (mean_look (z := .salt v c) (h _ le_rfl)) (only_call (by simp [rank])) h fun s T h => ?_
  refine mean_next (mean_look (z := .matrix s.2) (h _ le_rfl)) (only_call (by simp [rank])) h fun A T h => ?_
  refine mean_next (law_pairs s.1 fun _ _ _ _ => h _ le_rfl)
    (only_across fun p => only_call (x := Ora₅.pairKey p.1 p.2 (common x {p.1, p.2}) s.1) (by simp [rank])) h fun K T h => ?_
  simp only [deal, mean_bind', mean_pure']
  refine mean_next (law_pieces s.1 fun _ _ _ => h _ le_rfl) (only_across fun U => only_call (x := Ora₅.piece (x U) s.1 U) (by simp [rank])) h
    fun p T h => ?_
  simp only [mean_lawWith_seq, mean_lawWith_pure]
  have := law_groups (x := x) (T := T) s.1 (fun G : Finset (Party ρ) => ∑ U with Disjoint U.1 G, p U) (fun _ _ _ => h _ le_rfl)
    fun e => φ ((s.2, A), ⟨p, e⟩, fun a b => K (a, b))
  exact this

end Glaze.Game.Generated.Runs
