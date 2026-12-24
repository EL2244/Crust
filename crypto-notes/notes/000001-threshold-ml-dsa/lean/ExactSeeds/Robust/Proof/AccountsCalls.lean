import ExactSeeds.Robust.Proof.Base
import ExactSeeds.SlotRuns.Proof.BoxHopKeep
/-! The rules make no call, the order of acts calls on a summary once for an account or an answer, and two summaries rarely share a digest. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Acc
open Classical Finset Function Common Engine
open RobustTools (Checks)
open SlotRuns.Proof.Hop (via_foldlM via_several via_masks quiet_bind bind_quiet quiet_foldlM quiet_via)
open scoped ENNReal

section Via
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (g : (x : Q) → Prog Q' R' (R x)) {Γ : Profile} {ρ : Rule} (cap : ℕ)
  (hash : Bytes → Prog Q R Out) (pk : Online.Key) (a : Rho × Mat) (s : Pair)
theorem via_go (A : Mat) (b r z named h) :
    ((trueValues Γ.N ρ Γ.σ A s : Values Q R _ _ _).go b r z named h).via g = (trueValues Γ.N ρ Γ.σ A s).go b r z named h := by
  simp only [trueValues, via_bind, via_several, via_sample, via_masks, via_pure]
theorem via_challenges (r : Request Γ) (v) : (challenges hash pk r v).via g = challenges (fun x => (hash x).via g) pk r v := by
  unfold challenges
  split
  · simp only [via_bind, via_digest', via_map, via_each, via_challengeOf']
  · rfl
theorem via_settle (A : Mat) (r st) : (settle Γ ρ (trueValues Γ.N ρ Γ.σ A s : Values Q R _ _ _) r st).via g =
    settle Γ ρ (trueValues Γ.N ρ Γ.σ A s) r st := by
  unfold settle
  rw [via_foldlM]
  congr 1; funext st a
  split <;> rfl
theorem via_memory {G : Engine Γ} (ask st) :
    (memory (G := G) ρ cap hash a s ask st).via g = memory (G := G) ρ cap (fun x => (hash x).via g) a s ask st := by
  cases ask <;> simp only [memory, host, via_ite, via_pure, via_map, via_settle, via_bind, via_challenges]
  case reply =>
    split
    · simp only [via_bind, via_challenges]
      congr 1; funext c; split <;> rfl
    · rfl
  case look =>
    congr 2; funext c; split <;> (try simp only [via_ite]) <;> rfl
  all_goals split <;> first | rfl | simp only [via_ite, via_pure, via_map, via_settle, via_bind, via_go]
/-- With a fixed hash the rules are one program with no calls, under each type of calls. -/
theorem memory_eq {G : Engine Γ} (H : Bytes → Out) (ask st) : memory (G := G) (Q := Q) (R := R) ρ cap (fun y => pure (H y)) a s ask st =
    (memory (G := G) (Q := Empty) (R := fun _ => Unit) ρ cap (fun y => pure (H y)) a s ask st).via (·.elim) :=
  (via_memory (Q := Empty) (R := fun _ => Unit) (R' := R) (fun x => x.elim) cap (fun y => pure (H y)) a s ask st).symm
end Via

section Calls
variable {Q τ : Type} {R : Q → Type} {o : Q → Bool} {Γ : Profile} {G : Engine Γ} {ρ : Rule}
  {oracle : (z : G.Hash) → Prog Q R z.Ans} {H : Bytes → Out} {pk : Online.Key} {side : G.Side ρ Q R τ}
theorem quiet_memory (cap a s ask st) : (memory (G := G) (Q := Q) (R := R) ρ cap (fun y => pure (H y)) a s ask st).Calls o 0 :=
  memory_eq (Q := Q) (R := R) cap a s H ask st ▸ quiet_via _
theorem quiet_code {Z α : Type} {V : Z → Type} {f : (x : Z) → Prog Q R (V x)} (hf : ∀ z, (f z).Calls o 0) (p : Prog Z V α) :
    (p.via f).Calls o 0 := Prog.Calls.via (k := 0) (m := 0) (fun z => (hf z).mono (Nat.zero_le _)) (.none p 0)
theorem quiet_talk (S : G.accounts.Statement) {h : ℕ → G.Dg → G.accounts.Part → Prog Q R (G.Dg × G.accounts.Coins)}
    {next : G.accounts.Talk → Prog Q R G.accounts.Part} (hh : ∀ r g e, (h r g e).Calls o 0) (hn : ∀ t, (next t).Calls o 0) (n g t) :
    (Checks.talk S h next n g t).Calls o 0 := by
  induction n generalizing g t with
  | zero => trivial
  | succ n ih => exact quiet_bind (hn _) fun _ => quiet_bind (hh ..) fun _ => .ite trivial (ih ..)
/-- The calls on summaries. -/
def summing : G.Hash → Bool | .summary _ => true | _ => false
/-- The asks that may lead to such a call. -/
def counted : (Empty ⊕ G.Hash) ⊕ G.Ask ρ → Bool
  | .inl (.inr z) => summing z
  | .inr (.account ..) | .inr (.answer ..) => true
  | _ => false
theorem front_calls {k : ℕ} (h : ∀ z, (oracle z).Calls o (k * (summing z).toNat))
    (rules : ∀ y x, (side.rules y x).Calls o 0) (sends : ∀ m i u l x, (side.sends m i u l x).Calls o 0)
    (commits : ∀ m i u y x, (side.commits m i u y x).Calls o 0) (reveals : ∀ i g r x, (side.reveals i g r x).Calls o 0)
    (passes : ∀ i g E x, (side.passes i g E x).Calls o 0) (proves : ∀ m i st S x, (side.proves m i st S x).Calls o 0)
    (answers : ∀ m i y sm x, (side.answers m i y sm x).Calls o 0) (y st) :
    (front (Q₀ := Empty) (R₀ := fun _ => Unit) (·.elim) oracle (fun y => pure (H y)) pk side y st).Calls o (k * (counted y).toNat) := by
  have close (m i au n x) : (closes side m i au n x).Calls o 0 := .map (.ite trivial (rules _ _).map)
  have speak (m i n u l r x) : (speaks pk side m i n u l r x).Calls o 0 := by
    refine quiet_bind (sends ..) fun y => .ite (quiet_bind (reveals ..) fun z => ?_) (quiet_bind ?_ fun _ => trivial)
    · split
      exacts [trivial, close ..]
    · cases u.check pk.2
      exacts [trivial, commits ..]
  have take (m i n u e root x) : (takes oracle (fun y => pure (H y)) pk side m i n u e root x).Calls o 0 := by
    refine quiet_bind (h (.chain ..)) fun y => .ite (close ..) ?_
    split
    · exact .ite (close ..) (speak ..)
    · simp only [challenges_eq pk (fun _ => rfl), pure_bind]
      exact .ite (close ..) (quiet_bind (quiet_foldlM (fun _ _ => rules _ _) _ _) fun _ => .ite trivial (speak ..))
  obtain ⟨m, x⟩ := st
  rcases y with (y | z) | y
  · exact y.elim
  · exact (h z).map
  cases y <;> simp only [front]
  case fix => exact .ite trivial trivial
  case plain y => cases y <;> first | exact (rules _ _).map | trivial
  case offer => exact .ite trivial (.map (.sample _ _))
  case go =>
    split
    · exact quiet_bind (rules _ _) fun r => by split <;> trivial
    · trivial
  case verdict => exact quiet_bind (rules _ _) fun r => by split <;> trivial
  case start =>
    refine .ite (quiet_bind (rules _ _) fun r => ?_) trivial
    split
    exacts [quiet_bind (h (.name _)) fun _ => speak .., trivial]
  case audit =>
    split
    · refine quiet_bind (rules _ _) fun r => ?_
      split
      exacts [quiet_bind (h (.audit _)) fun _ => speak .., trivial]
    · trivial
  case reply i au n e root list =>
    split
    · refine .ite (quiet_bind ?_ fun r => .ite (close ..) (.ite trivial (take ..))) (take ..)
      cases list
      exacts [trivial, passes ..]
    · trivial
  case account =>
    refine .ite (quiet_bind (h (.claim ..)) fun st => ?_) trivial
    split
    · trivial
    · refine quiet_bind (proves ..) fun r => ?_
      split
      exacts [bind_quiet (h (.summary _)) fun _ => trivial, trivial]
  case answer => exact .ite (bind_quiet (h (.summary _)) fun _ => .ite (answers ..).map trivial) trivial
end Calls

/-! ## Two summaries with one digest -/

variable {Γ : Profile} {G : Engine Γ}
/-- The table gives two summaries one digest. -/
def Clash (T : Tab (Hash.Ans (G := G))) : Prop := ∃ y y' g, y ≠ y' ∧ T (.summary y) = some g ∧ T (.summary y') = some g
/-- The summaries in the table. -/
def summed (T : Tab (Hash.Ans (G := G))) : Set G.Summary := {y | T (.summary y) ≠ none}
theorem summary_of {z : G.Hash} (h : summing z = true) : ∃ y, z = .summary y := by cases z <;> first | exact ⟨_, rfl⟩ | cases h
theorem update_other {z : G.Hash} (h : summing z = false) (T : Tab (Hash.Ans (G := G))) (v y) :
    update T z v (.summary y) = T (.summary y) := update_of_ne (by rintro rfl; cases h) _ _
theorem update_ne {y y' : G.Summary} (h : y ≠ y') (T : Tab (Hash.Ans (G := G))) (v) :
    update T (.summary y') v (.summary y) = T (.summary y) := update_of_ne (fun e => h (Hash.summary.inj e)) _ _
/-- With `n` calls on summaries, a clash has chance at most `n² / |Dg|`. -/
theorem clash_rare {α : Type} (p : Prog G.Hash Hash.Ans α) {n : ℕ} (hp : p.Calls summing n) :
    mean (lawWith (ro G.uniform) p fun _ => none) (fun r => ind (Clash r.2)) ≤ (n : ℝ≥0∞) ^ 2 / Fintype.card G.Dg := by
  refine (mean_lawWith_le_calls (h := ro G.uniform) (Ψ := fun T => ind (Clash T)) (Inv := fun m T => (summed T).encard + m ≤ n)
    (δ := n * (Fintype.card G.Dg : ℝ≥0∞)⁻¹) (fun x T m l i r hr => ?_) (fun x T m l i => ?_) hp.law hp.law (by simp [summed])).trans ?_
  · rw [(mem_ro _ hr).1]
    cases e : summing x
    · simpa only [summed, update_other e, Bool.toNat_false, Nat.sub_zero] using i
    · obtain ⟨y, rfl⟩ := summary_of e
      have s : summed (update T (.summary y) (some r.1)) ⊆ insert y (summed T) := fun z hz => by
        by_cases q : z = y
        exacts [.inl q, .inr (by simpa only [summed, Set.mem_setOf_eq, update_ne q] using hz)]
      rw [e, Bool.toNat_true] at l
      rw [Bool.toNat_true]
      calc _ ≤ (summed T).encard + 1 + (m - 1 : ℕ) := by gcongr; exact (Set.encard_le_encard s).trans (Set.encard_insert_le _ _)
        _ = (summed T).encard + m := by rw [add_assoc, ← Nat.cast_one, ← Nat.cast_add, Nat.add_sub_cancel' l]
        _ ≤ n := i
  · rcases h : T x with _ | w
    swap
    · rw [ro_some _ h, mean_pure]; exact le_self_add
    rw [ro_none _ h, mean_map]
    cases e : summing x
    · exact (mean_le _ fun v _ => ind_mono fun ⟨y, y', g, a, b, c⟩ =>
        ⟨y, y', g, a, update_other e T _ y ▸ b, update_other e T _ y' ▸ c⟩).trans le_self_add
    obtain ⟨y, rfl⟩ := summary_of e
    let D : Set G.Dg := (fun z => (T (.summary z)).getD (Classical.arbitrary G.Dg)) '' summed T
    have mem {z g} (q : T (.summary z) = some g) : g ∈ D := ⟨z, by simp [summed, q], by simp [q]⟩
    have few : D.encard ≤ n := (Set.encard_image_le _ _).trans (le_self_add.trans i)
    refine (mean_mono (g' := fun v => ind (Clash T) + ind (v ∈ D)) _ fun v _ => ?_).trans ?_
    · by_cases b : v ∈ D
      · rw [ind_pos b]; exact (ind_le_one _).trans le_add_self
      refine (ind_mono fun ⟨z, z', g, ne, q, q'⟩ => ?_).trans le_self_add
      dsimp only at q q'
      by_cases a : z = y
      · subst a
        rw [update_ne ne.symm] at q'
        rw [update_self] at q
        cases q
        exact (b (mem q')).elim
      rw [update_ne a] at q
      by_cases a' : z' = y
      · subst a'
        rw [update_self] at q'
        cases q'
        exact (b (mem q)).elim
      · exact ⟨z, z', g, ne, q, update_ne a' T _ ▸ q'⟩
    · rw [mean_add, mean_const, Bool.toNat_true, Nat.cast_one, one_mul]
      gcongr
      exact mean_ind_mem_le (unif G.Dg) (fun a => (unif_apply a).le) D n few
  · rw [ind_neg (by rintro ⟨_, _, _, -, h, -⟩; cases h), zero_add, ← mul_assoc, ← sq, div_eq_mul_inv]
end ExactSeeds.Robust.Proof.Acc
