import Aggregate.Statement.Streams
import Aggregate.Proof.LazyLattice
import Digest.Main
/-! Digests of the family on tables of streams. -/
noncomputable section
namespace Aggregate.Streams.Proof
open Classical Common Finset Digest.Family Lazy Lazy.Proof
open Aggregate.Quantum (via_bind ans)
open scoped ENNReal
variable {p : Params} (S : Source (KeyMatrix p)) {Place : Type} [Fintype Place]

theorem shift_apply (α β : Place) (T : Place → S.X) :
    (digest S Place).shift α T β = if β = α then add S (Matrix.fromRows 0 (p.Λ • 1)) (T β) else T β := by
  unfold digest
  rw [Equiv.piCongrRight_apply, Pi.map_apply]
  split_ifs <;> rfl
theorem read_add (c) (x : S.X) : S.read (add S c x) = (S.read x).map (· + c) := by
  cases h : S.read x with
  | none => simp only [add, h, Option.elim_none, Option.map_none]
  | some G => simp only [add, h, Option.elim_some, S.read_write, Option.map_some]
theorem read_shift (α β : Place) (T : Place → S.X) :
    (S.read ((digest S Place).shift α T β)).isSome = (S.read (T β)).isSome := by
  rw [shift_apply]
  split_ifs
  · rw [read_add, Option.isSome_map]
  · rfl
theorem matrices_written (x : Place → S.X) (G : Place → KeyMatrix p) (α β : Place)
    (h : (S.read (S.write (x β) (G β))).isSome) :
    matrices S ((digest S Place).shift α fun β => S.write (x β) (G β)) β = shift p α G β := by
  rw [S.read_write, Option.isSome_map] at h
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h
  refine (congrArg (fun y => (S.read y).getD 0) (shift_apply S α β _)).trans ?_
  split_ifs with hb
  · subst hb
    simp only [read_add, S.read_write, hy, Option.map_some, Option.getD_some, shift, Equiv.coe_addRight, Pi.add_apply,
      Pi.single_eq_same]
  · simp only [S.read_write, hy, Option.map_some, Option.getD_some, shift, Equiv.coe_addRight, Pi.add_apply,
      Pi.single_eq_of_ne hb, add_zero]

theorem binds (hr : Room p) : (digest S Place).Binds (narrow S) := fun K T α s d X _ hn hα hs ho =>
  Digest.Main.familyDecodingNarrow p hr _ s α K d X (hn α s hα hs fun β hβ => read_shift S α β T ▸ ho.1 β hβ) ho.2

theorem world_mean (f : Trapdoor p × (Place → S.X) → ℝ≥0∞) : ∑' z, (digest S Place).world z * f z =
    ∑' z, world p Place z * ∑' x, unif (Place → S.X) x * f (z.1, fun α => S.write (x α) (z.2 α)) := by
  have bind {α β : Type} (μ : PMF α) (k : α → PMF β) (g : β → ℝ≥0∞) :
      ∑' b, μ.bind k b * g b = ∑' a, μ a * ∑' b, k a b * g b := by
    simp only [PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, mul_assoc]
    exact ENNReal.tsum_comm
  refine (bind (world p Place) _ f).trans (tsum_congr fun z => congrArg _ ((bind _ _ f).trans
    (tsum_congr fun x => congrArg _ ?_)))
  rw [tsum_eq_single (z.1, fun α => S.write (x α) (z.2 α)) fun b hb => by simp [hb]]
  simp

theorem wide_le : (digest S Place).wide (narrow S) ≤ (familyDigest p Place).wide (allNarrow p) := by
  refine (wide_eq (D := digest S Place) (narrow S)).trans_le
    (le_of_le_of_eq ?_ (wide_eq (D := familyDigest p Place) (allNarrow p)).symm)
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top ?_) ((world_mean S _).trans_le
    (ENNReal.tsum_le_tsum fun z => mul_le_mul_right ?_ _))
  · exact (ENNReal.tsum_le_tsum fun z => mul_le_of_le_one_right' (ind_le_one _)).trans_eq (PMF.tsum_coe _)
  · refine (ENNReal.tsum_le_tsum fun x => mul_le_mul_right (ind_mono (P' := ¬ allNarrow p z.1 z.2) (mt fun hn => ?_)) _).trans_eq
      (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
    intro α s hα hs hso
    obtain ⟨h1, E, h2, h3⟩ := hn α s hα hs
    exact ⟨h1, E, fun i hi => by rw [matrices_written S x z.2 α i (hso i hi)]; exact h2 i hi, h3⟩

/-- Writing matrices over streams, place by place, is a bijection of pairs of tables. -/
def swap : (Place → KeyMatrix p) × (Place → S.X) ≃ (Place → S.X) × (Place → KeyMatrix p) where
  toFun z := (fun α => S.write (z.2 α) (z.1 α), fun α => (S.read (z.2 α)).getD (z.1 α))
  invFun z := (fun α => (S.read (z.1 α)).getD (z.2 α), fun α => S.write (z.1 α) (z.2 α))
  left_inv z := Prod.ext (funext fun α => by cases h : S.read (z.2 α) <;> simp [S.read_write, h])
    (funext fun α => S.write_back _ _)
  right_inv z := Prod.ext (funext fun α => S.write_back _ _)
    (funext fun α => by cases h : S.read (z.1 α) <;> simp [S.read_write, h])

theorem hides (test) : (digest S Place).gap test ≤ lweOf S test := by
  refine le_trans (le_of_eq ?_) (Aggregate.Proof.familyHides (Digest.Main.familyHides p) _)
  simp only [DigestScheme.gap, chance_eq, bind_eq, sample_bind, wp_draw]
  exact congrArg₂ (fun a b : ℝ≥0∞ => |a.toReal - b.toReal|) (world_mean S _)
    (mean_over (swap S (Place := Place)) fun T => wp (test T) ind)

theorem lawful : (pointwise S Place).Lawful :=
  ⟨world_pair _ fun (z : Trapdoor p × (Place → KeyMatrix p)) x => (z.1, fun β => S.write (x β) (z.2 β)),
    fun a T => funext fun β => shift_apply S a β T⟩

theorem written_on (test : Prog Place (fun _ => S.X) Prop) (G : Place → KeyMatrix p) :
    wp (onTable (written S test) G) ind =
      ∑' x, unif (Place → S.X) x * wp (onTable test fun β => S.write (x β) (G β)) ind := by
  simp only [onTable, written, aside_via, aside_closed, via_via, via_bind, via_call, via_ret, bind_eq, pure_eq]
  rfl

theorem gap_written (test : Prog Place (fun _ => S.X) Prop) :
    gap (pointwise S Place).make test = gap (family p Place).make (written S test) := by
  have real : onDemand (pointwise S Place).make test = onDemand (family p Place).make (written S test) := by
    refine (onDemand_eq (pointwise S Place).make test).trans (Eq.trans (congrArg ENNReal.toReal (tsum_congr fun k =>
      congrArg (_ * ·) ?_)) (onDemand_eq (family p Place).make (written S test)).symm)
    exact (mean_pair fun (c : Place → (family p Place).Coins) (x : Place → S.X) =>
      wp (onTable test fun β => S.write (x β) ((family p Place).make k (c β))) ind).trans
      (tsum_congr fun c => congrArg (_ * ·) (written_on S test _).symm)
  have ideal : onDemand (fun (_ : Unit) (x : S.X) => x) test =
      onDemand (fun (_ : Unit) (x : KeyMatrix p) => x) (written S test) :=
    (onDemand_unif test).trans (Eq.trans (congrArg ENNReal.toReal ((mean_over (swap S (Place := Place)) fun T =>
      wp (onTable test T) ind).trans (tsum_congr fun G => congrArg (_ * ·) (written_on S test G).symm)))
      (onDemand_unif (written S test)).symm)
  exact congrArg₂ (fun a b => |a - b|) real ideal

theorem carries : Carries S Place :=
  ⟨binds S, wide_le S, hides S, lawful S, fun test =>
    ⟨(gap_written S test).trans_le (family_hides (Digest.Main.familyHides p) _), fun r m h => mix_calls r _ m
      (calls_aside _ (calls_mono (calls_via (c := 1) (fun _ => by
        exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩) h) (by omega)))⟩⟩
theorem exact : Exact S Place := by
  intro hr hs K T α s d X hw _ hα hl ho
  obtain ⟨z, hz, hw⟩ := (PMF.mem_support_bind_iff _ _ _).1 hw
  obtain ⟨x, -, hw⟩ := (PMF.mem_support_bind_iff _ _ _).1 hw
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).1 hw)
  obtain ⟨h1, h2, h3, E, h4, h5⟩ := Digest.Main.familyWorldTrapdoor p z.1 z.2 id s α hz (fun _ _ _ _ h => h) hα hl
  exact Digest.Main.familyDecoding p hr hs _ s α z.1 d X ⟨h1, h2, h3, E, fun i hi => by
    rw [matrices_written S x z.2 α i ((read_shift S α i _).symm.trans (ho.1 i hi))]; exact h4 i hi, h5⟩ ho.2

theorem forgers : Forgers S Place := fun _ _ _ _ _ B =>
  Lazy.Proof.bounds B (lawful S) fun test => ((carries S).2.2.2.2 test).1

theorem seldom : Seldom := fun _ => by
  simpa only [pairs, Option.isNone_map] using Digest.Main.ringStreams.2.2
end Aggregate.Streams.Proof
