import Flurry.Proof.RebaseBlind
import Common.MLDSA
import Common.Basic
import Common.Oracle
import Common.Prog
import Common.Laws
/-! # Rebase, part 3: the three parts that read a share, at a fixed oracle and at the shifted one -/
noncomputable section
open Common
namespace Flurry.Rebase
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {α β : Type} {A : Mat}

/-- The part of F_i that the honest dealers give. -/
def off (g : Ora G) (i : Party G) (grp : Bytes) (D : Finset (Party G)) (kid : Dig) (ds : Party G → Dig) : Share :=
  ∑ j ∈ D \ G.C, rot (turnsAt g D kid j) (g (.inr (.hidden (min i j) (max i j) (.deal grp j i (ds j)))))
def offset (g : Ora G) : Offset G := fun x => off g x.1 x.2.2.1 x.2.2.2.1.D x.2.2.2.1.kid x.2.2.2.2.1
theorem offset_merge (g1 : Ora G) (g2 : Pt G → Tag) : offset (merge g1 g2) = offset g1 := rfl
/-- The oracle of the game with base, for the oracle g of the game with shares. -/
def after (g : Ora G) : Ora G := shifted (offset g) g
theorem agree_after (g : Ora G) : Agree g (after g) := fun z h => merge_other _ _ z h
theorem agree_self (g : Ora G) : Agree g g := fun _ _ => rfl
/-- The part of F_i that the coordinator and the corrupt dealers give. -/
def known (g : Ora G) (m : Mem G) (k : Key G) (sum : Share) : Share :=
  sum + ∑ j ∈ k.D ∩ G.C, rot (turnsAt g k.D k.kid j) (value g m k.i j (.deal k.grp j k.i (k.ds j)))
def whole (g : Ora G) (m : Mem G) (k : Key G) (sum : Share) : Share := known g m k sum + off g k.i k.grp k.D k.kid k.ds
theorem honest_sum (g : Ora G) (m : Mem G) (k : Key G) :
    ∑ j ∈ k.D \ G.C, rot (turnsAt g k.D k.kid j) (if j ∈ k.D \ G.C then value g m k.i j (.deal k.grp j k.i (k.ds j)) else 0) =
      off g k.i k.grp k.D k.kid k.ds :=
  sum_congr rfl fun j hj => by rw [if_pos hj, value, if_neg (mem_sdiff.1 hj).2]
theorem value_keep (g : Ora G) (m : Mem G) (k : Key G) (hk : k.i ∉ G.C) (r : Vouch G) (hD : r.D = k.D) (hkid : r.kid = k.kid)
    (b : Share) : value (after g) m k.i k.i (.keep k.i k.grp r k.ds b) =
      value g m k.i k.i (.keep k.i k.grp r k.ds (b + off g k.i k.grp k.D k.kid k.ds)) := by
  rw [value, value, if_neg hk, if_neg hk, min_self, max_self, ← hD, ← hkid]; rfl
theorem fx_tag (g : Ora G) (m : Mem G) (i : Party G) (l grp r ds F) (K : Mid G) :
    Common.fixed g (OptionT.run (α := Tag) (byPair m i i (.keep l grp r ds F) : MidAct G _) K) =
      PMF.pure (some (α := Tag) (value g m i i (.keep l grp r ds F)), K) := fx_byPair ..
theorem fx_shareBy (g : Ora G) (m : Mem G) (κ : ℕ) (k : Key G) (r : Vouch G) (sum : Share) (K F b l) :
    Common.fixed g ((shareBy byPair m κ k r (turnsAt g k.D k.kid) sum).run (alter K F b l)) =
      PMF.pure (some (value g m k.i k.i (.keep k.i k.grp r k.ds (whole g m k sum))), alter K (update F κ (whole g m k sum)) b l) := by
  have e : sum + ∑ j ∈ k.D, rot (turnsAt g k.D k.kid j) (if j ∈ k.D then value g m k.i j (.deal k.grp j k.i (k.ds j)) else 0) =
      whole g m k sum := by
    rw [whole, known, ← honest_sum g m k, add_assoc, ← sum_inter_add_sum_sdiff k.D G.C]
    exact congrArg (sum + ·) (congrArg₂ (· + ·) (sum_congr rfl fun j hj => by rw [if_pos (mem_inter.1 hj).1])
      (sum_congr rfl fun j hj => by rw [if_pos (mem_sdiff.1 hj).1, if_pos hj]))
  simp only [shareBy, act_run_bind, fx_bind, fx_deals, PMF.pure_bind, modify_run, fx_pure]
  rw [fx_tag, e]; rfl
theorem fx_baseOf (g : Ora G) (m : Mem G) (k : Key G) (sum : Share) (K : Mid G) :
    Common.fixed (after g) ((baseOf m k (turnsAt g k.D k.kid) sum : MidAct G _).run K) =
      PMF.pure (some (known g m k sum), K) := by
  simp only [baseOf, act_run_bind, fx_bind, fx_deals, PMF.pure_bind, act_run_pure, fx_pure, known]
  refine congrArg (fun x => PMF.pure (some (sum + x), K)) (sum_congr rfl fun j hj => ?_)
  rw [if_pos hj]; rfl
variable (g : Ora G) (m : Mem G) (κ : ℕ) (k : Key G) (hk : k.i ∉ G.C) (r : Vouch G) (hD : r.D = k.D) (hkid : r.kid = k.kid)
include hk hD hkid
theorem fx_keep (sum : Share) (K F b l) :
    Common.fixed (after g) (((based A False).keep m κ k r (turnsAt g k.D k.kid) sum).run (alter K F b l)) =
      PMF.pure (some (value g m k.i k.i (.keep k.i k.grp r k.ds (whole g m k sum))),
        alter K F (update b κ (known g m k sum)) ((k.i, k.grp, r, k.ds, known g m k sum) :: l)) := by
  simp only [based, act_run_bind, fx_bind, fx_baseOf, PMF.pure_bind, modify_run, fx_pure]
  rw [fx_tag, value_keep g m k hk r hD hkid]; rfl
theorem fx_enter (sum : Share) (v : Tag) (K F b l) :
    Common.fixed (after g) (((based A False).enter m κ k r (turnsAt g k.D k.kid) sum v).run (alter K F b l)) =
      if value g m k.i k.i (.keep k.i k.grp r k.ds (whole g m k sum)) = v then
        (unif Dig).map fun nu => (some nu, alter K F (update b κ (known g m k sum)) l)
      else PMF.pure (none, alter K F b l) := by
  simp only [based, act_run_bind, fx_bind, fx_baseOf, PMF.pure_bind, get_run, fx_pure, test_run, IsEmpty.forall_iff, true_and]
  rw [fx_tag, value_keep g m k hk r hD hkid, PMF.pure_bind, ← whole]
  by_cases h : value g m k.i k.i (.keep k.i k.grp r k.ds (whole g m k sum)) = v
  · simp only [h, if_true, pure_bind, modify_run, up_run, fx_map, fx_sample]; rfl
  · simp only [h, if_false, pure_bind]; rfl
omit hk hD hkid
theorem fx_enter_left (sum : Share) (v : Tag) (K F b l) :
    Common.fixed g (((hiddenKeys A).enter m κ k r (turnsAt g k.D k.kid) sum v).run (alter K F b l)) =
      if value g m k.i k.i (.keep k.i k.grp r k.ds (whole g m k sum)) = v then
        (unif Dig).map fun nu => (some nu, alter K (update F κ (whole g m k sum)) b l)
      else PMF.pure (none, alter K (update F κ (whole g m k sum)) b l) := by
  simp only [logs, act_run_bind, fx_bind, fx_shareBy, PMF.pure_bind, fx_pure, test_run]
  by_cases h : value g m k.i k.i (.keep k.i k.grp r k.ds (whole g m k sum)) = v
  · simp only [h, if_true, up_run, fx_map, fx_sample]
  · simp only [h, if_false]; rfl
/-- Both codes answer as an act that reads the given share. -/
def answerOn (m : Mem G) (τ : ℕ) (k : Key G) (ct : Request G) (w : Party G → ZMod 512) (c : Fin 256 → ℤ) (d : Dig)
    (F : Share) : MidAct G Share := do
  let v ← masksBy byPair m k (ct.S.erase k.i) d
  pure (rot (w k.i) (modq ((← get).x τ).1) + scale c (weight ct.S k.i • F) + signed ct.S k.i v)
theorem ablind_answerOn (τ ct w c d F) : ABlind (answerOn m τ k ct w c d F) :=
  (ablind_masks m k _ d).bind fun v => ABlind.read
    (f := fun K => rot (w k.i) (modq (K.x τ).1) + scale c (weight ct.S k.i • F) + signed ct.S k.i v) fun _ _ _ _ => rfl
theorem masks_keep (g : Ora G) (J : Finset (Party G)) (d : Dig) (K : Mid G) : Common.fixed g ((masksBy byPair m k J d).run K) =
    PMF.pure (some fun j => if j ∈ J then value g m k.i j (.mask k.kid d (min k.i j) (max k.i j)) else 0, K) :=
  fx_each g _ _ K fun j => by
    split
    · exact fx_byPair ..
    · rfl
theorem fx_answer_left (τ a ct w c d) (K : Mid G) : Common.fixed g (((hiddenKeys A).answer m τ k a ct w c d).run K) =
    Common.fixed g ((answerOn m τ k ct w c d (K.F a.key)).run K) := by
  simp only [logs, answerOn, act_run_bind, fx_bind, masks_keep, PMF.pure_bind, get_run, fx_pure]
theorem fx_answer (τ a ct w c d) (K : Mid G) : Common.fixed (after g) (((based A False).answer m τ k a ct w c d).run K) =
    Common.fixed (after g) ((answerOn m τ k ct w c d (K.base a.key + off g k.i k.grp k.D k.kid k.ds)).run K) := by
  simp only [based, answerOn, act_run_bind, fx_bind, masks_keep, fx_turnsOf, fx_deals, PMF.pure_bind, get_run, fx_pure,
    honest_sum]
  rfl
theorem take_eq (j x tag) : (based A False).take m k j x tag = (hiddenKeys A).take m k j x tag := by
  simp only [based, logs, IsEmpty.forall_iff, and_true]
theorem ablind_take (j x tag) : ABlind ((hiddenKeys A).take m k j x tag) :=
  (ablind_byPair m k.i j (.tag k.kid j k.i x) trivial).bind fun _ => .pure _
end Flurry.Rebase
