import Selection.Proof.Single.Digest
import Selection.Proof.Single.ToyWins
/-! The term for collisions and the condition on the verifier are both needed. -/
namespace Selection.Single
open Faest Scheme Toy
open Faest.Prog hiding pure bind
variable {lam h k d γ : Nat}
local notation "𝓢" => scheme lam h k d γ

namespace Digest

theorem probMsgROM_zero {S : Scheme} {n : Nat} (f : S.Others) {p : Prog (S.MsgSig n) Bool} (hp : All (· = false) p) :
    S.probMsgROM n f p = 0 := by
  rw [probMsgROM_eq, expect_congr_on (hp.simulate _ _) (g := fun _ => 0) fun _ e => ind_false (by simp [e]),
    expect_const]

theorem check_false (hl : 0 < lam) {F : (𝓢).Functions} (hF : ∀ q, F (.other q) = world 0 id q) (μ a) :
    fix F ((𝓢).check () μ (1, a, 0)) = .pure false := by
  rw [fix_check, hF]
  refine congrArg _ (decide_eq_false ?_)
  simpa only [world, id, GF.mul_zero, GF.add_zero] using GF.zero_ne_one_of_pos hl

theorem apart_strings (hl : 0 < lam) : (𝓢).probROM (world 0 id) ((𝓢).nmaGame signIfApart) = 1 - 1 / 2 ^ h := by
  have tail (y y' : BitVec h) (c) : (run (world 0 id) ((if y = y' then .pure ([], 1, .replicate k 0, 0) else signer [] () :
      Prog (𝓢).All _).bind fun o => (𝓢).check () o.1 o.2) c).expect (fun r => ind (r.1 = true)) =
      1 + -1 * ind (y' = y) := by
    by_cases e : y = y'
    · rw [ite_eq_left e, ind_true e.symm, expect_congr_on (g := fun _ => 0)
        (all_run (P := (· = false)) _ _ c fun F hF => by rw [pure_bind', check_false hl hF.1]; rfl)
        fun _ e => ind_false (by simp [e]), expect_const]
      grind
    · rw [ite_eq_right e, ind_false (Ne.symm e), expect_congr_on (g := fun _ => 1) (signer_wins _ _ _ c)
        fun _ e => ind_true e, expect_const]
      grind
  have step {α : Type} (f : (𝓢).Others) (μ) (g : BitVec h → Prog (𝓢).All α) (c : Cache (𝓢)) (F)
      (hc : c.last.lookup ([], μ, (0 : Fin 1)) = none) :
      (run f (.query (.last [] μ (0 : Fin 1)) g) c).expect F =
        avg fun y => (run f (g y) { c with last := (([], μ, (0 : Fin 1)), y) :: c.last }).expect F := by
    simp only [run, simulate_query, rom_last, hc, expect_bind, expect_bits, expect_pure]
  rw [probROM_eq]
  show (run (world 0 id) ((signIfApart ()).bind fun o => (𝓢).check () o.1 o.2) {}).expect _ = _
  rw [signIfApart, query_bind, step _ _ _ _ _ rfl, avg_congr fun y => by rw [query_bind, step _ _ _ _ _ rfl]]
  refine (avg_congr fun y => avg_congr fun y' => tail y y' _).trans ?_
  simp only [avg_add, avg_mul_left, avg_ind_eq, avg_const, card_bitVec, Rat.natCast_pow, Rat.natCast_ofNat]
  grind

/-- The last hash read through an empty digest. -/
def collapse (F : (𝓢).Functions) : (𝓢).Functions
  | .last ι _ ctr => F (.last ι [] ctr)
  | q => F q

theorem apart_messages (hl : 0 < lam) :
    (𝓢).probMsgROM 0 (world 0 id) ((𝓢).nmaMsgGame 0 ((𝓢).msgForger 0 signIfApart)) = 0 := by
  refine probROM_of_all _ _ false fun F hF => ?_
  rw [bind_eq, fix_bind]
  refine (all_digest (P := (· = false)) F _ [] fun H _ => ?_).bind fun _ e => e
  have fns_eq {α} (p : Prog (𝓢).All α) : fixMsg F H ((𝓢).fns 0 p) = fix F p := lift_lift ..
  have : fixMsg F H ((𝓢).msgForger 0 signIfApart ()) = fix (collapse F) (signIfApart ()) :=
    (lift_lift ..).trans (congrArg (Prog.lift · _) (funext fun q => by cases q <;> rfl))
  show All _ (fixMsg F H (((𝓢).msgForger 0 signIfApart ()).bind _))
  rw [fixMsg, lift_bind, ← fixMsg, this, signIfApart, fix_query, fix_query]
  erw [ite_eq_left rfl]
  show All _ (fixMsg F H ((𝓢).fns 0 ((𝓢).check () _ _)))
  rw [fns_eq, check_false hl hF]; rfl

end Digest
open Digest

theorem toyCollision : ToyCollision := fun _ _ _ _ _ hl => ⟨apart_strings hl, apart_messages hl⟩

theorem toyReadsString : ToyReadsString := by
  intro lam h k d γ n hn S f
  refine ⟨probROM_of_all _ _ true fun _ _ => rfl, fun B => probMsgROM_zero f ?_⟩
  refine all_bind.2 (all_of_forall (fun _ => all_bind.2 (all_of_forall (fun _ => fun (y : BitVec n) => ?_) _)) _)
  show (toBits y).isEmpty = false
  rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff, toBits_length]; exact hn

end Selection.Single
