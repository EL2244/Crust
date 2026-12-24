import Refine.Aggregate.Statement.Whole
import Aggregate.Proof.Wp

/-! A control on the game with registration: each move reaches the adversary, and none of them excuses a forgery under another
key or on another message. It does not show that the code accepts any input. -/

noncomputable section
namespace Refine.Aggregate.Witness
open Aeneas Aeneas.Std Classical Aggregate.Iop Aggregate.Iop.Mod.Scheme aggregate_verify Aggregate.Reader Refine.Aggregate Common
open _root_.Aggregate Aggregate.Form
open Aggregate.Iop.KeyLists (Lst)

variable (files : Usize → Slice U8 × Slice U8 × Slice U8) (F : Mod.Scheme.Fixed Nw) (b : Fips204.Bound)
  (x : Slice U8) (m : Common.Bytes) (l : Lst)
  (y : (Fin 2 → Common.Bytes) → Block → Option Common.Bytes → Common.Bytes → KeyLists.Salt → Ending)
/-- It calls the hash, has key 0 sign `m`, corrupts key 1, registers `l`, and ends with a function of all answers. -/
def mover : Forger F b 2 := fun pk => .ask (.inr x) fun d => .ask (.inl (.sign 0 m)) fun s => .ask (.inl (.corrupt 1)) fun k =>
  .ask (.inl (.register (.inl l))) fun σ => .ret (y pk d s k σ)
/-- It wins whenever the code returns a pair under key 0 on another message, under a hashed salt or the one drawn for `l`. -/
def Moves [Fintype (Slice U8)] [Fintype Block] : Prop := chance (do
    let h ← sample (unif Sha)
    let keys ← Common.each 2 fun _ => (mldsa65 Fips204.real b).keygen
    let s ← (mldsa65 Fips204.real b).sign (keys 0).2 m
    let z := y (pub keys) (h x) s (keys 1).2
    let σ ← sample (unif KeyLists.Salt)
    pure (∃ shown, whole ⟨h, files⟩ (z σ) = .ok (some shown) ∧ (∃ p ∈ shown.flatMap Shown.pairs,
      Built.key (keysOf (z σ).list) p.1 = (keys 0).1 ∧ p.2 ≠ m) ∧
      ((z σ).salt matches .Drawn _ → keysOf (z σ).list = l ∧ saltOf h l (z σ).salt = σ))) ≤
  wholeGame files (mover F b x m l y) forged ∧ ∀ pk, (mover F b x m l y pk).Calls (·.isRight) 1 ∧ ¬ (mover F b x m l y pk).Calls (·.isRight) 0
theorem moves [Fintype (Slice U8)] [Fintype Block] : Moves files F b x m l y := by
  refine ⟨?_, fun pk => ⟨⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩, fun h => Nat.not_succ_le_zero 0 h.1⟩⟩
  rw [wholeGame, chance_eq, chance_eq]
  refine ENNReal.toReal_mono (wp_ind_ne_top _) ?_
  simp only [Aggregate.bind_eq, pure_eq, sample_bind, wp_draw, wp_bind, wp_ret]
  refine ENNReal.tsum_le_tsum fun h => mul_le_mul_right (wp_mono _ fun keys => ?_) _
  have no : ¬ (Built.form F b Built.onRequest).hashed (.inl l) := by simp [Built.form, Built.onRequest]
  simp only [mover, Prog.via, withHash, pure_eq, ret_bind, call_bind, serve_ask, serve_ret, host, Aggregate.bind_eq, inside_closed, wp_bind,
    wp_ret, if_neg no, salted]
  refine wp_mono _ fun s => ENNReal.tsum_le_tsum fun σ => mul_le_mul_right (ind_mono ?_) _
  rintro ⟨shown, h1, ⟨p, h2, h3, h4⟩, h5⟩ r hr
  have same : ∀ a c : Option (List Shown), (Result.ok a : Result _) = .ok c → a = c := fun a c e => by simpa using e
  obtain rfl := same _ _ (h1.symm.trans hr)
  refine ⟨shown, rfl, ⟨0, p, h2, h3, by simp, by simpa using h4⟩, fun d => ?_⟩
  obtain ⟨a, c⟩ := h5 d
  exact List.mem_singleton.2 (by rw [a, c]; rfl)

end Refine.Aggregate.Witness
