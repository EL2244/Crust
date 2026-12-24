import Refine.Serac.Proof.Book.Fly
import Refine.Serac.Proof.Profile.Facts
import Refine.Mldsa.Proof.Exact
import Refine.SeedEngine.Proof.Wire.Take
import Refine.Mldsa.Proof.SampleBall
import Fips204.Proof.Interface
import Fips204.Proof.Model
/-! # The challenge, the window and the low part in the terms of the model -/
noncomputable section
namespace Refine.Serac.Model
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine Classical
open _root_.MoulinCores (Book Call Act Item Hold Request Program Phase Code Counts Name Split)
open Refine.NunatakCores (Ident Stand out block atCore)
open Common (Bytes)
variable {π : MoulinCores.Profile} {η : Naming π} {sh : key.Share} {j : π.Party} {C : Finset π.Party} {N : Counts} {B B' : Book π}
  {m m' : Memory Flying} {w : Option (ℕ × order.Order)} {i : ℕ} {a : Opened Flying} {x x' : Flying}
open Fips204 (real toVec ml65 R Rq toRq w1Encode sampleInBall)
open Refine.Mldsa (centre1 ballLoop used)
open Refine.NunatakCores (byPlace)

theorem toVec_byPlace {α : Type} (g : ℕ → α) (l : Fin (6 * 256)) : toVec (byPlace 6 g) l = g l.val := by
  simp only [toVec, byPlace, Fin.getElem_fin, Vector.getElem_ofFn, Fin.coe_divNat, Fin.coe_modNat, Nat.div_add_mod]
theorem encode_byPlace (g : ℕ → ℕ) (h : ∀ l, g l < 16) :
    w1Encode ml65 (byPlace 6 fun l => (g l : ℤ)) = Common.w1Encode fun l => ((toVec (byPlace 6 fun l => (g l : ℤ)) l : ℤ) : ZMod 16) := by
  have f : (Fips204.q - 1) / (2 * ml65.gamma2) - 1 = 15 := rfl
  have f4 : Fips204.bitlen 15 = 4 := Fips204.bitlens.2.2.2.2.2.2.2.2.2.1
  rw [w1Encode, f, Common.w1Encode_form, ← Fips204.flatMap_bitPack 4 _ fun _ => ZMod.val_lt _, byPlace, Vector.toList_ofFn, List.ofFn_eq_map,
    List.flatMap_map]
  refine List.flatMap_congr fun i _ => ?_
  rw [Fips204.simpleBitPack_eq _ _ fun j => by simpa [f4] using h _, f4]
  refine congrArg _ (funext fun k => ?_)
  have := toVec_byPlace (fun l => (g l : ℤ)) (finProdFinEquiv (i, k))
  simp only [byPlace] at this
  simp only [Fips204.Ntt.elt, this, Fin.getElem_fin, Vector.getElem_ofFn, Int.toNat_natCast, Int.cast_natCast, ZMod.val_natCast]
  simp [finProdFinEquiv, Nat.add_comm, Nat.mod_eq_of_lt (h _)]
theorem chal_ball (ct : Bytes) : chal (toRq (ballLoop real used 49 ct).1) = Common.sampleInBall (real.out ct) := by
  funext k
  have e := (Mldsa.ballLoop_after (X := real) (b := used) (rho := ct) (tau := 49) (by omega)).2 k
  have b := (Mldsa.Sample.after_weight 49 (real.H ct) 256).1 k
  rw [Mldsa.Sample.common_ball]
  simp only [chal, centre1, toRq, Fin.getElem_fin, Vector.getElem_map] at e ⊢
  rw [e, show used.ball = 256 from rfl]
  generalize (Fips204.ballAfter 49 (real.H ct) 256).1 k = z at b
  exact Fips204.modpm_cast z (by omega)
theorem chal_zero : chal (.replicate 256 0) = 0 := by
  funext k
  simp only [chal, centre1, Fin.getElem_fin, Vector.getElem_map, Vector.getElem_replicate, ZMod.val_zero]
  rfl
/-- The view at the start is the empty view of the model. -/
theorem view_start (M h : Bytes) (S : ℕ) (J : List ℕ) (μ d : Bytes) :
    view η sh M ⟨h, opening sh.group.profile S J μ, d, 0, true, .replicate 1536 0, none, 0, 0, []⟩ = { msg := M } := by
  simp only [view, opening, chal_zero, told, MoulinCores.View.mk.injEq, true_and]
  refine ⟨funext fun l => ?_, funext fun l => by simp, rfl, by simp⟩
  rw [toVec_byPlace]; rfl

/-- What the reply to the top gives if the attempt goes on. -/
theorem take_top {p : profile.Profile} {s s' : Shown} {b : Bytes} (e : take p s 0 b = .ok (s', true)) :
    (∃ top, s' = afterTop p s top) ∧ MoulinCores.Admitted (chal s'.c) := by
  unfold take at e
  split_ifs at e with h1 h2
  · cases ht : tops p s.parts b <;> simp only [ht, orElse, Except.map, reduceCtorEq, Except.ok.injEq, Prod.mk.injEq, decide_eq_true_eq] at e
    obtain ⟨rfl, _, h⟩ := e
    exact ⟨⟨_, rfl⟩, h⟩
  all_goals exact absurd rfl h2
/-- The model's challenge on the reported top is the challenge of the code. -/
theorem afterTop_chal (p : profile.Profile) (s : Shown) (top : ℕ) : Common.sampleInBall (real.out (Common.take 48 (real.out (s.mu ++
    Common.w1Encode fun l => ((toVec (afterTop p s top).w1 l : ℤ) : ZMod 16))))) = chal (afterTop p s top).c := by
  simp only [afterTop]
  rw [chal_ball, Fips204.take_out _ (by omega), ← encode_byPlace _ fun l => Nat.mod_lt _ (by omega)]
/-- What the reply to a stage gives if the attempt goes on. -/
theorem take_stage {p : profile.Profile} {s s' : Shown} {b : Bytes} {k : ℕ} (e : take p s (k + 1) b = .ok (s', true)) :
    k < stages p ∧ (∃ sums d, sums.length = block p.cores ∧ (k + 1 ≠ stages p → d = s.d) ∧
      s' = { s with low := s.low.take (k * block p.cores) ++ sums ++ s.low.drop ((k + 1) * block p.cores), d }) ∧
    ∀ l, k * block p.cores ≤ l → l < (k + 1) * block p.cores → InWindow p l (lowPart p s' l) := by
  unfold take at e
  rw [if_neg k.succ_ne_zero] at e
  split_ifs at e with h1 h3
  all_goals
    cases h4 : unpackQ (block p.cores) (b.take ((block p.cores * 23 + 7) / 8)) with
    | none => simp [h4, orElse] at e
    | some sums =>
      have hl := SeedEngine.Proof.Take.unpackQ_length h4
      first
      | cases h5 : unpackP 1 (b.drop ((block p.cores * 23 + 7) / 8)) with
        | none => simp [h4, h5, orElse] at e; done
        | some D =>
          simp only [h4, h5, orElse, Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Except.ok.injEq, Prod.mk.injEq,
            decide_eq_true_eq, Nat.add_sub_cancel] at e
          obtain ⟨rfl, h⟩ := e
          exact ⟨by omega, ⟨sums, _, hl, fun z => absurd h3 z, rfl⟩, h⟩
      | simp only [h4, orElse, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Except.ok.injEq, Prod.mk.injEq,
          decide_eq_true_eq, Nat.add_sub_cancel] at e
        obtain ⟨rfl, h⟩ := e
        exact ⟨by omega, ⟨sums, _, hl, fun _ => rfl, rfl⟩, h⟩
theorem block_stages {p : profile.Profile} (h : Row p) : block p.cores * stages p = 1536 ∧ 0 < block p.cores := by
  have := h.stages_mem
  simp only [block, List.mem_cons, List.not_mem_nil, or_false] at this ⊢
  rcases this with e | e | e <;> rw [show p.cores.stages.val = _ from e] <;> simp [e]
theorem inside (f : Fits η sh j C) (s : Shown) (l : Fin (6 * 256)) (h : InWindow sh.group.profile l.val (lowPart sh.group.profile s l.val)) :
    π.Inside l (lowPart sh.group.profile s l.val : ℕ) := by
  have e := f.window l
  have v : lowPart sh.group.profile s l.val < q := Nat.mod_lt _ (by norm_num)
  unfold InWindow at h
  rw [← e] at h
  unfold MoulinCores.Profile.Inside
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt v]
  simp only at h
  have : Common.q = q := rfl
  omega

end Refine.Serac.Model
