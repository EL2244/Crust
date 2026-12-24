import Gyre.Async.Proof.Keygen.ActsCalc
import Gyre.Async.Proof.Keygen.Give
import Gyre.Async.Proof.Signing.ActsDeal
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace Gyre.Async.Both.Three
open Gyre.Async.Basic Gyre.Async.Game
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {c d : Ctx K A P} {μ : Move₃ K A P} {x : Proc P A}

theorem give_eq (h : Agrees₃ c (alt₃ c d) μ x) (s : Sid P A) (j : ℕ)
    (hv : (c.actGive .none x s j).isSome → Values₃ c (alt₃ c d) μ x (.out (.give s j))) :
    (alt₃ c d).actGive .none (μ.proc x) s j = (c.actGive .none x s j).map (μ.res x) := by
  unfold Ctx.actGive at hv ⊢
  refine bind_live₃ fun i sh hl => ?_
  rw [gate_eq h]
  rw [hl, Option.bind_some] at hv
  rcases hg : c.gate .none x s .give 1 with _ | pub
  · rfl
  rcases hq : s.party' j with _ | q
  · rfl
  simp only [hg, hq, Option.bind_some, none_flag, Bool.false_or, Bool.false_eq_true, if_false, Move₃.party_proc,
    Move₃.lg_proc, Move₃.givenBy_proc, Option.isNone_map, Ctx.stepPt_none] at hv ⊢
  rw [apply_ite (Option.map _)]
  refine if_ctx_congr Iff.rfl (fun g => ?_) fun _ => rfl
  rw [if_pos (show _ = true from g)] at hv
  have e := (hv rfl).give s i sh j pub rfl hl hg
  obtain ⟨h1, h2⟩ := h.joined s i sh hl
  have hk : s.hd.kind ≠ .sign := by
    have := (Option.filter_eq_some_iff.1 hg).2
    simp only [Ctx.hasStep_none, Bool.and_eq_true, decide_eq_true_eq] at this
    rcases this.1.1.1 with hm | hm
    · intro hs
      simp [Ctx.steps, hs] at hm
    · exact hm.2
  rw [Option.map_some, e]
  simp only [Move₃.res, List.map_cons, List.map_nil, Move₃.msg, h1, Option.getD_some]
  congr 3
  rw [apply_ite (List.map _)]
  refine if_ctx_congr Iff.rfl (fun g2 => ?_) fun _ => rfl
  obtain ⟨rfl, -⟩ := g2
  simp only [List.map_cons, List.map_nil, Move₃.fact, h1, h.target s j h2 hk hq, Option.getD_some]

def flatOf (Γ : ℕ → A × A) (n : ℕ) : A := if n % 2 = 0 then (Γ (n / 2)).1 else (Γ (n / 2)).2
theorem flat_moved (a : K) : ∀ (v : Share A) (Γ : ℕ → A × A),
    flat (v.mapIdx fun k y => y + a • Γ k) = (flat v).mapIdx fun n y => y + a • flatOf Γ n
  | [], _ => rfl
  | y :: v, Γ => by
    have ih := flat_moved a v fun k => Γ (k + 1)
    have e : ∀ n, flatOf Γ (n + 1 + 1) = flatOf (fun k => Γ (k + 1)) n := fun n => by
      unfold flatOf
      rw [show (n + 1 + 1) % 2 = n % 2 by omega, show (n + 1 + 1) / 2 = n / 2 + 1 by omega]
    simp only [flat, List.mapIdx_cons, List.flatMap_cons, List.cons_append, List.nil_append, e] at ih ⊢
    rw [ih]
    simp [flatOf]
theorem pairs_moved (cs : List A) (n : ℕ) (hn : cs.length = 2 * n) (Γ : ℕ → A × A) :
    pairsAt (cs.mapIdx fun k y => y + flatOf Γ k) 0 n = (pairsAt cs 0 n).mapIdx fun k y => y + (1 : K) • Γ k := by
  refine List.ext_getElem (by simp [pairsAt]) fun k h1 _ => ?_
  have hk : k < n := by simpa [pairsAt] using h1
  have g (m : ℕ) (hm : m < cs.length) : (cs.mapIdx fun k y => y + flatOf Γ k).getD m 0 = cs.getD m 0 + flatOf Γ m := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_mapIdx, List.getElem?_eq_getElem hm]
  simp only [pairsAt, List.getElem_map, List.getElem_range, List.getElem_mapIdx, one_smul, zero_add]
  rw [g _ (by omega), g _ (by omega)]
  simp only [flatOf, Nat.mul_mod_right, if_true, Nat.mul_add_mod, show (2 * k) / 2 = k by omega,
    show (2 * k + 1) / 2 = k by omega]
  rfl
theorem positionIn_party {r : Committee P} (hn : r.ps.Nodup) {h : ℕ} {q : P} (e : r.party h = some q) : positionIn r q = some h := by
  unfold Committee.party at e
  split_ifs at e with h0
  obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 e
  rw [positionIn, if_pos (List.getElem_mem _), hn.idxOf_getElem]
  congr 1
  omega
theorem decode_eq (h : Agrees₃ c (alt₃ c d) μ x) (s : Sid P A) (js : List ℕ) :
    (alt₃ c d).actDecode .none (μ.proc x) s js = (c.actDecode .none x s js).map (μ.res x) := by
  unfold Ctx.actDecode
  simp only [none_flag, Bool.false_or, Bool.false_and, Bool.or_false, Move₃.decodedAt_proc, Option.isNone_map, Ctx.giveDeg,
    Bool.false_eq_true, if_false, alt_onDeg₃, alt_atZero₃, Ctx.quorum]
  by_cases ha : x.approvesTask s = true
  · obtain ⟨h0, hp, hN, hn⟩ := h.poly s ha
    have e : Ctx.givenVec .none (μ.proc x) s =
        movedVec (Ctx.givenVec .none x s) (flatOf (μ.Γ s ((positionIn s.hd.target x.party).getD 0))) (μ.lag s) := by
      funext i
      simp only [Ctx.givenVec, movedVec, none_flag, Bool.false_eq_true, if_false, Option.or_none, Move₃.givenBy_proc]
      rcases hq : s.party i with _ | q
      · rfl
      simp only [Option.bind_some, positionIn_party hn hq, Option.getD_some]
      rcases x.givenBy q s with _ | v
      · rfl
      · exact flat_moved _ _ _
    rw [e]
    by_cases g : js.Nodup ∧ (∀ j ∈ js, j ∈ s.members) ∧ js.length = 2 * s.f + 1
    · have hN' : ∀ j ∈ js, j ≤ c.I.N := fun j hj => by
        have := List.mem_range'_1.1 (List.mem_filter.1 (g.2.1 j hj)).1
        omega
      rw [onDeg_moved c _ _ g.1 hN' (by omega) hp]
      split_ifs with g2
      · have hm : ∀ j ∈ js, (Ctx.givenVec .none x s j).length = 2 * s.chunks' := fun j hj => by
          simp only [Bool.and_eq_true, Ctx.onDeg, List.all_eq_true, decide_eq_true_eq] at g2
          exact (g2.2 j hj).1
        rw [atZero_moved c _ _ g.1 hN' (by omega) hp h0 hm, pairs_moved (K := K) _ _ (by simp [Ctx.atZero])]
        rfl
      · rfl
    · have no (b b' : Bool) : ¬ (b && decide js.Nodup && (js.all fun j => decide (j ∈ s.members)) &&
          decide (js.length = 2 * s.f + 1) && b') = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
        exact fun z => g ⟨z.1.1.1.2, z.1.1.2, z.1.2⟩
      rw [if_neg (no _ _), if_neg (no _ _)]
      rfl
  · have hb : ∀ q, x.givenBy q s = none := fun q => List.findSome?_eq_none_iff.2 fun y hy => by
      cases y with
      | given q' s' v =>
        refine if_neg ?_
        rintro ⟨rfl, rfl⟩
        exact ha (h.gives _ _ _ hy).1
      | _ => rfl
    have no (y : Proc P A) (hy : ∀ q, y.givenBy q s = none) (b : Bool) : ¬ (b && decide (js.length = 2 * s.f + 1) &&
        c.onDeg s.f (2 * s.chunks') js (Ctx.givenVec .none y s)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, Ctx.onDeg, List.all_eq_true]
      rintro ⟨⟨-, hl⟩, ho⟩
      obtain ⟨j, hj⟩ := List.exists_mem_of_length_pos (show 0 < js.length by omega)
      have := (ho j hj).1
      simp only [Ctx.givenVec, hy, none_flag, Bool.false_eq_true, if_false, Option.or_none, Option.bind_fun_none,
        Option.map_none, Option.getD_none, List.length_nil, Sid.chunks'] at this
      split_ifs at this
    rw [if_neg (no _ (fun q => by rw [Move₃.givenBy_proc, hb]; rfl) _), if_neg (no _ hb _)]
    rfl

theorem sign_eq (s : Sid P A) (b : Signed P A) : Ctx.signObj (μ.proc x) s b = (Ctx.signObj x s b).map (μ.res x) := by
  unfold Ctx.signObj
  simp only [Move₃.party_proc, μ.has_proc x (y := .obj x.party b) rfl]
  split_ifs
  · rfl
  · simp only [Option.map_some, Move₃.res, toParties, List.map_filterMap, Option.map_map]
    rfl
theorem ack_eq (h : Agrees₃ c (alt₃ c d) μ x) (s : Sid P A)
    (hv : (c.actAck .none x s).isSome → Values₃ c (alt₃ c d) μ x (.out (.ack s))) :
    (alt₃ c d).actAck .none (μ.proc x) s = (c.actAck .none x s).map (μ.res x) := by
  unfold Ctx.actAck at hv ⊢
  simp only [Move₃.party_proc, Move₃.life_proc, Move₃.decodedAt_proc, none_flag, Bool.false_or, Bool.false_eq_true,
    if_false] at hv ⊢
  rcases hj : positionIn s.hd.target x.party with _ | j
  · rfl
  rcases hd : x.decodedAt s with _ | v
  · rfl
  simp only [hj, hd, Option.map_some, Option.bind_some, Option.getD_some, h.ack s j v hj hd] at hv ⊢
  split_ifs at hv ⊢ with g
  swap
  · rfl
  have e : (alt₃ c d).encryptShare x.party s j x.life (μ.add s j 1 v) = c.encryptShare x.party s j x.life v := by
    by_cases hh : x.has (.obj x.party (.ack s x.life (c.encryptShare x.party s j x.life v))) = true
    · exact h.resealed s j v hj hd hh
    · exact (hv (by simp [Ctx.signObj, hh])).encrypted s j v rfl hj hd
  rw [e, sign_eq]
theorem cert_eq (s : Sid P A) : (alt₃ c d).actEndorse .none (μ.proc x) s = (c.actEndorse .none x s).map (μ.res x) := by
  unfold Ctx.actEndorse
  refine bind_live₃ fun j sh _ => ?_
  simp only [Ctx.gateFix, Move₃.gateDec_proc, Ctx.reshareOpened, Move₃.openedAt_proc, none_flag, Bool.false_eq_true, if_false,
    Option.map_bind, Function.comp_def, sign_eq]
  rfl
end Gyre.Async.Both.Three
