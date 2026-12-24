import Refine.MoulinBlock.Proof.Engine.Path
import Refine.MoulinUnaided.Witness.Runnable
/-! # A run of the engine's steps that refuses nothing: one signer, no pairs, and draws of 0 -/
noncomputable section
namespace Refine.MoulinBlock.Engine
open Classical Finset Common _root_.MoulinBlock.Engine Refine.MoulinUnaided Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream Landed ascii word)
open Refine.MoulinUnaided.Engine (elem kept stream chain small inTurn secretsOf linkWeights challengeOf res single shifted lines field modOf coefs
  Stride quiet secrets_zero small_zero plain_names lane_zero named_zero elem_zero blank turn_zero key_zero pos_nil cen_nil cut_nil
  rounded_nil strand_none size_nil lift_nil nth_nil six_nil one' me all_me sums_nil elem_nil pick late single_nil many_nil pos_of ok_iff
  gauss_key shifted_back challenges poly_co)
open Moulin.Engine (co_zero In_zero)
variable {G : Setup} {α β : Type}
set_option maxRecDepth 8000

section Draws
variable (dk : Bytes)
attribute [local irreducible] elem chain small MoulinUnaided.Engine.interval inTurn stream
theorem draws_ext {x : FirstDraws G} (h : x.w = 0 ∧ x.e = 0 ∧ x.nz = 0 ∧ x.e0 = 0 ∧ x.e1 = 0 ∧ x.ym = 0 ∧ x.cu = 0 ∧ x.gm = 0 ∧ x.loose = 0) :
    x = ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
  cases x; obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; rfl
theorem drawn_zero (j : Party G) : drawnOf quiet dk j 0 = ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
  have s := secrets_zero j (v := fun title => small quiet dk title 0) fun s hs i hi =>
    small_zero dk (plain_names s (List.mem_append_left ["nz", "e0", "e1", "ym", "pm", "lane"] hs)).1 hi
  have cu (l : Fin 3) (d : Fin 8) : MoulinUnaided.Engine.interval quiet dk (9 * 2 ^ 152) "lane-interval" 0 (8 * l + d) = 0 := lane_zero dk (by omega)
  have ga (l : Fin 3) (d : Fin 8) : chain quiet dk 51 1642492255488433999629502841505270534891003 "lane" 0 (8 * l + d) = 0 := named_zero dk (by omega) (by simp) (by omega)
  have mv (l : Fin 3) : moved ((fun d : Fin 8 => MoulinUnaided.Engine.interval quiet dk (9 * 2 ^ 152) "lane-interval" 0 (8 * l + d)) +
      fun d : Fin 8 => chain quiet dk 51 1642492255488433999629502841505270534891003 "lane" 0 (8 * l + d)) 0 = 0 := by
    rw [funext (cu l), funext (ga l)]; funext d; simp [moved]
  have u (c : Fin 36) : elem 128 (inTurn .Q1 4608 (stream quiet dk "gm" 0)) c = 0 :=
    elem_zero (by omega) fun i _ => by rw [blank dk (.inl rfl), turn_zero]
  have n (a b : ℕ) : nth (nth (fun _ : Fin 3 => (0 : Fin 8 → ℤ)) a) b = 0 := by unfold nth; split_ifs <;> rfl
  refine draws_ext ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;> dsimp only [drawnOf]
  · exact congrArg Prod.fst s
  · exact congrArg Prod.snd s
  · exact funext fun k => elem_zero (by omega) fun i hi => named_zero dk (by omega) (by simp) hi
  · exact funext fun _ => elem_zero (by omega) fun i hi => small_zero dk (plain_names _ (by simp)).1 hi
  · exact funext fun _ => elem_zero (by omega) fun i hi => small_zero dk (plain_names _ (by simp)).1 hi
  · funext i r
    have z (a b k) (h : a ≤ 60) : chain quiet dk a b "ym" k r = 0 := named_zero dk h (by simp) (r.isLt.trans (by norm_num))
    have all (f : Fin 3 → String → ℕ → ℕ → ℤ) (h : ∀ i k, f i "ym" k r = 0) : f i "ym" i r = 0 := h i i
    refine all _ fun i k => ?_
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (·.elim0))) i
    · rw [Matrix.cons_val_zero]; exact z 22 _ k (by norm_num)
    · rw [Matrix.cons_val_succ, Matrix.cons_val_zero]; exact z 5 _ k (by norm_num)
    · rw [Matrix.cons_val_succ, Matrix.cons_val_succ, Matrix.cons_val_zero]; exact z 6 _ k (by norm_num)
  · exact funext₂ cu
  · funext c
    rw [u, funext mv, n, ite_self, co_zero, sub_zero, Int.cast_zero, add_zero]; rfl
end Draws
/-- The scene with one signer, no ciphertext and the string 0. -/
abbrev void (c1 : Coin1 one') (c2 : Coin2) : Scene one' :=
  ⟨⟨0, 0, 0, 0, 0, 0, 0⟩, ⟨.batch univ 0 0 0⟩, ⟨true, 0, [], fun _ => (0, 0), fun _ _ => False, fun _ _ _ => .done (some ⟨[], []⟩)⟩, 0, c1, c2, 0⟩
def bytesOf (e : Wire.EngineStep) : List Bytes := sent (void 0 0) me 0 0 e
def back (e : Wire.EngineStep) : Landed :=
  ⟨(bytesOf e).map fun y => field .listed [.bytes y.length], ⟨false, [1], 0⟩, bytesOf e, [], none⟩
theorem place_me (c1 c2) : (signers (void c1 c2)).idxOf me = 0 := by
  rw [show signers (void c1 c2) = [me] from Fin.sort_univ 1]; simp
theorem entry_back (e k) : (back e).entry k 0 = (bytesOf e).getD k [] := by
  unfold Landed.entry back
  by_cases h : k < (bytesOf e).length
  · simp [h, field, Wire.Parties.places, Wire.Field.entryOf, Wire.cut, Wire.len, Wire.Form.len, Wire.Form.bytes]; omega
  · simp [List.getElem?_eq_none (not_lt.1 h), h]
theorem none_sent (c1 c2 k) : k ∉ (void c1 c2).cts := fun h => Nat.not_lt_zero _ (mem_filter.1 h).2
theorem no_pair (c1 c2 k) : k ∉ (void c1 c2).pairs := fun h => Nat.not_lt_zero _ (mem_filter.1 h).2
theorem T_one (c1 c2) : (void c1 c2).T = 1 := rfl
section Places
open moulin_mpc.ring.prime (Modulus)
theorem sent_upload (D : Scene G) (h : D.L.cts = 0) (j m pr) : sent D j m pr .upload = [res .Q3 16 6 fun i => m (.line (.ua j i)),
    single .Q2 1 (m (.ka 0)), single .Q2 1 (m (.kb 0)), res .Q3 16 32 fun g => m (.line (.ub g)), single .Q3 1 (m (.line .ca)),
    res .Q3 128 42 fun g => m (.line (.cb g)), res .Q1 128 42 fun g => m (.cm g)] := by
  rw [sent, h, lines, List.range_zero, List.map_nil]; simp only [List.cons_append, List.nil_append]
theorem sent_commit (D : Scene G) (j m pr) : sent D j m pr .commit = (List.ofFn fun c : Fin 36 => single (modOf c) 128 (m (.line (.cl c)))) ++
    (res .Q3 16 6 fun i => m (.tau (.ua j i))) :: (res .Q3 16 32 fun g => m (.tau (.ub g))) :: single .Q3 1 (m (.tau .ca)) ::
    (res .Q3 128 42 fun g => m (.tau (.cb g))) :: (packed 71 16384 fun i => co (m (.tau (.ko 0))) i / 2 ^ 47) :: [] ++
    List.ofFn fun c : Fin 36 => single (modOf c) 128 (m (.tau (.cl c))) := by
  rw [sent, lines]; simp only [List.cons_append, List.nil_append, List.append_assoc]
end Places
theorem got_nil (c1 c2 e) : got (void c1 c2) (back e) 0 e = 0 := by
  have s1 : Stride 1 := .inl rfl
  have s16 : Stride 16 := .inr (.inl rfl)
  have s128 : Stride 128 := .inr (.inr rfl)
  have U : (back .upload).common = _ := sent_upload (void 0 0) rfl me 0 0
  have C : (back .commit).common = _ := sent_commit (void 0 0) me 0 0
  have K : (back .jointKey).common = [packed 77 16384 fun i => co 0 i / 2 ^ 41] := by rw [back, bytesOf, sent]; rfl
  have R : (back .respond).common = [shifted 14 6144 (coefs 16 (nth fun _ : Fin 6 => 0)), shifted 14 16384 (co 0)] := by
    rw [back, bytesOf, sent]; rfl
  simp only [Pi.zero_apply] at U C
  funext y
  rcases y with (⟨i, k⟩ | k | _ | k | k | k) | k | k | k | k | k | (⟨i, k⟩ | k | _ | k | k | k) | (_ | _ | _ | ⟨i, k⟩ | k | k) <;>
    cases e <;> simp only [got, linesIn, Pi.zero_apply, zero_add, Nat.reduceAdd, if_neg (none_sent _ _ _), T_one]
  · rw [all_me i, place_me, entry_back, show bytesOf .upload = _ from U, List.getD_cons_zero]; exact many_nil s16 rfl k
  · rw [U, pick.2.2.1]; exact many_nil s16 rfl k
  · rw [U, pick.2.2.2.1]; exact single_nil s1 rfl
  · rw [U, pick.2.2.2.2.1]; exact many_nil s128 rfl k
  · exact elem_nil fun i hi => by
      rw [K, List.getD_cons_zero, sums_nil (c := 0) (by norm_num) (fun i => by rw [co_zero, Int.zero_ediv]) (by omega), mul_zero]
  · rw [C, late.2.2.2.2.1]; exact single_nil s128 rfl
  · rw [U, pick.1]; exact single_nil s1 rfl
  · rw [U, pick.2.1]; exact single_nil s1 rfl
  · rw [U, pick.2.2.2.2.2]; exact many_nil s128 rfl k
  · rw [all_me i, place_me, entry_back, bytesOf, sent_tau]; exact many_nil s16 rfl k
  · rw [C, late.1]; exact many_nil s16 rfl k
  · rw [C, late.2.1]; exact single_nil s1 rfl
  · rw [C, late.2.2.1]; exact many_nil s128 rfl k
  · exact elem_nil fun i hi => by
      rw [C, late.2.2.2.1, sums_nil (c := 0) (by norm_num) (fun i => by rw [co_zero, Int.zero_ediv]) (by omega), mul_zero]
  · rw [C, late.2.2.2.2.2, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]; exact single_nil s128 rfl
  · exact elem_nil fun i hi => by
      rw [R, List.getD_cons_succ, List.getD_cons_zero, shifted, sums_nil (c := 2 ^ 13) (by norm_num) (fun i => by rw [co_zero, zero_add]) (by omega)]
      norm_num
  · rw [all_me i, place_me, entry_back, show bytesOf .respond = _ from R, List.getD_cons_zero]
    exact shifted_back (v := fun _ => 0) (fun _ => In_zero (by norm_num)) (fun _ => by rw [size_nil]; omega) k
theorem projections_nil (c1 c2) : projectionsIn (void c1 c2) (back .multiply) 0 = 0 := funext₂ fun i r => by
  have (a b : ℕ) : nth ((0 : Fin 3 → Fin 256 → ℤ) i) b = 0 := by unfold nth; split_ifs <;> rfl
  have e : (back .multiply).common.getD (0 + 1 + i) [] = shifted (prBits i) 256 (nth ((0 : Fin 3 → Fin 256 → ℤ) i)) := by
    show ((_ :: List.ofFn fun i : Fin 3 => shifted (prBits i) 256 (nth ((0 : Fin 3 → Fin 256 → ℤ) i))).getD (0 + 1 + i) [] : Bytes) = _
    rw [zero_add, Nat.add_comm 1 i.val, List.getD_cons_succ, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  have p : 0 < prBits i := by fin_cases i <;> decide
  rw [projectionsIn, e, T_one, shifted, sums_nil (c := 2 ^ (prBits i - 1)) ⟨by positivity, pow_lt_pow_right₀ (by norm_num) (by omega)⟩
    (fun k => by rw [this 0, zero_add]) r.isLt]
  simp
theorem took_nil (c1 c2 n e) : took (void c1 c2) (back e) 0 n e = void c1 c2 := by
  simp only [took, got_nil]; congr 1; funext f; simp
abbrev x0 : FirstDraws one' := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩
theorem weigh_nil (c1 c2 l d J) : (void c1 c2).weigh l d J 0 = 0 := by
  simp only [Scene.weigh, eq_empty_of_forall_notMem (no_pair c1 c2), eq_empty_of_forall_notMem (none_sent c1 c2), sum_empty, ite_self,
    add_zero, Moulin.Engine.fold, strand_none]
theorem plain_nil (c1 c2) : (void c1 c2).plain 0 = 0 := funext fun y => by
  cases y <;> simp [Scene.plain, Moulin.Engine.low, strand_none]
theorem hide_nil (c1 c2) : (void c1 c2).hide 0 = 0 := funext fun g => by simp [Scene.hide, Moulin.Engine.low, strand_none]
theorem Ξ_nil (c1 c2 c) : (void c1 c2).Ξ c 0 0 0 0 = 0 := by
  unfold Scene.Ξ; split
  · simp only [Pi.zero_apply, lift_nil, sum_const_zero, add_zero]
  · simp only [mul_zero, neg_zero]; exact weigh_nil ..
theorem map_nil (c1 c2) : (void c1 c2).map 0 = 0 := funext fun y => by
  have s : (void c1 c2).secret 0 = 0 := funext fun s => by cases s <;> simp [Scene.secret, plain_nil]
  cases y <;> simp only [Scene.map, plain_nil, hide_nil, s, Pi.zero_apply, neg_zero, sub_zero]
  exact Ξ_nil ..
theorem err_nil (c1 c2 γ l) : (void c1 c2).err γ 0 0 l = 0 := by
  have s : shownSide (0 : Field one' → O) = 0 := funext fun s => by cases s <;> simp [shownSide]
  have b : (void c1 c2).b 0 l = 0 := by
    cases l <;> simp only [Scene.b, Pi.zero_apply, s, sub_zero]
    rw [show (fun _ : Fin 6 => (0 : O)) = 0 from rfl, Ξ_nil, ite_self, sub_zero]
  rw [Scene.err, b, map_nil]; simp [cen_nil]
theorem binds_nil (c1 c2 P T γ) : (void c1 c2).Binds P T γ 0 0 := by simp [Scene.Binds, err_nil, size_nil]
theorem answer_nil (c1 c2 γ) : (void c1 c2).answer γ = 0 := by
  have z {f : Part one' → O} (h : ∀ y, f y = 0) (l) : (void c1 c2).err γ 0 f l = 0 := funext h ▸ err_nil ..
  have θ : rounded Θ 0 = 0 := rounded_nil (by norm_num)
  unfold Scene.answer
  extract_lets z0 k z1
  have e0 (y) : z0 y = 0 := by cases y <;> rfl
  have r0 (l) : rounded Θ ((void c1 c2).err γ (void c1 c2).V z0 l) = 0 := (congrArg _ (z e0 l)).trans θ
  have ek (g) : k g = 0 := (congrArg (nth · g) (funext fun g => r0 _)).trans (nth_nil g)
  have e1 (y) : z1 y = 0 := by
    cases y
    exacts [sum_eq_zero fun g _ => by rw [ek, mul_zero], sum_eq_zero fun g _ => by rw [ek, mul_zero], rfl, rfl, r0 _, rfl]
  funext y
  cases y
  exacts [e1 .sk, e1 .uk, e1 .ck, e1 (.rk _ _), e1 (.cn _), (congrArg (rounded Γ) (z e1 _)).trans (rounded_nil (by norm_num))]
attribute [local irreducible] Moulin.Engine.pos Moulin.Engine.cut Moulin.Engine.cen rounded
theorem unsent (D : Scene G) (x k) (h : k ∉ D.cts) : D.first x 0 (.ct k) = 0 := by unfold Scene.first; exact if_neg h
theorem first_nil (c1 c2) : (void c1 c2).first x0 = 0 := funext fun y => by
  have l (y) : (void c1 c2).plain 0 y + (0 : Relation one' → O) y + (0 : Field one' → O) (.line y) = 0 := by simp [plain_nil]
  rcases y with (_ | _ | _ | _ | _ | _) | k | k | k | k | k | k | k
  exacts [pos_of _ (l _), pos_of _ (l _), pos_of _ (l _), pos_of _ (l _), rfl, rfl, unsent _ _ _ (none_sent c1 c2 k), pos_of _ (by simp), pos_of _ (by simp), pos_of _ (by
    rw [hide_nil, six_nil, show Fin.append (0 : Fin 6 → O) (0 : Fin 36 → O) k = 0 from by
      refine Fin.addCases (m := 6) (n := 36) (fun i => ?_) (fun i => ?_) k
      exacts [Fin.append_left .., Fin.append_right ..]]; simp), rfl, rfl, rfl]
theorem phase_nil (c1 c2) : (void c1 c2).phase x0 = 0 := funext fun k => by simp [Scene.phase, pos_nil, cen_nil]
theorem own_nil (c1 c2) (s : Held one') (h : s.D = void c1 c2 ∧ s.x = x0 ∧ s.w = 0) : s.own = 0 ∧ s.ow = 0 ∧ s.os = 0 ∧ s.on = 0 := by
  refine ⟨funext fun y => ?_, funext fun p => ?_, ?_, ?_⟩
  · cases y <;> simp [Held.own, h, phase_nil]
  all_goals simp [Held.ow, Held.os, Held.on, Scene.dot, h, phase_nil]
theorem wire_void (c1 c2) : sent (void c1 c2) = sent (void 0 0) := (same_wire rfl rfl).2
attribute [local irreducible] chain MoulinUnaided.Engine.interval sent got took MoulinUnaided.Engine.challengeOf coin1 linkWeights projectionsIn kept uncell cell
theorem pad_nil : _root_.MoulinBlock.Engine.padOf 0 = 0 := by simp [_root_.MoulinBlock.Engine.padOf, Moulin.Engine.poly]
theorem runnable : Runnable := by
  let t : Wire.Coin := ⟨[], 0, []⟩
  let c1 := coin1 (void 0 0) (t.stream quiet); let c2 : Coin2 := (linkWeights (t.stream quiet), 0)
  obtain ⟨c3, e3⟩ := challenges (t.stream quiet 0 0)
  let step : ℕ → Wire.EngineStep | 1 => .upload | 2 => .jointKey | 3 => .multiply | 6 => .commit | _ => .respond
  let r : Got one' := ⟨{}, 0, 0, (c1, c2, c3), 0, none⟩
  let f : Wire.Stream := fun _ => 0
  have u : Held.upload quiet me f (void 0 0) = (⟨void 0 0, x0, 0, 0, 0, 0, 0, 0⟩, bytesOf .upload, []) := by
    simp only [Held.upload, drawn_zero, first_nil]; rfl
  have k : Held.jointKey quiet me ⟨void 0 0, x0, 0, 0, 0, 0, 0, 0⟩ (back .upload) 0 f (co (_root_.MoulinBlock.Engine.padOf 0)) =
      (⟨void 0 0, x0, 0, 0, 0, 0, 0, 0⟩, bytesOf .jointKey) := by
    obtain ⟨-, -, os, on⟩ := own_nil 0 0 ⟨void 0 0, x0, 0, 0, 0, 0, 0, 0⟩ ⟨rfl, rfl, rfl⟩
    unfold Held.jointKey
    extract_lets D ga w
    have ew : w = 0 := funext fun y => by cases y <;> simp only [w, ga, os, gauss_key _ (n := 13) (.inl rfl) (by omega) (.inl rfl), sub_zero] <;> rfl
    rw [show D = void 0 0 from took_nil .., ew, bytesOf]
    congr 2
    funext y
    rcases y with (_ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;>
      simp only [plain_nil, ga, gauss_key _ (n := 13) (.inr rfl) (by omega) (.inl rfl), on, pad_nil, poly_co, Pi.zero_apply, add_zero, sub_zero, cut_nil]
  have e2 (T) : E2 true T 0 := fun i => by simp; fin_cases i <;> simp [projCap]
  have m : Held.multiply quiet me ⟨void 0 0, x0, 0, 0, 0, 0, 0, 0⟩ (back .jointKey) 0 t f =
      .ok (⟨void c1 0, x0, 0, 0, 0, 0, 0, 0⟩, bytesOf .multiply, []) := by
    obtain ⟨own, -⟩ := own_nil 0 0 ⟨void 0 0, x0, 0, 0, 0, 0, 0, 0⟩ ⟨rfl, rfl, rfl⟩
    unfold Held.multiply
    extract_lets D0 D dk uu hm pm y pr
    have eD : D = void c1 0 := by simp only [D, D0, took_nil]; rfl
    have ep : pr = 0 := funext₂ fun i q => by simp [pr, own, Scene.proj, co_zero]
    have om (q) : (void c1 0).Ω q = 0 := (congrArg (rounded Γ) (cen_nil _)).trans (rounded_nil (by norm_num))
    rw [eD, ep, ok_iff (show (void c1 0).E1 from fun q => by simp [om, size_nil, cen_nil]), ok_iff (e2 1), wire_void, bytesOf]
    refine congrArg (fun z => Except.ok (_, sent _ _ z _ _, _)) (funext fun y => ?_)
    cases y <;> first | exact if_neg (no_pair _ _ _) | rfl
  have p : Held.projected ⟨void c1 0, x0, 0, 0, 0, 0, 0, 0⟩ (back .multiply) 0 = .ok ⟨void c1 0, x0, 0, 0, 0, 0, 0, 0⟩ := by
    simp only [Held.projected, projections_nil, ok_iff (e2 _)]; rfl
  let cu (v : String) := elem 1 (MoulinUnaided.Engine.interval quiet (f.first 64) (3 * 2 ^ 47) v 1) 0
  have cu0 {v} (h : v = "lk" ∨ v = "fk") : cu v = 0 := elem_zero (by norm_num) fun _ hi => key_zero _ h hi
  have c : Held.commit quiet me ⟨void c1 0, x0, 0, 0, 0, 0, 0, 0⟩ t f (fun _ => 0) =
      .ok (⟨void c1 c2, x0, 0, 0, 0, 0, cu, 0⟩, bytesOf .commit) := by
    obtain ⟨own, ow, -⟩ := own_nil c1 0 ⟨void c1 0, x0, 0, 0, 0, 0, 0, 0⟩ ⟨rfl, rfl, rfl⟩
    unfold Held.commit
    extract_lets D0 D dk masks cu' ga mw me' mm
    have eD : D = void c1 c2 := rfl
    have em : masks = (0, 0) := secrets_zero me fun s hs i hi =>
      named_zero dk (by omega) (List.mem_append_left ["nz", "e0", "e1", "ym", "pm", "lane"] hs) hi
    have e1 : mw = 0 := funext fun y => by
      cases y <;> simp only [mw, em, ga, gauss_key _ (n := 15) (.inl rfl) (by omega) (.inr rfl), show cu' "lk" = 0 from cu0 (.inl rfl), add_zero] <;> rfl
    have e2 : me' = 0 := funext fun y => by
      cases y <;> simp only [me', em, ga, gauss_key _ (n := 15) (.inr rfl) (by omega) (.inr rfl), show cu' "fk" = 0 from cu0 (.inr rfl), add_zero] <;> rfl
    have tau0 (y) : Moulin.Engine.tau (D.map mw + me') y = 0 := by
      rw [eD, e1, e2, map_nil, add_zero]
      cases y
      exacts [pos_nil _, pos_nil _, pos_nil _, pos_nil _, cut_nil _, pos_nil _]
    have e3 : mm = 0 := funext fun y => by
      rcases y with (_ | _ | _ | _ | _ | k) | _ | _ | _ | _ | _ | y | _
      exacts [rfl, rfl, rfl, rfl, rfl, pos_of _ (by rw [eD, own, six_nil]; exact (add_zero _).trans (Ξ_nil _ _ k)), rfl, rfl, rfl, rfl, rfl,
        tau0 y, rfl]
    rw [ok_iff fun i d => by rw [eD, weigh_nil, co_zero]; simp [Moulin.Engine.Inner], e1, e3, eD, wire_void, add_zero]; rfl
  let γ := challengeOf (t.stream quiet 0 0)
  have s : Held.respond quiet me ⟨void c1 c2, x0, 0, 0, 0, 0, cu, 0⟩ (back .commit) 0 t =
      .ok (⟨void c1 c2, x0, 0, 0, 0, 0, cu, γ⟩, bytesOf .respond) := by
    obtain ⟨-, -, os, on⟩ := own_nil c1 c2 ⟨void c1 c2, x0, 0, 0, 0, 0, cu, 0⟩ ⟨rfl, rfl, rfl⟩
    simp only [Held.respond, took_nil, os, on, cu0 (.inl rfl), cu0 (.inr rfl), smul_zero, add_zero, mul_zero, sub_zero, co_zero, wire_void]
    rw [ok_iff ⟨fun _ _ => by simp [Moulin.Engine.Inner], binds_nil ..⟩, bytesOf]
    refine congrArg (fun z => Except.ok (_, sent _ _ z _ _)) (funext fun y => ?_)
    rcases y with _ | _ | _ | _ | _ | _ | _ | (_ | _ | _ | _ | _ | _) <;> rfl
  have fin : Held.finish ⟨void c1 c2, x0, 0, 0, 0, 0, cu, γ⟩ (back .respond) 0 = .ok () := by
    have key (q : Fin 1) : Moulin.Engine.size ((0 : Part one' → O) (.lk q)) ≤ 27 * 2 ^ 45 * 1 ∧
        Moulin.Engine.size ((void c1 c2).err γ 0 0 (.ko q)) ≤ 27 * 2 ^ 45 * 1 := by simp [err_nil, size_nil]
    have ct : (void c1 c2).ct = 0 := funext fun k => smul_zero _
    simp only [Held.finish, took_nil, answer_nil]
    rw [ok_iff ⟨binds_nil .., key⟩, ok_iff (show (void c1 c2).E5 γ by
        unfold Scene.E5; rw [answer_nil]; exact ⟨binds_nil .., fun _ => err_nil .., key⟩),
      ok_iff (show (void c1 c2).E6 0 from fun c _ => by
        have (a) (q : Fin 256) : nth (0 : Fin 3 → Fin 256 → ℤ) a q = 0 := by unfold nth; split <;> rfl
        simp [this, co_zero]),
      ok_iff (show (void c1 c2).E7 from fun l => by
        simp [ct, weigh_nil, nth_nil, cen_nil, co_zero]; rfl)]
    rfl
  refine ⟨one', quiet, me, void 0 0, fun _ => f, fun n => back (step n), fun _ => 0, fun _ => t, fun _ => r, fun _ => 0,
    ⟨void c1 0, x0, 0, 0, 0, 0, 0, 0⟩, ⟨void c1 c2, x0, 0, 0, 0, 0, cu, 0⟩,
    fun n => bytesOf (step n), [], ?_, fun σ => ⟨[({ echo := some .two, coin := some r.coin }, r)], ⟨σ, 0, some ⟨[], []⟩, ⟨0, 0, []⟩, 0, [], 0, c1.2⟩, 0, ?_⟩⟩
  · unfold Ran
    simp only [u, step, r, k, place_me, entry_back, zero_add, got_nil]
    exact ⟨trivial, fun _ _ => In_zero (by norm_num), trivial, trivial, _, _, m, p, c, s, fin, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, rfl, trivial, e3.symm, trivial⟩
  · refine Path.step (t := []) (.ret _) (tossed r.coin (Path.step (t := [_]) (t' := []) (a := r.coin) (.send r (.ret _)) ?_))
    simp only [r, c2, Pi.zero_apply, zero_smul, sum_const_zero, add_zero]
    exact .ret _
end Refine.MoulinBlock.Engine
