import Rime.Estimates.Repair.Witness.Controls.MoveList
import Rime.Estimates.Repair.Witness.Controls.MoveSure
noncomputable section
namespace Rime.Estimates.Repair.Live.Mv
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Live (Toy ev ev_map ev_mem ev_pure Goes xorBytes_one)
open Rime.Estimates.Live (honest mem_honest goes_one)
open Rime.Estimates.Repair.Control (Reach reach_goes' reach_key)
variable {y : Toy} {T : Signer y.G} {sess : (x : T.P) → T.A x} {fips : Bytes → Out}
theorem val_unbox_bad (s gid i) (N : ℕ) (hN : N + 1 ≤ 32 * y.G.width) :
    val (toyTable T sess fips) (unbox s gid i ((List.replicate (N + 1) (1 : Fin 256)).set 0 0, 0)) = none := by
  have e : xorBytes ((List.replicate (N + 1) (1 : Fin 256)).set 0 0) (1 : B (32 * y.G.width)).bytes = 1 :: List.replicate N 0 := by
    rw [xorBytes_one _ (by simpa using hN), List.replicate_succ, List.set_cons_zero, List.map_cons, List.map_replicate]; rfl
  have m : ¬ ((fun _ => ((1 : Fin 256) :: List.replicate N 0).sum : Dig) = 0) := fun h => by simpa using congrFun h 0
  simp only [unbox, val_bind, val_H, val_test, Option.bind_some, coinTable, toyH, e, if_neg m, Option.bind_none]
theorem signers0_get {j : Party y.G} (hj : Honest j) : (signers0 y)[(honest y).idxOf j]? = some (group0 y, held0 y j) := by
  simp only [signers0, List.getElem?_map, List.getElem?_idxOf (mem_honest.2 hj), Option.map_some]
theorem homes0_get {j : Party y.G} (hj : Honest j) : (homes0 y)[(honest y).idxOf j]? = some (.inl j) := by
  simp only [homes0, signers0, List.map_map, List.getElem?_map, List.getElem?_idxOf (mem_honest.2 hj), Option.map_some]; rfl
variable [M : Caps]
theorem reach_one {g : (z : Ora T) → z.Ans} {l s x r s'} (h : Reach g l s) (e : ev g (answer x s) = (r, s')) :
    Reach g (l ++ [⟨x, r⟩]) s' := h.next (e ▸ ev_mem g _)
section
variable (hy : y.Fit) {q : Party y.G} (hq : Honest q) (hk : 0 < M.devices)
include hy hq hk
theorem take_box (hr : Ready T sess q) (ps) (hl : ps.length ≤ y.n) {b h pr sh gf tk} (ht : tk < M.restores) {pr'}
    (hp : addPair pr (0, 0, q) = some pr') (hc : ∀ C ∈ held q, (C, (0 : Key)) ∈ offer q ps) :
    ev (toyTable T sess fips) (answer (.take 0 (rec0 y) q ps) (mst T b h pr sh gf tk)) =
      ((some (cert0 y q).1, (offer q ps).map fun z => okv z.2, []), mst T b h pr' sh gf (tk + 1)) := by
  have et := ev_take (T := T) (sess := sess) (fips := fips) hy 0 q ps hk hq hl (b := b) (h := h) (sh := sh) (gf := gf) ht hp
  rw [all_found _ hc] at et
  simp only [val_rebox hy _ _ q hr, Option.isSome_some, if_true] at et
  exact et
theorem take_none (ps) (hl : ps.length ≤ y.n) {b h pr sh gf tk} (ht : tk < M.restores) {pr'}
    (hp : addPair pr (0, 0, q) = some pr') {D} (hD : D ∈ held q) (hc : ∀ z ∈ offer q ps, z.1 = D → z.2 ≠ 0) :
    ev (toyTable T sess fips) (answer (.take 0 (rec0 y) q ps) (mst T b h pr sh gf tk)) =
      ((none, (offer q ps).map fun z => okv z.2, []), mst T b h pr' sh gf (tk + 1)) := by
  have et := ev_take (T := T) (sess := sess) (fips := fips) hy 0 q ps hk hq hl (b := b) (h := h) (sh := sh) (gf := gf) ht hp
  rw [unfound _ hD hc] at et
  exact et
theorem reload_bad {b h pr sh gf tk} :
    (ev (toyTable T sess fips) (answer (.reload 0 (rec0 y) q ((cert0 y q).1.1.set 0 0, (cert0 y q).1.2))
      (mst T b h pr sh gf tk))).1 = (false, []) := by
  obtain ⟨N, hN⟩ : ∃ N, 32 * secretLength q = N + 1 := ⟨32 * secretLength q - 1, by have := secret_pos' hy q; omega⟩
  have le : N + 1 ≤ 32 * y.G.width := hN ▸ Nat.mul_le_mul_left _ (secret_le' q)
  rw [answer.eq_def]
  simp only [ev_map, val_def, mst, val_bind, val_need, val_test, if_pos (And.intro hk hq), Option.bind_some, reopen, val_check,
    cert0, List.length_set, List.length_replicate, if_true, hN, val_unbox_bad _ _ _ N le, Option.bind_none, Option.getD_none]
omit hy in
theorem take_capped (ps) {b h pr sh gf tk} (ht : M.restores ≤ tk) :
    (ev (toyTable T sess fips) (answer (.take 0 (rec0 y) q ps) (mst T b h pr sh gf tk))).1.1 = none := by
  have no : ¬ (ps.length ≤ y.n ∧ tk < M.restores) := fun a => by omega
  rw [answer.eq_def]
  simp only [ev_map, val_def, mst, val_bind, val_need, val_test, if_pos (And.intro hk hq), val_check, Option.bind_some,
    if_neg no, Option.bind_none, Option.getD_none]
omit hy in
theorem publish_capped {b h pr sh gf tk} (hp : addPair pr (0, 0, q) = none) :
    (ev (toyTable T sess fips) (answer (.publish 0 (rec0 y) q) (mst T b h pr sh gf tk))).1 = none := by
  rw [answer.eq_def]
  simp only [ev_map, val_def, mst, val_bind, val_need, val_test, if_pos (And.intro hk hq), val_check, Option.bind_some,
    group0_gid, hp, Option.bind_none, Option.map_none]
end
theorem give_none {q j : Party y.G} (hq : Honest q) (hj : Honest j) {pr sh gf tk}
    (no : (0, q, ()) ∉ sh ∨ addGift gf (.inl j, 0, j, q, ()) = none) :
    (ev (toyTable T sess fips) (answer (.give ((honest y).idxOf j) q ()) (mst T (signers0 y) (homes0 y) pr sh gf tk))).1 = none := by
  rw [answer.eq_def]
  simp only [mst, signers0_get hj, homes0_get hj, if_pos hq, group0_gid]
  split
  · rename_i l h
    have := Option.filter_eq_some_iff.1 h
    rcases no with no | no
    · exact absurd (@of_decide_eq_true _ (_) this.2) no
    · cases no.symm.trans this.1
  · rfl
theorem give_first (hy : y.Fit) (hn : y.t + 1 ≤ y.n) {q j : Party y.G} (hq : Honest q) (hj : Honest j) (ne : j ≠ q)
    (hg : 0 < M.messages) (hb : 0 < M.perKey) {pr sh tk} (hs : (0, q, ()) ∈ sh) :
    ev (toyTable T sess fips) (answer (.give ((honest y).idxOf j) q ()) (mst T (signers0 y) (homes0 y) pr sh [] tk)) =
      (some (parcelOf j q), mst T (signers0 y) (homes0 y) pr sh [(.inl j, 0, j, q, ())] tk) :=
  ev_give hy _ q hq (held0 y j) (.inl j) (signers0_get hj) (homes0_get hj) hs (by simp [addGift, within, hg, hb, held0]) rfl
    (common_ne hn ne)
variable (T)
def helped (q : Party y.G) (J : List (Party y.G)) : KPlay T :=
  keyPlay T ++ [⟨.publish 0 (rec0 y) q, some ()⟩] ++ gives T q (J.filter fun j => decide (Honest j))
def helpedState (q : Party y.G) (J : List (Party y.G)) (tk : ℕ) : State T :=
  mst T (signers0 y) (homes0 y) [(0, 0, q)] [(0, q, ())] (gifts0 q (J.filter fun j => decide (Honest j))) tk
variable {T} (hy : y.Fit) (hr : ∀ i, Honest i → Ready T sess i) {q : Party y.G} (hq : Honest q) (hk : 0 < M.devices) (he : 0 < M.keys)
include hy hr hq hk he
theorem reach_publish : Reach (toyTable T sess fips) (keyPlay T ++ [⟨.publish 0 (rec0 y) q, some ()⟩])
    (mst T (signers0 y) (homes0 y) [(0, 0, q)] [(0, q, ())] [] 0) :=
  reach_one (s := mst T (signers0 y) (homes0 y) [] [] [] 0) (reach_key hy hr)
    (ev_publish 0 q hk hq (pr := []) (by simp [addPair, within, he]) _ _ _ _ _)
theorem reach_helped (hn : y.t + 1 ≤ y.n) {J : List (Party y.G)} (nd : J.Nodup) (hqJ : q ∉ J) (hg : J.length ≤ M.messages)
    (hb : J.length ≤ M.perKey) : Reach (toyTable T sess fips) (helped T q J) (helpedState T q J 0) := by
  have le := List.length_filter_le (fun j => decide (Honest j)) J
  exact reach_goes' (reach_publish hy hr hq hk he) (goes_gives hy hn q hq [] _ (by simpa using nd.filter _)
    (fun j hj => ⟨by simpa using (List.mem_filter.1 hj).2, fun e => hqJ (e ▸ (List.mem_filter.1 hj).1)⟩)
    (by simp only [List.nil_append]; omega) (by simp only [List.nil_append]; omega) _ _ (by simp) 0)
end Rime.Estimates.Repair.Live.Mv
