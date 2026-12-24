import Rime.Estimates.Repair.Proof.MoveSeedOpenGive
open Common.Hop
noncomputable section
set_option linter.unusedSimpArgs false
namespace Rime.Estimates.Repair.Moves.Seed.Open
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Repair.Still.Keygen (Cell Low priv answer₁ base)
open Rime.Estimates.Repair.Still.Keygen.Shell (eval_H eval_test eval_need bind_test eval_all eval_discard mapM_some eval_seedId seedIdOf eval_unbox)
open Rime.Estimates.Repair.Still.Keygen.Shell.Four (xor_twice flat_length keys_flat mapM_at loads)
variable {G : Setting} {T : Signer G} {α β : Type}
theorem mapM_getD {f : α → Option β} (d : β) : ∀ {l : List α} {v : List β}, l.mapM f = some v → l.map (fun x => (f x).getD d) = v
  | [], v, h => by cases h; rfl
  | a :: l, v, h => by
    rw [List.mapM_cons] at h
    obtain ⟨y, e, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨v', e', h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    rw [List.map_cons, e, mapM_getD d e']; rfl
theorem flatten_le {w : ℕ} : ∀ {L : List (List α)}, (∀ x ∈ L, x.length ≤ w) → L.flatten.length ≤ L.length * w
  | [], _ => Nat.zero_le _
  | x :: L, h => by
    have := h x (by simp)
    have := flatten_le (L := L) fun y hy => h y (by simp [hy])
    rw [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]; omega
theorem held_le (i : Party G) : (held i).length ≤ G.width := (List.length_filter_le _ _).trans (Nat.le_add_left _ _)
theorem seeds_found {o : (z : Ora T) → z.Ans} {P : Public G} {q : Party G} {xs : List Key} {v : Held G} {l : List (PieceSet G × Key)}
    (e : found q l = some xs) (h : Hop.eval o (load P q xs).run = some v) : (common v.i q).map v.seed = xs := by
  have L := loads h
  have self : common q q = held q := List.filter_eq_self.2 fun C hC => (List.mem_filter.1 hC).2
  rw [L.seat, self]
  refine (List.map_congr_left fun C hC => ?_).trans (mapM_getD 0 e)
  obtain ⟨y, e1, e2⟩ := (mapM_at e).2 C hC
  rw [L.seed, if_neg (by simpa using (List.mem_filter.1 hC).2), e1, List.getD_eq_getElem?_getD, e2]
theorem value_offers (u : Still.State T) (gid : Dig) (L : List α) (A : α → List (PieceSet G)) (B : α → List Key) :
    ((L.map fun b => (A b).zip ((B b).map Sum.inl)).flatten).filterMap (u.value gid) = (L.map fun b => (A b).zip (B b)).flatten := by
  have one (a : List (PieceSet G)) (y : List Key) : (a.zip (y.map Sum.inl)).filterMap (u.value gid) = a.zip y := by
    rw [List.zip_map_right, List.filterMap_map]; exact (List.filterMap_congr fun _ _ => rfl).trans List.filterMap_some
  simp only [List.filterMap_flatten, List.map_map, Function.comp_def, one]
theorem tested_some (o : (z : Ora T) → z.Ans) (P : Public G) (x : List (PieceSet G × Key)) : ∃ ok, Hop.eval o (tested P x).run = some ok :=
  ⟨_, (eval_optionMapM ..).trans (mapM_some ..)⟩
section
variable {o : (z : Ora T) → z.Ans} {P : Public G} {q : Party G} {x : List (PieceSet G × Key)} {ok : List Bool}
  (eo : Hop.eval o (tested P x).run = some ok)
include eo
theorem install_none (e : found q (passed x ok) = none) : Hop.eval o (Still.install q P x) = (none, ok, []) := by
  simp only [Still.install, eval_bind, eo, Option.getD_some, e, eval_pure]
theorem install_some {xs : List Key} (e : found q (passed x ok) = some xs) : Hop.eval o (Still.install q P x) =
    (Hop.eval o (load P q xs).run, ok, if (Hop.eval o (load P q xs).run).isSome then [] else xs) := by
  simp only [Still.install, eval_bind, eo, Option.getD_some, e, eval_map]
end
variable (g : Tab3 T)
def offerOf (gid : Dig) (q : Party G) (dk : G.W.kem.DK) (l : List (Party G × Parcel G)) : List (PieceSet G × Key) :=
  ((l.filter fun b => b.2.2.length = (common b.1 q).length).map fun b =>
    (common b.1 q).zip (hide b.2.2 (padOf g (G.W.kem.dec dk b.2.1) gid b.1 q b.2.1))).flatten
def lidOf (k : ℕ) (gid : Dig) (q : Party G) (xs : List Key) : Box :=
  (xorBytes (Rime.flat xs) (boxOf g k (macOf g k gid (number q) (Rime.flat xs))).bytes, macOf g k gid (number q) (Rime.flat xs))
theorem go_cover {u : Still.State T} {n : ℕ} {c : Group G} {v : Held G} (e : u.signers[n]? = some (c, v)) (o : Over G) (k : ℕ)
    (gid : Dig) {q : Party G} {xs : List Key} (h : (common v.i q).map v.seed = xs) : ∃ made lids, go g (cover' 0 o k gid q n) u =
      ((if (lidOf g k gid q xs).1 = Rime.flat xs then (none, xs) else (some (lidOf g k gid q xs), []), { o with made := made, lids := lids }), u) := by
  by_cases e' : (lidOf g k gid q xs).1 = Rime.flat xs <;> [rw [if_pos e']; rw [if_neg e']] <;> rw [cover', if_neg (by decide)] <;>
    simp only [go_bind, go_spare, spared_some e, Option.getD_some, h, go_shut, go_pure, lidOf] at e' ⊢
  · rw [if_pos e']; exact ⟨_, _, rfl⟩
  · rw [if_neg e']; exact ⟨_, _, rfl⟩
variable [M : Caps]
theorem eval_offered (h : Home G) (gid : Dig) (q : Party G) (dk : G.W.kem.DK) (l : List (Party G × Parcel G)) :
    Hop.eval (atHome g h) (offered gid q dk l).run = some (offerOf g gid q dk l) := by
  rw [home_free g h (y_offered idF ..), offered, eval_optionMap, eval_optionMapM]
  exact congrArg (Option.map List.flatten) (mapM_some ..)
theorem eval_rebox {k : ℕ} (l : k < M.devices) (sk : Key) (gid : Dig) (q : Party G) (P : Public G) {xs : List Key} (len : xs.length ≤ G.width) :
    Hop.eval (atHome g (.inr k)) (rebox sk gid q P xs).run = (Hop.eval (ora g) (load P q xs).run).bind fun _ =>
      if (lidOf g k gid q xs).1 = Rime.flat xs then none else some (lidOf g k gid q xs) := by
  have hm (gid j x) : atHome g (.inr k) (.h (.mac sk gid j x)) = macOf g k gid j x := atHome_mac g l ..
  have hb (m) : atHome g (.inr k) (.h (.box sk m)) = boxOf g k m := atHome_box g l ..
  have twice (pad : B (32 * G.width)) : xorBytes (xorBytes (Rime.flat xs) pad.bytes) pad.bytes = Rime.flat xs :=
    xor_twice _ _ (by rw [flat_length, B.bytes, List.length_ofFn]; omega)
  simp only [rebox, eval_map, eval_bind, eval_pure, eval_optionBind, eval_optionPure, eval_optionLift, eval_optionMap, eval_need, eval_test, bind_test, eval_H, Option.bind_some, Option.bind_none, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none, hm, hb, eval_unbox, twice, if_true, keys_flat, eval_discard, home_load, lidOf]
  cases Hop.eval (ora g) (load P q xs).run
  · rfl
  · exact (ite_flip _ _).symm
theorem take_evals (k : ℕ) (r : RecoveryData G) (q : Party G) (l : List (Party G × Parcel G)) : Evals (T := T) (.take k r q l) := by
  intro g
  refine Tie.ind fun seed vk params away insts a lk log more hm pairs gifts takes b shown sent lids made near far away' a' lk' ha hs z => ?_
  obtain rfl : seed = 0 := z
  dsimp only [answer, act, homeOf]
  by_cases c : k < M.devices ∧ Honest q
  swap
  · rw [if_neg c]
    rcases params with _ | p <;> simp only [eval_map, eval_bind, eval_pure, eval_optionBind, eval_optionPure, eval_optionLift, eval_optionMap, eval_need, eval_test, bind_test, eval_H, Option.bind_some, Option.bind_none, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none, if_neg c] <;> exact ⟨rfl, tie_of ha hs⟩
  rw [if_pos c]
  rcases params with _ | p
  · rw [checked_none g _ _ rfl]; exact ⟨rfl, tie_of ha hs⟩
  rcases ec : Hop.eval (ora g) (check p r).run with _ | cg
  · rw [checked_fail g _ _ rfl ec]
    simp only [eval_map, eval_bind, eval_pure, eval_optionBind, eval_optionPure, eval_optionLift, eval_optionMap, eval_need, eval_test, bind_test, eval_H, Option.bind_some, Option.bind_none, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none, if_pos c, home_check, ec]
    exact ⟨rfl, tie_of ha hs⟩
  rw [checked_pass g _ _ rfl ec]
  dsimp only
  by_cases c2 : l.length ≤ G.n ∧ takes < M.restores
  swap
  · simp only [eval_map, eval_bind, eval_pure, eval_optionBind, eval_optionPure, eval_optionLift, eval_optionMap, eval_need, eval_test, bind_test, eval_H, Option.bind_some, Option.bind_none, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none, if_pos c, home_check, ec, if_neg c2]
    exact ⟨rfl, tie_of ha hs⟩
  rw [if_pos c2]
  rcases ep : addPair pairs (k, cg.gid, q) with _ | cp
  · simp only [eval_map, eval_bind, eval_pure, eval_optionBind, eval_optionPure, eval_optionLift, eval_optionMap, eval_need, eval_test, bind_test, eval_H, Option.bind_some, Option.bind_none, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none, if_pos c, home_check, ec, if_pos c2, ep]
    exact ⟨rfl, tie_of ha hs⟩
  obtain ⟨ok, eo⟩ := tested_some (ora g) r.publicValues (offerOf g cg.gid q (G.W.kem.gen (g (.inl (.mend (.inr k) cg.gid (.kem (number q)))))).2 l)
  simp only [eval_map, eval_bind, eval_pure, eval_optionBind, eval_optionPure, eval_optionLift, eval_optionMap, eval_need, eval_test, bind_test, eval_H, Option.bind_some, Option.bind_none, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none, if_pos c, home_check, ec, if_pos c2, ep, repairKem, atHome_mend g (hand_new c.1), eval_offered,
    home_free g _ (y_tested idF ..), eo]
  rw [go_bind, pairOf, go_map, go_side]
  dsimp only
  rw [go_bind, go_mapM g _ _ fun b => go_offers g _ _ _ _ _ _ b]
  dsimp only
  rw [go_bind, go_adopt g _ rfl c.2 ((flatten_le (w := G.width) ?len).trans
    (Nat.mul_le_mul_right _ (by rw [List.length_map]; exact (List.length_filter_le ..).trans c2.1))) ec]
  case len =>
    intro x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    rw [List.length_zip]; exact (min_le_left ..).trans ((List.length_filter_le ..).trans (held_le _))
  dsimp only
  rw [value_offers]
  rcases ef : found q (passed (offerOf g cg.gid q (G.W.kem.gen (g (.inl (.mend (.inr k) cg.gid (.kem (number q)))))).2 l) ok) with _ | xs
  · erw [install_none eo ef]
    exact ⟨rfl, tie_of ha (hs.extra []) (by simp [go_pure])⟩
  erw [install_some eo ef]
  simp only [eval_map, eval_bind, eval_pure, eval_optionBind, eval_optionPure, eval_optionLift, eval_optionMap, eval_need, eval_test, bind_test, eval_H, Option.bind_some, Option.bind_none, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none, eval_rebox g c.1 _ _ _ _ ((mapM_at ef).1.trans_le (held_le q))]
  rcases el : Hop.eval (ora g) (load r.publicValues q xs).run with _ | v
  · exact ⟨rfl, tie_of ha (hs.extra []) (by simp [go_pure])⟩
  obtain ⟨made', lids', e⟩ := go_cover g (u := ⟨0, vk, some p, away', insts, a' ++ [(cg, v)], lk', log⟩) List.getElem?_concat_length
    ⟨vk, some p, away, a'.length + 1, b, cp, shown, gifts, takes + 1, sent, lids, made, (cg.gid, r.publicValues) :: near, far, false⟩ k cg.gid
    (seeds_found ef el)
  simp only [Option.isSome_some, if_true, Option.toList_some, List.map_cons, List.map_nil, go_map, e, Option.bind_some]
  by_cases e' : (lidOf g k cg.gid q xs).1 = Rime.flat xs
  · simp only [if_pos e']; exact ⟨rfl, tie_of ha (hs.extra [(cg, v)]) (by simp)⟩
  · simp only [if_neg e']; exact ⟨rfl, tie_of ha (hs.extra [(cg, v)]) (by simp)⟩
end Rime.Estimates.Repair.Moves.Seed.Open
