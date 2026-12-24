import Refine.RangeKeys.Proof.Signed.Tables
/-! # The run that signs meets its premises -/
noncomputable section
namespace Refine.RangeKeys.Signed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Code Bridge Classical
open Refine.Nilas (label first used weights)
open Witness (loud Nil nil_zeros first_zero zeros_len first_is rep_get)
open Refine.Nilas.Witness (firstRow vecOf_bytes)
open Honest (Published Plain back fair_of facts rising_mem parties_at)
namespace Tables
variable {P : Published}

theorem O_lengths : Lengths (O P) :=
  let L := marked_lengths; ⟨L.kemKey, L.encaps, L.decaps, L.keys, L.once, L.made, L.full, L.taken⟩
theorem signed {s k m r} {σ : Bytes} (h : σ ∈ (O P).sign s k m r) : σ.length = 4627 := Option.some.inj h ▸ zeros_len _
theorem standard : Standard (O P) (g P) :=
  ⟨fun _ _ => rfl, O_lengths, P.expands, fun _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ _ _ h => decide_eq_true (signed h), fun _ _ => rfl⟩
theorem honest : Honest (O P) (g P) u := by
  have big := usize_big
  have cap : firstRow.cap.val = 4640 := first_is.2.2.2.2.2.2.2.2.1
  have nil : (alloc.vec.Vec.new U8).deref.val = [] := deref_val _
  refine ⟨⟨by decide, (by decide : ∀ p ∈ [1, 2, 3], 1 ≤ p ∧ p ≤ 4)⟩, (by decide : 4 - (4 - 1) / 3 ≤ [1, 2, 3].length),
    ⟨le_rfl, by show 1 ≤ firstRow.cap.val; omega, by decide, by decide⟩,
    ⟨le_rfl, le_rfl, Nat.zero_le _⟩, fun l hl => ⟨rfl, ?_, fun m r σ h => ?_⟩, (by decide : 0 < min 1 (3 * ((1 * ((4 - 1) / 3 + 1) + 4 - 1) / 4) / ((4 - 1) / 3 + 1))),
    (congrArg List.length nil).trans_le (Nat.zero_le _),
    (congrArg List.length nil).trans_lt (by norm_num)⟩
  · refine (vecOf_bytes (by rw [List.length_replicate]; omega)).trans ?_
    rw [Group.key, show (g P).L.keys = List.ofFn (quad.listed P.a fun i => (k i).1) from rfl, listed]
    have hl : l ∈ [1, 2, 3] := hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    exacts [(ofFn_get keyOf 0).symm, (ofFn_get keyOf 1).symm, (ofFn_get keyOf 2).symm]
  · exact ⟨signed h, decide_eq_true (signed h)⟩
theorem O_g : (O P).g = (Q P (zeros 64)).g := rfl
theorem R_O : (R P).O = O P := rfl
theorem sid_eq : (R P).sid = zeros 64 := by
  rw [Honest.Run.sid, sessionId, dig, R_O, O_g, Q_zero "range-keys/session", first_zero]
theorem vals_zero (s : String) (x : Bytes) (h n : ℕ) : vals (O P) s x h n = .replicate n 0 := by
  rw [vals, show (O P).values (label s) x h = fun _ => 0 from Q_values .., List.map_const', List.length_range]
theorem secrets (i m : ℕ) : Nil ((R P).dealing i).keys[m]!.2 := by
  unfold Honest.Run.dealing
  cases e : dealingOf (R P).O (R P).g ((R P).joined i) ((R P).invite i) ((R P).seed i 3) ((R P).lasting i) with
  | none => exact Witness.nil_nil
  | some d =>
    obtain ⟨L, -, e⟩ := Option.bind_eq_some_iff.1 e
    have ok : ∀ r : Except range_keys.Abort Dealing, r.toOption = some d → r = .ok d := fun r h => by
      cases r <;> cases h; rfl
    refine sealed_nil (P := P) (O := O P) rfl ?_ (dealing_ok (ok _ e)).1 m
    rw [R_O, O_g, Q_zero "range-keys/dealer", first_zero]
    exact nil_zeros _

/-! ## The lots -/
theorem lot_eq (ok : quad.Ok) (i : Fin 4) (b : Fin quad.G.Λ) : ((R P).lot (i.val + 1) b.val).x = short P i.val b.val := by
  have lt : b.val < 65 := b.isLt
  have σ : seedBytes (cut ((R P).fresh (i.val + 1)) (17 * b.val) 17) = opBytes 0 := by
    have lots : (R P).sh.lots (R P).g = 65 := (by decide : 1 + 15 + (1 * ((4 - 1) / 3 + 1) + 4 - 1) / 4 + 48 = 65)
    rw [Honest.Run.fresh, show (R P).O = O P from rfl, vals_zero, lots, cut, List.drop_replicate, List.take_replicate,
      min_eq_left (by omega), opBytes, show List.ofFn (0 : _root_.RangeKeys.Op) = .replicate 17 0 from List.ofFn_const ..]
  have dr : ∀ w₁ w₂, (w₁, w₂) = quad.scales b.val → (draw (O P) (zeros 64) (i.val + 1) b.val (opBytes 0) w₁ w₂).2 =
      quad.sam b (T P (.draw (κ, i, b) 0) : Bits × _root_.RangeKeys.Op).1 := fun w₁ w₂ e => by
    simp only [draw, Setting.sam, Setting.reads, ← e, O, Q, tabled, if_pos,
      if_neg (show label "range-keys/draw" ≠ label "range-keys/commit" by decide), named_stem ok, Option.elim_some,
      first_then _ _ (first_length ..)]
  refine Eq.trans ?_ (sam_eq b (short_short i.val b.val))
  rw [Honest.Run.lot, form, σ, sid_eq]
  split
  · rename_i c; exact dr _ _ (if_pos c).symm
  · rename_i c; exact dr _ _ (if_neg c).symm
theorem order_eq : (R P).order = [1, 2, 3] := by
  simp only [Honest.Run.order, own, show (R P).O = O P from rfl, vals_zero, rep_get, ZMod.val_zero]; rfl
theorem plain (ok : quad.Ok) (L : (R P).Lays) : Plain P (R P) := by
  have f : (R P).g.f = 1 := (by decide : (4 - 1) / 3 = 1)
  have lot : ∀ (i : Fin 4) a, a < (R P).sh.lots (R P).g → ((R P).lot (i.val + 1) a).x = short P i.val a := fun i a h =>
    lot_eq ok i ⟨a, h⟩
  obtain ⟨x, y, pl⟩ : ∃ x y, (R P).places = [(1, x), (2, y)] := by
    simp only [Honest.Run.places, Layout.lots, Honest.Run.layout, layout, order_eq, f, show (R P).v = 0 from rfl]
    exact ⟨_, _, rfl⟩
  obtain ⟨x', y', kp⟩ : ∃ x y, (R P).keyPlaces = [(1, x), (2, y)] := by
    have : (R P).makers = [1, 2] := by
      rw [Honest.Run.makers, order_eq, f, show (R P).g.parties = [1, 2, 3, 4] from rfl]; decide
    rw [Honest.Run.keyPlaces, this]
    exact ⟨_, _, rfl⟩
  have x1 : ((R P).lot 1 x).x = back := (lot 0 x (L.nonce.1.2 (1, x) (by simp [pl])).2).trans
    ((if_pos rfl).trans (if_neg (not_lt.2 (L.nonce.2 (1, x) (by simp [pl])))))
  have x2 : ((R P).lot 2 y).x = 0 := lot 1 y (L.nonce.1.2 (2, y) (by simp [pl])).2
  have k1 : ((R P).lot 1 x').x = P.s := (lot 0 x' (L.key.1.2 (1, x') (by simp [kp])).2).trans
    ((if_pos rfl).trans (if_pos (L.key.2 (1, x') (by simp [kp]))))
  have k2 : ((R P).lot 2 y').x = 0 := lot 1 y' (L.key.1.2 (2, y') (by simp [kp])).2
  have nil : (alloc.vec.Vec.new U8).deref.val = [] := deref_val _
  refine ⟨fun _ _ => rfl, rfl, ?_, ?_, congrArg bytes nil, congrArg bytes nil, first_is.2.2.2.2.2.2.1, first_is.2.2.2.2.2.2.2.2.2, ?_⟩
  · simp only [Honest.Run.s, Honest.Run.total, kp, List.map_cons, List.map_nil, k1, k2, List.sum_cons, List.sum_nil, add_zero]
  · simp only [Honest.Run.y, Honest.Run.total, pl, List.map_cons, List.map_nil, x1, x2, List.sum_cons, List.sum_nil, add_zero]
  · simp only [Honest.Run.w, pl, List.map_cons, List.map_nil, x1, x2]
end Tables
open Tables

theorem setup (hw : Wide) (P : Published) : Setup P := by
  obtain ⟨grp, hg⟩ := group (P := P) hw
  have fair : (R P).Fair := fair_of hg.ok standard honest
  have joins : (R P).Joins := ⟨fair, fun _ _ => rfl, fun _ _ => rfl⟩
  refine ⟨quad_ok hw, ⟨grp, hg⟩, drawn, ⟨⟨joins, fun _ _ => rfl, fun i hi l hl => ?_⟩, fun _ _ => rfl⟩,
    plain (quad_ok hw) ((facts _).lays fair), sid_eq, fun _ h => for_Q h, streams_nil, secrets, fun i a x => ⟨?_, fun _ => ?_⟩⟩
  · have e := (dealing_ok (((facts _).invites joins).draws i hi)).1
    unfold sealAll at e
    split at e
    swap; · cases e
    rw [Honest.Run.secret, ← Except.ok.inj e, parties_at _ (rising_mem fair.rising (Honest.Run.mem_rest.1 hl).1), sealFor, if_pos hl]
    rfl
  · simp only [commitKey, show (O P).gq = (Q P (zeros 64)).gq from rfl, Q_gq]; exact List.ofFn_const 64 0
  · rw [commitNonce, O_g]; exact Q_commit _

end Refine.RangeKeys.Signed
