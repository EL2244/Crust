import Refine.GlazeEngine.Proof.Network
/-! # Two members end a pool -/
noncomputable section
namespace Refine.GlazeEngine.Witness
open Classical Common _root_.Moulin
open Refine.MoulinUnaided
open Refine.MoulinUnaided.Wire hiding Request
open Refine.MoulinUnaided.Wire.Run (fine_values fits_nil ok_bind' pure_ok)
open _root_.Glaze.Game.OnEngine hiding Fits Exact
open _root_.Glaze.Game.OnEngine.Fresh
open Truly

/-- An engine that makes no test. It opens L ones, and gives the shares a and b to place 0 and none to the others. -/
def plain (L : ℕ) (a b : List Fp) (j : ℕ) : Engine Unit Unit where
  fields | .multiply, _ => [.values L] | _, _ => []
  upload _ _ _ _ := ((), [], if j = 0 then a else [])
  jointKey _ _ _ _ _ := ((), [])
  multiply _ _ _ _ _ := .ok ((), [packMod (List.replicate L (if j = 0 then 1 else 0 : Fp))], if j = 0 then b else [])
  projected _ _ _ := .ok ()
  commit _ _ _ _ := .ok ((), [])
  respond _ _ _ _ := .ok ((), [])
  check _ _ _ := .ok ()
  slots _ _ := []
  shown := []
  held _ _ := []
def ask : Ask := ⟨[0, 1], 1, 3, 0, [], 2, 2, 0, none⟩
def member (i : ℕ) : Glaze.Key := ⟨i, [], 0, .replicate _ 0, [.replicate (1 - i) 1, .replicate i 1], [0, 1], [], [], (0, 0), 0, 0, 0, 0, (0, 0), none, true⟩
def zeros : Glaze.Hash := fun _ _ _ => 0
def calls : Calls := ⟨fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ _ => 0⟩
theorem fits : Fits ask.model := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · rw [cts, Request.span_all]; decide
  · rw [Request.length_pairs]; decide
theorem placed : ask.Placed := ⟨by decide, rfl, by simp [ask], by simp [ask], by decide, fits⟩
theorem root_one : Glaze.Game.OnEngine.root 1 ≠ 0 := by
  have h : ∃ a : Fp, a ^ 2 = 1 ∧ 2 * a.val < Moulin.P := ⟨1, one_pow _, by rw [ZMod.val_one]; decide⟩
  rw [Glaze.Game.OnEngine.root, Glaze.Game.anyOf, dif_pos h]
  exact fun e : h.choose = 0 => zero_ne_one (by rw [← h.choose_spec.1, e]; ring)
theorem draw_zeros : ∀ n, Glaze.drawF (fun _ => 0) n 0 = some (.replicate n 0, 8 * n)
  | 0 => rfl
  | n + 1 => by
    have z (i) : Rust.number (Mldsa.read (fun _ => 0) i 8) = 0 := rfl
    have e : Glaze.below Moulin.P (fun _ => 0) (8 * n) = some (0, 8 * (n + 1)) := by
      have h : ∃ t, ((fun b => if Rust.number b < 2 ^ 64 - 2 ^ 64 % Moulin.P then some (Rust.number b % Moulin.P) else none)
          (Mldsa.read (fun _ => 0) (8 * n + 8 * t) 8)).isSome := ⟨0, by simp only [z]; decide⟩
      rw [Glaze.below, Glaze.firstKept, dif_pos h, (Nat.find_eq_zero h).2 (by simp only [z]; decide)]
      simp only [z]; rfl
    have := draw_zeros n
    rw [Glaze.drawF] at this ⊢
    rw [Glaze.draws, this, List.replicate_succ']
    simp only [Option.bind_eq_bind, Option.bind_some, e]; rfl
theorem pad_zero (key pool sid i j) : padOf zeros key pool sid i j 1 = some 0 := by
  rw [padOf, show Glaze.stream zeros _ _ = fun _ => 0 from rfl, draw_zeros]
  refine congrArg some (funext fun k => ?_)
  have z (i) : (List.replicate (23 * 1) (0 : Fp)).getD i 0 = 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> rfl
  simp only [coinAt, z, ZMod.val_zero, Nat.cast_zero]
  rfl
/-- The shares at place j, and the opened squares. -/
def mine (a b : List Fp) (j : ℕ) : Mine := some (if j = 0 then a else [], if j = 0 then b else [], decide (j = 0))
def ones : List Fp := .replicate (shownSlots ask.model).length 1
theorem cells_ones {x} (h : x ∈ shownSlots ask.model) : cells ask.model ones x.1 x.2 = 1 := by
  rw [cells, ones, List.getD_eq_getElem _ _ (by simpa using List.idxOf_lt_length_of_mem h), List.getElem_replicate]
theorem rooted : Rooted ask.model ones := fun k hk s hs => by
  rw [Request.rt, Function.uncurry, cells_ones (mem_shown.2 ⟨k, hk, s, hs, rfl⟩)]
  exact root_one
theorem sum_ones (L) : Wire.Run.total [0, 1] (fun j => .replicate L (if j = 0 then 1 else 0)) L = .replicate L 1 :=
  List.ext_getElem (by simp [Wire.Run.total]) fun _ _ _ => by
    simp [Wire.Run.total, List.getD_eq_getElem?_getD]
theorem ended (G a b) : ∃ (N : Network Unit Unit) (n : ℕ) (id : Bytes) (x : _) (c : ℕ → Glaze.Coins), ∃ t, N.a = ask ∧ N.Starts zeros calls ∧
    N.relay zeros calls G (fun _ => ()) n = .ok (id, x) ∧ ∀ j < 2, x j = .ok (.done (some (c j), (mine a b j, ones))) ∧
      (c j).shares = [Glaze.Play.coin (coinAt ((outs ask.model ones t).map (holder ask.model (mine a b j)).share) 0)] := by
  let L := (shownSlots ask.model).length
  have few : L ≤ 2 ^ 28 := (List.length_filter_le ..).trans ((List.length_product ..).trans_le (by
    rw [List.length_finRange, List.length_finRange]; decide))
  have one (j) (hj : j < 2) : ∃ z : Party (Pooling Unit Unit) × Bytes,
      Pooling.party zeros calls True (member j) ask (encode (ask.task zeros)) [] = .ok z := by
    rw [Pooling.party, check, if_pos ⟨placed, rfl, by interval_cases j <;> simp [ask, member], by simp [ask, member], rfl, rfl, rfl, rfl,
      by interval_cases j <;> simp [Glaze.OwnApart, member, Nat.lt_succ_iff_lt_or_eq] <;> decide, trivial⟩]
    simp only [Coins.nonce, due, Wire.begin, check, ok_bind', pure_ok]
    rw [if_pos]
    · exact ⟨_, rfl⟩
    · interval_cases j
      exacts [(by decide : 0 ∈ List.range 2), (by decide : 1 ∈ List.range 2)]
  have : Nonempty (Party (Pooling Unit Unit) × Bytes) := (one 0 (by decide)).nonempty
  choose! z hz using one
  let N : Network Unit Unit := ⟨ask, member, fun _ => [], plain L a b, plain L a b 0, fun j => (z j).1, fun j => (z j).2,
    opens (ask.channel zeros 0 (fun _ => []) false) ⟨ask, none, .empty, .start, (none, []), .nonces⟩ (nonces .signers), encode (ask.task zeros)⟩
  have starts : N.Starts zeros calls := by
    refine ⟨⟨fun s f hf => ?_, fun j _ => ⟨rfl, fun _ _ _ _ => ⟨.nil, fun _ _ _ _ => ⟨.nil, fun _ _ _ _ => .cons ?_ .nil⟩⟩,
      fun _ _ _ => trivial, fun _ _ _ _ => .nil, fun _ _ _ _ => .nil, fun _ _ _ => trivial⟩⟩, fun i hi j hj => ?_, ?_, fun j hj => ?_⟩
    · cases s <;> simp only [N, plain, List.not_mem_nil, List.mem_singleton] at hf
      exact hf ▸ ⟨rfl, fine_values few, .inr (.inl rfl)⟩
    · have := fits_pack (List.replicate L (if j = 0 then 1 else 0 : Fp))
      rwa [List.length_replicate] at this
    · simp only [N, ask, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> rfl
    · rw [Pooling.coordinator, check, if_pos placed]; rfl
    · have hj : j < 2 := hj
      interval_cases j
      exacts [⟨rfl, hz 0 (by decide)⟩, ⟨rfl, hz 1 (by decide)⟩]
  have gave {fresh products o} (h : Gave calls N fresh products o) :
      o = ones ∧ ∀ j < 2, fresh j = (if j = 0 then a else []) ∧ products j = if j = 0 then b else [] := by
    obtain ⟨data, l, own, ch, c, nx, read, rfl, -, each⟩ := h
    refine ⟨?_, fun j hj => ?_⟩
    · rw [read.sums 0 _ L (fun j => .replicate L (if j = 0 then 1 else 0)) rfl rfl rfl rfl fun j hj => ⟨List.length_replicate, ?_⟩]
      · exact sum_ones L
      · obtain ⟨-, _, _, _, _, _, _, _, e, -⟩ := each j (List.mem_range.1 hj)
        rw [← (Prod.mk.inj (Prod.mk.inj (Except.ok.inj e)).2).1]; rfl
    · obtain ⟨⟨_, _, _, e₁⟩, _, _, _, _, _, _, _, e, e₂⟩ := each j hj
      exact ⟨e₁, e₂.trans (Prod.mk.inj (Prod.mk.inj (Except.ok.inj e)).2).2.symm⟩
  obtain ⟨n, done⟩ := reached (G := G) (read := fun _ => ()) starts
  generalize e : N.relay zeros calls G (fun _ => ()) n = y at done
  rcases y with _ | ⟨id, x⟩
  · obtain ⟨-, ⟨j, -, _, h⟩ | ⟨_, _, _, h, bad⟩⟩ := done
    · simp [N, plain] at h
    · exact absurd ((gave h).1 ▸ rooted) bad
  obtain ⟨fresh, products, o, kept, sid, dg, h, ⟨-, t, told, -⟩, -, out⟩ := done
  obtain ⟨eo, h⟩ := gave h
  rw [eo] at told out
  refine ⟨N, n, id, x, fun j => ⟨poolId zeros dg, [0, 1], j, [], 3, 0, none, [Glaze.Play.coin (kept j 0)]⟩, t, rfl, starts, e, fun j hj => ?_⟩
  have same : some (fresh j, products j, decide (j = 0)) = mine a b j := by rw [(h j hj).1, (h j hj).2, mine]
  refine ⟨(out j hj).trans ?_, by dsimp only; rw [told j hj]; dsimp only; rw [same]⟩
  dsimp only
  rw [same]
  interval_cases j <;> simp [padded, N, ask, pad_zero]
theorem share_one {r : Request} {a b least} (v) : (holder r (some (a, b, least))).share (Moulin.Engine.one v) =
    if Inside r v then (a ++ b).getD (placeOf r v) 0 else 0 := by
  rw [← ev_one (fun v => if Inside r v then (a ++ b).getD (placeOf r v) 0 else 0) v]
  cases least <;> rfl
theorem reaches : Reaches := by
  obtain ⟨N, n, id, x, c, _, e, starts, relay, out⟩ := ended Moulin.Engine.oneSeat (.replicate (16384 * 368) 1) []
  refine ⟨_, _, _, _, N, n, id, x, c, _, 1, starts, e ▸ rfl, relay, fun j hj => (out j hj).1, ?_⟩
  have val (v) : (N.a.model.layout True Moulin.Engine.oneSeat).exact 1 v = 1 := by rcases v with v | v; exacts [rfl, one_mul _]
  rw [e] at val ⊢
  refine ⟨⟨ones, fun _ _ => by dsimp only, fun x hx => by rw [val, cells_ones hx]⟩, fun v hv _ => ?_⟩
  have lt : placeOf ask.model v < 16384 * 368 := by
    obtain ⟨-, -, a, b⟩ := fits
    rcases v with ⟨k, i⟩ | ⟨k, i⟩ <;> have := i.2 <;> simp only [Inside, placeOf] at hv ⊢ <;> omega
  rw [val, Finset.sum_range_succ, Finset.sum_range_one]
  dsimp only [mine]
  rw [share_one, share_one, if_pos hv, if_pos hv, if_pos rfl, if_pos rfl,
    List.append_nil, List.getD_eq_getElem _ _ (by rwa [List.length_replicate]), List.getElem_replicate]
  exact add_zero _
theorem falseProduct : FalseProduct := by
  let r := ask.model
  let a : List Fp := .replicate (16384 * cts r) 0; let b : List Fp := .replicate (16384 * 192) 1
  obtain ⟨N, n, id, x, c, t, e, starts, relay, out⟩ := ended Moulin.Engine.oneSeat a b
  refine ⟨_, _, _, _, N, n, id, x, c, _, starts, e ▸ rfl, relay, fun j hj => (out j hj).1, ?_⟩
  let w := r.wires (cells r ones) t 0
  have zero (j y) (hy : y.Used r.n) : shareOf (holder r (mine a b j)) (w.x y) = 0 := by
    have : (r.spot 0 y).1.val < cts r := inside_x fits (by decide) hy
    have := (r.spot 0 y).2.2
    refine (share_one _).trans ?_
    split_ifs <;> try rfl
    rw [List.getD_append _ _ _ _ (by rw [List.length_replicate, placeOf]; omega), List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split_ifs <;> rfl
  have prod (j) : shareOf (holder r (mine a b j)) (w.xx (key false 0) (mask 0)) = if j = 0 then 1 else 0 := by
    have i := inside_xx fits (k := 0) (by decide) (paired_key (v := 0) (l := 0) (by decide) (by decide))
    have := (r.product 0 (key false 0) (mask 0)).1.2
    have := (r.product 0 (key false 0) (mask 0)).2.2
    refine (share_one _).trans ((if_pos i).trans ?_)
    split_ifs <;> try rfl
    rw [List.getD_append_right _ _ _ _ (by rw [List.length_replicate, placeOf]; omega), List.getD_eq_getElem _ _ (by
      rw [List.length_replicate, List.length_replicate, placeOf]; omega), List.getElem_replicate]
  have get (j v) (hv : v < 23) : ((outs r ones t).map (holder r (mine a b j)).share).getD (23 * 0 + v) 0 =
      shareOf (holder r (mine a b j)) (w.output r.n r.far v) := by
    have : v < 23 * r.A := hv
    rw [List.getD_eq_getElem _ _ (by simpa [outs] using this)]
    simp only [outs, List.getElem_map, List.getElem_range, show (23 * 0 + v) / 23 = 0 by omega, show (23 * 0 + v) % 23 = v by omega]
    rfl
  have keys (j) : (Glaze.Play.coin (coinAt ((outs r ones t).map (holder r (mine a b j)).share) 0)).key = 0 := by
    refine (congrArg coords.symm (funext fun l => ?_)).trans (map_zero _)
    have : w.output r.n r.far (5 + l) = w.x (key false l) := by fin_cases l <;> rfl
    simp only [coinAt, get j _ (show 5 + l.val < 23 by omega), this, zero j (key false l) l.2]
    simp
  have macs (j) : coords ((Glaze.Play.coin (coinAt ((outs r ones t).map (holder r (mine a b j)).share) 0)).macs 0) 0 = if j = 0 then 1 else 0 := by
    refine (congrFun (coords.apply_symm_apply _) 0).trans ?_
    have : w.output r.n r.far (8 + (0 : Fin 3)) = w.xx (key false 0) (mask 0) + (0 : Fp) • w.x (mask 0) + w.t (mask 0) • w.x (key false 0) := rfl
    simp only [coinAt, get j _ (show 8 + (0 : Fin 3).val < 23 by decide), this, map_add, map_smul, prod, zero j (key false 0) (show 0 < 3 by decide),
      zero_smul, smul_zero, add_zero]
    split_ifs
    · rw [ZMod.val_one, Nat.cast_one, map_one]
    · rw [ZMod.val_zero, Nat.cast_zero, map_zero]
  intro s e
  have := congrArg (coords · 0) e
  simp only [s, GlazeEngine.total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, (out 0 (by decide)).2, (out 1 (by decide)).2,
    List.getElem!_cons_zero, Pi.add_apply, map_add] at this
  rw [keys, keys, macs, macs] at this
  simp at this
end Refine.GlazeEngine.Witness
