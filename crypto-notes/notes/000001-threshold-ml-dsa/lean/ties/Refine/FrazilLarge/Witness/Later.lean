import Refine.FrazilLarge.Witness.Desk
import Refine.FrazilLarge.Witness.Holder
import Refine.FrazilLarge.Proof.Joined
/-! # A coordinator that takes kits, and a holder that ends key generation -/
noncomputable section
namespace Refine.FrazilLarge.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.items (Order Seat)
open frazil_large.stock (Attempt Kit Load Held)
open large_engine.base (Ring Planes)
open large_engine.keys (Keys)
open seed_engine (Abort)
open Common (Bytes)
open frazil_large.coordinator (Coordinator)
open frazil_large.keygen (Keygen)
open LargeEngine.Proof
open FrazilLarge.Holder (ok_then vec_val)
set_option maxRecDepth 100000

open Desk in
theorem kits : KitsMet := fun w p o h few bo ok => by
  have := Fact.mk w
  obtain ⟨X, hX⟩ := real_some w
  have z := h.sizes
  obtain ⟨g, hg, rfl, -⟩ := group_met h (same 0#u8)
  obtain ⟨r, -, h0⟩ := spec_imp_exists ((fields_holds.2 hX).1 g hg)
  rcases r with c₀ | e
  swap; · exact absurd h0.2 (by simp [few])
  obtain ⟨f0, b0, rfl, -⟩ := h0
  set p := c₀.group.profile with hp
  obtain ⟨⟨v, G⟩, e⟩ := (Joined.accepts_holds w).1 p o h.seated bo fun c => by simp [c.1] at ok
  have formed : LargeEngine.Formed G := ((spec_ok _).1 (e ▸ (Joined.plans_holds w).1 p o h.seated)).2.1
  obtain ⟨n, -, hn⟩ := spec_imp_exists (LargeEngine.Calls.Plan.rounds_spec G formed)
  let R : large_engine.relay.Relay := ⟨G, same 0#u8, n, .new _, .new _, .new _, false, 0#u64⟩
  let s : Seat := ⟨p, same 0#u8⟩
  let c : Coordinator := { c₀ with work := some (R, o, s) }
  have eb : board c = { fresh p with work := some (R, o, s) } := by rw [← b0]; rfl
  have fc : FitDesk c := ⟨f0.fixed, by
    have f := b0 ▸ f0.fit
    exact eb ▸ ⟨f.schedule, f.attempts, f.owed, ⟨f.parts.1, f.parts.2.1, f.parts.2.2.1, fun _ hw => Option.some.inj hw ▸ ⟨formed, bo, h.part⟩⟩,
      f.task, f.run⟩⟩
  have sm : Desk.Small (board c) := by simp [eb, Desk.Small, fresh]
  let m : Messages := (filled p.terms.n.val (.new _) (by omega)).deref
  have em : owned m.val = List.replicate p.terms.n.val [] := by simp [m, owned, filled_val]
  refine ⟨X, hX, c, R, s, v, m, fc, sm, rfl, rfl, e, ⟨rfl, hn⟩, spec_mono (batches_holds hX c m fc sm).2.2.1 fun ⟨r, c'⟩ ⟨h1, w1⟩ => ?_⟩
  have yes {c : Prop} {e} (h : c) : test c e = .ok () := if_pos h
  rw [eb, em, Board.committed] at h1 w1
  simp only [Option.filter, show Ended R from ⟨rfl, hn⟩, decide_true, if_true, Board.add, ok] at h1 w1
  rw [yes (by simp [fresh, Board.Took]), Desk.ok_then, yes ⟨List.length_replicate, fun j hj => by simp [hj, s]⟩] at h1 w1
  have b' := w1.2.1
  rcases FrazilLarge.Holder.matches_cases h1 with ⟨_, -, e⟩ | ⟨u, _, rfl, e, hu⟩ <;> cases e
  exact ⟨⟨u, rfl, by simpa [lastOf] using congrArg List.length hu⟩, congrArg Board.work b', by simpa [board, fresh] using congrArg (·.kits.length) b'⟩

theorem xor_length {l : List Bytes} (h : ∀ x ∈ l, x.length = 32) : (LargeEngine.xorAll l).length = 32 := by
  induction l using List.reverseRecOn with
  | nil => simp [LargeEngine.xorAll, zeros]
  | append_singleton l y ih =>
    rw [LargeEngine.xorAll, List.foldl_concat, xorBytes, List.length_zipWith, ← LargeEngine.xorAll, ih fun x m => h x (by simp [m]), h y (by simp)]; rfl
/-- Zero bytes are planes of zeros modulo q. -/
theorem grid_zero (a n : ℕ) : ∃ g, gridOf .Q 23 a n (List.replicate (a * ((n * 23 + 7) / 8)) 0) = some g ∧ ∀ c i, g.val c i = 0 := by
  have zero : ∀ k, number (List.replicate k 0) = 0 := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ, number_cons, ih]; rfl
  refine ⟨.ofLists n ((List.range a).map fun _ => List.replicate n 0), ?_, fun c i => ?_⟩
  · rw [gridOf, if_pos List.length_replicate, Proof.mapM_some (g := fun _ => List.replicate n 0) fun c hc => ?_]
    · rfl
    · have := succ_mul_le (n := (n * 23 + 7) / 8) (List.mem_range.1 hc)
      rw [List.drop_replicate, List.take_replicate, min_eq_left (by omega), planeOf, unpackQ, unpack, zero, if_pos ⟨List.length_replicate, by positivity⟩]
      simp [split, Option.filter]
  · simp only [Grid.ofLists, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases (List.range a)[c]? <;> simp [List.getElem?_replicate]
    split <;> rfl
open Generation in
theorem finish : FinishMet := fun w p h => by
  have := Fact.mk w
  have z := h.sizes
  have wl := Small.wires_le h
  have ll := Small.long_le h
  obtain ⟨k, hk, serves, me, -⟩ := keys_met h (j := 0) (by omega)
  obtain ⟨kept', -, hkept⟩ := spec_imp_exists (Small.stored_spec k hk)
  have wide (n) (hn : n < 2 ^ 32) := shaped_met heldWide.toLaws (a := 8) (by omega) hn
  have bit (n) (hn : n < 2 ^ 32) := shaped_met heldBit.toLaws (a := 8) (by omega) hn
  have long (n) (hn : n < 2 ^ 32) := shaped_met heldQ.toLaws (a := 1) (by omega) hn
  obtain ⟨x1, h1⟩ := wide 2816 (by omega)
  obtain ⟨x2, h2⟩ := wide (if p.absent then 704 else 2816) (by split <;> omega)
  obtain ⟨x3, h3⟩ := wide 128 (by omega)
  obtain ⟨x4, h4⟩ := bit 128 (by omega)
  obtain ⟨x5, h5⟩ := long (wiresOf p) (by omega)
  obtain ⟨x6, h6⟩ := long 12 (by omega)
  obtain ⟨x7, h7⟩ := wide 12 (by omega)
  obtain ⟨x8, h8⟩ := bit 32 (by omega)
  obtain ⟨x9, h9⟩ := long 2816 (by omega)
  obtain ⟨x0, h0⟩ := long 1280 (by omega)
  have big := usize_big
  let y : keygen.Kept := ⟨x1, x2, x3, x4, LargeEngine.vec [x5, x5, x5, x5, x6], x7, x8, x9, x0⟩
  have ey : y.masks.val = [x5, x5, x5, x5, x6] := vec_val (by simp; omega)
  let n := upTo 1536 p.terms.slots.val
  have cn : (word n).val = n := word_val (by omega)
  obtain ⟨own, -, ho⟩ := spec_imp_exists (LargeEngine.Calls.Planes.new_spec onQ.BaseInst 1#usize (word n) (by simp) (by omega))
  replace ho : Holds .Q own (.zero 1 n) := cn ▸ ho
  let K : Keygen := ⟨p, key.CAPS, 0#u64, kept', .Listed 4#usize, some y, same 0#u8, filled 1 (.Q own) (by omega), Array.repeat 2#usize 0#u64,
    Array.repeat 32#usize 0#u8⟩
  have eo : K.own.val = [.Q own] := by simp [K, filled_val]
  have cd : (word (deg p.terms + p.terms.slots.val - 1)).val = deg p.terms + p.terms.slots.val - 1 := word_val (by unfold deg; omega)
  have parts : partsOf p 4 = [⟨.Q, word n, word (deg p.terms + p.terms.slots.val - 1)⟩] := rfl
  have fK : FitHolder K := ⟨⟨h, by simp [K, key.CAPS, nats]⟩, by simp, by simp, ⟨y, rfl, ⟨h1.holds, h2.holds, h3.holds, h4.holds,
    by simp only [kept, ey]; exact .cons h5.holds (.cons h5.holds (.cons h5.holds (.cons h5.holds (.cons h6.holds .nil)))), h7.holds, h8.holds,
    h9.holds, h0.holds⟩, by
      simp only [Sizes, kept, ey]
      simp only [y, sizes, List.map, seen_planes, seen_count, h1.planes, h1.count, h2.planes, h2.count, h3.planes, h3.count, h4.planes,
        h4.count, h5.planes, h5.count, h6.planes, h6.count, h7.planes, h7.count, h8.planes, h8.count, h9.planes, h9.count, h0.planes, h0.count]
      simp [K]⟩, ⟨[some (.Q, .zero 1 n)], eo ▸ .cons ho .nil, parts ▸ .cons ⟨_, rfl, by rw [cn]; rfl⟩ .nil⟩⟩
  have mine : (ownOf K).flatMap Vector.bytes = (Grid.zero 1 n).bytes .Q 23 := by
    have : AreData K.own.val (ownOf K) := epsilon_spec (p := AreData K.own.val) ⟨[some (.Q, .zero 1 n)], eo ▸ .cons ho .nil⟩
    rw [eo] at this
    obtain ⟨v, _, hv, e1, e2⟩ := List.forall₂_cons_left_iff.1 this
    rw [e2, List.forall₂_nil_left_iff.1 e1]
    rcases v with _ | ⟨ρ, g⟩
    · exact hv.elim
    cases ρ <;> try exact hv.elim
    simp only [List.flatMap_singleton, Vector.bytes]
    rw [← seen_bytes (show Holds .Q own g from hv), ← seen_bytes ho]; rfl
  obtain ⟨known, e1, e2⟩ := grid_zero ((deg p.terms + p.terms.slots.val - 1 + 1) * 1) n
  obtain ⟨k1, k2⟩ := Pairs.gridOf_shape e1
  let H : Bytes := List.replicate (handedBytes (partsOf p 4)) 0
  have eH : H.take ((deg p.terms + p.terms.slots.val - 1 + 1) * partBytes ⟨.Q, word n, word (deg p.terms + p.terms.slots.val - 1)⟩) =
      List.replicate ((deg p.terms + p.terms.slots.val - 1 + 1) * 1 * ((n * 23 + 7) / 8)) 0 := by
    simp [H, parts, handedBytes, partBytes, cn, cd, LargeEngine.coords, bitsOf]
  obtain ⟨g, f, e3, g0, f0⟩ : ∃ g f, openParts k.terms (partsOf p 4) H = .ok ([some (.Q, g)], f) ∧ (∀ c i, g.val c i = 0) ∧
      f 0 = (Grid.zero 1 n).bytes .Q 23 := by
    simp only [parts, openParts, openPart, cn, cd, eH, serves.1, show LargeEngine.coords .Q = 1 from rfl, show bitsOf .Q = 23 from rfl, e1]
    rw [if_neg (by unfold deg; omega)]
    refine ⟨_, _, rfl, fun c i => by simp [Grid.rows, Mat.times, e2], ?_⟩
    simp [Grid.bytes, Grid.shown, Grid.rows, Grid.zero, e2, k2]
  let ν := bytes K.view.val
  let tail := LargeEngine.xorAll ((others k.terms.n.val k.me.val).map fun j => listMac k ν j k.me.val (f j))
  have lt : tail.length = 32 := xor_length fun x hx => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx; exact Pairs.short_length ..
  have lH : H.length < 2 ^ 20 := by
    have : deg p.terms + p.terms.slots.val - 1 + 1 ≤ 100 := by unfold deg; omega
    have := Nat.mul_le_mul this (show (n * 23 + 7) / 8 ≤ 2300 by omega)
    simp [H, parts, handedBytes, partBytes, cn, cd, LargeEngine.coords, bitsOf]; omega
  let b : Slice U8 := .from (unbytes (H ++ tail)) (by simp; omega)
  have taken : listTaken k ν (partsOf p 4) (ownOf K) (bytes b.val) = .ok [some (.Q, g)] := by
    have lH' : H.length = handedBytes (partsOf p 4) := List.length_replicate
    rw [show bytes b.val = H ++ tail by simp [b], listTaken, if_neg (by simp [lH', lt]), List.take_left' lH', List.drop_left' lH', e3]
    exact if_pos ⟨by rw [mine, me]; exact f0.symm, rfl⟩
  obtain ⟨o, -, ho'⟩ := spec_imp_exists (Calls.Group.new_spec p (Array.make 2#usize [k.«name», arr 64#usize (fix _ (named ν 5 [some (.Q, g)]))])
    (Array.repeat 32#usize 0#u8) (Array.repeat 6#usize (Array.repeat 256#usize 0#u32)) h (Frazil.Proof.Keys.reds.2 (by
      intro y hy
      obtain ⟨a, ha, hy⟩ := List.mem_flatMap.1 hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      rw [Array.repeat_val] at ha
      rw [List.eq_of_mem_replicate ha, Array.repeat_val] at hx
      rw [List.eq_of_mem_replicate hx]; decide)))
  rcases o with _ | G
  · exact absurd ho' zero_expands
  obtain ⟨G1, G2, G3, G4, G5⟩ := ho'
  obtain ⟨G3, G6⟩ : G.setup = k.«name» ∧ G.kid = _ := by simpa [Array.make] using G3
  refine ⟨K, k, b, rfl, fK, ⟨hk, hkept.symm, serves.1⟩, serves, rfl, fun fresh => ?_⟩
  obtain ⟨r, e, hr⟩ := spec_imp_exists ((lists_holds w K k b fK ⟨hk, hkept.symm, serves.1⟩ y rfl).2 (.new _) fresh rfl serves)
  rw [show listTaken k (bytes K.view.val) (partsOf K.profile 4) _ _ = _ from taken, ok_then, groupOf, dif_pos ⟨G, G1, by
    rw [groupBytes, G2, G3, G4, G5, G6, bytes_arr, ofFn_fix (64#usize : Usize).val (named ..) (Pairs.digest_length ..)]
    congr 2
    simp only [partNo, List.getD_cons_zero, Vector.grid, Option.map_some, Option.getD_some, g0, List.map_const', List.length_range, Array.repeat_val,
      List.flatMap_replicate, nats, List.map_replicate, List.flatten_replicate_replicate]
    rfl⟩, ok_then, show test _ _ = .ok () from if_pos (by simp)] at hr
  cases r
  exacts [⟨_, e⟩, hr.elim]

end Refine.FrazilLarge.Witness
