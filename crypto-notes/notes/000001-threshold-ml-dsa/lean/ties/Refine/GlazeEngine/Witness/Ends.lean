import Refine.GlazeEngine.Witness.Begun
import Refine.GlazeEngine.Witness.Reaches
import Refine.GlazeEngine.Witness.Plain
import Refine.GlazeEngine.Witness.Leads
import Refine.GlazeEngine.Witness.Zero
import Refine.MoulinUnaided.Witness.Engine
/-! # The drivers end a pool on a plain engine -/
noncomputable section
namespace Refine.GlazeEngine.Witness
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_mpc glaze_engine
open Refine.MoulinUnaided
open Refine.MoulinUnaided.Wire hiding Request
open Refine.MoulinUnaided.Wire.Run (ok_bind' pure_ok)
open Refine.Glaze (cshake keyOf)
open _root_.Glaze.Game.OnEngine (Request)
open Truly Relay
attribute [local irreducible] shown held shownSlots

/-- Hashes that give zeros, and other calls that do not return. -/
@[reducible] def quiet : glaze_engine.Ext :=
  { hash := 0, g := 0, prf := 0, shake256 := 0, shake128 := 0, ext_kem_public := fun _ => div, ext_encapsulate := fun _ _ => div
    ext_decapsulate := fun _ _ => div, proof_block_commit := fun _ _ _ _ => div, proof_leaf := fun _ _ _ _ => div
    proof_prove := fun _ _ _ _ _ _ => div }
variable {r : Request}
theorem fits_blank : Wire.Fits [⟨16384 * r.pairs.length, 1, 2⟩] (blank r) := by
  have := MoulinUnaided.Engine.fits_zeros [⟨16384 * r.pairs.length, 1, 2⟩]
  rwa [show len [⟨16384 * r.pairs.length, 1, 2⟩] = (16384 * r.pairs.length + 7) / 8 by simp [len, Form.len]] at this
theorem add_none : ∀ (l : List (ℕ × Fp)) (v : List Fp), (∀ x ∈ l, x.2 = 0) → l.foldl (fun v (n, x) => v.set n (v.getD n 0 + x)) v = v
  | [], _, _ => rfl
  | (n, x) :: l, v, h => by
    obtain rfl : x = 0 := h (n, x) (by simp)
    have : v.set n (v.getD n 0 + 0) = v := by
      by_cases hn : n < v.length
      · rw [add_zero, List.getD_eq_getElem _ _ hn, List.set_getElem_self]
      · exact List.set_eq_of_length_le (not_lt.1 hn)
    rw [List.foldl_cons]; dsimp only; rw [this]
    exact add_none l v fun y hy => h y (by simp [hy])
theorem decoded_at {i} (h : i < 16384 * r.pairs.length) : (decoded r).getD i 0 = if i ∈ shown r then 1 else 0 := by
  rw [decoded, List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map, List.getElem_range]
/-- On this engine the squares open as 1, and each place keeps its part. -/
theorem gave {O} {N : Network Unit Unit} (fits : Fits r) (low : ∀ i ∈ shown r, i < 16384 * r.pairs.length) (hA : N.A = text r) (hC : N.C = text r 0)
    {fresh products o} (h : Gave O N fresh products o) : o = .replicate (shownSlots r).length 1 ∧ ∀ j < N.a.set.length,
      fresh j = part (16384 * cts r) j ∧ products j = part (16384 * r.pairs.length) j := by
  obtain ⟨data, L, own, ch, c, nx, -, rfl, ⟨⟨fs, ps, came⟩, rfl, -, rfl, rfl⟩, each⟩ := h
  rw [hA, hC] at *
  generalize N.a.set.length = m at *
  set g : Gather := ⟨(text r 0).fields .multiply m, ps, came⟩
  have out : (text r 0).handOut m g.products = (shown r).map ((decoded r).getD · 0) :: (List.range m).map fun i => (held r i m).map ((decoded r).getD · 0) :=
    if_neg (List.ne_nil_of_length_pos (by
      show 0 < (g.sum 0 _ 0 ⟨16384 * r.pairs.length, 1, 2⟩).length
      rw [Gather.sum, List.length_ofFn]; exact Nat.mul_pos (by norm_num) fits.pairs_pos))
  rw [out] at each ⊢
  refine ⟨(read_pack count_P _).trans ?_, fun j hj => ?_⟩
  · rw [List.getD_cons_zero, List.map_congr_left (g := fun _ => 1) fun i hi => by rw [decoded_at (low i hi), if_pos hi], List.map_const', shown, List.length_map]
  obtain ⟨⟨_, _, _, e₁⟩, _, _, _, _, _, _, _, e, e₂⟩ := each j hj
  cases (Prod.mk.inj (Prod.mk.inj (Except.ok.inj e)).2).2
  refine ⟨e₁, e₂.trans (add_none _ _ fun x hx => ?_)⟩
  have mem := (List.of_mem_zip hx).2
  have own (v : List (List Fp)) (h : j + 1 < v.length) : (g.fields.zipIdx.map fun (f, i) => g.own v j i f).getD 0 [] = packMod (v.getD (j + 1) []) := if_pos h
  dsimp only at mem
  rw [own _ (by simpa using hj), read_pack count_P, List.getD_cons_succ,
    List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_range] at mem
  obtain ⟨i, hi, e⟩ := List.mem_map.1 mem
  rw [← e, decoded_at (held_lt hi), if_neg]
  rw [held] at hi
  exact (of_decide_eq_true (List.mem_filter.1 hi).2).2
theorem ends : PlainEnds := ⟨quiet, fun w => by
  let _ := quiet
  let a := askOf request; let r := a.model; let G := Moulin.Engine.oneSeat; let run := run r G fun _ => ()
  have asked := placement_spec w request
  rw [if_pos request_placed] at asked
  obtain ⟨p, ep, new, hp⟩ := asked
  obtain ⟨c₀, -, h₀⟩ := spec_imp_exists (Engine.strings calls rfl).1
  have h₁ : Engine.Expanded calls { c₀ with keys := .new _ } := (spec_ok _).1 ((Engine.strings calls rfl).2 c₀ h₀).2.1
  obtain ⟨⟨_, c⟩, -, -, -, fit, -⟩ := spec_imp_exists (expands w request p _ ep h₁ (by simp))
  have set : a.set = [0, 1] := request_set
  have ind : a.indices = [1, 2] := by rw [Ask.indices, set]; rfl
  have box j : ∃ B : Box (engineOf r) p.layout (text r j) ⟨a.indices, j, some (a.seed cshake)⟩, (∀ c, B.Ready c) ∧ Follows p request.far B run := by
    obtain ⟨B, h1, h2⟩ := plainBox hp.fits hp.layout ⟨a.indices, j, some (a.seed cshake)⟩ (by simp [ind])
    exact ⟨B, h1, Prog.meet w _ _ request.far p new (by decide) (by decide) G _ _ _ _ _ _ _ B fun _ _ _ _ => h2 ..⟩
  let at' (i : ℕ) := two.getD i (keyAt 0#usize 2#u8 1#u8, .repeat _ 0#u8)
  have seat j : ∃ Is, (PartyRuns Is (engineOf r) (pooling cshake calls (text r j) run) c ∧
        CoordinatorMeets (·.channel) Is (code (engineOf r)) calls (pooling cshake calls (text r j) run) c (bytes ·.val = ·)) ∧
      (j < 2 → ∀ y : Slice U8, pool.Pool.party (engineOf r) c (at' j).1 request y (at' j).2 ⦃ x =>
        Ends (fun x z => PartyIs (·.channel) Is x.1 (some z.1) ∧ bytes x.2.val = z.2) x
          (Pooling.party cshake calls True (keyOf (at' j).1) a (bytes y.val) (bytes (at' j).2.val)) ⦄) ∧
      (j = 0 → pool.Pool.coordinator (engineOf r) request ⦃ x =>
        Ends (fun x z => CoordinatorIs (·.channel) Is x.1 z.1 ∧ bytes x.2.val = z.2) x (Pooling.coordinator cshake a) ⦄) := by
    obtain ⟨B, ready, go⟩ := box j
    obtain ⟨Is, h1, h2, h3⟩ := pools w _ _ _ (engineOf r) _ _ request p B _ ep go rfl rfl
    have := h1 c
    dsimp only at this
    rw [unguarded _ fit] at this
    refine ⟨Is, ⟨this.1 fun _ => ready c, this.2⟩, fun hj y => ?_, h3⟩
    have := h2 c (at' j).1 y (at' j).2 fun _ => by rw [request_set]; interval_cases j <;> rfl
    dsimp only at this
    rwa [eq_true fit] at this
  choose Is meet start lead using seat
  let C : Coordinator (Pooling Unit Unit) := opens (a.channel cshake 0 (fun _ => []) false) ⟨a, none, .empty, .start, (none, []), .nonces⟩ (nonces .signers)
  have eC : Pooling.coordinator cshake a = .ok (C, encode (a.task cshake)) := by rw [Pooling.coordinator, check, if_pos request_placed]; rfl
  obtain ⟨x, ex, hC, task⟩ := returned (lead 0 rfl) eC
  have key j (hj : j < 2) : (keyOf (at' j).1).id = j ∧ (keyOf (at' j).1).pairs[1 - j]! = .replicate 32 1 ∧ (keyOf (at' j).1).apart = true ∧
      (keyOf (at' j).1).pairs.length = 2 ∧ (keyOf (at' j).1).group = a.group ∧ (keyOf (at' j).1).set = a.set ∧ (keyOf (at' j).1).row = a.row := by
    interval_cases j <;> refine ⟨rfl, by simp only [at', two, List.getD_cons_zero, List.getD_cons_succ, pairs_at]; rfl, ?_,
      congrArg List.length (pairs_at ..), rfl, rfl, rfl⟩ <;>
      simp [at', two, keyOf, keyAt, request, Glaze.others, Glaze.strs, bytes, nats, Std.Array.repeat_val] <;> decide
  have one j (hj : j < 2) : ∃ z : Party (Pooling Unit Unit) × Bytes,
      Pooling.party cshake calls True (keyOf (at' j).1) a (encode (a.task cshake)) (bytes (at' j).2.val) = .ok z ∧
      Still a (j, (keyOf (at' j).1).pairs) (some z.1) := by
    obtain ⟨id, -, apart, len, same⟩ := key j hj
    rw [Pooling.party, check, if_pos ⟨request_placed, rfl, by rw [id, set]; interval_cases j <;> simp, by simp [set, len], same.1, same.2.1, same.2.2, apart,
      own_at _ (by interval_cases j <;> simp [at', two]), trivial⟩]
    simp only [Coins.nonce, due, Wire.begin, check, ok_bind', pure_ok]
    rw [if_pos]
    · exact ⟨_, rfl, fun q hq => by cases hq; exact ⟨nofun, rfl, by rw [id]⟩⟩
    · simp only [Ask.channel, ind, id, set]
      interval_cases j
      exacts [(by decide : 0 ∈ List.range 2), (by decide : 1 ∈ List.range 2)]
  have : Nonempty (Party (Pooling Unit Unit) × Bytes) := (one 0 (by decide)).nonempty
  choose! z hz still using one
  let N : Network Unit Unit := ⟨a, fun i => keyOf (at' i).1, fun i => bytes (at' i).2.val, text r, text r 0, fun j => (z j).1, fun j => (z j).2, C,
    encode (a.task cshake)⟩
  have len : N.a.set.length = 2 := congrArg List.length set
  have starts : N.Starts cshake calls := by
    refine ⟨⟨fun s f hf => ?_, fun j _ => ⟨rfl, fun _ _ _ _ => ⟨.nil, fun _ _ _ _ => ⟨.nil, fun _ _ _ _ => .cons fits_blank .nil⟩⟩,
      fun _ _ _ => trivial, fun _ _ _ _ => .nil, fun _ _ _ _ => .nil, fun _ _ _ => trivial⟩⟩, fun i hi j hj => ?_, eC, fun j hj => ?_⟩
    · have ok := fine hp.fits rfl s f hf
      cases s <;> simp only [N, text, List.not_mem_nil, List.mem_singleton] at hf
      subst hf
      exact ⟨rfl, ok, .inr (.inr ⟨rfl, _, rfl, Nat.mul_pos (by norm_num) hp.fits.pairs_pos⟩)⟩
    · simp only [N, set, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      exacts [rfl, (key 0 (by decide)).2.1.trans (key 1 (by decide)).2.1.symm, (key 1 (by decide)).2.1.trans (key 0 (by decide)).2.1.symm, rfl]
    · rw [len] at hj
      have e : N.a.set[j]! = j := by rw [show N.a.set = _ from set]; interval_cases j <;> rfl
      rw [e]; exact ⟨(key j hj).1, hz j hj⟩
  have low : ∀ i ∈ shown r, i < 16384 * r.pairs.length := fun _ => shown_lt hp.layout
  have ones {y} (hy : y ∈ shownSlots r) : cells r (.replicate (shownSlots r).length 1) y.1 y.2 = 1 := by
    rw [cells, List.getD_eq_getElem _ _ (by simpa using List.idxOf_lt_length_of_mem hy), List.getElem_replicate]
  obtain ⟨n, done⟩ := reached (G := G) (read := fun _ => ()) starts
  generalize e : N.relay cshake calls G (fun _ => ()) n = y at done
  rcases y with _ | ⟨id, out⟩
  · obtain ⟨-, ⟨j, -, _, h⟩ | ⟨_, _, _, h, bad⟩⟩ := done
    · simp [N, text] at h
    refine absurd (fun k hk s hs => ?_) bad
    rw [(gave hp.fits low rfl rfl h).1, Request.rt, Function.uncurry, ones (Truly.mem_shown.2 ⟨k, hk, s, hs, rfl⟩)]
    exact root_one
  obtain ⟨fresh, products, o, kept, sid, dg, h, -, -, got⟩ := done
  obtain ⟨rfl, own⟩ := gave hp.fits low rfl rfl h
  rw [len] at own got
  have some' j (hj : j < 2) : ∃ y, padded cshake N.a N.a.set[j]! (N.key N.a.set[j]!).pairs (kept j) sid dg = some y := by
    obtain ⟨k, ek⟩ := relay_still (fun _ _ => rfl) n _ _ _ (still j hj) e (got j hj)
    obtain ⟨v, ev⟩ := pads_end
    have other := (key j hj).2.1
    generalize List.replicate 32 (1 : Fin 256) = pair at ev other
    rw [show padded _ _ _ _ _ _ _ = _ from ek]
    interval_cases j <;> simp only [Nat.sub_zero, Nat.sub_self, List.getElem!_eq_getElem?_getD] at other <;>
      simp [padded, set, padOf, other, show a.attempts = 1 from rfl, ev]
  have : Nonempty Glaze.Coins := (some' 0 (by decide)).nonempty
  choose! coins hc using some'
  have said j (hj : j < 2) := (got j hj).trans (by rw [hc j hj])
  refine ⟨_, _, engineOf r, G, N, c, request, p, two, n, id, out, coins, _, 1, ep, rfl, rfl, fun y hy => ?_,
    fun j _ => let ⟨B, h1, h2⟩ := box j; ⟨B, h1 c, h2⟩, starts, e, said, ⟨⟨_, fun _ _ => rfl, fun y hy => (ones hy).trans (one_mul _).symm⟩, fun v hv _ => ?_⟩, ?_⟩
  · rcases List.mem_pair.1 hy with rfl | rfl <;> exact ⟨rfl, rfl⟩
  · have val : (N.a.model.layout True G).exact 1 v = 1 := by rcases v with v | v; exacts [rfl, one_mul _]
    have lt : placeOf r v < 16384 * cts r + 16384 * r.pairs.length := by
      replace hv : Inside r v := hv
      rcases v with ⟨k, i⟩ | ⟨k, i⟩ <;> have := i.2 <;> simp only [Inside, placeOf] at hv ⊢ <;> omega
    rw [val, Finset.sum_range_succ, Finset.sum_range_one]
    dsimp only
    rw [share_one, share_one, if_pos hv, if_pos hv, (own 0 (by decide)).1, (own 0 (by decide)).2, (own 1 (by decide)).1, (own 1 (by decide)).2]
    simp only [part, if_true, one_ne_zero, if_false, ← List.replicate_add]
    rw [List.getD_eq_getElem _ _ (by rwa [List.length_replicate]), List.getD_eq_getElem _ _ (by rwa [List.length_replicate]), List.getElem_replicate,
      List.getElem_replicate, add_zero]
  have began j (hj : j < 2) := returned (start j hj x.2.deref) (by rw [deref_val, show bytes x.2.val = _ from task]; exact hz j hj)
  obtain ⟨u, eu, hu⟩ := began 0 (by decide)
  obtain ⟨v, ev, hv⟩ := began 1 (by decide)
  have dst j : ∀ s, ∀ f ∈ (text r j).fields s 2, f.dst ≠ .new := fun s f hf => by
    cases s <;> simp only [text, List.not_mem_nil, List.mem_singleton] at hf; subst hf; nofun
  obtain ⟨y, ey⟩ := leads (m := 2) (S := fun j => pooling cshake calls (text r j) run) (meet 0).2 (fun j _ => even (dst j)) (even (dst 0))
    (fun j _ p st y h => by
      intro u ne
      have := (meet j).1 p st y h
      dsimp only at this
      rwa [if_neg fun ⟨g, e⟩ => ne g e] at this) (fun j hj => ⟨_, _, said j hj⟩) n [u.1, v.1] [u.2, v.2] x.1 _ _ C rfl rfl
    (fun i hi => by have hi : i < 2 := hi; interval_cases i; exacts [hu.1, hv.1]) (fun i hi => by have hi : i < 2 := hi; interval_cases i; exacts [hu.2, hv.2])
    hC ⟨rfl, _, rfl, rfl, congrArg List.length ind, reads (by simp [nonces, Wire.plain])⟩ e
  refine ⟨y, ?_⟩
  simp only [at', two, List.getD_cons_zero, List.getD_cons_succ] at eu ev
  simp only [wholePool, ex, two, List.mapM_cons, List.mapM_nil, eu, ev, bind_tc_ok, pure]
  exact ey⟩
end Refine.GlazeEngine.Witness
