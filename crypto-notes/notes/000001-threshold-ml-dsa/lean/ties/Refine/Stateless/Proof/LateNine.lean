import Refine.Stateless.Proof.LateRelease
/-! # Step 9 -/
noncomputable section
namespace Refine.Stateless.Late
open Aeneas Aeneas.Std Result Aeneas.Std.WP Common Rust _root_.Stateless _root_.Stateless.Sessions Classical
open Refine.Nunatak (sigBytes bitsAt)
open nunatak_stateless Refine.Stateless.Setting

/-! ## The reading of a decision -/

/-- A refusal on (T3), after its kind and attempt. -/
def refusalAt (i : Item) (f : Bytes → Reading) : Bytes → Reading
  | [] => stop .Malformed
  | p :: x => if h : p.val < 5 then entry i [.inl ⟨p, h⟩] .resp x f else stop .Malformed
/-- A release, after its kind and attempt. -/
def releaseAt (i : Item) (f : Bytes → Reading) (x : Bytes) : Reading :=
  if x.length < 5467 then entry i highs .none x fun _ => stop .Malformed
  else entry i highs (.final (fun j => (bitsAt 3 x 3707 j : ZMod 8)) fun j => bitsAt 8 x 4187 j) x fun y => f (y.drop 1760)
section Read
variable {P : Index → Option Index} {last : Index → Prop} {ν a : Index} {l : List Index} {free : Bool} {kind : Fin 256}
  {x b y : Bytes}
theorem read8_empty : read8 P last (ν :: l) free [] = stop .Malformed := by rw [read8]
theorem read8_due (h : free = true ∧ P ν ≠ none) : read8 P last (ν :: l) free (0 :: x) = stop .Claim := by
  rw [read8, if_pos rfl, if_pos h]
theorem read8_short (h : kind ≠ 0) (c : cut 4 x = none) : read8 P last (ν :: l) free (kind :: x) = stop .Malformed := by
  rw [read8, if_neg h, c]
theorem read8_unopened (h : kind ≠ 0) (c : cut 4 x = some (b, y)) (p : P ν = none) :
    read8 P last (ν :: l) free (kind :: x) = stop .Claim := by rw [read8, if_neg h, c, p]
theorem read8_named (h : kind ≠ 0) (c : cut 4 x = some (b, y)) (p : P ν = some a) :
    read8 P last (ν :: l) free (kind :: x) = if number b ≠ a.val then stop .Claim else
      if kind = 1 then refusalAt (ν, a) (read8 P last l free) y else if kind ≠ 2 ∨ free = false then stop .Claim
      else releaseAt (ν, a) (read8 P last l false) y := by
  rw [read8, if_neg h, c, p]; cases y <;> rfl
end Read
theorem u32_cases (x : Slice U8) (a : Usize) (ha : a.val ≤ x.val.length) :
    (cut 4 (rest x a) = none ∧ link.read_u32 x a = ok (.Err .Malformed, a)) ∨ ∃ v a1 b,
      link.read_u32 x a = ok (.Ok v, a1) ∧ cut 4 (rest x a) = some (b, rest x a1) ∧ v.val = number b ∧ a1.val ≤ x.val.length := by
  obtain ⟨⟨y, a1⟩, e, h⟩ := spec_imp_exists (read_u32_spec x a)
  have lr : (rest x a).length = x.val.length - a.val := by simp [rest]
  split_ifs at h with c
  · obtain ⟨v, rfl, hv, h⟩ := h
    exact .inr ⟨v, a1, _, e, by rw [cut, if_pos (by omega), rest, rest, List.drop_drop, h], hv, by omega⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact .inl ⟨by rw [cut, if_neg (by omega)], e⟩
/-- The signature of a release, and the facts of refusals. -/
def sigOf (L : Setting) (e : Entry) : Option Bytes :=
  match e.test with | .final u m => some (sigBytes (L.sigAt e.i e.claim u m)) | _ => none
def highFacts (es : List Entry) : List Told := (es.filter fun e => e.test matches .resp).map fun e => .high e.i.1
theorem highFacts_append (a b : List Entry) : highFacts (a ++ b) = highFacts a ++ highFacts b := by
  simp only [highFacts, List.filter_append, List.map_append]
theorem bitsAt_drop (b : ℕ) (x : Bytes) (a c j : ℕ) : bitsAt b (x.drop a) c j = bitsAt b x (a + c) j := by
  rw [bitsAt, bitsAt, List.drop_drop]

variable [nunatak_stateless.Ext] {s : Listing} {L : Setting} {k : keys.Keys} {r r' : party.Run} {i : Usize} {it : Item}
  {R : Reading} {pre : List Entry} {op : List Item} {t : List Told}

theorem check_refusal_spec (K : Keyed s L k) (h : Ready s L op t r) (hi : L.items[i.val]? = some it) (x : Slice U8) (a : Usize)
    {f : Bytes → Reading} (S : Splits L R pre (refusalAt it f (rest x a))) (ht : t.length < 2 ^ 20) :
    party.Run.check_refusal r k i x a ⦃ z => Rest r z.2.1 ∧ z.2.1.signature = r.signature ∧ match z.1 with
      | .Ok _ => z.2.2.val ≤ x.val.length ∧ ∃ cl, Splits L R (pre ++ [⟨it, cl, .resp⟩]) (f (rest x z.2.2)) ∧
        Ready s L op (t ++ [.high it.1]) z.2.1
      | .Err e => L.refusal R = some e ⦄ := by
  have F := h.fixed
  have big := usize_big
  have lr := h.report.length_eq
  obtain ⟨y, ey, hy⟩ := forall₂_at h.attempts hi
  unfold party.Run.check_refusal
  simp only [vec_wipe, array_wipe, bind_ok_id]
  rcases byte_cases x a with ⟨e0, e⟩ | ⟨b, a0, e, e0, l0⟩
  · simp only [e, bind_tc_ok, Std.uncurry_apply_pair, halt, back]
    exact (spec_ok _).2 ⟨rfl, rfl, (e0 ▸ S).stop⟩
  rw [e0, refusalAt] at S
  simp only [e, bind_tc_ok, Std.uncurry_apply_pair, go]
  refine spec_bind (lift_eq _) ?_
  rintro p ep
  have ep : p.val = (Rust.byte b).val := by rw [ep, byte_val]; scalar_tac
  split
  · rw [dif_neg (by scalar_tac)] at S
    exact (spec_ok _).2 ⟨rfl, rfl, S.stop⟩
  have c : (Rust.byte b).val < 5 := by scalar_tac
  rw [dif_pos c] at S
  rcases claim_cases K F hi x a0 256#usize (ps := [.inl ⟨_, c⟩]) rfl (by simp) (by simp) l0 with
    ⟨hc, ⟨a1, e1⟩ | ⟨v, a1, a2, e1, e2⟩⟩ | ⟨cl, v, τ, a1, a2, hc, -, la, e1, e2, hv, hτ⟩
  · simp only [e1, bind_tc_ok, Std.uncurry_apply_pair, halt, back]
    exact (spec_ok _).2 ⟨rfl, rfl, (entry_none hc ▸ S).stop⟩
  · simp only [e1, e2, bind_tc_ok, Std.uncurry_apply_pair, go, halt, back]
    exact (spec_ok _).2 ⟨rfl, rfl, (entry_none hc ▸ S).stop⟩
  rw [entry_some hc] at S
  have ps := (readClaim_some hc).1
  simp only [e1, e2, bind_tc_ok, Std.uncurry_apply_pair, go]
  refine spec_bind (one_slice p (r := .inl ⟨_, c⟩) ep) fun u hu => ?_
  rw [hτ u .resp hu]
  split
  swap
  · simp only [bind_tc_ok, halt, back]
    exact (spec_ok _).2 ⟨rfl, rfl, S.fail (bad_tag ‹_›)⟩
  have test := bad_test ‹_› (by simp)
  simp only [bind_tc_ok, go, get_eq ey]
  refine spec_bind (nonce_side_spec K F hi) ?_
  rintro ⟨own, -⟩ ⟨h1, -⟩
  refine spec_bind (high_poly _ _ (by simpa using h1) ⟨_, c⟩ ep) fun w hw => ?_
  refine spec_bind (party_plus_spec _ _ (by simpa using one_words.1 (by simpa using hv)) (by simpa using hw)) fun f hf => ?_
  refine spec_bind (t3_fails_spec _ (by simpa using hf)) fun d hd => ?_
  have claim : (∃ p ∈ cl.ps, ∃ k, ¬ InResponseWindow (L.seen it cl p k)) ↔ d = true := by
    rw [hd, ps]
    simp only [List.mem_toFinset, List.mem_singleton, exists_eq_left, Setting.seen, Pi.add_apply]
    exact exists_congr fun k => by rw [add_comm (cl.val _ k)]; rfl
  split
  · step as ⟨rp, er⟩
    obtain ⟨g1, -, g3⟩ := Ready.report' (r' := { r with report := rp }) (t' := t ++ [.high it.1]) h rfl
      (er ▸ List.rel_append h.report (by simp [IsTold, hy.1]))
    exact ⟨g1, la, cl, S.next (test.trans (if_pos (claim.2 ‹_›))), g3⟩
  · exact (spec_ok _).2 ⟨rfl, rfl, S.fail (test.trans (if_neg (mt claim.1 ‹_›)))⟩

theorem take_release_spec (K : Keyed s L k) (h : Ready s L op t r) (hi : L.items[i.val]? = some it) (x : Slice U8) (a : Usize)
    {f : Bytes → Reading} (S : Splits L R pre (releaseAt it f (rest x a))) (ha : a.val ≤ x.val.length) :
    party.Run.take_release r k i x a ⦃ z => Rest r z.2.1 ∧ match z.1 with
      | .Ok _ => z.2.2.val ≤ x.val.length ∧ ∃ e, highFacts [e] = [] ∧ Splits L R (pre ++ [e]) (f (rest x z.2.2)) ∧
        Ready s L op t z.2.1 ∧ z.2.1.signature.map (bytes ·.val) = sigOf L e
      | .Err e => L.refusal R = some e ⦄ := by
  have F := h.fixed
  have nl := nonce_len
  have lr : (rest x a).length = x.val.length - a.val := by simp [rest]
  obtain ⟨test, g, T, hg⟩ : ∃ test g, Splits L R pre (entry it highs test (rest x a) g) ∧
      ((rest x a).length < 5467 ∧ test = .none ∧ g = (fun _ => stop .Malformed) ∨ 5467 ≤ (rest x a).length ∧
        test = .final (fun j => (bitsAt 3 (rest x a) 3707 j : ZMod 8)) (fun j => bitsAt 8 (rest x a) 4187 j) ∧
        g = fun y => f (y.drop 1760)) := by
    unfold releaseAt at S
    split at S
    exacts [⟨_, _, S, .inl ⟨‹_›, rfl, rfl⟩⟩, ⟨_, _, S, .inr ⟨by omega, rfl, rfl⟩⟩]
  unfold party.Run.take_release
  rcases claim_cases K F hi x a params.NONCE_LEN (ps := highs) (by rw [nl, highs_length]) highs_nodup
    (by rw [highs_length]; omega) ha with ⟨hc, ⟨a1, e1⟩ | ⟨v, a1, a2, e1, e2⟩⟩ | ⟨cl, v, τ, a1, a2, hc, ea, la, e1, e2, hv, hτ⟩
  · simp only [e1, bind_tc_ok, Std.uncurry_apply_pair, halt, back]
    exact (spec_ok _).2 ⟨rfl, (entry_none hc ▸ T).stop⟩
  · simp only [e1, e2, bind_tc_ok, Std.uncurry_apply_pair, go, halt, back]
    exact (spec_ok _).2 ⟨rfl, (entry_none hc ▸ T).stop⟩
  rw [entry_some hc] at T
  rw [highs_length] at ea
  simp only [e1, e2, bind_tc_ok, Std.uncurry_apply_pair, go]
  refine spec_bind highs_slice fun w hw => ?_
  rw [hτ w test hw]
  split
  swap
  · simp only [bind_tc_ok, halt, back]
    exact (spec_ok _).2 ⟨rfl, T.fail (bad_tag ‹_›)⟩
  rename_i H
  have short (c : x.val.length < a2.val + 1760) : L.refusal R = some .Malformed := by
    obtain ⟨-, rfl, rfl⟩ := hg.resolve_right fun d => by have := d.1; omega
    exact (T.next (rest := stop .Malformed) (bad_none H)).stop
  obtain ⟨⟨y3, a3⟩, e3, h3⟩ := spec_imp_exists (unpack_spec x a2 params.NONCE_LEN 3#u32 (by simp) (by simp [nl]) (by simp [nl]))
  rw [show params.NONCE_LEN.val * (3#u32).val / 8 = 480 by rw [nl]; rfl] at h3
  split_ifs at h3
  swap
  · simp only [e3, h3.1, bind_tc_ok, Std.uncurry_apply_pair, go, halt, back]
    exact (spec_ok _).2 ⟨rfl, short (by omega)⟩
  obtain ⟨u, rfl, hu, ea3⟩ := h3
  obtain ⟨⟨y4, a4⟩, e4, h4⟩ := spec_imp_exists (unpack_spec x a3 params.NONCE_LEN 8#u32 (by simp) (by simp) (by simp [nl]))
  rw [show params.NONCE_LEN.val * (8#u32).val / 8 = 1280 by rw [nl]; rfl] at h4
  split_ifs at h4
  swap
  · simp only [e3, e4, h4.1, bind_tc_ok, Std.uncurry_apply_pair, go, halt, back]
    exact (spec_ok _).2 ⟨rfl, short (by omega)⟩
  obtain ⟨m, rfl, hm, ea4⟩ := h4
  obtain ⟨-, rfl, rfl⟩ := hg.resolve_left fun d => by have := d.1; omega
  simp only [e3, e4, bind_tc_ok, Std.uncurry_apply_pair, go]
  refine spec_bind (assemble_spec K F hi v.deref u.deref m.deref (cl := cl)
    (x := fun j => (bitsAt 3 (rest x a) 3707 j : ZMod 8)) (f := fun j => bitsAt 8 (rest x a) 4187 j)
    (by rw [Rust.deref_val]; exact high_words.1 (by rw [Rust.deref_val]; exact hv)) ?_ ?_) ?_
  · rw [Rust.deref_val, Rust.Below, hu, List.ofFn_congr (show _ = 5 * 256 from nl)]
    refine congrArg _ (funext fun j => ?_)
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (show _ < 8 from Nunatak.bitsAt_lt 3 _ _ _), rest, bitsAt_drop, ea]; rfl
  · rw [Rust.deref_val, hm, List.ofFn_congr (show _ = 5 * 256 from nl)]
    refine congrArg _ (funext fun j => ?_)
    rw [rest, bitsAt_drop, ea3, ea]; rfl
  rintro (σ | e) hσ
  · simp only [go, bind_tc_ok]
    have F' := F.rest (r' := { r with signature := some σ }) rfl
    have T' := T.next (rest := f ((rest x a2).drop 1760)) ((if_pos H).trans hσ.1)
    rw [show (rest x a2).drop 1760 = rest x a4 by rw [rest, rest, List.drop_drop, ea4, ea3]] at T'
    exact (spec_ok _).2 ⟨rfl, by dsimp only; omega, _, rfl, T', ⟨F'.begun, F'.attempts, h.passes, h.report⟩, congrArg some hσ.2⟩
  · simp only [halt, back, bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, T.fail ((if_pos H).trans hσ)⟩

theorem nine_nonce_spec (K : Keyed s L k) (h : Ready s L op t r) (sub : ∀ i ∈ op, i ∈ L.items) {n : Usize} {ν : Index}
    (hν : L.nonces[n.val]? = some ν) (high : (ν, 1023) ∈ L.items → op.find? (·.1 = ν) = none → .high ν ∈ t) (x : Slice U8)
    (a : Usize) (free : Bool) (l : List Index) (ht : t.length < 2 ^ 20) (hs : free = true → r.signature = none)
    (S : Splits L R pre (read8 (fun ν => (op.find? (·.1 = ν)).map (·.2)) (fun ν => (ν, 1023) ∈ L.items) (ν :: l) free (rest x a))) :
    party.Run.nine_nonce r k n x a free ⦃ z => Rest r z.2.1 ∧ match z.1 with
      | .Ok _ => z.2.2.1.val ≤ x.val.length ∧ ∃ new, Splits L R (pre ++ new)
          (read8 (fun ν => (op.find? (·.1 = ν)).map (·.2)) (fun ν => (ν, 1023) ∈ L.items) l z.2.2.2 (rest x z.2.2.1)) ∧
        Ready s L op (t ++ highFacts new) z.2.1 ∧ (highFacts new).length ≤ 1 ∧ (z.2.2.2 = true → z.2.1.signature = none) ∧
        z.2.1.signature.map (bytes ·.val) = (r.signature.map (bytes ·.val)).or (new.findSome? (sigOf L))
      | .Err e => L.refusal R = some e ⦄ := by
  obtain ⟨p, ep, hp⟩ := passes_at h hν
  have none : p = none ↔ op.find? (·.1 = ν) = none := by cases p <;> cases c : op.find? (·.1 = ν) <;> simp_all
  unfold party.Run.nine_nonce
  rcases byte_cases x a with ⟨e0, e⟩ | ⟨b, a0, e, e0, l0⟩
  · simp only [e, bind_tc_ok, Std.uncurry_apply_pair, halt, back]
    exact (spec_ok _).2 ⟨rfl, (read8_empty ▸ e0 ▸ S).stop⟩
  rw [e0] at S
  simp only [e, bind_tc_ok, Std.uncurry_apply_pair, go]
  split
  · rw [‹b = _›, byte0] at S
    obtain ⟨d, ed, hd⟩ := spec_imp_exists (failed_all_spec K h hν high)
    have go_on (c : ¬ (free = true ∧ p ≠ .none)) (free' : Bool) (e : free' = (free && d)) :
        a0.val ≤ x.val.length ∧ ∃ new, Splits L R (pre ++ new)
          (read8 (fun ν => (op.find? (·.1 = ν)).map (·.2)) (fun ν => (ν, 1023) ∈ L.items) l free' (rest x a0)) ∧
        Ready s L op (t ++ highFacts new) r ∧ (highFacts new).length ≤ 1 ∧ (free' = true → r.signature = .none) ∧
        r.signature.map (bytes ·.val) = (r.signature.map (bytes ·.val)).or (new.findSome? (sigOf L)) := by
      have dec (D : Decidable ((ν, 1023) ∈ L.items ∧ (op.find? (·.1 = ν)).map (·.2) = .none)) : @decide _ D = d :=
        Bool.eq_iff_iff.2 (by rw [decide_eq_true_iff, hd, Option.map_eq_none_iff])
      rw [read8_zero (by rwa [ne_eq, Option.map_eq_none_iff, ← none]), dec, ← e] at S
      exact ⟨l0, [], by simpa using S, by simpa [highFacts] using h, by simp [highFacts], fun c => hs (by simp_all), by simp⟩
    cases free
    · simp only [ed, bind_tc_ok, Bool.false_eq_true, if_false, ite_self]
      exact (spec_ok _).2 ⟨rfl, go_on (by simp) _ rfl⟩
    simp only [get_eq ep, ed, bind_tc_ok, if_true]
    rcases p with _ | p
    · cases d <;> exact (spec_ok _).2 ⟨rfl, go_on (by simp) _ rfl⟩
    · rw [read8_due ⟨rfl, by rw [ne_eq, Option.map_eq_none_iff, ← none]; nofun⟩] at S
      rw [if_pos (show core.option.Option.is_some (some p) = true from rfl),
        if_pos (show core.option.Option.is_none r.signature = true by rw [hs rfl]; rfl)]
      exact (spec_ok _).2 ⟨rfl, S.stop⟩
  have b0 : Rust.byte b ≠ 0 := byte0 ▸ mt byte_eq.1 ‹_›
  rcases u32_cases x a0 l0 with ⟨c, e1⟩ | ⟨v, a1, w, e1, c, hv, l1⟩
  · simp only [e1, bind_tc_ok, Std.uncurry_apply_pair, halt, back]
    exact (spec_ok _).2 ⟨rfl, (read8_short b0 c ▸ S).stop⟩
  unfold party.Run.passing
  simp only [e1, bind_tc_ok, Std.uncurry_apply_pair, go, get_eq ep]
  rcases p with _ | j
  · simp only [halt, back, bind_tc_ok]
    rw [read8_unopened b0 c (by rw [none.1 rfl]; rfl)] at S
    exact (spec_ok _).2 ⟨rfl, S.stop⟩
  obtain ⟨it, ei, ej⟩ := Option.map_eq_some_iff.1 hp.symm
  have hi : L.items[j.val]? = some it := by
    rw [← show L.items.idxOf it = j.val from ej]; exact List.getElem?_idxOf (sub _ (List.mem_of_find?_eq_some ei))
  obtain rfl : it.1 = ν := by simpa using List.find?_some ei
  obtain ⟨y, ey, hy⟩ := forall₂_at h.attempts hi
  rw [read8_named b0 c (a := it.2) (by rw [ei]; rfl)] at S
  simp only [get_eq ey, bind_tc_ok]
  by_cases d : y.a = v
  swap
  · rw [if_pos fun f => d (UScalar.eq_of_val_eq (by rw [hy.2.1, hv, f]))] at S
    simp only [if_neg d, halt, back, bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, S.stop⟩
  rw [if_neg (not_not.2 (by rw [← hv, ← d, hy.2.1]))] at S
  simp only [if_pos d, go, bind_tc_ok]
  split
  · rw [if_pos (‹b = _› ▸ byte1)] at S
    refine spec_bind (check_refusal_spec K h hi x a1 S ht) ?_
    rintro ⟨_ | e', r', a'⟩ ⟨h1, h2, h3⟩
    · obtain ⟨la, cl, T, g⟩ := h3
      exact (spec_ok _).2 ⟨h1, la, _, T, g, le_rfl, fun c => h2.trans (hs c), by rw [h2]; exact Option.or_none.symm⟩
    · exact (spec_ok _).2 ⟨h1, h3⟩
  rw [if_neg (byte1 ▸ mt byte_eq.1 ‹_›)] at S
  split
  · rw [if_pos (.inl (byte2 ▸ mt byte_eq.1 (bne_iff_ne.1 ‹_›)))] at S
    exact (spec_ok _).2 ⟨rfl, S.stop⟩
  cases free
  · rw [if_pos (.inr rfl)] at S
    exact (spec_ok _).2 ⟨rfl, S.stop⟩
  rw [if_neg (not_or.2 ⟨not_not.2 (not_ne_iff.1 (mt bne_iff_ne.2 ‹_›) ▸ byte2), nofun⟩)] at S
  rw [if_pos rfl, if_neg (by rw [hs rfl]; nofun)]
  refine spec_bind (take_release_spec K h hi x a1 S l1) ?_
  rintro ⟨_ | e', r', a'⟩ ⟨h1, h3⟩
  · obtain ⟨la, e, ef, T, g, eg⟩ := h3
    simp only [Std.uncurry_apply_pair, go, bind_tc_ok]
    exact (spec_ok _).2 ⟨h1, la, [e], T, by rwa [ef, List.append_nil], by simp [ef], nofun, by rw [eg, hs rfl]; simp⟩
  · simp only [Std.uncurry_apply_pair, halt, back, bind_tc_ok]
    exact (spec_ok _).2 ⟨h1, h3⟩

theorem nine_spec (K : Keyed s L k) {x6 : Bytes} {z} (h7 : L.step7 x6 = .ok z) (h : Ready s L z.2.2 z.2.1 r)
    (hs : r.signature = none) (x : Slice U8) : party.Run.step_nine r k x ⦃ y r' => Rest r r' ∧
      Gives y (L.step9 z.2.2 (bytes x.val)) fun _ u => Ready s L z.2.2 (z.2.1 ++ u.1) r' ∧
        r'.signature.map (bytes ·.val) = u.2 ⦄ := by
  obtain ⟨c, c', -, ln, -⟩ := K.count h.fixed
  obtain ⟨sub, high, lt⟩ : (∀ i ∈ z.2.2, i ∈ L.items) ∧
      (∀ ν, (ν, 1023) ∈ L.items → z.2.2.find? (·.1 = ν) = none → .high ν ∈ z.2.1) ∧ z.2.1.length ≤ 128 := by
    unfold Setting.step7 at h7
    dsimp only at h7
    cases e : L.refusal (read6 L.items x6) with
    | some a => rw [e] at h7; cases h7
    | none =>
      rw [e] at h7
      obtain rfl := Except.ok.inj h7
      have items := read6_items _ _ e
      obtain ⟨f1, -, f3, f4⟩ := answer7_facts (L := L) (read6 L.items x6).1 []
      refine ⟨fun i hi => items ▸ (f1 i hi).resolve_left (by simp), fun ν m d => ?_, by
        have := congrArg List.length items; rw [List.length_map] at this; omega⟩
      obtain ⟨e, he, ei⟩ := List.mem_map.1 (items ▸ m)
      refine f3 e he (fun b => ?_) _ (by simp [ei, failed])
      obtain ⟨j, hj, ej⟩ := List.mem_map.1 b
      exact List.find?_eq_none.1 d j hj (by simp [ej, ei])
  unfold party.Run.step_nine Setting.step9
  generalize eR : read9 L.items z.2.2 (bytes x.val) = R
  step
  let I (n : ℕ) (r1 : party.Run) (a : Usize) (free ok1 : Bool) (why : Abort) : Prop := Rest r r1 ∧
    if ok1 then a.val ≤ x.val.length ∧ ∃ pre, Splits L R pre (read8 (fun ν => (z.2.2.find? (·.1 = ν)).map (·.2))
      (fun ν => (ν, 1023) ∈ L.items) (L.nonces.drop n) free (rest x a)) ∧ Ready s L z.2.2 (z.2.1 ++ highFacts pre) r1 ∧
      (highFacts pre).length ≤ n ∧ (free = true → r1.signature = none) ∧
      r1.signature.map (bytes ·.val) = pre.findSome? (sigOf L)
    else L.refusal R = some why
  refine spec_bind (Pₘ := fun u => ∃ free, I L.nonces.length u.1 u.2.1 free u.2.2.1 u.2.2.2) ?_ ?_
  · unfold party.Run.step_nine_loop
    refine index_loop _ (fun n (u : party.Run × Usize × Bool × Bool × Abort) => I n u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2)
      _ _ _ _ (by simp) ⟨rfl, by simp, [], eR ▸ Splits.start, by simpa [highFacts] using h, by simp [highFacts], fun _ => hs,
        by rw [hs]; rfl⟩ ?_ ?_
    · rintro n it1 it2 ⟨r1, a, free, ok1, why⟩ hn e ⟨h1, hI⟩
      have hn : n.val < L.nonces.length := by simpa [ln] using hn
      simp only [party.Run.step_nine_loop.body, vec_wipe, e, bind_tc_ok, Std.uncurry_apply_pair]
      cases ok1
      · exact (spec_ok _).2 ⟨_, rfl, h1, hI⟩
      obtain ⟨-, pre, S, h3, lp, hf, eq⟩ := hI
      rw [List.drop_eq_getElem_cons hn] at S
      rw [if_pos rfl]
      refine spec_bind (nine_nonce_spec K h3 sub (List.getElem?_eq_getElem hn)
        (fun m d => List.mem_append_left _ (high _ m d)) x a free _ (by rw [List.length_append]; omega) hf S) ?_
      rintro ⟨_ | e', r2, a', free'⟩ ⟨g1, hz⟩
      · obtain ⟨la, new, S', g3, l', hf', eq'⟩ := hz
        refine (spec_ok _).2 ⟨_, rfl, rest_trans h1 g1, la, _, S', by rwa [highFacts_append, ← List.append_assoc],
          by rw [highFacts_append, List.length_append]; omega, hf', ?_⟩
        rw [List.findSome?_append, ← eq]; exact eq'
      · exact (spec_ok _).2 ⟨_, rfl, rest_trans h1 g1, hz⟩
    · rintro it1 it2 ⟨r1, a, free, ok1, why⟩ e hI
      simp only [party.Run.step_nine_loop.body, vec_wipe, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, free, by simpa [ln] using hI⟩
  rintro ⟨r1, a, ok1, why⟩ ⟨free, h1, hI⟩
  cases ok1
  · refine pair_ok ⟨h1, ?_⟩
    rw [show L.refusal R = some why from hI]; rfl
  obtain ⟨ha, pre, S, h3, -, -, eq⟩ := hI
  rw [List.drop_length, read8] at S
  obtain ⟨e1, e2⟩ := S.close
  simp only [Std.uncurry_apply_pair, if_true]
  split
  · refine pair_ok ⟨h1, ?_⟩
    rw [e2, if_neg (mt (rest_nil ha).1 (bne_iff_ne.1 ‹_›))]; rfl
  refine pair_ok ⟨h1, ?_⟩
  rw [e2, if_pos ((rest_nil ha).2 (not_ne_iff.1 (mt bne_iff_ne.2 ‹_›))), e1]
  exact ⟨h3, eq⟩

end Refine.Stateless.Late
