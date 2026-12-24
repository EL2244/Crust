import Refine.AllLive.Proof.Party.Response
import Refine.AllLive.Proof.Party.Wanted
import Refine.AllLive.Proof.Party.Reveal
/-! # Signer::respond: one masked response for each wanted attempt -/
noncomputable section
namespace AllLive.Tie
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar all_live
open Common hiding fixed
open AllLive (Row Record Parcel Share Use Point Signer Committed Session Flagged load commit reveal flag respond
  deal encapsulate H rows)
open Rime (B Key)
open Refine.Mldsa (Poly SignedPoly Red AllUnder AllRed IsMatrix IsPublicOn)
open Refine.Mldsa (Written)
theorem packed_fqs {w n : ℕ} {v : List Poly} (h : AllRed v n) : packed w n (word v) = bitPack w fun i => (fqs n v i).val :=
  congrArg (bitPack w) (funext fun i => (ZMod.val_natCast_of_lt (word_lt h i.isLt)).symm)
variable [X : all_live.Ext] {φ : Fns} {O : Oracles}

/-- The response of the model to attempt k, if it has a pick. -/
def answerAt (O : Oracles) {r : Row} (a : Signer r) (f : Flagged r) (k : Fin r.K) : Option (Vec 5 Fq) := (f.picks k).map fun p =>
  modq ((f.y k).1 + scale p.c a.x.1) + ∑ j, signedMask O a f.lb k.val j
def answerBytes (O : Oracles) {r : Row} (a : Signer r) (f : Flagged r) (k : Fin r.K) : Bytes :=
  (answerAt O a f k).elim [] fun v => bitPack 23 fun i => (v i).val
omit X in
theorem run_respond {r : Row} (a : Signer r) (f : Flagged r) {S : Finset (Fin r.K)} (h : AllLive.Wanted f.bits S) :
    run (κ := φ) O (respond a f S) = some fun k => if k ∈ S then answerAt O a f k else none := by
  unfold respond
  rw [if_pos h]
  simp only [value_map, value_each]
  refine congrArg some (funext fun k => ?_)
  unfold answerAt
  cases f.picks k with
  | none => simp only [Option.map_none, ite_self]; rfl
  | some p =>
    by_cases c : k ∈ S
    · simp only [if_pos c, value_map, Option.map_some]; rw [← run_masks (φ := φ)]; rfl
    · simp only [if_neg c, value_pure]
omit X in
theorem responses_listOf {r : Row} (a : Signer r) (f : Flagged r) (S : Finset (Fin r.K)) :
    responsesBytes (fun k => if k ∈ S then answerAt O a f k else none) = (listOf S).flatMap (answerBytes O a f) := by
  unfold responsesBytes listOf
  generalize List.finRange r.K = l
  induction l with
  | nil => rfl
  | cons k l ih =>
    rw [List.flatMap_cons, ih, List.filter_cons]
    by_cases c : k ∈ S <;> simp [c, answerBytes]

variable (hX : Computes φ O)
include hX
theorem respond_claim : ∀ r ∈ rows, ∀ x a v a' f, (links φ O r).signer x a → (links φ O r).flagged v a' f →
    ∀ req : Slice U8, party.Signer.respond x v req ⦃ res =>
    if Foreign a' a then Refuses res .refused else
    ((∀ S : Finset (Fin r.K), ¬ IsWant (bytes req.val) S) → Refuses res .malformed) ∧
    ∀ S, IsWant (bytes req.val) S → if ¬ ∀ k ∈ S, f.bits k then Refuses res .refused else
      ∃ z, run (κ := φ) O (respond a f S) = some z ∧ Gives res fun out => bytes out.val = responsesBytes z ⦄ := by
  intro r hr x a v a' f hx hv req
  have hx : IsSigner φ O x a := hx
  have hv : IsFlagged v a' f := hv
  by_cases c : Foreign a' a
  · simp only [if_pos c]
    exact ((foreign_claim (φ := φ) (O := O) r hr r hr x a hx).2.2 v a' f hv (foreign_iff.2 c) req)
  simp only [if_neg c]
  have ⟨_, k805⟩ := (tame hr).K
  have big := usize_big
  have eK := hx.row.attempts
  unfold party.Signer.respond party.Signer.respond_body party.Signer.respond_body_loop party.accepted party.accepted_loop
  refine spec_bind (owns_spec hx hv.owner) fun y hy => ?_
  rw [hy, if_neg (foreign_iff.not.2 c)]
  simp only [try_ok, bind_tc_ok]
  refine spec_bind (wanted_spec req _) fun o ho => ?_
  rw [eK] at ho
  cases o with
  | none => exact (spec_ok _).2 ⟨fun _ => ⟨_, rfl, rfl⟩, fun S hS => absurd (isWant_numbers (by omega) hS).1 ho⟩
  | some list =>
  obtain ⟨S, hS⟩ := isWant_of ho.1
  have same {S'} (h : IsWant (r := r) (bytes req.val) S') : S' = S := by
    have e := (isWant_numbers (by omega) h).2.symm.trans (isWant_numbers (by omega) hS).2
    rw [← toFinset_listOf S', List.map_injective_iff.2 Fin.val_injective e, toFinset_listOf]
  have el : nats list.val = (listOf S).map (·.val) := by
    rw [ho.2, ← (isWant_numbers (by omega) hS).2, bytes_length]
  have ll : list.val.length = (listOf S).length := by simpa using congrArg List.length el
  have two : (listOf S).length ≤ 2 := (listOf_length S).trans_le hS.2.1
  have at' (m : ℕ) (hm : m < (listOf S).length) : (list.val[m]!).val = ((listOf S)[m]).val := by
    have := congrArg (·[m]?) el
    simp only [nats, List.getElem?_map, List.getElem?_eq_getElem hm, List.getElem?_eq_getElem (ll ▸ hm), Option.map_some,
      Option.some.injEq] at this
    rw [getElem!_pos list.val m (ll ▸ hm), this]
  refine spec_bind (all_loop _ (fun m => ∀ hm : m < (listOf S).length, f.bits (listOf S)[m] = true) _ _ _ (by simp) ?_ ?_) fun all hall => ?_
  · intro m it it' s _ hm e
    have hm : m.val < (listOf S).length := by simpa [ll] using hm
    unfold party.accepted_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (slice_index list.deref m (by rw [deref_val]; omega)) fun k hk => ?_
    have ek : k.val = ((listOf S)[m.val]).val := by rw [hk, deref_val, at' _ hm]
    refine spec_bind (slice_index _ k (by rw [deref_val, hv.bits.1, ek]; exact Fin.isLt _)) fun b hb => ?_
    rw [deref_val] at hb
    have eb := hv.bits.2 (listOf S)[m.val]
    rw [← ek, ← hb] at eb
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [Bool.and_eq_true, decide_eq_true_eq, forall_prop_of_true hm]
    refine and_congr_right fun _ => ?_
    generalize f.bits _ = t at eb
    cases t
    · exact ⟨fun h => (by rw [h] at eb; cases eb), fun h => by cases h⟩
    · exact ⟨fun _ => rfl, fun _ => UScalar.eq_of_val_eq eb⟩
  · intro it it' s e
    simp [party.accepted_loop.body, e]
  have hall : all = true ↔ ∀ k ∈ S, f.bits k = true := by
    rw [hall, eq_self, true_and]
    refine ⟨fun h k hk => ?_, fun h m _ _ hm => h _ (mem_listOf.1 (List.getElem_mem hm))⟩
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem (mem_listOf.2 hk)
    exact h m (Nat.zero_le _) (by simpa [ll] using hm) hm
  split
  swap
  · rename_i no
    refine (spec_ok _).2 ⟨fun h => absurd hS (h S), fun S' h' => ?_⟩
    rw [same h', if_pos (fun h => no (hall.2 h))]; exact ⟨_, rfl, rfl⟩
  rename_i yes
  have yes := hall.1 yes
  step as ⟨len, hlen⟩
  refine spec_bind (Usize.mul_spec (by rw [hlen, vec_len_val]; omega)) fun n hn => ?_
  rw [hlen, vec_len_val, ll] at hn
  step as ⟨out, hout⟩
  have lo : out.val.length = 3680 * (listOf S).length := by rw [hout]; simp [hn]
  refine spec_bind (index_loop _ (fun m (s : alloc.vec.Vec U8) => s.val.length = out.val.length ∧
    (bytes s.val).take (3680 * m) = ((listOf S).take m).flatMap (answerBytes O a f))
    (fun s : alloc.vec.Vec U8 => bytes s.val = (listOf S).flatMap (answerBytes O a f)) _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_) fun z hz => ?_
  · rintro m it it' s hm e ⟨ls, done⟩
    have hm : m.val < (listOf S).length := by simpa [ll] using hm
    unfold party.Signer.respond_body_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, Std.lift, alloc.vec.Vec.deref_mut]
    generalize ht : (listOf S)[m.val] = t
    have tS : t ∈ S := mem_listOf.1 (ht ▸ List.getElem_mem hm)
    have idx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) list m ⦃ k => k.val = t.val ⦄ :=
      spec_mono (vec_index list m (by omega)) fun k hk => by rw [hk, at' _ hm, ht]
    obtain ⟨o, ho1, ho2⟩ := hv.picks.2 t
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 (hv.picked t (yes t tS))
    obtain ⟨⟨u, hu1, hu2⟩, small, -⟩ := hv.nonces.2 t
    rw [hp] at ho2
    cases ho2
    rename_i w keeps
    refine spec_bind idx fun k hk => spec_bind (vec_index v.picks k (by rw [hk]; exact t.isLt.trans_eq hv.picks.1.symm)) fun o ho => ?_
    rw [ho, hk, List.getElem!_eq_getElem?_getD, ho1, Option.getD_some]
    refine spec_bind idx fun k1 hk1 => spec_bind idx fun k2 hk2 => ?_
    step as ⟨u', hu'⟩
    · rw [hk2]; exact t.isLt.trans_eq hv.nonces.1.symm
    have eu : u' = u := by
      rw [hu']; simp only [hk2]; exact (List.getElem?_eq_some_iff.1 hu1).2
    refine spec_bind (response_spec' hX hr hx v.label k1 (hk1 ▸ t.isLt) w.c keeps.1 (keeps.2.1 ▸ keeps.2.2) u' (eu ▸ hu2) small)
      fun z ⟨z1, z2, z3⟩ => ?_
    step as ⟨len', hlen'⟩
    refine spec_bind (Usize.mul_spec (by rw [hlen']; omega)) fun off hoff => ?_
    rw [hlen'] at hoff
    refine spec_bind (put_spec z.deref 23#u32 _ off (by decide) (by decide)
      (by rw [deref_val, z1]; exact ⟨z2.1, fun l hl j hj => (z2.2 l hl j hj).trans (by decide)⟩)
      (by rw [deref_val, z1, hoff]; show _ + 32 * 23 * 5 ≤ s.val.length; omega)) fun s' hs' => ?_
    have ea : packed 23 5 (word z.val) = answerBytes O a f t := by
      rw [answerBytes, answerAt, hp, Option.map_some, Option.elim_some, ← keeps.2.1, ← hv.label, ← hk1, ← z3]
      exact packed_fqs z2
    have pl : (answerBytes O a f t).length = 3680 := by rw [← ea, packed_length]
    obtain ⟨w1, -⟩ := hs'
    rw [deref_val, z1, show (23#u32 : U32).val = 23 from rfl, ea, hoff, pl] at w1
    have w1 : bytes s'.val = (bytes s.val).take (3680 * m.val) ++ answerBytes O a f t ++ (bytes s.val).drop (3680 * m.val + 3680) := w1
    have l1 : ((bytes s.val).take (3680 * m.val) ++ answerBytes O a f t).length = 3680 * (m.val + 1) := by
      rw [List.length_append, pl, List.length_take, bytes_length]; omega
    refine (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · show s'.val.length = _
      rw [← bytes_length, w1, List.length_append, l1, List.length_drop, bytes_length]; omega
    · show (bytes s'.val).take _ = _
      rw [w1, List.take_left' l1, done, List.take_succ_eq_append_getElem hm, List.flatMap_append, ht]; simp
  · rintro it it' s e ⟨ls, done⟩
    unfold party.Signer.respond_body_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    rw [vec_len_val, ll, List.take_length, List.take_of_length_le (by rw [bytes_length]; omega)] at done
    exact ⟨_, rfl, done⟩
  refine (spec_ok _).2 ⟨fun h => absurd hS (h S), fun S' h' => ?_⟩
  rw [same h', if_neg (not_not.2 yes)]
  exact ⟨_, run_respond a f ⟨hS.1, hS.2.1, yes⟩, _, rfl, hz.trans (responses_listOf a f S).symm⟩
end AllLive.Tie
