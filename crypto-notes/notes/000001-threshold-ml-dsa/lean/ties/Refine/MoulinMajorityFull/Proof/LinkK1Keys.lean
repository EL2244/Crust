import Refine.MoulinMajorityFull.Proof.GreetBlocks
import Refine.MoulinMajorityFull.Proof.GreetCaps
open Common _root_.Rust MoulinMajority
open moulin_majority_full.key.kem_exchange moulin_majority_full.rounds
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full
open scoped Refine.MoulinMajorityFull.Code
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

def decStep (l : Line) (ct : Bytes) : Coins × Line :=
  match Line.dec X.toTables l ct with
  | (some (.dec k), l') => (k, l')
  | (_, l') => (0, l')

def decsFold (l : Line) : List Bytes → List Coins × Line
  | [] => ([], l)
  | ct :: cts => let a := decStep l ct; let r := decsFold a.2 cts; (a.1 :: r.1, r.2)

def ctsOf (got : Bytes) (n : ℕ) : List Bytes := (List.range n).map fun kk => cut 1568 kk got

theorem decsFold_append (l : Line) (cts : List Bytes) (c : Bytes) :
    decsFold l (cts ++ [c]) =
      ((decsFold l cts).1 ++ [(decStep (decsFold l cts).2 c).1], (decStep (decsFold l cts).2 c).2) := by
  induction cts generalizing l with
  | nil => rfl
  | cons c' cts ih => simp only [List.cons_append, decsFold, ih]

theorem decsFold_length (l : Line) (cts : List Bytes) : (decsFold l cts).1.length = cts.length := by
  induction cts generalizing l with
  | nil => rfl
  | cons c cts ih => simp [decsFold, ih]

omit X in
theorem ctsOf_succ (got : Bytes) (n : ℕ) : ctsOf got (n + 1) = ctsOf got n ++ [cut 1568 n got] := by
  simp [ctsOf, List.range_succ]

theorem dec_host (l : Line) (ct : Bytes) (h : l.host.isSome) : (Line.dec X.toTables l ct).2.host.isSome := by
  unfold Line.dec Line.onHost
  split_ifs
  · exact h
  · rcases hp : l.past with _ | ⟨a, rest⟩
    · rcases hh : l.host with _ | h'
      · simp [hh] at h
      · simp
    · simp only
      split_ifs <;> exact h

theorem decStep_host (l : Line) (ct : Bytes) (h : l.host.isSome) : (decStep l ct).2.host.isSome := by
  have := dec_host l ct h
  unfold decStep
  split <;> rename_i heq <;> rw [heq] at this <;> exact this

theorem decsFold_host (l : Line) (cts : List Bytes) (h : l.host.isSome) : (decsFold l cts).2.host.isSome := by
  induction cts generalizing l with
  | nil => exact h
  | cons c cts ih => exact ih _ (decStep_host l c h)

theorem line_decapsulate_gen (l : Line) (hh : l.host.isSome) (ct : Slice U8) (hct : ct.val.length = 1568) :
    link.line.Line.decapsulate l ct ⦃ r => r.1 = arr 32#usize (decStep l (bytes ct.val)).1 ∧ r.2 = (decStep l (bytes ct.val)).2 ⦄ := by
  have hb : link.line.Line.bare l = false := by
    simp [link.line.Line.bare, Option.isNone_iff_eq_none, Option.isSome_iff_ne_none.1 hh]
  simp only [link.line.Line.decapsulate, hb, hct, bne_self_eq_false, Bool.false_or, Bool.false_eq_true, if_false]
  unfold decStep
  split <;> rename_i heq <;> simp only [heq] <;> exact (spec_ok _).2 ⟨rfl, rfl⟩

theorem pair_key_at_gen (hG : G.Ok) {t : MoulinMajority.Task G} (ht : t.Ok) (hnp : NewPoints t) (x : link.Link)
    (hc : QuorumIs x.quorum.val t) (hp : x.place.val < (allParties t).length) (hh : x.line.host.isSome)
    (context : Std.Array U8 64#usize)
    (sent secrets got : Slice U8) (j k : Usize) (hj : j.val < (allParties t).length)
    (hsent : 1568 * (k.val + 1) ≤ sent.val.length) (hsec : 32 * (k.val + 1) ≤ secrets.val.length)
    (hgot : 1568 * (k.val + 1) ≤ got.val.length) (keys : Slice U8) (hkeys : 64 * (j.val + 1) ≤ keys.val.length) :
    pair_key_at x context (sent, secrets, got) (j, k) keys ⦃ r =>
      r.1 = { x with line := (decStep x.line (cut 1568 k.val (bytes got.val))).2 } ∧
      r.2.val.length = keys.val.length ∧
      ∀ q, blockAt 64 q (bytes r.2.val) = if q = j.val then
        pairBytes t x.place.val j.val (bytes context.val) (cut 1568 k.val (bytes sent.val)) (cut 1568 k.val (bytes got.val))
          (cut 32 k.val (bytes secrets.val)) (decStep x.line (cut 1568 k.val (bytes got.val))).1
        else blockAt 64 q (bytes keys.val) ⦄ := by
  have hcap : CIPHERTEXT.val = 1568 := by simp [CIPHERTEXT]
  have hpk : link.PAIR_KEY.val = 64 := by simp [link.PAIR_KEY]
  have hgm := got.property
  have hsm := sent.property
  have hkm := keys.property
  have hsecm := secrets.property
  unfold pair_key_at
  simp only [Std.uncurry_apply_pair]
  step as ⟨i0, hi0⟩
  step as ⟨s0, hs0, hs0'⟩
  step as ⟨cap0, hcap0, hcap0'⟩
  · simp only [hs0', Slice.length] at *
    scalar_tac
  have hfl : cap0.val.length = 1568 := by simp only [Slice.length] at hcap0'; scalar_tac
  have vcut : ∀ (l : List U8) (w k : ℕ), bytes ((l.drop (w * k)).take w) = cut w k (bytes l) := fun l w k => by
    simp [bytes, cut, List.map_take, List.map_drop]
  have ecap : bytes cap0.val = cut 1568 k.val (bytes got.val) := by
    rw [hcap0, hs0, hi0, hcap, List.slice_zero_j, vcut]
  have hdec := line_decapsulate_gen x.line hh cap0 hfl
  rw [ecap] at hdec
  step with hdec as ⟨sec, l, hsec1, hl1⟩
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step with quorum_part_spec hG ht hnp hc x.place hp as ⟨own, hown⟩
  step with quorum_part_spec hG ht hnp hc j hj as ⟨oth, hoth⟩
  step*
  all_goals try (simp only [Slice.length] at *; scalar_tac)
  simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.SliceIndexRangeFullSlice.index,
    core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFullSlice, bind_tc_ok]
  step with greet_pair_key_spec as ⟨key1, hkey1⟩
  step*
  all_goals try (simp only [Slice.length] at *; scalar_tac)
  have es2 : bytes s2.val = cut 1568 k.val (bytes sent.val) := by
    rw [s2_post, s1_post, i1_post, hcap, List.slice_zero_j, vcut]
  have es6 : bytes s6.val = cut 32 k.val (bytes secrets.val) := by
    rw [s6_post, s5_post, i2_post, List.slice_zero_j, vcut]
  have eown : bytes own.deref.val = partAt t x.place.val := by
    simp only [Code.deref_val, hown, partAt, List.getElem?_eq_getElem hp, Option.elim]
  have eoth : bytes oth.deref.val = partAt t j.val := by
    simp only [Code.deref_val, hoth, partAt, List.getElem?_eq_getElem hj, Option.elim]
  have esec : bytes (Array.to_slice sec).val = List.ofFn (decStep x.line (cut 1568 k.val (bytes got.val))).1 := by
    rw [Code.to_slice_val, hsec1]
    exact bytes_arr 32#usize _
  have ek1 : bytes key1.val = pairBytes t x.place.val j.val (bytes context.val) (cut 1568 k.val (bytes sent.val))
      (cut 1568 k.val (bytes got.val)) (cut 32 k.val (bytes secrets.val)) (decStep x.line (cut 1568 k.val (bytes got.val))).1 := by
    rw [hkey1, pairBytes, eown, eoth, es2, ecap, es6, esec]
    simp only [decide_eq_true_eq, UScalar.lt_equiv]
  have hk1 : key1.val.length = 64 := by simp
  have hset : (index_mut_back (index_mut_back1 s11)).val =
      keys.val.take (64 * j.val) ++ key1.val ++ keys.val.drop (64 * j.val + 64) := by
    rw [s8_post2, s9_post2, s11_post, s10_post, s8_post, i3_post, hpk, Code.to_slice_val]
    exact set_block _ _ _ _ hk1 (by omega)
  refine ⟨by rw [hl1], ?_, fun q => ?_⟩
  · rw [hset]; simp [hk1]; omega
  · rw [hset, show bytes (keys.val.take (64 * j.val) ++ key1.val ++ keys.val.drop (64 * j.val + 64)) =
        (bytes keys.val).take (64 * j.val) ++ bytes key1.val ++ (bytes keys.val).drop (64 * j.val + 64) by
      simp [bytes, List.map_take, List.map_drop]]
    rw [blockAt_set 64 j.val q (bytes keys.val) (bytes key1.val) (by simp [bytes, hk1]) (by simp [bytes]; omega), ek1]

def KeysAtG (t : MoulinMajority.Task G) (x : link.Link) (context : Bytes) (sent secrets got keys0 : Bytes) (i : ℕ)
    (s : link.Link × secret.Secret (alloc.vec.Vec U8) × Usize) : Prop :=
  let mb := madeBelow t x.place.val i
  let D := decsFold x.line (ctsOf got mb.length)
  s.1 = { x with line := D.2 } ∧ s.2.2.val = mb.length ∧
  (bytes s.2.1.val).length = keys0.length ∧
  (∀ kk (hk : kk < mb.length), blockAt 64 mb[kk] (bytes s.2.1.val) =
    pairBytes t x.place.val mb[kk] context (cut 1568 kk sent) (cut 1568 kk got) (cut 32 kk secrets) (D.1.getD kk 0)) ∧
  ∀ q, q ∉ mb → blockAt 64 q (bytes s.2.1.val) = blockAt 64 q keys0

end Refine.MoulinMajorityFull
