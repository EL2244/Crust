import Refine.AllLive.Proof.Party.Keys
import Refine.AllLive.Proof.Params
/-! # The list of attempts in a Respond request -/
noncomputable section
namespace AllLive.Tie
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar all_live
open Common hiding fixed
open AllLive (Row Record Parcel Share Use Point Signer Committed Session Flagged load commit reveal flag respond
  deal encapsulate H rows)
open Rime (B Key)
open Refine.Mldsa (Poly SignedPoly Red AllUnder AllRed IsMatrix IsPublicOn)

theorem listOf_sorted {K : ℕ} (S : Finset (Fin K)) : (listOf S).Pairwise (· < ·) := (List.pairwise_lt_finRange K).filter _
theorem mem_listOf {K : ℕ} {S : Finset (Fin K)} {k : Fin K} : k ∈ listOf S ↔ k ∈ S := by simp [listOf]
theorem listOf_toFinset {K : ℕ} {l : List (Fin K)} (h : l.Pairwise (· < ·)) : listOf l.toFinset = l :=
  (listOf_sorted _).eq_of_mem_iff h fun _ => mem_listOf.trans List.mem_toFinset
theorem toFinset_listOf {K : ℕ} (S : Finset (Fin K)) : (listOf S).toFinset = S := Finset.ext fun _ => List.mem_toFinset.trans mem_listOf
theorem listOf_length {K : ℕ} (S : Finset (Fin K)) : (listOf S).length = S.card := by
  rw [← List.toFinset_card_of_nodup ((listOf_sorted S).imp ne_of_lt), toFinset_listOf]
/-- Number t of a request. -/
def numAt (b : Bytes) (t : ℕ) : ℕ := (b.getD (2 * t) 0).val + 256 * (b.getD (2 * t + 1) 0).val
theorem le16_eq (n : ℕ) : le16 n = [.ofNat 256 n, .ofNat 256 (n / 256)] := by simp [le16, Rust.le, List.range_succ]
theorem le16_pair (x y : Fin 256) : le16 (x.val + 256 * y.val) = [x, y] := by
  have := x.isLt; have := y.isLt
  rw [le16_eq]; congr 1
  · exact Fin.ext (by simp only [Fin.val_ofNat]; omega)
  · congr 1; exact Fin.ext (by simp only [Fin.val_ofNat]; omega)
/-- One or two rising numbers below K. -/
def Rises (b : Bytes) (K : ℕ) : Prop :=
  (b.length = 2 ∧ numAt b 0 < K) ∨ (b.length = 4 ∧ numAt b 0 < numAt b 1 ∧ numAt b 1 < K)
theorem isWant_numbers {r : Row} (hK : r.K ≤ 65536) {b : Bytes} {S : Finset (Fin r.K)} (h : IsWant b S) :
    Rises b r.K ∧ (List.range (b.length / 2)).map (numAt b) = (listOf S).map (·.val) := by
  obtain ⟨h1, h2, rfl⟩ := h
  have l1 := listOf_length S
  have s := listOf_sorted S
  have := h1.card_pos
  unfold wantBytes Rises
  generalize listOf S = l at l1 s
  rcases l with _ | ⟨j, _ | ⟨k, _ | _⟩⟩ <;> simp only [List.length_cons, List.length_nil] at l1 <;> try omega
  · have := j.isLt
    simp [le16_eq, numAt, List.range_succ]; omega
  · have := j.isLt; have := k.isLt
    have : j.val < k.val := by simpa using s
    simp [le16_eq, numAt, List.range_succ]; omega
theorem wantOf_eq {r : Row} (hK : r.K ≤ 65536) {b : Bytes} {S : Finset (Fin r.K)} (h : IsWant b S) : wantOf r b = S := by
  ext k
  have e : k.val ∈ (List.range (b.length / 2)).map (numAt b) ↔ k.val ∈ (listOf S).map (·.val) := by rw [(isWant_numbers hK h).2]
  rw [List.mem_map_of_injective Fin.val_injective, mem_listOf] at e
  rw [← e]
  simp only [wantOf, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_map, List.mem_range, numAt]
theorem isWant_of {r : Row} {b : Bytes} (h : Rises b r.K) : ∃ S : Finset (Fin r.K), IsWant b S := by
  rcases h with ⟨l, h⟩ | ⟨l, h, h'⟩
  · obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 l
    refine ⟨[(⟨_, h⟩ : Fin r.K)].toFinset, by simp, by simp, ?_⟩
    rw [wantBytes, listOf_toFinset (by simp)]
    simp [numAt, le16_pair]
  · obtain ⟨x, y, z, w, rfl⟩ := List.length_eq_four.1 l
    refine ⟨[(⟨_, h.trans h'⟩ : Fin r.K), ⟨_, h'⟩].toFinset, by simp, (List.toFinset_card_le _).trans (by simp), ?_⟩
    rw [wantBytes, listOf_toFinset (by simpa using h)]
    simp [numAt, le16_pair]

theorem wanted_spec [all_live.Ext] (req : Slice U8) (count : Usize) : party.wanted req count ⦃ o => match o with
    | none => ¬ Rises (bytes req.val) count.val
    | some v => Rises (bytes req.val) count.val ∧ nats v.val = (List.range (req.val.length / 2)).map (numAt (bytes req.val)) ⦄ := by
  have big := usize_big
  unfold party.wanted party.wanted_loop Rises
  rw [bytes_length]
  step as ⟨e, he⟩
  split
  · rename_i c
    have : req.val.length = 0 := by simpa [he] using c
    rw [spec_ok]; omega
  rename_i c0
  have c0 : req.val.length ≠ 0 := by simpa [he] using c0
  have two : params.ANSWERS.val = 2 := by unfold params.ANSWERS; rfl
  refine spec_bind (Usize.mul_spec (by rw [two]; show 2 * 2 ≤ _; omega)) fun four h4 => ?_
  have h4 : four.val = 4 := by rw [h4, two]; rfl
  split
  · rename_i c
    have : 4 < req.val.length := by scalar_tac
    rw [spec_ok]; omega
  rename_i c1
  have c1 : req.val.length ≤ 4 := by scalar_tac
  step as ⟨odd, hodd⟩
  split
  · rename_i c
    have : req.val.length % 2 = 1 := by scalar_tac
    rw [spec_ok]; omega
  rename_i c2
  have c2 : req.val.length % 2 ≠ 1 := by scalar_tac
  step as ⟨n, hn⟩
  have hn : n.val = req.val.length / 2 := by scalar_tac
  refine spec_bind (index_loop _ (fun m (s : alloc.vec.Vec Usize × Bool × Usize) =>
    nats s.1.val = (List.range m).map (numAt (bytes req.val)) ∧ s.2.2.val = (if m = 0 then 0 else numAt (bytes req.val) (m - 1) + 1) ∧
    (s.2.1 = true ↔ ∀ t < m, numAt (bytes req.val) t < count.val ∧ (0 < t → numAt (bytes req.val) (t - 1) < numAt (bytes req.val) t)))
    (fun y : alloc.vec.Vec Usize × Bool => nats y.1.val = (List.range n.val).map (numAt (bytes req.val)) ∧
      (y.2 = true ↔ ∀ t < n.val, numAt (bytes req.val) t < count.val ∧ (0 < t → numAt (bytes req.val) (t - 1) < numAt (bytes req.val) t)))
    _ _ _ (by simp) ⟨by simp [nats], by simp, by simp⟩ ?_ ?_) ?_
  · rintro m it it' ⟨out, fine, least⟩ hm e ⟨i1, i2, i3⟩
    have lo : out.val.length = m.val := by simpa using congrArg List.length i1
    unfold party.wanted_loop.body
    simp only [e, bind_tc_ok, Std.lift] at i2 i3 ⊢
    step as ⟨a, ha⟩
    step as ⟨x, hx⟩
    step as ⟨a1, ha1⟩
    step as ⟨a2, ha2⟩
    step as ⟨y, hy⟩
    have x8 : x.val < 256 := by scalar_tac
    have y8 : y.val < 256 := by scalar_tac
    have wide (u : U8) : (core.convert.num.FromUsizeU8.from u).val = u.val := by simp
    refine spec_bind (Usize.mul_spec (by rw [wide]; show 256 * _ ≤ _; omega)) fun u hu => ?_
    have hu : u.val = 256 * y.val := by rw [hu, wide]; rfl
    refine spec_bind (Usize.add_spec (by rw [wide]; omega)) fun k hk => ?_
    have ek : k.val = numAt (bytes req.val) m.val := by
      rw [hk, wide, hu, numAt, ← ha, ← show a2.val = a.val + 1 by omega, Rust.bytes_getD (i := a.val) (by omega),
        Rust.bytes_getD (i := a2.val) (by omega), hx, hy]
    have test : (if least ≤ k then ok (decide (k < count)) else ok false : Result Bool) ⦃ t =>
        t = true ↔ least.val ≤ k.val ∧ k.val < count.val ⦄ := by
      split <;> rename_i c <;> rw [spec_ok]
      · simp only [decide_eq_true_eq]; exact ⟨fun h => ⟨c, h⟩, fun h => h.2⟩
      · exact ⟨fun h => (by cases h), fun h => absurd h.1 c⟩
    refine spec_bind test fun t ht => ?_
    have k16 : k.val < 65536 := by rw [hk, wide]; omega
    step as ⟨k1, hk1⟩
    step as ⟨out', ho⟩
    refine ⟨_, rfl, by rw [ho, nats_append, i1, List.range_succ, List.map_append, List.map_singleton, ← ek]; rfl, by simp [hk1, ek], ?_⟩
    rw [Bool.and_eq_true, i3, ht, i2, ek, Nat.forall_lt_succ_right]
    refine and_congr_right fun _ => ?_
    split <;> omega
  · rintro it it' ⟨out, fine, least⟩ e ⟨i1, _, i3⟩
    unfold party.wanted_loop.body
    simp only [e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, i1, i3⟩
  rintro ⟨out, fine⟩ ⟨i1, i3⟩
  have iff : fine = true ↔ (req.val.length = 2 ∧ numAt (bytes req.val) 0 < count.val) ∨
      (req.val.length = 4 ∧ numAt (bytes req.val) 0 < numAt (bytes req.val) 1 ∧ numAt (bytes req.val) 1 < count.val) := by
    refine Iff.trans i3 ?_
    obtain c | c : req.val.length = 2 ∧ n.val = 1 ∨ req.val.length = 4 ∧ n.val = 2 := by omega
    · simp [c.1, c.2]
    · simp only [c.1, c.2, Nat.forall_lt_succ_right]; simp; omega
  simp only [uncurry_apply_pair]
  split <;> rename_i c <;> rw [spec_ok]
  · exact ⟨iff.1 c, hn ▸ i1⟩
  · exact fun h => c (iff.2 h)
end AllLive.Tie
