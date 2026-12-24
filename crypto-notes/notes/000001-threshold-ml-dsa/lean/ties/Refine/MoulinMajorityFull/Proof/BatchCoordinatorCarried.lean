import Refine.MoulinMajorityFull.Proof.CoordinatorDrive
import Refine.MoulinMajorityFull.Proof.DealSend
import Refine.MoulinMajorityFull.Proof.FipsBase
import Refine.MoulinMajorityFull.Proof.LinkFormSize
import Refine.MoulinMajorityFull.Proof.PackedDealForm
import Refine.MoulinMajorityFull.Proof.QuorumOf
import Rust.MoulinMajorityFull.Funs.Batch
open MoulinMajority MoulinMajority.ByteBlame MoulinMajority.Check
open moulin_majority_full.key_share
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full

theorem plain_lenOf {v : wire.Vector} (h : Plain v) : Bits.lenOf v = (formOf v).1.size + (formOf v).2 := by
  rcases h with ⟨x, hx⟩ | ⟨n, hn⟩
  · have f := (Bits.forms_fit (l := [v]) (f := [x]) (.cons hx .nil)).1
    obtain ⟨c, b, m⟩ := hx
    have e : formOf v = ([x], 0) := by
      obtain ⟨h1, h2⟩ := x
      cases h1 <;> simp [formOf, m, modulus, c]
    rw [e]; simpa [Bits.lenAll] using f
  · have e : formOf v = ([], n) := by simp [formOf, hn.2.2, hn.1]
    rw [e, octets_lenOf hn]; simp [Form.size]

theorem Shaped.lenAll {vs : List wire.Vector} {l : List (Form × ℕ)} (h : Shaped vs l) : Bits.lenAll vs = sizeOf' l := by
  rw [← h.2.1]
  unfold Bits.lenAll sizeOf'
  rw [List.map_map]
  exact congrArg List.sum (List.map_congr_left fun v hv => plain_lenOf (h.1 v hv))

theorem sizeOf'_const {α : Type} (l : List α) (x : Form × ℕ) : sizeOf' (l.map fun _ => x) = l.length * (x.1.size + x.2) := by
  induction l with
  | nil => simp [sizeOf']
  | cons a l ih => simp only [List.map_cons, List.length_cons]; rw [sizeOf'_cons, ih]; ring

theorem per_le (n c : ℕ) : ceilDiv n c ≤ n := by
  unfold ceilDiv
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  · have h1 : n ≤ n * c := Nat.le_mul_of_pos_right n hc
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hc).2 (by rw [Nat.succ_mul]; omega))

theorem sentForm_deal {G : Setup} (l : Link G) (j : Party G) (b : Bool) : sentForm l j (.deal b) =
    if j ∈ Field.senders l.task (.deal b) then List.replicate (Field.targets l.task j (.deal b)).length (dealForm l.task b, 0)
    else [] := by
  unfold sentForm
  split_ifs <;> simp_all [Field.piece, List.map_const']

theorem deal_sent_le {G : Setup} (gok : G.Ok) {S : Finset (Party G)} {key : KeyInfo} {K : ℕ}
    (ok : (Task.batch S key K : MoulinMajority.Task G).Ok) (l : Link G) (hl : l.task = Task.batch S key K) (j : Party G) (b : Bool) :
    sizeOf' (sentForm l j (.deal b)) ≤ 2 ^ 38 := by
  rw [sentForm_deal]
  split_ifs with hj
  · rw [← List.map_const', sizeOf'_const, hl]
    have card : S.card ≤ 128 := (Finset.card_le_card ok.1).trans (Linking.Keep.card_on gok key.committee)
    have ht : (Field.targets (Task.batch S key K : MoulinMajority.Task G) j (.deal b)).length ≤ 128 := by
      simp only [Field.targets]
      refine (List.length_filter_le _ _).trans ?_
      simp only [Task.holders, Task.dealers, Task.receivers, Task.parties]
      cases b <;> simp <;> omega
    obtain ⟨-, -, -, hK4, hK32, -⟩ := ok
    have hP : Check.Sized (Task.plan (Task.batch S key K : MoulinMajority.Task G)) := by simp only [Check.Sized, Task.plan]; omega
    have hb := hP.bounds
    have p1 := per_le ((Task.plan (Task.batch S key K : MoulinMajority.Task G)).count (Task.batch S key K) b).1 (Task.batch S key K : MoulinMajority.Task G).width
    have p2 := per_le ((Task.plan (Task.batch S key K : MoulinMajority.Task G)).count (Task.batch S key K) b).2 (Task.batch S key K : MoulinMajority.Task G).width
    have hs : (dealForm (Task.batch S key K : MoulinMajority.Task G) b).size ≤ 2 ^ 31 := by
      simp only [dealForm, Form.size, width, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at *
      simp only [Plan.count, Task.plan] at p1 p2 hb ⊢
      cases b <;> simp at p1 p2 ⊢ <;> omega
    calc _ ≤ 128 * ((dealForm (Task.batch S key K : MoulinMajority.Task G) b).size + 0) := Nat.mul_le_mul_right _ ht
      _ ≤ 2 ^ 38 := by omega
  · simp [sizeOf']

variable [X : MoulinMajority.Rust.Ext]

theorem deal_bytes_spec {G : Setup} (gok : G.Ok) {S : Finset (Party G)} {key : KeyInfo} {K : ℕ} {i : Party G}
    (ok : (Task.batch S key K : MoulinMajority.Task G).Ok) (hsm : Small (Task.batch S key K : MoulinMajority.Task G)) (hw : System.Platform.numBits = 64)
    {c : quorum.Quorum} (hc : QuorumIs c (Task.batch S key K : MoulinMajority.Task G)) (tries : Usize) (htr : tries.val = K)
    (hi : (Task.batch S key K : MoulinMajority.Task G).partyList.head? = some i) :
    batch.deal_bytes c tries ⦃ r => r.val = dealBytes (Task.batch S key K : MoulinMajority.Task G) i ⦄ := by
  have ok' := ok
  obtain ⟨-, -, -, hK4, hK32, -⟩ := ok
  have umax : Usize.max = 2 ^ 64 - 1 := by simp [Usize.max, UScalarTy.numBits, Usize.numBits, hw]
  unfold batch.deal_bytes
  step with dealt_batch_spec S key tries (by rw [umax, htr]; omega) as ⟨s, hs, _⟩
  rw [htr] at hs
  have hP : Check.Sized (Task.plan (Task.batch S key K : MoulinMajority.Task G)) := by simp only [Check.Sized, Task.plan]; omega
  have hb := hP.bounds
  have sz : (Task.plan (Task.batch S key K : MoulinMajority.Task G)).signs = 62716 * K ∧
      (Task.plan (Task.batch S key K : MoulinMajority.Task G)).masks = 3981 * K ∧
      (Task.plan (Task.batch S key K : MoulinMajority.Task G)).kept = 6130 * K + 2816 ∧
      (Task.plan (Task.batch S key K : MoulinMajority.Task G)).keptModQ = 5632 * K := by simp [Task.plan]
  step with dealt_deals_spec (Task.batch S key K : MoulinMajority.Task G) (fun _ _ _ h => by cases h) s hs hP (by rw [umax]; omega)
    (by rw [umax]; omega) (by rw [umax]; omega) as ⟨d0, d1, ds, ed, k0, to0, c0, k1, to1, c1⟩
  have hd : DealsAre ds (Task.batch S key K : MoulinMajority.Task G) :=
    ⟨d0, d1, ed, ⟨k0, by simp [to0], c0⟩, ⟨k1, by simp [to1, Task.receivers], c1⟩⟩
  step with dealt_fields_spec gok ok' hsm hd hc 1 false as ⟨fs, hfs⟩
  have hlen : fs.val.length = 2 := hfs.length_eq
  have card : (allParties (Task.batch S key K : MoulinMajority.Task G)).length ≤ 128 := by
    have := Linking.Keep.card_on gok key.committee
    have := Finset.card_le_card ok'.1
    simp [allParties, Task.partyList, Task.receiverList, Task.receivers, Task.parties, Task.committee] at *
    omega
  have seat0 : (allParties (Task.batch S key K : MoulinMajority.Task G))[0]? = some i := by
    simp only [allParties, Task.receiverList, Task.receivers]; rw [← List.head?_eq_getElem?]; simpa using hi
  unfold batch.deal_bytes_loop
  refine Fips.range_loop _ 2 (fun k (b : Usize) => b.val = sizeOf' ((([.deal false, .deal true] : List (MoulinMajority.Field G)).take k).flatMap
    (sentForm (bareLink (Task.batch S key K) 1 i) i))) _ _ _ (by simp [hlen]) (by simp) (by simp [sizeOf']) ?_ ?_
  · intro j it it' b hj e hb
    simp only [batch.deal_bytes_loop.body, e, bind_tc_ok]
    step as ⟨f, hf⟩
    have hF : FieldIs (Task.batch S key K : MoulinMajority.Task G) 1 false f
        (([.deal false, .deal true] : List (MoulinMajority.Field G))[j.val]'(by simp; omega)) := by
      have := hfs.get (i := j.val) (by omega) (by simp; omega)
      simpa [hf] using this
    step with field_sent_in_spec gok hc hsm ok' hF (fun a b h => by
        obtain h2 | h2 : j.val = 0 ∨ j.val = 1 := by omega
        all_goals simp [h2] at h) (bareLink (Task.batch S key K) 1 i) rfl rfl (Or.inl fun s h => by
        obtain h2 | h2 : j.val = 0 ∨ j.val = 1 := by omega
        all_goals simp [h2] at h) (by
        have hlen' : f.entry.val.length = 2 ∧ f.other_entry = f.entry := by
          obtain h2 | h2 : j.val = 0 ∨ j.val = 1 := by omega
          all_goals
            simp only [h2, List.getElem_cons_zero, List.getElem_cons_succ] at hF
            obtain ⟨-, -, -, he, ho, -⟩ := hF
            unfold VecsAre at he
            exact ⟨by rw [he.length_eq]; simp [dealForm], ho⟩
        rw [hlen'.2, hlen'.1, umax]; omega) 0#usize (List.getElem?_eq_some_iff.1 seat0).1 as ⟨v, hv⟩
    have e0 : (allParties (Task.batch S key K : MoulinMajority.Task G))[0]'(List.getElem?_eq_some_iff.1 seat0).1 = i :=
      (List.getElem?_eq_some_iff.1 seat0).2
    rw [e0] at hv
    obtain ⟨bb, ebb⟩ : ∃ bb, ([.deal false, .deal true] : List (MoulinMajority.Field G))[j.val]'(by simp; omega) = .deal bb := by
      obtain h2 | h2 : j.val = 0 ∨ j.val = 1 := by omega
      · exact ⟨false, by simp [h2]⟩
      · exact ⟨true, by simp [h2]⟩
    have le1 := deal_sent_le gok ok' (bareLink (Task.batch S key K) 1 i) rfl i bb
    have eL := Shaped.lenAll hv
    rw [ebb] at eL
    have le0 : sizeOf' ((([.deal false, .deal true] : List (MoulinMajority.Field G)).take j.val).flatMap
        (sentForm (bareLink (Task.batch S key K) 1 i) i)) ≤ 2 ^ 39 := by
      obtain h2 | h2 : j.val = 0 ∨ j.val = 1 := by omega
      · simp [h2, sizeOf']
      · have := deal_sent_le gok ok' (bareLink (Task.batch S key K) 1 i) rfl i false
        simp only [h2, List.take_add_one, List.take_zero, List.getElem?_cons_zero, Option.toList_some, List.nil_append,
          List.flatMap_singleton]
        omega
    have hL : Bits.lenAll (alloc.vec.Vec.deref v).val ≤ 2 ^ 38 := by simpa [alloc.vec.Vec.deref, eL] using le1
    step with Bits.wire_len_spec (alloc.vec.Vec.deref v) (fun w hw => by
        have := lenOf_le_lenAll (vs := (alloc.vec.Vec.deref v).val) hw
        simp only [Bits.lenOf] at this
        rw [umax]
        omega) (by rw [umax]; omega) as ⟨n, hn⟩
    have hn' : n.val = sizeOf' (sentForm (bareLink (Task.batch S key K) 1 i) i (.deal bb)) := by
      rw [hn, ← eL]; simp [alloc.vec.Vec.deref]
    step as ⟨b', hb'⟩
    refine ⟨b', rfl, ?_⟩
    rw [hb', hb, hn', List.take_add_one, List.flatMap_append]
    simp only [sizeOf', List.map_append, List.sum_append]
    rw [List.getElem?_eq_getElem (by simp; omega), ebb]
    simp
  · intro it b e hb
    simp only [batch.deal_bytes_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨b, rfl, ?_⟩
    rw [hb, dealBytes]
    rfl

theorem carried_spec {G : Setup} (gok : G.Ok) {S : Finset (Party G)} {key : KeyInfo} {K : ℕ} {i : Party G}
    (ok : (Task.batch S key K : MoulinMajority.Task G).Ok) (hsm : Small (Task.batch S key K : MoulinMajority.Task G)) (hw : System.Platform.numBits = 64)
    {task : task.Task} {roster : Committee} (hk : task.kind = kindOf (Task.batch S key K : MoulinMajority.Task G))
    (hs : task.parties.val.map (·.val) = (Task.batch S key K : MoulinMajority.Task G).partyList.map G.point)
    (hr : ∃ n, CommitteeHead roster (Task.batch S key K : MoulinMajority.Task G).f n) (ht : task.attempts.val = K)
    (hi : (Task.batch S key K : MoulinMajority.Task G).partyList.head? = some i) :
    batch.carried task roster ⦃ b => b = decide (dealBytes (Task.batch S key K : MoulinMajority.Task G) i ≤ 2 ^ 24) ⦄ := by
  set t : MoulinMajority.Task G := Task.batch S key K with et
  unfold batch.carried
  step with quorum_of_spec (t := t) task roster none hk hs hr ⟨by simp [t, Task.receivers], by simp [t, newF]⟩ (fun h => absurd rfl h)
    as ⟨c, hc⟩
  rw [hk, show moulin_majority_full.task.Kind.Insts.CoreCmpPartialEqKind.eq (kindOf t) .Packed = .ok false by
    simp [moulin_majority_full.task.Kind.Insts.CoreCmpPartialEqKind.eq, Aeneas.Std.Discriminant.read_discriminant, moulin_majority_full.task.Kind.read_discriminant, t, kindOf]]
  simp only [bind_tc_ok, Bool.false_eq_true, if_false, bind_assoc]
  step as ⟨n, hn⟩
  step with deal_bytes_spec gok ok hsm hw hc n (by rw [hn]; simpa using ht) hi as ⟨d, hd⟩
  step as ⟨m, hm⟩
  have usz : Usize.size = 2 ^ 64 := by simp [Usize.size, Usize.numBits, hw]
  simp [hd, hm, usz, et]

theorem carried_packed_spec {G : Setup} {t : MoulinMajority.Task G} (ok : MoulinMajority.Packed.Ok t) (hw : System.Platform.numBits = 64) {i : Party G} (hi : i ∈ t.parties)
    {task : task.Task} {roster : Committee} (hk : task.kind = kindOf t) (hs : task.parties.val.map (·.val) = t.partyList.map G.point)
    (hr : ∃ n, CommitteeHead roster t.f n) (ht : task.attempts.val = t.attempts)
    (hp : task.k.val = t.slots ∧ min task.w.val t.partyList.length = t.signers.card ∧ 2 * t.f + 1 ≤ t.signers.card) :
    batch.carried task roster ⦃ b => b = decide (dealBytes t i ≤ 2 ^ 24) ⦄ := by
  have hnew : t.receivers = ∅ := Task.new_packed ok.packed
  have hf : newF t = 0 := by cases t <;> first | rfl | exact absurd rfl ok.packed
  unfold batch.carried
  step with quorum_of_spec (t := t) task roster none hk hs hr ⟨by simp [hnew], hf⟩ (fun _ => hp) as ⟨c, hc⟩
  rw [hk, kindOf_packed.2 ok.packed, show moulin_majority_full.task.Kind.Insts.CoreCmpPartialEqKind.eq .Packed .Packed = .ok true by
    simp [moulin_majority_full.task.Kind.Insts.CoreCmpPartialEqKind.eq]]
  simp only [bind_tc_ok, if_true, bind_assoc]
  step as ⟨n, hn⟩
  step with MoulinMajorityFull.Packed.entry_bytes_spec hw ok hc n (by rw [hn]; simpa using ht) as ⟨d, hd, _⟩
  step as ⟨m, hm⟩
  have usz : Usize.size = 2 ^ 64 := by simp [Usize.size, Usize.numBits, hw]
  have hne : t.partyList ≠ [] := List.ne_nil_of_mem ((Finset.mem_sort _).2 hi)
  have e : dealBytes t i = d.val := by
    rw [hd, List.getLast?_eq_some_getLast hne, dealBytes, if_neg ok.packed, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne]
    simp only [Option.getD_some, Option.elim_some, List.flatMap_singleton, sentForm, bareLink]
    rw [if_neg (not_not.2 (show _ ∈ Field.senders t (.packed 2) from List.getLast_mem hne))]
    simp [sizeOf', Form.size, Function.comp_def]
  simp [e, hm, usz]

end Refine.MoulinMajorityFull.Coordinator
