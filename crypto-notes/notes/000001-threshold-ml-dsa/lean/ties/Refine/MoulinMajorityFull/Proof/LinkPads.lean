import Refine.MoulinMajorityFull.Proof.LinkIs
import Refine.MoulinMajorityFull.Proof.LinkPadsAdd
import Refine.MoulinMajorityFull.Proof.LinkPadsStream
open Common _root_.Rust MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Refine.MoulinMajorityFull.LinkMath
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {F : Type} {I : field.Scalar F} {m : ℕ}

def runStream (t : MoulinMajority.Task G) (runs : Party G → Bytes) (me : Party G) (w : String) (i j : Party G) (more : List Bytes) : MoulinMajority.Stream :=
  X.gOf w (runs (if i = me then j else i) :: MoulinMajority.le 2 (t.number i) :: MoulinMajority.le 2 (t.number j) :: more)
def pairStream (H : Here G) (place p : ℕ) (modulus : ℕ) : MoulinMajority.Stream :=
  X.prfOf (H.keys (placeParty H.l.task p H.l.party)) "pad" [H.l.sid, H.l.task.part (placeParty H.l.task (min place p) H.l.party),
    H.l.task.part (placeParty H.l.task (max place p) H.l.party), MoulinMajority.le 8 modulus]
omit X in
theorem partyOfPlace_eq (t : MoulinMajority.Task G) (p : ℕ) : partyOfPlace t p = (allParties t)[p]? := rfl

omit X in
theorem partner_deals {t : MoulinMajority.Task G} (ht : t.Ok) {p q : ℕ} (hp : p < (allParties t).length) (hq : q < (allParties t).length)
    (h : (allParties t)[q] ∈ t.partners (allParties t)[p]) : p < dealersEnd t ∨ q < dealersEnd t ∨ t.slots ≠ 0 := by
  unfold Task.partners at h
  split_ifs at h with hd
  · exact hd.imp (dealersEnd_parties ht hp).2 .inr
  · exact .inr (.inl ((dealersEnd_parties ht hq).2 (List.mem_of_mem_erase h)))

omit X in
theorem blockAt_vb (p : ℕ) (l : List U8) : blockAt 64 p (bytes l) = bytes ((l.drop (64 * p)).take 64) := by
  simp [blockAt, bytes, List.map_take, List.map_drop]

theorem Link.pad_run_spec (L : Laws I m) (hw : (m.log2 + 8) / 8 = 3 ∨ (m.log2 + 8) / 8 = 6)
    (ok : G.Ok) {x : link.Link} {H : Here G} {s : Stage} (hx : LinkIs x H s) (hl : s ≠ .committed) (hn : H.l.n ≠ 0)
    (ht : H.l.task.Ok) (hnp : NewPoints H.l.task) (hs : Small H.l.task)
    (label : Str) (w : String) (hsp : Spells label w) (number : Usize) (side : quorum.Side) (values : Slice F)
    (hin : x.place.val ∈ sidePlaces H.l.task side)
    (hpart : ∀ p ∈ sidePlaces H.l.task side, p ≠ x.place.val → placeParty H.l.task p H.l.party ∈ H.l.task.partners H.l.party)
    (hkey : ∀ p ∈ sidePlaces H.l.task side, p ≠ x.place.val → (H.runs (placeParty H.l.task p H.l.party)).length = 64)
    (hc : values.val.length ≤ 2 ^ 21) (hg : ∀ v ∈ values.val, L.good v)
    (hu : ∀ p ∈ sidePlaces H.l.task side, p ≠ x.place.val →
      (runStream H.l.task H.runs H.l.party w (placeParty H.l.task (min x.place.val p) H.l.party) (placeParty H.l.task (max x.place.val p) H.l.party)
        [MoulinMajority.le 2 (number.val % 65536)]).Unspent' m 0 values.val.length) :
    x.pad_run I label number side values ⦃ r => r.val.length = values.val.length ∧ (∀ v ∈ r.val, L.good v) ∧
      ∀ k < values.val.length, (r.val.map L.val).getD k 0 = (values.val.map L.val).getD k 0 +
        padOn x.place.val (sidePlaces H.l.task side)
          (fun p => ((runStream H.l.task H.runs H.l.party w (placeParty H.l.task (min x.place.val p) H.l.party)
            (placeParty H.l.task (max x.place.val p) H.l.party) [MoulinMajority.le 2 (number.val % 65536)]).draw m k : ZMod m))
          (fun p => ((runStream H.l.task H.runs H.l.party w (placeParty H.l.task (min x.place.val p) H.l.party)
            (placeParty H.l.task (max x.place.val p) H.l.party) [MoulinMajority.le 2 (number.val % 65536)]).draw m k : ZMod m)) ⦄ := by
  unfold link.Link.pad_run
  simp only [Std.lift, bind_tc_ok]
  have ea : bytes (core.num.U16.to_le_bytes (UScalar.cast .U16 number)).val = MoulinMajority.le 2 (number.val % 65536) := by
    rw [u16_to_le, UScalar.cast_val_eq]; rfl
  have hle := placesOf_le_length H.l.task side
  have hpl : x.place.val < (allParties H.l.task).length := by
    simp only [sidePlaces, Finset.mem_Ico] at hin; omega
  have hseat : (allParties H.l.task)[x.place.val] = H.l.party := by
    have := hx.place; rw [partyOfPlace_eq, List.getElem?_eq_getElem hpl] at this; exact Option.some.inj this
  have nd := allParties_nodup ht
  let st : ℕ → MoulinMajority.Stream := fun p => runStream H.l.task H.runs H.l.party w (placeParty H.l.task (min x.place.val p) H.l.party)
    (placeParty H.l.task (max x.place.val p) H.l.party) [MoulinMajority.le 2 (number.val % 65536)]
  have hst : ∀ q : Usize, q.val ∈ sidePlaces H.l.task side → q.val ≠ x.place.val →
      x.pad_stream label (.Run (core.num.U16.to_le_bytes (UScalar.cast .U16 number))) q ⦃ s => Opens s (st q.val) ⦄ := by
    intro q hq hqp
    have hql : q.val < (allParties H.l.task).length := by simp only [sidePlaces, Finset.mem_Ico] at hq; omega
    have hj : placeParty H.l.task q.val H.l.party = (allParties H.l.task)[q.val] := by
      simp only [placeParty]; rw [List.getD_eq_getElem]
    have hpart' := hpart q.val hq hqp
    rw [hj, ← hseat] at hpart'
    have hblock := hx.runs hl hn q.val (allParties H.l.task)[q.val] (by rw [partyOfPlace_eq, List.getElem?_eq_getElem hql])
      (by rw [hseat] at hpart'; exact hpart')
    rw [blockAt_vb] at hblock
    have hk := hkey q.val hq hqp
    rw [hj, ← hblock] at hk
    have hlen : 64 * q.val + 64 ≤ x.run_keys.val.length := by
      simp only [bytes, List.length_map, List.length_take, List.length_drop] at hk; omega
    refine spec_mono (pad_stream_run_spec ok x hx.group hs ht hnp label w hsp _ q H.l.party hql hpl hqp
      (partner_deals ht hpl hql hpart') hlen) fun s hs' => ?_
    rw [ea, hblock] at hs'
    have eo : (if placeParty H.l.task (min x.place.val q.val) H.l.party = H.l.party then
        placeParty H.l.task (max x.place.val q.val) H.l.party else placeParty H.l.task (min x.place.val q.val) H.l.party) =
        (allParties H.l.task)[q.val] := by
      rcases Nat.lt_or_gt_of_ne hqp with lt | gt
      · rw [min_eq_right lt.le]
        simp only [placeParty, List.getD_eq_getElem _ _ hql]
        rw [if_neg]
        intro e
        rw [← hseat] at e
        exact hqp ((nd.getElem_inj_iff).1 e)
      · rw [min_eq_left gt.le, max_eq_right gt.le]
        simp only [placeParty, List.getD_eq_getElem _ _ hpl, List.getD_eq_getElem _ _ hql, hseat, if_true]
    show Opens s (X.gOf w _)
    rw [eo]
    exact hs'
  exact add_pad_spec L hw x hx.group hs side values label _ st hin hst hc hu hg

theorem Link.pad_spec (L : Laws I m) (hw : (m.log2 + 8) / 8 = 3 ∨ (m.log2 + 8) / 8 = 6) (modulus : U64) (hm : I.MODULUS = ok modulus) (hmv : modulus.val = m)
    (ok : G.Ok) {x : link.Link} {H : Here G} {s : Stage} (hx : LinkIs x H s) (hb : ¬ H.bare) (hn : H.l.n ≠ 0)
    (ht : H.l.task.Ok) (hnp : NewPoints H.l.task) (hs : Small H.l.task) (values : Slice F)
    (hin : x.place.val ∈ sidePlaces H.l.task .Old)
    (hkey : ∀ p ∈ sidePlaces H.l.task .Old, p ≠ x.place.val → (H.keys (placeParty H.l.task p H.l.party)).length = 64)
    (hc : values.val.length ≤ 2 ^ 21) (hg : ∀ v ∈ values.val, L.good v)
    (hu : ∀ p ∈ sidePlaces H.l.task .Old, p ≠ x.place.val → (pairStream H x.place.val p m).Unspent' m 0 values.val.length) :
    x.pad I values ⦃ r => r.val.length = values.val.length ∧ (∀ v ∈ r.val, L.good v) ∧
      ∀ k < values.val.length, (r.val.map L.val).getD k 0 = (values.val.map L.val).getD k 0 +
        padOn x.place.val (sidePlaces H.l.task .Old)
          (fun p => ((pairStream H x.place.val p m).draw m k : ZMod m))
          (fun p => ((pairStream H x.place.val p m).draw m k : ZMod m)) ⦄ := by
  unfold link.Link.pad
  simp only [hm, Std.lift, bind_tc_ok]
  have ea : bytes (core.num.U64.to_le_bytes modulus).val = MoulinMajority.le 8 m := by rw [u64_to_le, hmv]
  have hle := placesOf_le_length H.l.task .Old
  have hpl : x.place.val < (allParties H.l.task).length := by
    simp only [sidePlaces, Finset.mem_Ico] at hin; omega
  have hseat : (allParties H.l.task)[x.place.val] = H.l.party := by
    have := hx.place; rw [partyOfPlace_eq, List.getElem?_eq_getElem hpl] at this; exact Option.some.inj this
  have nd := allParties_nodup ht
  let st : ℕ → MoulinMajority.Stream := fun p => pairStream H x.place.val p m
  have hst : ∀ q : Usize, q.val ∈ sidePlaces H.l.task .Old → q.val ≠ x.place.val →
      x.pad_stream (Rust.toStr "pad") (.Pair (core.num.U64.to_le_bytes modulus)) q ⦃ s => Opens s (st q.val) ⦄ := by
    intro q hq hqp
    have hql : q.val < (allParties H.l.task).length := by simp only [sidePlaces, Finset.mem_Ico] at hq; omega
    have hj : placeParty H.l.task q.val H.l.party = (allParties H.l.task)[q.val] := by
      simp only [placeParty]; rw [List.getD_eq_getElem]
    have hk := hkey q.val hq hqp
    rw [hj] at hk
    have hne : (allParties H.l.task)[q.val] ≠ H.l.party := by
      intro e; rw [← hseat] at e; exact hqp ((nd.getElem_inj_iff).1 e)
    have hblock := hx.keys hb q.val (allParties H.l.task)[q.val] (by rw [partyOfPlace_eq, List.getElem?_eq_getElem hql]) hne
      (by intro e; rw [e] at hk; simp at hk)
    rw [blockAt_vb] at hblock
    rw [← hblock] at hk
    have hlen : 64 * q.val + 64 ≤ x.keys.val.val.length := by
      simp only [bytes, List.length_map, List.length_take, List.length_drop] at hk; omega
    refine spec_mono (pad_stream_pair_spec ok x hx.group ht hnp _ _ q H.l.party hql hpl hlen) fun s hs' => ?_
    rw [ea, hblock, hx.sid hn] at hs'
    show Opens s (X.prfOf (H.keys (placeParty H.l.task q.val H.l.party)) "pad" _)
    rw [hj]
    exact hs'
  exact add_pad_spec L hw x hx.group hs .Old values _ _ st hin hst hc hu hg
end Refine.MoulinMajorityFull
