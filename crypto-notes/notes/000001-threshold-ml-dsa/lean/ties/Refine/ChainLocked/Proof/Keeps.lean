import Refine.ChainLocked.Proof.Keeps.Final
/-! # Building and resuming, and the claim on the records -/
noncomputable section
namespace Refine.ChainLocked
open Aeneas Aeneas.Std Result Aeneas.Std.WP Common Rust chain_locked Spec Classical
open _root_.Consensus (Suite Committee Digest ascii faults quorum epochOf IsLast)
open Refine.Chain (dig num toHeader toCommittee toProposal Formed)
open Refine.Freshet hiding Runs
open Refine.Freshet.Spec (Oracles Setting be numberAt readTerms readCard newMembers vouchBody)
open Refine.RangeKeys (Wide Gives A64 sto sfrom srange vext aext sidx)
open Refine.RangeKeys.Spec (cut)
open Refine.Maps
open alloc.collections.btree.map (BTreeMap)
variable {S : Suite} {O : Oracles} {R : Relay} [X : Ext]

theorem offer_spec (U : Runs X S O R) (b : record.Board) (K : Option chain_core.committee.Committee) (hK : ∀ y ∈ K, Formed y.members.val)
    (d : A48) (e : U64) (he : e.val + 1 < 2 ^ 64) (k : U8) (x : Option (Slice U8)) (hx : ∀ y ∈ x, y.val.length < 2 ^ 59) :
    b.offer K d e k x ⦃ r => r.map ownedOf = ((x.map bytesOf).map (byte k :: ·)).filter fun record => record.length = 1 ∨
      ∃ y ∈ K.map toCommittee, ((boardOf b).apply S O y (dig d) e.val record).isSome ⦄ := by
  have hw := U.wide
  unfold Wide at hw
  unfold record.Board.offer
  refine spec_bind (alloc.vec.Vec.push_spec _ _ (by simp; omega)) fun o ho => ?_
  rcases x with _ | x
  · simp
  have lx := hx x rfl
  simp only [branch_some, bind_tc_ok]
  step as ⟨s, hs⟩
  have lo : o.val.length = 1 := by simp [ho]
  step with vext o s (by rw [hs]; omega) as ⟨v, hv, lv⟩
  have ev : ownedOf v = byte k :: bytesOf x := by rw [ownedOf, hv, ho, hs]; simp
  simp only [Option.map_some, ← ev, Option.filter_some]
  split
  · exact (spec_ok _).2 (by rw [if_pos (by simp; left; scalar_tac)]; rfl)
  have n1 : ¬ v.val.length = 1 := by scalar_tac
  rcases K with _ | K
  · simp [n1]
  simp only [branch_some, bind_tc_ok]
  step with apply_spec U b K (hK K rfl) d e he v.deref (by simp [Small]; rw [hs] at lv; omega) as ⟨c, hc⟩
  rw [show bytesOf v.deref = ownedOf v by simp [bytesOf]] at hc
  cases c <;> simp [n1, ← hc]

variable (r : record.Records) (hr : RecordsGood r)
include hr
theorem build_spec (U : Runs X S O R) (L : U64) (parent : chain_core.header.Header) (a c : BTreeMap U64 (Slice U8) Global) (hL : 2 ≤ L.val)
    (hp : parent.height.val + 1 < 2 ^ 64) (ha : Rises a.items) (hc : Rises c.items) (hs : ∀ z ∈ a.items ++ c.items, z.2.val.length < 2 ^ 59) :
    r.build L parent a c ⦃ z => z.map ownedOf = (recordsOf r).build S O L.val (toHeader parent) (funOf bytesOf a) (funOf bytesOf c) ⦄ := by
  have := hr.1
  unfold record.Records.build Records.build
  step as ⟨h, hh⟩
  step with Refine.Chain.header_digest_spec U.chain as ⟨x, hx⟩
  step as ⟨o, ho⟩
  rw [← hx, blocks_dig, ← ho, show (toHeader parent).height.val + 1 = h.val from hh.symm]
  rcases o with _ | y
  · simp
  simp only [branch_some, bind_tc_ok]
  step as ⟨e, he⟩
  have : e.val + 1 < 2 ^ 64 := by
    have : h.val / L.val ≤ h.val / 2 := Nat.div_le_div_left hL (by norm_num)
    rw [he, epochOf]; scalar_tac
  step with Refine.Chain.domain_after_spec U.chain as ⟨d, hd⟩
  step as ⟨l, hl⟩
  obtain ⟨K, eK, hK, mK⟩ : ∃ K, (if l = true then ok none else core.option.Option.as_ref r.committee) = ok K ∧
      (∀ y ∈ K, Formed y.members.val) ∧ ∀ P : Committee → Prop, (∃ y ∈ K.map toCommittee, P y) ↔
        ¬ IsLast L.val h.val ∧ ∃ y ∈ (recordsOf r).committee, P y := by
    rw [← hl]
    cases l
    · exact ⟨r.committee, by cases r.committee <;> rfl, hr.2.2, fun P => by simp [recordsOf]⟩
    · exact ⟨none, rfl, by simp, by simp⟩
  have small {m : BTreeMap U64 (Slice U8) Global} (hm : ∀ z ∈ m.items, z ∈ a.items ++ c.items) (k : U64) :
      ∀ y ∈ look m.items (key k), y.val.length < 2 ^ 59 := fun y hy => hs _ (hm _ (mem_of_look hy))
  rw [eK, bind_tc_ok]
  step as ⟨o1, ho1⟩
  step with offer_spec U y.board K hK d e this record.RETIREMENT o1 (ho1 ▸ small (by simp +contextual) e) as ⟨o2, ho2⟩
  simp only [mK, ho1, hd, ← hx, key_scalar, he, record.RETIREMENT, show byte 2#u8 = 2 from rfl] at ho2
  simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, afterOf, funOf]
  rcases o2 with _ | v
  swap
  · exact (spec_ok _).2 (by erw [← ho2]; rfl)
  step as ⟨i, hi⟩
  step as ⟨o3, ho3⟩
  step with offer_spec U y.board K hK d e this record.CARD o3 (ho3 ▸ small (by simp +contextual) i) as ⟨o4, ho4⟩
  simp only [mK, ho3, hd, ← hx, key_scalar, hi, he, record.CARD, show byte 1#u8 = 1 from rfl] at ho4
  erw [← ho2, ← ho4]
  rcases o4 with _ | v
  · simp [lift, to_vec_eq, record.NOTHING, ownedOf, byte]
  · exact (spec_ok _).2 rfl

theorem resume_spec (hw : Wide) (x : A48) (K : chain_core.committee.Committee) (hK : Formed K.members.val)
    (hc : r.cards.items.length < 2 ^ 60) (height e : U64) (f : U64 × record.Board) : r.resume x height e f K ⦃ z =>
      recordsOf z = (recordsOf r).resume (dig x).1 height.val e.val (f.1.val, boardOf f.2) (toCommittee K) ∧ RecordsGood z ⦄ := by
  unfold Wide at hw
  obtain ⟨a, b⟩ := f
  unfold record.Records.resume
  simp only [uncurry_apply_pair]
  step with keep_spec r.cards _ _ hr.2.1 (by omega) as ⟨m, hm⟩
  have rm : Rises m.items := hm ▸ hr.2.1.filter _
  obtain ⟨m1, e1, r1, f1⟩ : ∃ m1, (if b.running.val.isEmpty = true then ok m else do
        let b1 ← bytes.bytes.Bytes.Insts.CoreCloneClone.clone b.running
        let (_, m2) ← BTreeMap.insert core.core.clone.CloneGlobal core.cmp.OrdU64 m e b1
        ok m2) = ok m1 ∧ Rises m1.items ∧ funOf bytesOf m1 = fun k => if k < e.val then funOf bytesOf r.cards k
          else if k = e.val ∧ (boardOf b).running ≠ [] then some (boardOf b).running else none := by
    have fm := funOf_keep bytesOf hm
    split
    · refine ⟨m, rfl, rm, fm.trans (funext fun k => ?_)⟩
      simp_all [Inside, boardOf, bytesOf]
    · obtain ⟨⟨_, m2⟩, e2, -, h2⟩ := spec_imp_exists (insert_spec core.core.clone.CloneGlobal core.cmp.OrdU64 m e rm b.running)
      refine ⟨m2, by simp [bytes.bytes.Bytes.Insts.CoreCloneClone.clone, e2], h2 ▸ rm.put _ _, (funOf_put _ h2).trans (funext fun k => ?_)⟩
      rw [fm]
      by_cases c : k = e.val <;> simp_all [Inside, boardOf, bytesOf, bytes_eq_nil]
  simp only [bytes.bytes.Bytes.is_empty, bind_tc_ok, e1]
  step as ⟨b1, hb1⟩
  refine spec_mono (note_record_spec ⟨r.blocks, some K, m1, (a, b1), r.asked⟩ ⟨hr.1, r1, by simpa using hK⟩ x height b false) fun z ⟨ez, gz⟩ => ⟨?_, gz⟩
  rw [ez, hb1]
  simp only [recordsOf, Records.resume, Records.note, f1, Option.map_some]

omit X in
theorem stalled_spec (e : U64) : r.stalled e ⦃ b z => (b, recordsOf z) = (recordsOf r).stalled e.val ∧ RecordsGood z ⦄ := by
  unfold record.Records.stalled Records.stalled
  show (if r.stored.2.retired = true then _ else _ : Result _) ⦃ _ ⦄
  split
  · exact (spec_ok _).2 ⟨by rw [if_pos (by assumption)], hr⟩
  · have e1 : core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU64 r.asked (some e) =
        ok (decide ((recordsOf r).asked = some e.val)) := by
      rcases ea : r.asked with _ | a <;>
        simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq, recordsOf, ea, UScalar.eq_equiv]
    rw [ne_of_eq (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqU64) e1, bind_tc_ok]
    exact (spec_ok _).2 ⟨by rw [if_neg (by assumption)]; simp [recordsOf], hr⟩

omit hr X in
theorem keeps (S O R) : Keeps S O R := fun U =>
  ⟨records_new_spec, fits_spec, found_spec, below_spec, find_spec, fun r hr =>
    ⟨by
      unfold record.Records.forget
      step as ⟨m, hm⟩
      refine ⟨?_, hr.1, by simp [hm], hr.2.2⟩
      simp only [recordsOf]; congr 1; funext k; simp [funOf, hm],
    (spec_ok (x := r.stored.2.next.val.isEmpty)).2 (by simp [recordsOf, boardOf, bytesOf, bytes_eq_nil]),
    fun e => ⟨by
      have := hr.2.1
      unfold record.Records.card
      step as ⟨o, ho⟩
      rw [show (recordsOf r).cards e.val = o.map bytesOf by rw [ho]; rfl]
      cases o <;> simp [bytes.bytes.Bytes.Insts.CoreCloneClone.clone], stalled_spec r hr e⟩,
    locked_spec r hr, fun L p a c => build_spec r hr U L p a c, fun x => ⟨by
      have := hr.1
      unfold record.Records.tested
      step as ⟨b, hb⟩
      rw [blocks_dig, hb]; simp, by
      have := hr.1
      unfold record.Records.board
      step as ⟨o, ho⟩
      rw [blocks_dig, ← ho]
      rcases o with _ | y
      · simp
      · simp only [branch_some, bind_tc_ok]
        step as ⟨b, hb⟩
        rw [hb]; rfl,
      note_record_spec r hr x, fun K hK hb hc =>
        ⟨resume_spec r hr U.wide x K hK hc, finalized_spec r hr U.wide x K hK hb hc⟩⟩⟩⟩

end Refine.ChainLocked
