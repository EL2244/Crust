import Refine.MoulinMajorityFull.Proof.BatchEarlyPartyShow
import Refine.MoulinMajorityFull.Proof.OnlinePure
import Refine.MoulinMajorityFull.Proof.PackedDealForm
import Refine.MoulinMajorityFull.Proof.PackedDealRunDefs
import Refine.MoulinMajorityFull.Proof.PackedGivenCalls
import Refine.MoulinMajorityFull.Proof.PackedRunPartyAt
import Refine.MoulinMajorityFull.Proof.PackedShapeLayoutRead
import MoulinMajority.Proof.Packed.SizeAll
open Refine.MoulinMajorityFull.Packed _root_.Rust MoulinMajority MoulinMajority.Check MoulinMajority.Packed
open Refine.MoulinMajorityFull.Audit
noncomputable section
namespace Refine.MoulinMajorityFull.PackedRun.Party
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Common
open Classical
open Moulin.Engine (nth)
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ)
variable [X : MoulinMajority.Rust.Ext] {G : Setup}
variable {x₀ x : link.Link} {H₀ H : Here G} {n : ℕ} (hS : Start x₀ H₀) (h : At x₀ H₀ n x H)
include hS h

theorem At.arcs : ArcsGood H := hS.arcs.keep h.frame.keys h.frame.runs h.frame.sid h.frame.t h.frame.party
theorem At.named : ∀ j ∈ (H.l.task.partyList ++ H.l.task.receiverList).erase H.l.party, H.streams j = some (arcOf H j H.l.party j, arcOf H j j H.l.party) := by
  have e : arcOf H = arcOf H₀ := by
    funext o i j
    unfold arcOf arcOne Link.streamId
    rw [h.frame.keys, h.frame.runs, h.frame.sid, h.frame.t, h.frame.party]
  rw [e, h.frame.named, h.frame.t, h.frame.party]; exact hS.named
theorem At.runs : ∀ j ∈ H.l.task.partners H.l.party, (H.runs j).length = 64 := by
  rw [h.frame.t, h.frame.party, h.frame.runs]; exact hS.runs
theorem At.partner {j : Party G} (m : j ∈ H.l.task.parties) (ne : j ≠ H.l.party) : j ∈ H.l.task.partners H.l.party := by
  rw [Task.partners, if_pos (.inr (h.frame.t ▸ hS.packed.packed))]
  exact (List.mem_erase_of_ne ne).2 (List.mem_append_left _ ((Finset.mem_sort _).2 m))
theorem At.keysOf {j : Party G} (m : j ∈ H.l.task.partners H.l.party) : H.own.streams j = (arcOf H j H.l.party j, arcOf H j j H.l.party) := by
  simp [Here.own, h.named hS j (other_of_partner m)]
theorem At.ready : DealReady x H .shows := by
  have ht : Ok H.l.task := h.frame.t ▸ hS.packed
  have c := h.count
  have nm : NamedArcs H := fun j m => by
    have e (a b : Party G) : arcOf H j a b = arcAt H j a b := by funext u k; simp only [arcOf, arcAt, arcOne_eq]
    rw [h.named hS j (other_of_partner m), e, e]
  obtain ⟨n0, n1, n2, n3, n4, n5, -⟩ := (Packed.sizes G _ ht).counts
  have sz := (Packed.sizes G _ ht).sizes
  have w : 2 ≤ Packed.width H.l.task := by unfold Packed.width; unfold deg at sz; omega
  have p {a : ℕ} (ha : a ≤ 2 ^ 21) : ceilDiv a (Packed.width H.l.task) < 2 ^ 21 := by
    unfold ceilDiv
    refine Nat.div_lt_of_lt_mul ?_
    have := Nat.mul_le_mul_right (2 ^ 21 - 1) w
    rw [show 2 ^ 21 = 2 ^ 21 - 1 + 1 from rfl, Nat.mul_succ]; omega
  refine ⟨ht.setup, h.frame.t ▸ hS.fits, h.link, nofun, by omega, ht, ⟨dealArcs_of nm false, dealArcs_of nm true⟩, fun j m z mz => ?_, h.runs hS, hS.wide⟩
  have ne := ne_of_partner ht.task m
  have A := h.arcs hS
  have cov : coverDealings H.l.task < 2 ^ 21 := by
    have a := mixing_le ht; have b := tied_le ht
    have s : start H.l.task 12 ≤ 2 ^ 21 := by
      have e : (Packed.count H.l.task false).1 = rest H.l.task false + start H.l.task 11 + 24 := rfl
      have := Nat.mul_le_mul_right (Packed.count H.l.task false).1 sz.2.1
      have := (Packed.sizes G _ ht).units.2.2.2.1
      have B : polysPerVector H.l.task ≤ 11 * 128 * 32 := Nat.mul_le_mul (Nat.mul_le_mul_left _ (bounds ht).2.2.2.2.2.2.2.1) (Packed.attempts_bounds ht).2
      rw [start_12]; omega
    have : ceilDiv (start H.l.task 12) (Packed.width H.l.task) ≤ 2 ^ 20 := by
      unfold ceilDiv
      refine Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul ?_)
      have := Nat.mul_le_mul_right (2 ^ 20) w
      rw [Nat.mul_succ]; omega
    unfold coverDealings; omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mz
  rcases mz with rfl | rfl | rfl | rfl
  · exact ⟨A.runStream m ne (.inl ⟨rfl, rfl⟩) (u := .point false) (fun _ _ => rfl) (p n4), A.runStream m ne (.inr ⟨rfl, rfl⟩) (u := .point false) (fun _ _ => rfl) (p n4)⟩
  · exact ⟨A.runStream m ne (.inl ⟨rfl, rfl⟩) (u := .point true) (fun _ _ => rfl) (p n1), A.runStream m ne (.inr ⟨rfl, rfl⟩) (u := .point true) (fun _ _ => rfl) (p n1)⟩
  · exact ⟨A.runStream m ne (.inl ⟨rfl, rfl⟩) (u := .point true) (fun _ _ => rfl) (p (by omega)),
      A.runStream m ne (.inr ⟨rfl, rfl⟩) (u := .point true) (fun _ _ => rfl) (p (by omega))⟩
  · exact ⟨A.runStream m ne (.inl ⟨rfl, rfl⟩) (u := .deal false) (fun _ _ => rfl) cov, A.runStream m ne (.inr ⟨rfl, rfl⟩) (u := .deal false) (fun _ _ => rfl) cov⟩
theorem At.seeded (hr : H.l.party ∈ H.l.task.rounders) : Audit.Seeded H := by
  have := hS.seeded (by rwa [← h.frame.party, ← h.frame.t])
  unfold Audit.Seeded; rw [h.frame.seeds, h.frame.t]; exact this
theorem At.rounder (h3 : 3 ≤ n) (hr : H.l.party ∈ H.l.task.rounders) : Audit.Rounder X.toTables H := by
  have ht : Ok H.l.task := h.frame.t ▸ hS.packed
  have c := (Packed.sizes G _ ht).units.2.2.2.2.2.2
  have part (j) (m : j ∈ H.l.task.rounders.erase H.l.party) : j ∈ H.l.task.partners H.l.party :=
    h.partner hS (dealers_subset _ (rounders_subset ht.setup ht.task (Finset.mem_of_mem_erase m))) (Finset.ne_of_mem_erase m)
  have one (j) (m : j ∈ H.l.task.partners H.l.party) (a b : Party G) (u : Bool) : arcOne H j a b .rounding u =
      drawnOf u (Audit.padStream X.toTables H (if u then "field pad" else "round pad") j a b) := by
    have : (H.l.streamId a b .rounding u).input = some (if u then "field pad" else "round pad", [MoulinMajority.le 2 (H.l.task.number a), MoulinMajority.le 2 (H.l.task.number b), MoulinMajority.le 2 0]) := by
      rw [Link.streamId, ← le_two_mod (H.l.task.number a), ← le_two_mod (H.l.task.number b)]; cases u <;> rfl
    rw [arcOne, if_neg nofun, if_pos m, this]; rfl
  refine ⟨h.seeded hS hr, fun j m => h.runs hS j (part j m), fun j m k => ?_, fun j m => ?_, h.dither h3 hr⟩
  · rw [h.keysOf hS (part j m)]
    exact ⟨by simp only [arcOf, one j (part j m)]; rfl, by simp only [arcOf, one j (part j m)]; rfl⟩
  · have e : min H.l.party j = H.l.party ∧ max H.l.party j = j ∨ min H.l.party j = j ∧ max H.l.party j = H.l.party :=
      (le_total H.l.party j).imp (fun u => ⟨min_eq_left u, max_eq_right u⟩) fun u => ⟨min_eq_right u, max_eq_left u⟩
    exact ⟨(h.arcs hS).run (part j m) e (u := .rounding) (b := false) (fun _ _ => rfl) (by omega),
      (h.arcs hS).run (part j m) e (u := .rounding) (b := true) (fun _ _ => rfl) (by omega)⟩
theorem At.place : H₀.l.task.partyList[x.place.val]? = some H₀.l.party := by
  have := h.link.place
  have new := (Packed.sizes G _ hS.packed).sizes.2.2.2.2.2.2.2.2.2
  rw [partyOfPlace_eq, h.frame.t, h.frame.party] at this
  simpa [allParties, Task.receiverList, new] using this

theorem rounded_law (h3 : 3 ≤ n) {cls} (hc : ClassReads cls (G.params H₀.l.task.committee)) {on} (ho : RoundsOn H₀.l.task (partyViews G) cls H on)
    (cx : Slice field.Fp) (mq : Slice field.Fq) (hk : H₀.l.party ∈ H₀.l.task.signers →
      Audit.Tab IsP cx.val (2816 * H₀.l.task.candidates) (fun j => (nonceMask H₀.l.task H₀.l.party H.own j).1) ∧
      Audit.Tab IsQ mq.val (2816 * H₀.l.task.candidates) fun j => (nonceMask H₀.l.task H₀.l.party H.own j).2) :
    on.field x cx mq ⦃ v => bytes v.val = if H₀.l.party ∈ H₀.l.task.rounders then
      MoulinMajority.pack [(true, 2816 * H₀.l.task.candidates)] (H₀.l.task.plan.roundingMessage H₀.l.task H₀.l.party H.own) else [] ⦄ := by
  have R := h.rounder hS h3
  have ht := hS.packed
  rw [← h.frame.t, ← h.frame.party] at *
  obtain ⟨-, -, -, -, -, -, -, s1, s2, new⟩ := (Packed.sizes G _ ht).sizes
  by_cases c : H.l.party ∈ H.l.task.rounders
  · obtain ⟨a, b⟩ := hk (s1 (s2 c))
    exact Audit.field_meets h.link ht.setup ht.task new (Packed.attempts_bounds ht).2 R on ⟨ho.1 ▸ Audit.ClassReads.is hc, ho.2.1, ho.2.2.1, ho.2.2.2⟩ _
      cx mq (by rw [Plan.cx_packed ht.packed]; exact a) (by rw [Plan.cx_packed ht.packed]; exact b)
  · unfold audit.Rounding.field
    simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
    refine spec_bind (Audit.rounds_spec (Audit.rounders_of h.link.group ht.setup ht.task) x.place) fun b hb => ?_
    rw [hb, if_neg (by simpa using (Audit.place_rounds h.link ht.setup ht.task).1.not.2 c), if_neg c]
    exact (spec_ok _).2 rfl
theorem entries_law (h4 : 4 ≤ n) {cls} (hc : ClassReads cls (G.params H₀.l.task.committee)) {d : audit.Drawn} (pts : dealt.Points)
    (hd : Audit.DrawnIs d H₀.l.task (H.reply 3).audited (H.reply 3).rows)
    (h1 : Audit.Tab IsP (show alloc.vec.Vec field.Fp from pts.kept).val (2816 * H₀.l.task.candidates) fun j => (nonceMask H₀.l.task H₀.l.party H.own j).1)
    (h2 : Audit.Tab IsQ (show alloc.vec.Vec field.Fq from pts.kept_q).val (2816 * H₀.l.task.candidates) fun j => (nonceMask H₀.l.task H₀.l.party H.own j).2) :
    d.entries x cls pts ⦃ v => owned v.val = [if H₀.l.party ∈ H₀.l.task.rounders then (partyViews G).seeds H else [],
      MoulinMajority.pack [(false, 40), (true, 40)] (H₀.l.task.plan.audit H₀.l.task H₀.l.party H.own (H.reply 3)).toCoordinator] ⦄ := by
  have R := h.seeded hS
  have ht := hS.packed
  rw [← h.frame.t, ← h.frame.party] at *
  rw [show (partyViews G).seeds H = ((H.reply 3).audited.sort (· ≤ ·)).flatMap (H.seeds.getD · []) by rw [← (h.audited h4).1]; rfl]
  exact Audit.entries_meets h.link ht.setup ht.task R hd hc _ pts (by rw [Plan.cx_packed ht.packed]; exact h1)
    (by rw [Plan.cx_packed ht.packed]; exact h2) le_rfl le_rfl
theorem shown_law (h17 : n ≤ 17) {q m} (hq : Prog.Is q m) (hf : H₀.l.party ∈ H₀.l.task.dealers → m.follows = false)
    (hl : m.landed = m.values.length) (hw : m.waiting = 256 * H₀.l.task.attempts) :
    link.Link.Insts.Moulin_majority_fullPrepRunning.revealed x q ⦃ v => bytes v.val = if H₀.l.party ∈ H₀.l.task.dealers then MoulinMajority.pack [(false, 256 * H₀.l.task.attempts)]
      (H.own.padded H₀.l.task H₀.l.party n (256 * H₀.l.task.attempts) fun j => (m.boarding (m.path 0)).getD j 0) else [] ⦄ := by
  obtain ⟨c1, c2⟩ := h.count
  have t32 := (Packed.attempts_bounds hS.packed).2
  have M : MRel .shows H.bare H₀.l.task H₀.l.party x H := ⟨⟨h.link, by omega, rfl, h.short⟩, h.frame.t, h.frame.party, h.frame.start.trans hS.start,
    hS.fits, h.arcs hS, fun _ f hf => showArcs_of_named hS.fits.ok H f hf fun j m => h.named hS j (by
      have := (dealers_nodup _).mem_erase_iff.1 m
      exact (List.mem_erase_of_ne this.1).2 (List.mem_append_left _ ((Finset.mem_sort _).2 (dealers_subset _ (List.mem_toFinset.2 this.2))))),
    by rw [h.frame.runs]; exact hS.runs, h.frame.attempts.trans hS.attempts, by rw [h.frame.seeds, h.frame.runs]; exact hS.showLen,
    fun b => by rw [h.frame.keys]; exact hS.keys (h.frame.bare ▸ b)⟩
  obtain ⟨v, e, hv⟩ := party_shown hS.fits.ok .shows nofun _ _ _ x H q m M hq ⟨_, by omega, fun m' hm' => by
    obtain ⟨a1, a2, a3, a4, a5⟩ := shown_agrees hq hm'
    refine ⟨fun d => a1.trans (hf d), by rw [a2, a3, hl], by rw [a4, hw]; omega, ?_⟩
    show (if H₀.l.party ∈ H₀.l.task.dealers then MoulinMajority.pack [(false, m.waiting)] (H.own.padded H₀.l.task H₀.l.party (H.l.n + 1) m.waiting
      fun j => (m.boarding (m.path 0)).getD j 0) else []) = _
    split
    · next d => rw [a4, a5 (hf d)]
    · rfl⟩
  rw [e]
  exact (spec_ok _).2 (by rw [(hv.2 m hq).2.2.2, hw, c1])
end Refine.MoulinMajorityFull.PackedRun.Party
