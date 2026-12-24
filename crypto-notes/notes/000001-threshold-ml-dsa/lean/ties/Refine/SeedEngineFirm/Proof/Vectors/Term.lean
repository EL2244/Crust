import Refine.SeedEngineFirm.Proof.Vectors.TermValues
import Refine.SeedEngineFirm.Proof.Vectors.Part
/-! # The term of a sender -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Vectors
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Finset (range Ico)
variable {P : Plan} {s : store.Store} {x : Mem} {l : Load} {r : ℕ}

theorem getD_range {R : Type} [Zero R] {n i : ℕ} (f : ℕ → R) (h : i < n) : ((List.range n).map f).getD i 0 = f i := by
  simp [List.getD_eq_getElem?_getD, h]
theorem Holding.eq {R : Type} {M n : ℕ} {ρ : U32 → R} {w g} (h : Holding M ρ n w g) : w.map ρ = (List.range n).map g := by
  refine List.ext_getElem (by simp [h.1]) fun i a b => ?_
  have hi : i < w.length := by simpa using a
  simpa [getElem!_pos w i hi] using h.2.2 i (h.1 ▸ hi)

theorem bundle_term (W : Words64) (ht : Valid P.terms) {S most} (hB : IsBundle P l S most) {a} (ha : IsLoad a l) (j : Usize)
    (hj : j.val < P.terms.n.val) (hp : ∀ e ∈ S, Parted P s x l.ring e.1) :
    bundle.firm.term P s a j ⦃ d => IsPoints (deg P) l.ring l.count d (termOf P x.points l j.val) ⦄ := by
  have hc := class_at ha.1
  have e1 : l.carry = carryOf a.carry := congrArg Load.carry ha.2
  have e2 : l.ring = a.ring := congrArg Load.ring ha.2
  have e3 : l.count = a.ask.count.val := congrArg Load.count ha.2
  have e4 : l.slots = (a.ask.slots.1.val, a.ask.slots.2.val) := congrArg Load.slots ha.2
  have car := hB.carry
  unfold bundle.firm.term bundle.firm.wide_term termOf
  rw [car] at e1 ⊢
  cases c : a.carry <;> rw [c] at e1 <;> cases e1
  rename_i steps
  have hB : IsBundle P l (triples steps.deref.val) most := by rw [deref_val]; exact hB
  have hp : ∀ e ∈ triples steps.deref.val, Parted P s x l.ring e.1 := by rw [deref_val]; exact hp
  have ev : triples steps.deref.val = steps.val.map fun a => (a.1.val, a.2.1.val, a.2.2.val) := by rw [deref_val]; rfl
  simp only [class_eq, bind_tc_ok, ← ev]
  obtain (e | e | e) | ⟨n, e, -⟩ := hB.ring <;> rw [e] at hc hp ⊢
  · rw [decide_eq_false (by simp [hc, classAt, classOf]), decide_eq_true (show _ = firm.pads.Class.Bits from hc), if_neg Bool.false_ne_true, if_pos rfl]
    refine spec_bind (bit_term_spec W ht _ hB e hp a.ask e3.symm e4.symm j hj) fun v hv =>
      (spec_ok _).2 ⟨⟨rfl, hv.1, hv.2.1, Eq.trans (List.map_congr_left fun i hi => ?_) hv.2.2⟩, nofun⟩
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [laid, joined, Vec.ks, List.flatMap_map]
    rw [getD_range _ (List.mem_range.1 hi)]; rfl
  · have cnt : a.ask.count.val = most := by rw [← e3, hB.count, e]; rfl
    rw [decide_eq_false (by simp [hc, classAt, classOf]), decide_eq_false (by simp [hc, classAt, classOf]), if_neg Bool.false_ne_true,
      if_neg Bool.false_ne_true]
    refine spec_bind (residue_term_spec (v := fun p => (masked x.points (step P p) .none).qs) computesQ ht _ hB
      (fun u hu => spec_mono (hp u hu) fun d c => ⟨c.1.residuesIn.1, c.1.residuesIn.2.1, c.1.residuesIn.2.2 c.2⟩) a.ask
      (by simp [hc, classAt, classOf]) cnt e4.symm j hj (·.q) fun _ _ c => by rw [hc] at c; exact c) fun v hv => (spec_ok _).2 ?_
    rw [e3, cnt]
    exact ⟨⟨rfl, hv.1, hv.2.1, hv.eq.trans (by simp only [laid, joined, Vec.qs, List.flatMap_map]; rfl)⟩, nofun⟩
  · have cnt : a.ask.count.val = most := by rw [← e3, hB.count, e]; rfl
    rw [decide_eq_false (by simp [hc, classAt, classOf]), decide_eq_false (by simp [hc, classAt, classOf]), if_neg Bool.false_ne_true,
      if_neg Bool.false_ne_true]
    refine spec_bind (residue_term_spec (v := fun p => (masked x.points (step P p) .none).ss) computesS ht _ hB
      (fun u hu => spec_mono (hp u hu) fun d c => ⟨c.1.tenIn.1, c.1.tenIn.2.1, c.1.tenIn.2.2 c.2⟩) a.ask
      (by simp [hc, classAt, classOf]) cnt e4.symm j hj (·.s) fun _ _ c => by rw [hc] at c; exact c) fun v hv => (spec_ok _).2 ?_
    rw [e3, cnt]
    exact ⟨⟨rfl, hv.1, hv.2.1, hv.eq.trans (by simp only [laid, joined, Vec.ss, List.flatMap_map]; rfl)⟩, nofun⟩
  · rw [decide_eq_true (show _ = firm.pads.Class.Wide from hc), if_pos rfl, bits_eq (e2 ▸ e), bind_tc_ok]
    refine spec_bind (wide_bundle_spec W ht _ hB e hp a.ask e3.symm e4.symm j hj) fun v hv => (spec_ok _).2 ⟨v, rfl, hv.1, ?_⟩
    rw [pointsZ_eq]
    refine congrArg (Vec.two n.val) (List.map_congr_left fun i hi => ?_)
    rw [hv.2 i (List.mem_range.1 hi)]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [laid, joined, Vec.ls, map_readAt_self, List.flatMap_map]
    rw [getD_range _ (List.mem_range.1 hi)]; rfl

/-- **term,** from the parts of the places of a vector and the rules on further parts. -/
theorem term_spec (W : Words64) (h : Spaced P) (hs : Stands P s x) (h1 : 1 ≤ r) (h2 : r ≤ rounds P) (hl : l ∈ loads P r) {a} (ha : IsLoad a l)
    (j : Usize) (hj : j.val < P.terms.n.val) (hU : l.senders < 2 ^ P.terms.n.val) (kind : l.Packed ∨ l.Plain ∧ P.run ∧ l.ring = .Bit)
    (hp : ∀ e ∈ l.places P, Parted P s x l.ring e.1)
    (more : ∀ p, l.carry = .plain p → (step P p).slot.val < P.terms.slots.val ∧ ∀ a ∈ (step P p).parts.val,
      IsWire P a.val .Bit (step P p).count.val ∧ (node P a.val).slot.val < P.terms.slots.val ∧ (x.points a.val).There) :
    bundle.firm.term P s a j ⦃ d => IsPoints (deg P) l.ring l.count d (termOf P x.points l j.val) ⦄ := by
  obtain c | ⟨c, run, hb⟩ := kind
  · obtain ⟨S, most, hB⟩ := packed_is h h1 h2 hl c
    exact bundle_term W h.terms.1 hB ha j hj fun e he => hp e (by rw [Load.places, hB.carry]; exact he)
  obtain ⟨p, one, car, cnt, -, small, -⟩ := plain_is h h1 h2 hl c run hb
  have hc := class_at ha.1
  have e1 : l.carry = carryOf a.carry := congrArg Load.carry ha.2
  have e3 : l.count = a.ask.count.val := congrArg Load.count ha.2
  have hp := hp _ (by rw [one.places]; exact List.mem_singleton_self _)
  obtain ⟨m1, m2⟩ := more p car
  have lt := one.place.1
  rw [one.senders] at hU
  unfold bundle.firm.term termOf
  rw [car] at e1 ⊢
  rw [hb] at hc hp ⊢
  cases c : a.carry <;> rw [c] at e1 <;> cases e1
  rename_i p
  simp only [class_eq, bind_tc_ok]
  rw [decide_eq_false (by simp [hc, classAt, classOf]), decide_eq_true (show _ = firm.pads.Class.Bits from hc), if_neg Bool.false_ne_true, if_pos rfl]
  refine spec_bind (step_at p lt) ?_
  rintro _ rfl
  refine spec_bind (plain_term_spec W h.terms.1 hs hp a.ask.count j (e3 ▸ cnt) small hj hU m1 m2) ?_
  rintro v ⟨y, g1, g2⟩
  rw [e3, ← g2]
  exact (spec_ok _).2 ⟨⟨rfl, g1⟩, nofun⟩

/-- The same on a plan that keeps the rules on places. -/
theorem term_carried (W : Words64) (h : Carried P) (h1 : 1 ≤ r) (h2 : r ≤ rounds P) {a} (hl : l ∈ loads P r) (ha : IsLoad a l)
    (hi : InPoints P l) (j : Usize) (hs : Stands P s x) (hj : j.val < P.terms.n.val) (kind : l.Packed ∨ l.Plain)
    (read : ∀ e ∈ l.places P, Readable x (step P e.1)) :
    bundle.firm.term P s a j ⦃ d => IsPoints (deg P) l.ring l.count d (termOf P x.points l j.val) ⦄ := by
  have sp := spaced h.laid
  by_cases c : l.Packed
  · obtain ⟨S, most, hB⟩ := packed_is sp h1 h2 hl c
    refine bundle_term W sp.terms.1 hB ha j hj fun e he => ?_
    obtain ⟨p1, p2, p3, -⟩ := hB.places e he
    obtain ⟨k, ek, -⟩ := Option.map_eq_some_iff.1 p3
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hk, -⟩ := h.framed.steps _ p1
    rw [Parted, ← p2]
    exact parts W P s x h hs _ p1 (hk k ek).2.2.2.1 (p2 ▸ hB.ring.imp_right fun ⟨n, d, _⟩ => ⟨n, d⟩)
      (read e (by rw [Load.places, hB.carry]; exact he))
  obtain ⟨q, car⟩ := kind.resolve_left c
  obtain ⟨d, run, hb⟩ := (hi.resolve_left c).resolve_left fun ⟨p, e⟩ => by rw [car] at e; cases e
  obtain ⟨p, one, car', -, -, -, no⟩ := plain_is sp h1 h2 hl d run hb
  have rd := read _ (by rw [one.places]; exact List.mem_singleton_self _)
  have bit : (step P p).ring = .Bit := one.ring ▸ hb
  obtain ⟨-, -, -, -, -, -, u, slot, -, -, hparts, -, -, -, -, -, -, -, hk⟩ := h.framed.steps _ one.place.1
  refine term_spec W sp hs h1 h2 hl ha j hj ?_ (.inr ⟨d, run, hb⟩) (fun e he => ?_) fun p' e => ?_
  · rw [one.senders, ← u]; exact Nat.and_le_right.trans_lt h.framed.preparers_lt
  · rw [one.places, List.mem_singleton] at he
    subst he
    rw [Parted, one.ring]
    refine parts W P s x h hs _ one.place.1 (Option.isSome_iff_ne_none.2 fun e => ?_) (.inl (.inl bit)) rd
    cases k : (step P p).kind <;> rw [k] at hk no <;>
      first | exact (no _).1 rfl | exact (no _).2 rfl | exact hk.2 e bit | simp [bit] at hk
  · cases car'.symm.trans e
    exact ⟨slot, fun w hw => ⟨bit ▸ (hparts.2 w hw).2.2.2.2.1, (h.framed.nodes _ (hparts.2 w hw).2.2.2.2.1.1).2.2.2.1, rd.2.1 w hw⟩⟩

end Refine.SeedEngineFirm.Proof.Vectors
