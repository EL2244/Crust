import Refine.StatelessKeygen.Proof.Coord.CircuitCheck
import Refine.StatelessKeygen.Proof.Coord.CircuitLines
import Refine.StatelessKeygen.Proof.Coord.ListsTake
import Refine.StatelessKeygen.Proof.Coord.ListsChosen
/-! # Weighing the replies of a round -/
noncomputable section
namespace Refine.StatelessKeygen.Coord
open Aeneas Aeneas.Std Result ControlFlow Common Rust Classical nunatak_stateless keygen.coordinator Aeneas.Std.WP
open Refine.Stateless (Words64)

variable [Outside] {C : Calls} {S : Certs} {B : ℕ} {o c : Coordinator}

theorem take_final_goes (law : Laws C) (w : Words64) (h : Goes S B o c) (hB : B + 12 < 2 ^ 32) (j : Usize) (s g b)
    (hj : j.val < 4) (hr : GoodReply (.Final s g)) :
    circuit.Coordinator.take_final c j s g b ⦃ _ c' => Goes S (B + 12) o c' ⦄ := by
  unfold circuit.Coordinator.take_final
  step with final_holds_spec law c j s.deref h.shape.circuit as ⟨y⟩
  step as ⟨_⟩
  split
  · step as ⟨x, back, _, eb⟩
    step as ⟨a1, e1⟩
    refine spec_bind (Pₘ := fun x => x.1 = { c.dealt with unseen := x.1.unseen } ∧ x.2 = { c.chosen with holders := x.2.holders })
      (by split <;> step*) ?_
    rintro ⟨d, k⟩ ⟨ed, ek⟩
    simp only [uncurry_apply_pair]
    have g1 : Goes S B o { c with dealt := d, chosen := k, circuit := { c.circuit with finals := a1 } } := by
      dsimp only at ed ek
      rw [ed, ek]
      exact h.of { h.shape with
        dealt := { h.shape.dealt with }, chosen := { h.shape.chosen with }
        circuit := { h.shape.circuit with finals := by rw [e1, eb]; exact all_some h.shape.circuit.finals hr.1 _ _ } }
    refine spec_bind (keep_all_given_spec law w g1.shape hB j g.deref hj (by simpa using hr.2)) fun c1 e => ?_
    exact then_true (reach_goes (g1.of e.2 (by rw [e.1]) (by rw [e.1]) (by rw [e.1]) (by rw [e.1]) (by rw [e.1])
      (by rw [e.1]) (by rw [e.1])) j _ hj)
  · exact (spec_ok _).2 (h.mono (by omega))

theorem weigh_goes (law : Laws C) (w : Words64) (h : Goes S B o c) (hB : B + 16 < 2 ^ 32) (j : Usize) (a : Ask)
    (r : Option keygen.wire.Reply) (hj : j.val < 4) (ha : GoodAsk a) (hr : ∀ x ∈ r, GoodReply x) (hs : WithinReply S r) :
    Coordinator.weigh c j a r ⦃ _ c' => Goes S (B + 16) o c' ⦄ := by
  have no : (ok (false, c) : Result (Bool × Coordinator)) ⦃ _ c' => Goes S (B + 16) o c' ⦄ := (spec_ok _).2 (h.mono (by omega))
  have up {m : Result (Bool × Coordinator)} {D : ℕ} (hm : m ⦃ _ c' => Goes S D o c' ⦄) (hD : D ≤ B + 16 := by omega) :
      m ⦃ _ c' => Goes S (B + 16) o c' ⦄ := spec_mono hm fun _ g => g.mono hD
  have next {m : Result (Bool × Coordinator)} {D : ℕ} (hm : m ⦃ _ c' => Shape D c' ∧ Once S c c' ⦄) (hD : D ≤ B + 16 := by omega) :
      m ⦃ _ c' => Goes S (B + 16) o c' ⦄ := spec_mono hm fun _ g => (h.next g).mono hD
  have complaint (x) (hx : GoodComplaint x) : lists.Coordinator.take_complaint c j x ⦃ _ c' => Goes S (B + 16) o c' ⦄ :=
    spec_mono (take_complaint_spec (S := S) law w h.shape (by omega) j x hj hx) fun _ g => (h.next ⟨g.1, g.2.1⟩).mono (by omega)
  unfold Coordinator.weigh
  rcases r with _ | r
  · exact no
  replace hr := hr r rfl
  cases r with
  | Hello x => cases a <;> first | exact no | exact next (take_hello_spec law w h.shape (by omega) j x hj hr)
  | Deal d => cases a <;> first | exact no | exact next (take_deal_spec law w h.shape (by omega) j d hj hr)
  | Accept s p => cases a <;> first | exact no | exact next (take_accept_spec law w h.shape (by omega) j _ s p hj hr)
  | Complaint x => cases a <;> first | exact no | exact complaint x hr
  | Missing l => cases a <;> first | exact no | exact next (take_missing_spec law w h.shape (by omega) j hj)
  | Forward f => cases a <;> first | exact no | exact next (take_forward_spec law w h.shape (by omega) j _ f hj ha hr)
  | Commit s p => cases a <;> first | exact no | exact up (take_commit_goes law h j _ s p hj hr)
  | Proof p t => cases a <;> first | exact no | exact up (take_proof_goes law h j p t hj hr)
  | Complain l => cases a <;> first | exact no | exact up (take_complain_goes h j _ hj (by simpa using hr.2))
  | ProofSig s => cases a <;> first | exact no | exact up (take_signature_goes law h j s hj hr)
  | Ends v t => cases a <;> first | exact no | exact up (take_ends_goes h j v t hj hr)
  | Vector v t => cases a <;> first | exact no | exact up (take_vector_goes h j _ v t hj (by simp) hr)
  | Final s g => cases a <;> first | exact no | exact up (take_final_goes law w h (by omega) j s g _ hj hr)
  | Given g => exact no
  | Marks m s l =>
    refine spec_bind (take_marks_spec law w h.shape (by omega) j m s l hj hr hs) ?_
    rintro ⟨taken, c1⟩ g
    replace g := h.next g
    simp only [uncurry_apply_pair]
    step as ⟨before⟩
    refine spec_bind (take_last_spec (S := S) law w g.shape (by omega) j m s l hj hr) ?_
    rintro ⟨b, c2⟩ g2
    replace g2 := (g.next g2).mono (show B + 2 ≤ B + 16 by omega)
    simp only [uncurry_apply_pair]
    step*

theorem handed_goes (h : Goes S B o c) (j : Usize) (hj : j.val < 4) (b : Bool) :
    (if b = true then ok c else lists.Coordinator.handed c j) ⦃ c' => Goes S B o c' ⦄ := by
  split
  · exact (spec_ok _).2 h
  · refine spec_mono (handed_spec c j hj) fun _ e => ?_
    rw [e]
    exact h.of { h.shape with
      dealt := { h.shape.dealt with }, chosen := { h.shape.chosen with }
      circuit := { h.shape.circuit with check := { h.shape.circuit.check with } } }

theorem weigh_whole_goes (law : Laws C) (w : Words64) (h : Goes S B o c) (hB : B + 16 < 2 ^ 32) (j : Usize) (a : Ask)
    (r : Option keygen.wire.Reply) (b : Bool) (hj : j.val < 4) (ha : GoodAsk a) (hr : ∀ x ∈ r, GoodReply x)
    (hs : WithinReply S r) : Coordinator.weigh_whole c j a r b ⦃ _ c' => Goes S (B + 16) o c' ⦄ := by
  have on : (do
      let self1 ← if b = true then ok c else lists.Coordinator.handed c j
      Coordinator.weigh self1 j a r) ⦃ _ c' => Goes S (B + 16) o c' ⦄ :=
    spec_bind (handed_goes h j hj b) fun _ g => weigh_goes law w g hB j a r hj ha hr hs
  unfold Coordinator.weigh_whole
  rcases r with _ | r
  · exact (spec_ok _).2 (h.mono (by omega))
  cases r with
  | Complaint x =>
    exact spec_mono (take_complaint_spec (S := S) law w h.shape (by omega) j x hj (hr _ rfl)) fun _ g =>
      (h.next ⟨g.1, g.2.1⟩).mono (by omega)
  | Missing l => exact spec_mono (take_missing_spec law w h.shape (by omega) j hj) fun _ g => (h.next g).mono (by omega)
  | Complain l =>
    refine spec_bind (handed_goes h j hj b) fun c1 g => ?_
    step as ⟨i, _⟩
    split
    · exact spec_mono (take_complain_goes g j _ hj (by simpa using (hr _ rfl).2)) fun _ g => g.mono (by omega)
    · exact weigh_goes law w g hB j a _ hj ha hr hs
  | _ => exact on

theorem weigh_one_goes (law : Laws C) (w : Words64) (h : Goes S B o c) (hB : B + 18 < 2 ^ 32) (j : Usize) (a : Ask) (b : Bool)
    (hj : j.val < 4) (ha : GoodAsk a) : Coordinator.weigh_one c j a b ⦃ c' => Goes S (B + 18) o c' ⦄ := by
  have big := usize_big
  unfold Coordinator.weigh_one
  step as ⟨_, back, _, eb⟩
  step as ⟨x, back1, ex, eb1⟩
  step as ⟨y, _⟩
  obtain ⟨g0, hs, hr⟩ := h.taken j (by simpa using hj)
  rw [← ex] at hs hr
  have g1 : Goes S B o { c with asked := back none, replies := back1 none } := by
    rw [eb, eb1]
    exact g0.of { g0.shape with asked := all_set h.shape.asked (by simp) j }
  refine spec_bind (Pₘ := fun x => Goes S (B + 16) o x.1) ?_ ?_
  · split
    · exact spec_bind (weigh_whole_goes law w g1 (by omega) j a x b hj ha hr hs) fun ⟨_, _⟩ g => (spec_ok _).2 g
    · exact spec_bind (weigh_goes law w g1 (by omega) j a x hj ha hr hs) fun ⟨_, _⟩ g => (spec_ok _).2 g
  rintro ⟨c1, passed⟩ g
  dsimp only at g
  simp only [uncurry_apply_pair]
  step as ⟨_⟩
  refine spec_bind (Pₘ := Goes S (B + 17) o) ?_ fun c2 g2 => ?_
  · split
    · exact (spec_ok _).2 (g.mono (by omega))
    step as ⟨i, hi⟩
    step as ⟨f, ef⟩
    step as ⟨i1, e1⟩
    have hf : ∀ x ∈ f.val, x.val ≤ B + 16 := g.shape.fails f (ef ▸ List.getElem_mem _)
    have := hf i1 (e1 ▸ List.getElem_mem _)
    step as ⟨i2, e2⟩
    step as ⟨f1, back2, ef1, eb2⟩
    step as ⟨f2, ef2⟩
    step as ⟨b1, _⟩
    refine spec_bind (Pₘ := fun _ => True) (by split <;> step*) fun b2 _ => ?_
    step as ⟨a3, _⟩
    have g' := g.mono (show B + 16 ≤ B + 17 by omega)
    refine g'.of { g'.shape with fails := ?_ }
    rw [eb2, ef2]
    exact all_set g'.shape.fails (all_set (g'.shape.fails f1 (ef1 ▸ List.getElem_mem _)) (by omega) _) _
  step as ⟨b1⟩
  have g' := g2.mono (show B + 17 ≤ B + 18 by omega)
  split
  · refine spec_bind (count_bool _) fun i hi => ?_
    step as ⟨i1, e1⟩
    have := g2.shape.misses i1 (e1 ▸ List.getElem_mem _)
    step as ⟨i2, e2⟩
    step as ⟨m, em⟩
    step as ⟨_⟩
    step as ⟨i3, _⟩
    step as ⟨_, back2, _, _⟩
    step as ⟨_, _⟩
    exact g'.of { g'.shape with misses := em ▸ all_set g'.shape.misses (by omega) _ }
  · exact (spec_ok _).2 g'

theorem weigh_all_goes (law : Laws C) (w : Words64) (h : Goes S B o c) (hB : B + 72 < 2 ^ 32) (b : Bool) :
    Coordinator.weigh_all c b ⦃ c' => Goes S (B + 72) o c' ⦄ := by
  unfold Coordinator.weigh_all Coordinator.weigh_all_loop
  refine spec_mono (party_loop (B := B) 18 (fun D x => Goes S D o x) _ _ h ?_ ?_) fun _ g => by simpa [parties] using g
  · intro i it it' x D hi e hD g
    rw [parties] at hi hD
    simp only [Coordinator.weigh_all_loop.body, e, bind_tc_ok]
    step as ⟨a, ea⟩
    have stay : (ok (cont (it', x)) : Result (ControlFlow (Span × Coordinator) Coordinator)) ⦃ r =>
        ∃ x', r = cont (it', x') ∧ Goes S (D + 18) o x' ⦄ := (spec_ok _).2 ⟨_, rfl, g.mono (by omega)⟩
    rcases a with _ | a
    · exact stay
    step as ⟨r, _⟩
    step as ⟨y⟩
    refine spec_ite (fun _ => ?_) fun _ => stay
    exact spec_bind (weigh_one_goes law w g (by omega) i a b hi (g.shape.asked _ (ea ▸ List.getElem_mem _) a rfl)) fun _ g' =>
      (spec_ok _).2 ⟨_, rfl, g'⟩
  · intro it it' x e
    simp only [Coordinator.weigh_all_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl

end Refine.StatelessKeygen.Coord
