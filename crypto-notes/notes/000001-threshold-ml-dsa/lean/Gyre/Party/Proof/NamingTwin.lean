import Gyre.Party.Proof.NamingNotes
import Gyre.Party.Proof.NamingVote
/-! # Naming: states that differ in notes alone -/
noncomputable section
namespace Gyre.Party.Naming
open Common Classical Polynomial
open Gyre.Engine (Plan)
variable {w : World} {c d : Lead} {M : Plan Two} {a : Answers}

variable {xs xs' : ℕ → Member} {A : ℕ → Member → Prop} {i : ℕ} {c' : Lead}
structure Twin (c c' : Lead) : Prop where
  (rest : c' = { c with
    book := c'.book, log := c'.log, seen := c'.seen, sent := c'.sent, away := c'.away, behind := c'.behind
    lacking := c'.lacking, held := c'.held, side := c'.side })
  (length : c'.log.length = c.log.length)
theorem Noted.twin (n : Noted c c') : Twin c c' := ⟨by rw [n.rest], n.length⟩
theorem Noted.msg (n : Noted c c') (k i) : msg c' k i = msg c k i := by
  have e : c'.members = c.members := by rw [n.rest]
  have := congrArg (·[k]?) n.log
  simp only [List.getElem?_map] at this
  unfold Naming.msg
  rw [e]
  cases h : c'.log[k]? <;> cases h' : c.log[k]? <;> simp_all
theorem Twin.at (t : Twin c c') : w.At c' M = w.At c M := by
  have l := t.length
  rw [t.rest]; funext i z; unfold World.At World.Sync; simp only [l]
theorem Twin.cert (t : Twin c c') : w.Certifies c' M = w.Certifies c M := by rw [t.rest]; rfl
theorem Twin.good (t : Twin c c') : w.Good c' M = w.Good c M := by
  have l := t.length
  rw [t.rest]; funext i b; unfold World.Good World.Objects; simp only [l]; rfl
theorem Twin.waits (t : Twin c c') : Waits c' = Waits c := by rw [t.rest]; rfl
theorem Twin.asked (t : Twin c c') : Asked c' = Asked c := by rw [t.rest]; rfl
theorem Twin.node (t : Twin c c') (h : w.Node c M) : w.Node c' M := by
  have l := t.length
  rw [t.rest]; exact { h with first := fun m => l ▸ h.first m }
theorem Twin.struck (t : Twin c c') : Twin (struck c) (struck c') := ⟨by rw [t.rest]; rfl, by simp [Naming.struck, t.length]⟩
theorem Twin.members (t : Twin c c') : c'.members = c.members := by rw [t.rest]
theorem Twin.place (t : Twin c c') (i) : c'.place i = c.place i := by rw [t.rest]; rfl
theorem World.Shape.twin (h : w.Shape c M A) (t : Twin c c') (ht : Tidy w.O c' False (Asked c) (c.locked = true))
    (hl : ∀ e' ∈ c'.log.getLast?, ∃ e ∈ c.log.getLast?, e'.common = e.common ∧
      ∀ k, (e'.own.getD k []).take c.vouched.2.2 = (e.own.getD k []).take c.vouched.2.2) : w.Shape c' M A := by
  have e1 : c'.mode = c.mode := by rw [t.rest]
  have e2 : c'.locked = c.locked := by rw [t.rest]
  have e3 : c'.vouched = c.vouched := by rw [t.rest]
  have e4 : c'.task = c.task := by rw [t.rest]
  refine ⟨e4.trans h.task, t.asked ▸ e2 ▸ ht, e1 ▸ h.live, fun m => t.node (h.node (e1 ▸ m)), e1 ▸ e2 ▸ h.free, by rw [t.rest]; exact h.blank,
    e3 ▸ h.statements, fun a b m i hi hC e' he' => ?_, fun a => ?_⟩
  · obtain ⟨e, he, q1, q2⟩ := hl e' he'
    have := h.mends (by rwa [e3, t.length] at a) (t.waits ▸ b) (e1 ▸ m) i (t.members ▸ hi) hC e he
    rwa [t.at, t.good, t.cert, t.members, e3, e4, q1, q2]
  · obtain ⟨M₀, a1, a2, a3⟩ := h.idle (t.asked ▸ a)
    exact ⟨M₀, t.struck.node a1, t.struck.waits ▸ a2, t.struck.at ▸ t.members ▸ a3⟩
theorem Noted.last (n : Noted c c') (k : ℕ) : ∀ e' ∈ c'.log.getLast?, ∃ e ∈ c.log.getLast?, e'.common = e.common ∧
    ∀ j, (e'.own.getD j []).take k = (e.own.getD j []).take k := fun e' he => by
  rw [Option.mem_def, List.getLast?_eq_getElem?, n.length] at he
  obtain ⟨e, h1, h2, h3, -⟩ := n.entry he
  exact ⟨e, List.getLast?_eq_getElem?.trans h1, h2.symm, fun _ => h3 ▸ rfl⟩
theorem World.Trail.twin {y} (h : w.Trail c M A i y) (t : Twin c c') (hm : ∀ k, msg c' k i = msg c k i) : w.Trail c' M A i y := by
  unfold World.Trail at *
  simpa only [t.at, t.good, t.cert, t.waits, t.length, hm] using h
theorem World.Trail.same {y z} (h : w.Trail c M A i y) (e : bare z = bare y) (s : z.seen = y.seen) : w.Trail c M A i z := by
  unfold World.Trail at *; rwa [e, s]
theorem World.Walk.le {y z} (h : w.Walk c i y z) : y.seen ≤ z.seen := by
  induction h with
  | stay _ s => exact s.ge
  | hop _ h ih => exact ih.trans (by rw [h.2.1]; omega)
theorem World.Step.mono {B B' D D' : Member → Prop} {G G' K K' : Bytes → Prop} {m} (h : w.Step i B m D G K) (h1 : ∀ z, B' z → B z)
    (h2 : ∀ z, D z → D' z) (h3 : ∀ b, G b → G' b) (h4 : ∀ b, K b → K' b) : w.Step i B' m D' G' K' := fun y k r z a e =>
  let ⟨s1, s2, s3⟩ := h y k r z (h1 _ a) e
  ⟨h2 _ s1, fun l v => h3 _ (s2 l v), fun s hs => (s3 s hs).imp id fun q v => h4 _ (q v)⟩
theorem outgoing_served {b} (h : (i, b) ∈ c.outgoing) : i ∈ c.served := by
  unfold Lead.outgoing at h
  split_ifs at h with q <;> obtain ⟨j, hj, e⟩ := List.mem_map.1 h
  · rw [Lead.served, if_pos q]; exact List.mem_map.2 ⟨j, hj, (Prod.mk.inj e).1⟩
  · exact (Prod.mk.inj e).1 ▸ hj
/-- Deliveries keep the invariant. -/
theorem deliver_inv (hw : w.Fine) (h : w.Inv c xs M A) (hf : c.Framed)
    (hx : ∀ i ∉ w.C, xs' i = xs i ∨ ∃ b, (i, b) ∈ c.outgoing ∧ xs' i = (w.respond i (xs i) b).2) : w.Inv c xs' M A := by
  refine { h with member := fun i hi hC hb => ?_ }
  obtain ⟨t, k⟩ := h.member i hi hC hb
  rcases hx i hC with e | ⟨b, hd, e⟩ <;> rw [e]
  · exact ⟨t, k⟩
  by_cases hs : c.side = .attest
  · obtain ⟨e1, e2, -⟩ := attests h hs hd (xs i)
    exact ⟨t.same e1 e2, e2 ▸ k.low, e2 ▸ k.high, k.sent, k.news, e2 ▸ k.lacks⟩
  · obtain ⟨-, a1, a2, a3, -⟩ := delivered hw h hf hi hC hs hd
    exact ⟨a2, k.low.trans a1.le, fun a => a3 a ▸ k.high a, k.sent, k.news, fun s l => let ⟨b1, b2, _, b4⟩ := k.lacks s l
      ⟨b1, b2, fun e => absurd e hs, b4⟩⟩
theorem fair_named (hf : Firm w.O d) (h : d.book.Fair w.C w.x) {l : List ℕ} (hl : ∀ j ∈ l, j ∈ d.batch.listed ∧ j ∈ w.C) :
    (d.name l).book.Fair w.C w.x :=
  ⟨⟨(marks_length ..).trans h.1.1, h.1.2⟩, fun i hi hC => (marks_other _ _ fun j hj e => by
    have := (hf.entry (hl j hj).1).1
    have := (mem_upTo.1 hi).1
    exact hC ((show j = i by omega) ▸ (hl j hj).2)).trans (h.2.1 i hi hC), h.2.2⟩
theorem arranged_mem {r o} (h : (i, o) ∈ arranged c r) : ∀ b ∈ o, (i, some b) ∈ r := fun b hb => by
  obtain ⟨j, -, e⟩ := List.mem_map.1 h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  obtain ⟨y, hy, q⟩ := List.exists_of_findSome?_eq_some (Option.filter_eq_some_iff.1 hb).1
  obtain ⟨y1, y2⟩ := List.mem_filter.1 hy
  rwa [← q, ← of_decide_eq_true y2]
end Gyre.Party.Naming
