import MoulinHelped.Adaptive.Proof.WrapOnForm
/-! # The state of sessions of four rounds under other moves -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Wrap
open Classical Finset Function Shared.Games Moulin.Proof Common Common.Hop
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {τ : Type} {K : Kit G τ} {g : Oracles} {C F : Finset (Party G)}
variable {s s₂ : State G} {l : Pads G} {u : FastState G} {a b : OnlineRun G} {c : ℕ}

/-- No session of four rounds waits at run c. -/
def Free (s : State G) (c : ℕ) : Prop := ∀ y ∈ s.fast.waits, y.1 ≠ c
theorem Sides.free_wait (h : Sides K C s l u) (hc : s.runs[c]? = some a) (e : a.wait.isSome ∨ a.result ≠ none) : Free s c := fun y hy q => by
  obtain ⟨b, hb, h1, h2, -⟩ := h.idle y hy
  rw [q, hc] at hb
  cases hb
  rcases e with e | e
  exacts [by simp [h1] at e, e h2]
theorem Sides.free_end (h : Sides K C s l u) : Free s s.runs.length := fun y hy q => by
  obtain ⟨b, hb, -⟩ := h.idle y hy
  rw [q] at hb
  simp at hb
theorem waits_none {β : Type} {w : List (ℕ × β)} (h : ∀ y ∈ w, y.1 ≠ c) : w.lookup c = none :=
  List.lookup_eq_none_iff.2 fun y hy => bne_iff_ne.2 (h y hy).symm
theorem num_parties (e : s₂.runs.map (·.party) = s.runs.map (·.party)) (c : ℕ) : num C s₂ c = num C s c := by
  have (x : State G) : num C x c = ((x.runs.map (·.party)).take c).countP (· ∉ C) := by rw [num, ← List.map_take, List.countP_map]; rfl
  rw [this, this, e]
/-- The runs change, but keep their parties, and those at which a session waits keep waiting. -/
theorem Sides.runs (h : Sides K C s l u) (side : s₂.fast = s.fast) (e : s₂.runs.map (·.party) = s.runs.map (·.party))
    (keep : ∀ y ∈ s.fast.waits, ∀ a, s.runs[y.1]? = some a → a.wait = none → a.result = none → a.party ∈ a.transcript.task.signers →
      ∃ b, s₂.runs[y.1]? = some b ∧ b.wait = none ∧ b.result = none ∧ b.party ∈ b.transcript.task.signers) : Sides K C s₂ l u where
  marks := side ▸ h.marks
  waits c b hb o := by
    have := congrArg (·[c]?) e
    simp only [List.getElem?_map, hb, Option.map_some] at this
    obtain ⟨a, ha, q⟩ := Option.map_eq_some_iff.1 this.symm
    rw [num_parties e, side]
    exact h.waits c a ha (q ▸ o)
  bound y hy := by
    have := congrArg (List.countP (· ∉ C)) e
    rw [List.countP_map, List.countP_map] at this
    exact lt_of_lt_of_eq (h.bound y hy) this.symm
  idle y hy := by
    obtain ⟨a, ha, h1, h2, h3⟩ := h.idle y (side ▸ hy)
    exact keep y (side ▸ hy) a ha h1 h2 h3
  linked d hd := h.linked d (by simpa only [Used, side] using hd)
  pads k d := (h.pads k d).trans (if_congr (by simp only [Used, side]) rfl rfl)
theorem parties_set {L : List (OnlineRun G)} (hc : L[c]? = some a) (e : b.party = a.party) : (L.set c b).map (·.party) = L.map (·.party) := by
  rw [List.map_set, e]
  exact set_self (by rw [List.getElem?_map, hc]; rfl)
theorem Sides.put (h : Sides K C s l u) (hc : s.runs[c]? = some a) (e : b.party = a.party) (free : Free s c) : Sides K C (s.put c b) l u :=
  h.runs rfl (parties_set hc e) fun y hy x hx h1 h2 h3 => ⟨x, (List.getElem?_set_ne (free y hy).symm).trans hx, h1, h2, h3⟩
theorem Sides.add (h : Sides K C s l u) : Sides K C (s.add a) l u where
  marks := h.marks
  waits c b hb o := by
    rcases lt_trichotomy c s.runs.length with q | rfl | q
    · have hb' : s.runs[c]? = some b := (List.getElem?_append_left q).symm.trans hb
      have : num C (s.add a) c = num C s c := by simp only [num, State.add, List.take_append_of_le_length q.le]
      rw [this]; exact h.waits c b hb' o
    · have : num C (s.add a) s.runs.length = s.runs.countP (·.party ∉ C) := by simp only [num, State.add, List.take_left']
      rw [this, waits_none fun y hy => (h.bound y hy).ne]
      exact (waits_none h.free_end).symm
    · rw [State.add, List.getElem?_eq_none (by simp; omega)] at hb
      cases hb
  bound y hy := (h.bound y hy).trans_le (by simp only [State.add, List.countP_append]; omega)
  idle y hy := by
    obtain ⟨x, hx, e⟩ := h.idle y hy
    exact ⟨x, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 hx).1).trans hx, e⟩
  linked := h.linked
  pads := h.pads
theorem called_side {β : Type} {p : PostCommit G β} (s : State G) : (s.called g a p).fast = s.fast := by rw [called_form]
theorem after_side {p : PostCommit G (Option ReadyBatch)} {v} : (afterO g C a p s c v).2.fast = s.fast := called_side s
theorem Sides.after {p : PostCommit G (Option ReadyBatch)} {v} (h : Sides K C s l u) (hc : s.runs[c]? = some a) (free : Free s c) :
    Sides K C (afterO g C a p s c v).2 l u := by
  have form (x : OnlineRun G) := lift_form (g := g) (C := C) (a := a) (p := p) (v := v) (b := x)
  have hl : (s.runs.map (lift g C a p v))[c]? = some (lift g C a p v a) := by rw [List.getElem?_map, hc]; rfl
  refine h.runs after_side ?_ fun y hy x hx h1 h2 h3 => ⟨lift g C a p v x, ?_, ?_⟩
  · refine (parties_set hl ?_).trans ?_
    · unfold fin; rcases p.head g with _ | _ | _ | _ <;> rfl
    · rw [List.map_map]; exact List.map_congr_left fun x _ => by obtain ⟨o, e⟩ := form x; simp only [comp, e]
  · refine (List.getElem?_set_ne (free y hy).symm).trans ?_
    rw [List.getElem?_map, hx]; rfl
  · obtain ⟨o, e⟩ := form x
    rw [e]; exact ⟨h1, h2, h3⟩
end MoulinHelped.Adaptive.Wrap
