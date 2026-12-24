import MoulinMajority.Adaptive.Proof.MoreMoves
import MoulinMajority.Adaptive.Proof.MoreEnd
import MoulinMajority.Adaptive.Proof.MoreTop
/-! # One more party leaves the set that the simulator is told -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
namespace MoulinMajority.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D F : Finset (Party G)} {j : Party G} {ω ω' : ℕ → Coins G} {tot : ℕ → OutputShares}
  {z z' z₁ z₁' zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l₁ lf : List KeyState} {τ : Calls} {w : World G} {s s' s₁ : State G}
variable {H : Story (Act.Reply (G := G)) IdealSigner.Call.Reply (List KeyState)} {b b₁ : Bool}

theorem patch_falls (D : Finset (Party G)) (i : Party G) (z : Stand G × Notes G) : (patch D i z).1.falls = z.1.falls := by
  unfold patch
  generalize List.range z.1.w.committed.length = m
  induction m generalizing z with
  | nil => rfl
  | cons no m ih => exact (ih _).trans (Stand.patchAt_falls z no)
theorem not_spoils (e : z₁.w.committed = z.w.committed) : ¬ z.Spoils z₁ := fun h => by
  have := h.1; rw [e] at this; exact lt_irrefl _ this
theorem goes_move {x : Move G} {r} : Goes (box G g) (machine ω D (.move x) ((z, n), b)) l τ (r, (z₁, n₁), b₁) l₁ ↔
    Goes (box G g) (moveAt ω (z.fallen ∪ D) x z n) l τ ((r, z₁), n₁) l₁ ∧ b₁ = (b || decide (z.Spoils z₁)) := by
  simp only [machine, told, goes_map]
  constructor
  · rintro ⟨_, ⟨⟨⟨r', z'⟩, n'⟩, h, rfl⟩, e⟩
    cases e; exact ⟨h, rfl⟩
  · rintro ⟨h, rfl⟩; exact ⟨_, ⟨_, h, rfl⟩, rfl⟩
theorem goes_fall {i : Party G} {r} : Goes (box G g) (machine ω D (.fall i) ((z, n), b)) l τ (r, (z₁, n₁), b₁) l₁ ↔
    τ = [] ∧ l₁ = l ∧ b₁ = (b || decide (z.Spoils z₁)) ∧ (r, z₁, n₁) = if z.May i then
      (let y := if i ∈ D then (z, n) else patch (z.fallen ∪ D) i (z, n); (some (y.1.history i), y.1.without i, y.2)) else (none, z, n) := by
  simp only [machine, told, goes_map, Sim.answer, goes_pure]
  constructor
  · rintro ⟨⟨r', z', n'⟩, ⟨rfl, e, rfl⟩, e'⟩
    cases e'; exact ⟨rfl, rfl, rfl, e⟩
  · rintro ⟨rfl, rfl, rfl, e⟩; exact ⟨_, ⟨rfl, e, rfl⟩, rfl⟩
theorem Goes.fallen {x r} (h : Goes (box G g) (machine ω D x ((z, n), b)) l τ (r, (z₁, n₁), b₁) l₁) : z.fallen ⊆ z₁.fallen ∧ (b₁ = false → b = false) := by
  cases x with
  | move x =>
    obtain ⟨h', rfl⟩ := goes_move.1 h
    exact ⟨by rw [Stand.fallen, Stand.fallen, h'.steps.1], by cases b <;> simp⟩
  | fall i =>
    obtain ⟨-, -, rfl, e⟩ := goes_fall.1 h
    refine ⟨?_, by cases b <;> simp⟩
    split_ifs at e with may hi <;> cases e
    · rw [Stand.fallen_without]; exact subset_insert _ _
    · rw [Stand.fallen_without, Stand.fallen, Stand.fallen, patch_falls]; exact subset_insert _ _
    · exact subset_rfl
theorem Runs.fallen {u u'} (h : Runs (box G g) (machine ω D) u H u') : u.1.1.1.fallen ⊆ u'.1.1.1.fallen ∧ (u'.1.2 = false → u.1.2 = false) := by
  induction h with
  | nil => exact ⟨subset_rfl, id⟩
  | cons go _ ih => exact ⟨go.fallen.1.trans ih.1, fun e => go.fallen.2 (ih.2 e)⟩
/-- The forms of a move of the left simulator before the fall of j. -/
inductive Form (g : Oracles) (P : Finset (Party G)) (j : Party G) (ω : ℕ → Coins G) (z : Stand G) (n : Notes G) (l : List KeyState) :
    (x : Act G) → x.Reply → Calls → Stand G → Notes G → List KeyState → Prop
  | move {x r τ z₁ n₁ l₁} : Goes (box G g) (moveAt ω (insert j P) x z n) l τ ((r, z₁), n₁) l₁ → ¬ z.Spoils z₁ → Form g P j ω z n l (.move x) r τ z₁ n₁ l₁
  | fall {i} : i ∈ P → z.May i → Form g P j ω z n l (.fall i) (some (z.history i)) [] (z.without i) n l
  | refused {i} : ¬ z.May i → Form g P j ω z n l (.fall i) none [] z n l
theorem Goes.form {x r} (h : Goes (box G g) (machine ω (insert j P) x ((z, n), false)) l τ (r, (z₁, n₁), false) l₁) (sub : z₁.fallen ⊆ P) :
    Form g P j ω z n l x r τ z₁ n₁ l₁ := by
  have sub₀ := h.fallen.1.trans sub
  cases x with
  | move x =>
    obtain ⟨h, e⟩ := goes_move.1 h
    rw [union_eq_right.2 (sub₀.trans (subset_insert _ _))] at h
    exact .move h (by simpa using e)
  | fall i =>
    obtain ⟨rfl, rfl, -, e⟩ := goes_fall.1 h
    split_ifs at e with may hi <;> cases e
    · exact .fall (sub (by rw [Stand.fallen_without]; exact mem_insert_self _ _)) may
    · exact absurd (mem_insert_of_mem (sub (by rw [Stand.fallen_without]; exact mem_insert_self _ _))) hi
    · exact .refused may
section
variable {x : Act G} {r : x.Reply} (fit : G.Fit) (bears : G.Bears (insert j P)) (h : Inv g P j ω z n l) (f : Form g P j ω z n l x r τ z₁ n₁ l₁)
include fit bears h f
theorem Form.inv : Inv g P j ω z₁ n₁ l₁ := by
  cases f with
  | move go ok => exact (move_inv fit h go ok).1
  | fall hi may => exact fall_inv fit h hi may
  | refused => exact h
theorem Form.toward (t : Toward g P zf nf z₁ n₁ l₁) : Toward g P zf nf z n l := by
  letI := Bad.of P
  cases f with
  | move go ok =>
    have gr := grows_step fit h.sane.toTidy h.sub go.steps
    have la := (move_inv fit h go ok).2
    refine ⟨gr.trans t.grows, fun no I hI y hy => ?_⟩
    obtain ⟨y₁, h₁, k₁, o₁, d₁⟩ := la.moved no I hI y hy
    have lt := (List.getElem?_eq_some_iff.1 hI).1
    have hI₁ : z₁.w.committed[no]? = some I := by
      obtain ⟨m, e⟩ : z.w.committed <+: z₁.w.committed := gr.passed
      rw [← e, List.getElem?_append_left lt]; exact hI
    obtain ⟨yf, hf, kf, of, df⟩ := t.moved no I hI₁ y₁ h₁
    refine ⟨yf, hf, kf.trans k₁, of.trans o₁, ?_⟩
    have := (df.mono (la.rises.levels lt)).add d₁
    rwa [sub_add_sub_cancel] at this
  | fall hi may => exact ⟨(grows_fall h.sane.toTidy h.sub hi).trans t.grows, t.moved⟩
  | refused => exact t
end
theorem toward_refl : Toward g P z n z n l := letI := Bad.of P
  ⟨.refl _, fun _ _ _ y hy => ⟨y, hy, rfl, rfl, by rw [sub_self]; exact .zero⟩⟩
theorem Runs.left (fit : G.Fit) (bears : G.Bears (insert j P)) {u u'} (h : Runs (box G g) (machine ω (insert j P)) u H u')
    (flag : u'.1.2 = false) (sub : u'.1.1.1.fallen ⊆ P) (inv : Inv g P j ω u.1.1.1 u.1.1.2 u.2) :
    Inv g P j ω u'.1.1.1 u'.1.1.2 u'.2 ∧ Toward g P u'.1.1.1 u'.1.1.2 u.1.1.1 u.1.1.2 u.2 := by
  induction h with
  | nil => exact ⟨inv, toward_refl⟩
  | @cons u x r τ s l H u' go rest ih =>
    obtain ⟨⟨⟨z, n⟩, b⟩, l₀⟩ := u
    obtain ⟨⟨z₁, n₁⟩, b₁⟩ := s
    obtain rfl : b₁ = false := rest.fallen.2 flag
    obtain rfl : b = false := go.fallen.2 rfl
    have f := go.form (rest.fallen.1.trans sub)
    have := ih flag sub (f.inv fit bears inv)
    exact ⟨this.1, f.toward fit bears inv this.2⟩
theorem Form.twin {x r} (goal : Goal g P j ω ω' tot zf nf lf) (h : Inv g P j ω z n l) (f : Form g P j ω z n l x r τ z₁ n₁ l₁)
    (t : Toward g P zf nf z₁ n₁ l₁) (near : Near P j ω' tot z n z' n') : ∃ z₁' n₁',
    Goes (box G g) (machine ω' P x ((z', n'), false)) l τ (r, (z₁', n₁'), false) l₁ ∧ Near P j ω' tot z₁ n₁ z₁' n₁' := by
  have fallen : z'.fallen = z.fallen := by rw [Stand.fallen, near.falls]; rfl
  have may (i) : z'.May i ↔ z.May i := by rw [Stand.May, fallen]; rfl
  have t₀ := f.toward goal.fit goal.bears h t
  cases f with
  | move go ok =>
    obtain ⟨z₁', n₁', go', near', ok'⟩ := move_twin goal h go ok t near
    refine ⟨z₁', n₁', goes_move.2 ⟨?_, by simpa using ok'⟩, near'⟩
    rwa [fallen, union_eq_right.2 h.sub]
  | @fall i hi m =>
    obtain ⟨e, near'⟩ := fall_twin goal h hi t₀ near
    refine ⟨_, _, goes_fall.2 ⟨rfl, rfl, by simpa using not_spoils (z := z') (z₁ := z'.without i) rfl, ?_⟩, near'⟩
    rw [if_pos ((may i).2 m), if_pos hi, ← e]
  | @refused i m =>
    refine ⟨z', n', goes_fall.2 ⟨rfl, rfl, by simpa using not_spoils (z := z') rfl, ?_⟩, near⟩
    rw [if_neg (mt (may i).1 m)]
theorem Runs.twin (goal : Goal g P j ω ω' tot zf nf lf) {u u'} (h : Runs (box G g) (machine ω (insert j P)) u H u') (e : u' = (((zf, nf), false), lf))
    (inv : Inv g P j ω u.1.1.1 u.1.1.2 u.2) (near : Near P j ω' tot u.1.1.1 u.1.1.2 z' n') :
    ∃ zf' nf', Runs (box G g) (machine ω' P) (((z', n'), false), u.2) H (((zf', nf'), false), lf) ∧ Near P j ω' tot zf nf zf' nf' := by
  induction h generalizing z' n' with
  | nil => subst e; exact ⟨z', n', .nil _, near⟩
  | @cons u x r τ s l H u' go rest ih =>
    subst e
    obtain ⟨⟨⟨z, n⟩, b⟩, l₀⟩ := u
    obtain ⟨⟨z₁, n₁⟩, b₁⟩ := s
    obtain rfl : b₁ = false := rest.fallen.2 rfl
    obtain rfl : b = false := go.fallen.2 rfl
    have f := go.form (rest.fallen.1.trans goal.last.subset)
    have inv₁ := f.inv goal.fit goal.bears inv
    obtain ⟨z₁', n₁', go', near'⟩ := f.twin goal inv (rest.left goal.fit goal.bears rfl goal.last.subset inv₁).2 near
    obtain ⟨zf', nf', rest', last⟩ := ih rfl inv₁ near'
    exact ⟨zf', nf', .cons go' rest', last⟩
theorem core (patches : Patch.Patches) : Core := by
  intro G g P j fit out bears ω H z n l run last
  have inv := (run.left fit bears rfl last.subset inv_start).1
  obtain ⟨ω', pact, far, law, patched⟩ := finish patches fit out bears last inv
  obtain ⟨z', n', run', near⟩ := run.twin ⟨fit, out, bears, last, inv, pact⟩ rfl inv_start near_start
  have e : n.coins = _ := inv.fed.coins
  refine ⟨?_, by rw [e]; simp, ω', z', n', run', near.falls, patched z' n' near, far, law⟩
  letI := Bad.of z.fallen
  have c := inv.sane.tidy.count
  rw [e, List.length_map, List.length_range]
  exact c.2.trans (List.countP_le_length.trans c.1)
end MoulinMajority.Adaptive.More
namespace MoulinMajority.Adaptive
theorem oneMore (patches : Patch.Patches) : OneMore := More.oneMore_of (More.core patches)
end MoulinMajority.Adaptive
