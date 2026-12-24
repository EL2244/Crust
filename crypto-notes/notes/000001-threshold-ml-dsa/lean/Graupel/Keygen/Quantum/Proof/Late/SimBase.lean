import Graupel.Keygen.Quantum.Proof.Late.Plan
import Graupel.Keygen.Links.Proof.Simulates
import Graupel.Keygen.Links.Proof.Rates
import Common.OracleGames.Proof.Mean
import Common.KeyOnly.Proof.Fixed
/-! # The last store with its tables of G laid apart -/
noncomputable section
namespace Graupel.Keygen.Quantum.Late
open Classical Finset Function Common Common.Threshold Whole Links
open MoulinUnaided (Bits shareBits)
variable {Λ : Tools} {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {v : Links.Early}

abbrev Pt := Digest × Party × Digest
/-- The store m, whose table at honest parties holds the written points alone, with the tables P, D and B of values that were read. -/
def fit (m : Mid Λ) (P : Pt → Option Digest) (D : Pt → Option Bits) (B : Pt → Option Vow) (L : Prop) : Mid Λ :=
  { m with t := { m.t with prints := P, pads := D, com := fun x => (m.t.com x).orElse fun _ => B x }, lost := L }
variable (C) in
/-- The call reads no table of G. -/
def Quiet : Prim Λ → Prop | .G _ => False | .test _ j (.vow _) .. => j ∉ C | _ => True
variable {m : Mid Λ} {P D B L}
theorem fix_fit (i ι h x) : (fit m P D B L).fix N C i ι h x = (m.fix N C i ι h x).map (fit · P D B L) := by
  unfold Mid.fix
  refine (ite_congr rfl (fun _ => ?_) fun _ => ?_).trans (apply_ite (PMF.map _) ..).symm
  · rw [PMF.map_comp]; rfl
  · (try dsimp only); rw [PMF.pure_map]; try rfl
theorem reveal_fit (i ι) : (fit m P D B L).reveal N C i ι = (m.reveal N C i ι).map fun r => (r.1, fit r.2 P D B L) := by
  unfold Mid.reveal
  refine (ite_congr rfl (fun _ => ?_) fun _ => ?_).trans (apply_ite (PMF.map _) ..).symm
  · (try dsimp only); rw [PMF.pure_map]; try rfl
  · change (match m.shown ι i with | some y => _ | none => _) = _
    cases m.shown ι i
    · dsimp only; rw [PMF.map_comp]; rfl
    · (try dsimp only); rw [PMF.pure_map]; try rfl
theorem draw_fit (c) : (fit m P D B L).draw v c = (m.draw v c).map fun r => (r.1, fit r.2 P D B L) := by
  unfold Mid.draw; rw [PMF.map_comp]; rfl
theorem stream_fit (i j x o) : (fit m P D B L).stream C v i j x o = (m.stream C v i j x o).map fun r => (r.1, fit r.2 P D B L) := by
  unfold Mid.stream
  refine (ite_congr rfl (fun _ => ?_) fun _ => ?_).trans (apply_ite (PMF.map _) ..).symm
  · (try dsimp only); rw [PMF.pure_map]; try rfl
  · exact draw_fit ⟨.inl _, o⟩
theorem answer_fit {x : Prim Λ} (hx : Quiet C x) :
    Mid.answer N C v x (fit m P D B L) = (Mid.answer N C v x m).map fun r => (r.1, fit r.2 P D B L) := by
  cases x
  case G => exact hx.elim
  case link => simp only [Mid.answer, Mid.tables, Tables.answer, lawWith_pure, PMF.pure_map]; rfl
  case tag =>
    simp only [Mid.answer, Mid.tables_eq, Tables.law_tag]
    split_ifs <;> simp only [PMF.pure_map, PMF.map_comp] <;> rfl
  case test i j e h y =>
    simp only [Mid.answer, Mid.tables_eq, Tables.law_test]
    split_ifs with c
    · cases e <;> first | exact (hx c).elim | (simp only [PMF.pure_map]; rfl)
    · simp only [PMF.pure_map]; rfl
  case pad =>
    simp only [Mid.answer, fix_fit, PMF.bind_map, PMF.map_bind, comp_def, reveal_fit, PMF.map_comp]; rfl
  case point => simp only [Mid.answer]; split_ifs <;> simp only [stream_fit, PMF.map_comp] <;> rfl
  case encrypt => simp only [Mid.answer, stream_fit, PMF.map_comp]; rfl
  case decrypt => simp only [Mid.answer, stream_fit, PMF.map_comp]; rfl
  case stored => simp only [Mid.answer, stream_fit, PMF.map_comp]; rfl
  case masks => simp only [Mid.answer, draw_fit, PMF.map_comp]; rfl
  case errors => simp only [Mid.answer, draw_fit, PMF.map_comp]; rfl
  case coinKey => simp only [Mid.answer, draw_fit, PMF.map_comp]; rfl
  case vow i h x =>
    simp only [Mid.answer]
    change (match m.vowed i with | some y => _ | none => _) = _
    cases m.vowed i
    · simp only [fix_fit, PMF.bind_map, PMF.map_bind, comp_def, PMF.map_comp]; rfl
    · (try dsimp only); rw [PMF.pure_map]; try rfl
  case reveal i =>
    simp only [Mid.answer]
    change (match m.vowed i with | none => _ | some (s, c, z, o) => _) = _
    rcases m.vowed i with _ | ⟨s, c, z, _ | r⟩
    · (try dsimp only); rw [PMF.pure_map]; try rfl
    · simp only [reveal_fit, PMF.bind_map, PMF.map_bind, comp_def, PMF.map_comp]
      refine congrArg _ (funext fun y => congrArg (PMF.map · _) (funext fun r => ?_))
      simp only [fit]; congr 3; funext w
      by_cases e : w = (s, i, r)
      · subst e; simp
      · simp [update_of_ne e]
    · simp only [reveal_fit, PMF.bind_map, PMF.map_bind, comp_def, PMF.pure_map]

/-! ## The store over the private functions -/
variable (N C v) in
/-- G reads the private functions and the written points, and it fills no table. -/
def celled : (x : (Oracle ⊕ Stream) ⊕ Prim Λ) → Answers × Mid Λ →
    Prog Cell Cell.Ans (Two (Two Oracle.Ans Stream.Ans) (Prim.Ans Λ) x × Answers × Mid Λ)
  | .inr (.G x), s => (·, s) <$> look C s.2.t x
  | .inr (.test i j (.vow c) h y), s => if j ∈ C then .ask (.pad (Λ.sid h.1, j, c.1)) fun _ =>
      .ret ((s.2.t.known i j (j, i, .tag (.vow c) h)).2.2 = y, s) else sample (lower N C v (.inr (.test i j (.vow c) h y)) s)
  | x, s => sample (lower N C v x s)
variable (C) in
def Silent : (Oracle ⊕ Stream) ⊕ Prim Λ → Prop | .inl _ => True | .inr x => Quiet C x
theorem celled_silent {x} (hx : Silent (Λ := Λ) C x) (s) : celled N C v x s = sample (lower N C v x s) := by
  rcases x with z | x
  · rfl
  cases x
  case G => exact hx.elim
  case test i j e h y => cases e <;> first | rfl | exact if_neg hx
  all_goals rfl
theorem lower_fit {x} (hx : Silent (Λ := Λ) C x) (o) :
    lower N C v x (o, fit m P D B L) = (lower N C v x (o, m)).map fun r => (r.1, r.2.1, fit r.2.2 P D B L) := by
  rcases x with z | x
  · simp only [lower, both, PMF.map_comp]; rfl
  · simp only [lower, both, answer_fit hx, PMF.map_comp]; rfl

/-! ## Programs whose calls all have a property -/
section
variable {Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type} {H : Q → Prop}
def Only (H : Q → Prop) : Prog Q R α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Only H (k b)
  | .ask x k => H x ∧ ∀ r, Only H (k r)
theorem Only.bind {p : Prog Q R α} {f : α → Prog Q R β} (a : Only H p) (b : ∀ x, Only H (f x)) : Only H (p >>= f) := by
  induction p with
  | ret x => exact b x
  | draw l k ih => exact fun y => ih y (a y)
  | ask x k ih => exact ⟨a.1, fun y => ih y (a.2 y)⟩
theorem Only.map {p : Prog Q R α} {f : α → β} (a : Only H p) : Only H (f <$> p) := a.bind fun _ => trivial
theorem Only.ite {c : Prop} [Decidable c] {p q : Prog Q R α} (a : c → Only H p) (b : ¬ c → Only H q) : Only H (if c then p else q) := by
  split_ifs with h; exacts [a h, b h]
theorem Only.each {n : ℕ} {f : Fin n → Prog Q R α} (a : ∀ i, Only H (f i)) : Only H (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (a 0).bind fun _ => (ih fun i => a i.succ).bind fun _ => trivial
theorem Only.via {g : (x : Q') → Prog Q R (R' x)} (a : ∀ x, Only H (g x)) (p : Prog Q' R' α) : Only H (p.via g) := by
  induction p with
  | ret x => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact (a x).bind ih
theorem Only.mono {H' : Q → Prop} (e : ∀ x, H x → H' x) {p : Prog Q R α} (a : Only H p) : Only H' p := by
  induction p with
  | ret x => trivial
  | draw l k ih => exact fun y => ih y (a y)
  | ask x k ih => exact ⟨e _ a.1, fun y => ih y (a.2 y)⟩
theorem Only.among [Zero α] {c : Party → Prop} {f : Party → Prog Q R α} (a : ∀ j, c j → Only H (f j)) : Only H (among c f) :=
  .each fun j => .ite (a j) fun _ => trivial
end
theorem only_prim {H} {x : Prim Λ} (h : H (.inr x)) : Only H (prim x) := ⟨h, fun _ => trivial⟩
theorem silent_tags (s : Seat Λ) (e) : Only (Silent C) (s.tagsTo N e) := .among fun _ _ => only_prim trivial
theorem silent_speak (s : Seat Λ) (ι) : Only (Silent C) (s.speak T N ι) := by
  unfold Seat.speak; dsimp only; split <;>
    repeat' first | trivial | exact silent_tags .. | exact only_prim trivial | exact .among fun _ _ => only_prim trivial |
      refine .ite (fun _ => ?_) (fun _ => ?_) | refine .bind ?_ fun _ => ?_
theorem silent_finish (s : Seat Λ) (y p sealed w) : Only (Silent C) (Counts.finish T N loads s y p sealed w) := by
  refine .ite (fun _ => trivial) fun _ => .ite (fun _ => .map ?_) fun _ => (silent_speak ..).map
  refine .bind (.among fun _ _ => only_prim trivial) fun _ => .bind (only_prim trivial) fun _ => .bind (silent_tags ..) fun _ => trivial
/-- A step on a reply reads G in its tests alone. -/
theorem only_reply {H} (h : ∀ x, Silent C x → H x) (s : Seat Λ) (p sealed tags) (hear : Only H (s.hear N tags (p.cut N))) :
    Only H (s.step T N loads (.reply p sealed tags)) := by
  rcases e : s.view.take s.round ((p.cut N).reply 0 0 0 0 0) with _ | next
  · rw [Counts.step_none _ _ e]; trivial
  rw [Counts.step_some _ _ e]
  refine hear.bind fun _ => .mono h (.ite (fun _ => trivial) fun _ => .bind (.ite (fun _ => .map (.among fun _ _ => ?_)) fun _ => trivial) fun _ =>
    .bind (.via (fun _ => by exact ⟨trivial, fun _ => trivial⟩) _) fun _ => silent_finish ..)
  exact .ite (fun _ => only_prim trivial) fun _ => only_prim trivial
theorem silent_begin (s : Seat Λ) (a b c d) : Only (Silent C) (s.step T N loads (.begin a b c d)) :=
  .ite (fun _ => trivial) fun _ => .bind (only_prim trivial) fun _ =>
    .ite (fun _ => .bind (.map (only_prim trivial)) fun _ => (silent_speak ..).map) fun _ => (silent_speak ..).map
end Graupel.Keygen.Quantum.Late
