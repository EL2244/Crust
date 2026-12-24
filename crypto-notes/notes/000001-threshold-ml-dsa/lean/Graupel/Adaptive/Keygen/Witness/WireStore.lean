import Graupel.Adaptive.Keygen.Witness.WireSpec
import Graupel.Adaptive.Keygen.Witness.KeysTrial
import Graupel.Keygen.Links.Witness.Plants
import Graupel.Keygen.Links.Proof.Spare
import Graupel.Keygen.Links.Proof.Rates
/-! # Real messages with falls: the code of a party over the key store, for fixed answers -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Wire.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control (Sure sure_bind sure_map sure_serve_bind)
open Graupel.Keygen.Whole (Stream)
open Graupel.Keygen.Links (Tools Ring Seat Order Steps Peer among prim below)
open Graupel.Keygen.Links.Trim (Calm)
open Graupel.Keygen.Links.Relay (Spots)
variable {Λ : Tools} {T N : ℕ} {α : Type}

/-- The cells of the static game among the cells of this game. -/
def place : Spots Λ → Cell Λ
  | .inl (.inl (.inl z)) => .inl (.inl (.inl z)) | .inl (.inl (.inr z)) => .inl (.inr z) | .inl (.inr z) => .inr (.inl z)
  | .inr z => .inr (.inr z)
def pull (g : (z : Cell Λ) → z.Ans) : (z : Spots Λ) → z.Ans
  | .inl (.inl (.inl z)) => g (.inl (.inl (.inl z))) | .inl (.inl (.inr z)) => g (.inl (.inr z)) | .inl (.inr z) => g (.inr (.inl z))
  | .inr z => g (.inr (.inr z))
/-- The calls that party i makes after it has taken its keys. -/
def Own (i : Party) : (Oracle ⊕ Stream) ⊕ Keygen.Links.Prim Λ → Prop
  | .inl _ | .inr (.G _) => True | .inr (.link ..) => False | .inr x => caller x = i
theorem calm_among {Q β : Type} {R : Q → Type} [Zero β] {G : Q → Prop} {c : Party → Prop} {f : Party → Prog Q R β}
    (h : ∀ j, Calm G (f j)) : Calm G (among c f) := Keygen.Links.Trim.Near.each fun j => Keygen.Links.Trim.Near.ite (fun _ => h j) fun _ => trivial
theorem calm_map {Q β : Type} {R : Q → Type} {G : Q → Prop} {p : Prog Q R α} {f : α → β} (h : Calm G p) : Calm G (f <$> p) :=
  Keygen.Links.Trim.Near.map h fun _ => trivial
theorem calm_true {Q : Type} {R : Q → Type} (p : Prog Q R α) : Calm (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask z k ih => exact ⟨trivial, ih⟩
section
variable (s : Seat Λ)
theorem own_prim {i} {x : Keygen.Links.Prim Λ} (e : Own i (.inr x)) : Calm (Own i) (prim x) := ⟨e, fun _ => trivial⟩
theorem own_tags (e) : Calm (Own s.me) (s.tagsTo N e) := calm_among fun _ => own_prim rfl
theorem own_tested (e t) : Calm (Own s.me) (s.tested N e t) :=
  calm_map (Keygen.Links.Trim.Near.each fun _ => Keygen.Links.Trim.Near.ite (fun _ => calm_map (own_prim rfl)) fun _ => trivial)
theorem own_speak (ι) : Calm (Own s.me) (s.speak T N ι) := by
  have pad (x : Λ.Hist) (y) : Calm (Own s.me) (Keygen.Links.used ι <$> prim (.pad s.me ι x y)) := calm_map (own_prim rfl)
  have tags (s' : Seat Λ) (e : s'.me = s.me) (x) : Calm (Own s.me) (s'.tagsTo N x) := e ▸ own_tags s' x
  unfold Seat.speak; dsimp only; split
  · exact Keygen.Links.Trim.Near.ite (fun _ => Keygen.Links.Trim.Near.seq (own_prim rfl) fun _ => Keygen.Links.Trim.Near.seq (calm_among fun _ => own_prim rfl) fun _ =>
      Keygen.Links.Trim.Near.seq (calm_among fun _ => own_prim rfl) fun _ => trivial) fun _ => trivial
  · exact Keygen.Links.Trim.Near.seq (pad ..) fun _ => trivial
  · exact Keygen.Links.Trim.Near.seq (pad ..) fun _ => Keygen.Links.Trim.Near.seq (tags _ rfl _) fun _ => trivial
  · exact Keygen.Links.Trim.Near.seq (pad ..) fun _ => trivial
  · exact Keygen.Links.Trim.Near.seq (own_prim rfl) fun _ => Keygen.Links.Trim.Near.seq (tags _ rfl _) fun _ => trivial
  · exact Keygen.Links.Trim.Near.seq (own_prim rfl) fun _ => Keygen.Links.Trim.Near.seq (tags _ rfl _) fun _ => trivial
  · exact Keygen.Links.Trim.Near.seq (pad ..) fun _ => trivial
theorem own_code (i) (p : Keygen.Whole.Code α) : Calm (Own (Λ := Λ) i) (p.via fun z => (.ask (.inl z) .ret : Steps Λ _)) := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask z k ih => exact ⟨trivial, ih⟩
theorem own_step (loads p sealed tags) : Calm (Own s.me) (s.step T N loads (.reply p sealed tags)) := by
  rcases e : s.view.take s.round ((p.cut N).reply 0 0 0 0 0) with _ | next
  · rw [Keygen.Links.Counts.step_none _ _ e]; trivial
  rw [Keygen.Links.Counts.step_some _ _ e]
  refine Keygen.Links.Trim.Near.seq ?_ fun _ => Keygen.Links.Trim.Near.ite (fun _ => trivial) fun _ => Keygen.Links.Trim.Near.seq (Keygen.Links.Trim.Near.ite (fun _ => calm_map (calm_among fun _ =>
    Keygen.Links.Trim.Near.ite (fun _ => own_prim rfl) fun _ => own_prim rfl)) fun _ => trivial) fun y => Keygen.Links.Trim.Near.seq (own_code ..) fun v => ?_
  · cases p.cut N with
    | digits => exact own_tested ..
    | vows => exact calm_map (own_tested ..)
    | openings => exact Keygen.Links.Trim.Near.seq (own_tested ..) fun _ => Keygen.Links.Trim.Near.seq (Keygen.Links.Trim.Near.each fun _ =>
        Keygen.Links.Trim.Near.ite (fun _ => calm_map (own_prim trivial)) fun _ => trivial) fun _ => trivial
    | _ => trivial
  · unfold Keygen.Links.Counts.finish
    exact Keygen.Links.Trim.Near.ite (fun _ => trivial) fun _ => Keygen.Links.Trim.Near.ite (fun _ => calm_map (Keygen.Links.Trim.Near.seq (calm_among fun _ => own_prim rfl) fun _ =>
      Keygen.Links.Trim.Near.seq (own_prim rfl) fun _ => Keygen.Links.Trim.Near.seq (own_tags (Seat.after { s with points := y } (p.cut N) sealed v) _) fun _ => trivial))
      fun _ => calm_map (own_speak (Seat.after { s with points := y } (p.cut N) sealed v) _)
end
/-- The cells that the store reads for party i. -/
def Mine (i : Party) : Spots Λ → Prop | .inl _ => True | .inr z => Shown {i} z
theorem pair_mem {C : Finset Party} {i : Party} (m : i ∈ C) (j : Party) : max i j < min i j ∨ min i j ∈ C ∨ max i j ∈ C := by
  rcases le_total i j with e | e
  exacts [.inr (.inl (by simpa [e])), .inr (.inr (by simpa [e]))]
theorem mine_answer (x : Keygen.Links.Prim Λ) (w : Ring Λ) : Calm (Mine (caller x)) (Ring.answer N ∅ x w) := by
  have str (i j y) : Calm (Mine i) (w.stream ∅ i j y) := Keygen.Links.Trim.Near.ite (fun _ => trivial) fun _ => ⟨pair_mem (mem_singleton_self i) j, fun _ => trivial⟩
  have zero (i ι d) : Calm (Mine i) (w.zeroShare N ∅ i ι d) := calm_map (calm_among fun _ => calm_map (str ..))
  cases x with
  | link | reveal => trivial
  | pad => exact calm_map (zero ..)
  | tag | test | point | encrypt | decrypt | stored => exact calm_map (str ..)
  | masks | errors | coinKey => exact ⟨mem_singleton_self _, fun _ => trivial⟩
  | G => exact ⟨trivial, fun _ => trivial⟩
  | vow i d y =>
    simp only [Ring.answer]
    cases w.vowed i
    exacts [Keygen.Links.Trim.Near.seq (zero ..) fun _ => ⟨mem_singleton_self _, fun _ => ⟨trivial, fun _ => trivial⟩⟩, trivial]
section
variable {Q σ : Type} {R : Q → Type} {g : (z : Cell Λ) → z.Ans} {read : (z : Cell Λ) → Prog Q R z.Ans}
  {host : (x : Q) → σ → Code Λ (R x × σ)} {u : σ} {A : Spots Λ → Prop}
  (ok : ∀ z, A z → Sure g ((read (place z)).serve host u) (· = (g (place z), u)))
include ok
theorem sure_below {p : Keygen.Links.Base Λ α} {P} (calm : Calm A p) (h : Sure (pull g) p P) :
    Sure g ((p.via fun
      | .inl (.inl (.inl z)) => read (.inl (.inl (.inl z))) | .inl (.inl (.inr z)) => read (.inl (.inr z))
      | .inl (.inr z) => read (.inr (.inl z)) | .inr (.inl z) => read (.inr (.inr (.inl (turned ∅ z))))
      | .inr (.inr z) => read (.inr (.inr (.inr z)))).serve host u) fun r => P r.1 ∧ r.2 = u := by
  induction p with
  | ret a => exact ⟨h, rfl⟩
  | draw q k ih => exact fun b m => ih b (calm b) (h b m)
  | ask z k ih =>
    refine sure_serve_bind.2 ?_
    rcases z with ((z | z) | z) | z | z
    case inr.inl =>
      have go := ok _ calm.1
      rw [place, ← show turned ∅ z = z from if_neg (by simp)] at go
      exact go.mono fun _ e => e ▸ (show turned ∅ z = z from if_neg (by simp)).symm ▸ ih _ (calm.2 _) h
    all_goals exact (ok _ calm.1).mono fun _ e => e ▸ ih _ (calm.2 _) h
/-- The code of a party gives what it gives in the static game with no corrupt party. -/
theorem sure_running {C : Finset Party} {G} (pub : ∀ z, A (.inl z)) (fit : ∀ x, G (.inr x) → (C = ∅ ∨ ¬ x matches .link ..) ∧
      ∀ w : Ring Λ, Calm A (Ring.answer N ∅ x w)) {p : Steps Λ α} (calm : Calm G p) {w : Ring Λ} {P}
    (h : Sure (pull g) (p.serve (below Λ N ∅) w) P) : Sure g ((running N read C p (w, fun _ => ∅)).serve host u)
      fun r => P (r.1.1, r.1.2.1) ∧ r.1.2.2 = (fun _ => ∅) ∧ r.2 = u := by
  unfold running
  induction p generalizing w with
  | ret a => exact ⟨h, rfl, rfl⟩
  | draw q k ih => exact fun b m => ih b (calm b) (h b m)
  | ask z k ih =>
    refine sure_serve_bind.2 ?_
    rcases z with (z | z) | x
    · exact sure_serve_bind.2 ((ok (.inl (.inl (.inl z))) (pub _)).mono fun _ e => e ▸ ih _ (calm.2 _) h)
    · exact sure_serve_bind.2 ((ok (.inl (.inl (.inr z))) (pub _)).mono fun _ e => e ▸ ih _ (calm.2 _) h)
    · refine sure_serve_bind.2 ((sure_below ok ((fit x calm.1).2 w) (sure_bind.1 h)).mono ?_)
      rintro ⟨y, _⟩ ⟨hy, rfl⟩
      have go := ih _ (calm.2 _) hy
      cases x
      case link i a b =>
        obtain rfl := (fit _ calm.1).1.resolve_right (not_not.2 rfl)
        have e : update (fun _ : Party => (∅ : Finset Party)) i (Finset.filter (b · ≠ 0) ∅) = fun _ => ∅ := update_eq_self i _
        show Sure g (Prog.serve host (Prog.serve _ _ (y.2, update (fun _ : Party => (∅ : Finset Party)) i (Finset.filter (b · ≠ 0) ∅))) _) _
        rw [e]; exact go
      all_goals exact go
end
theorem sure_plain {g : (z : Cell Λ) → z.Ans} {p : Code Λ α} {P : α → Prop}
    (h : Sure g (p.serve (fun z _ => (·, ()) <$> call z) ()) fun r => P r.1) : Sure g p P := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask z k ih => exact ih _ h
theorem sure_real {g : (z : Cell Λ) → z.Ans} {C : Finset Party} {G} (fit : ∀ x, G (.inr x) → C = ∅ ∨ ¬ x matches .link ..)
    {p : Steps Λ α} (calm : Calm G p) {w : Ring Λ} {P} (h : Sure (pull g) (p.serve (below Λ N ∅) w) P) :
    Sure g (running N call C p (w, fun _ => ∅)) fun r => P (r.1, r.2.1) ∧ r.2.2 = fun _ => ∅ :=
  sure_plain ((sure_running (A := fun _ => True) (read := call) (host := fun z _ => (·, ()) <$> call z) (u := ()) (fun _ _ => rfl)
    (fun _ => trivial) (fun x c => ⟨fit x c, fun _ => calm_true _⟩) calm h).mono fun _ e => ⟨e.1, e.2.1⟩)
end Graupel.Adaptive.Keygen.Wire.Control
