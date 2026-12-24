import Graupel.Adaptive.Keygen.Proof.Wire.Masks.Falls
/-! # The layer hides the secrets of h: whole runs -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Wire.Hide
open Classical Finset Function Common Common.Threshold
open Common.Channels (win)
open Graupel.Keygen.Whole (Names honest lead)
open Graupel.Keygen.Links (Tools Seat Order)
open Graupel.Keygen.Links.Trim (leaves_seq leaves_all)
open Graupel.Release (Entry)
open _root_.Graupel.Adaptive.Keygen.One (fallen_first)
open scoped ENNReal
variable {Λ : Tools} {T N : ℕ} {h : Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {c : Count} {e : Spare} {P : Stand}
  {whole : Bool}

/-! ## All parties wait for a whole naming -/
def Waits (whole : Bool) (k : Desk Λ) : Prop := whole → k.named = false → ∀ j, (k.seats j).round = 21
theorem step_waits {a : Seat Λ} (r : a.round = 21) (o : Order Λ) : a.step T N loads o = pure (none, none, a) := by
  cases o with
  | begin => exact if_pos (by omega)
  | reply p sealed tags => exact Keygen.Links.Counts.step_none _ _ (by rw [r]; cases p <;> rfl)
theorem leaves_ite {Q α : Type} {R : Q → Type} {A : α → Prop} {a : Prop} {_ : Decidable a} {p q : Prog Q R α} (hp : Leaves A p)
    (hq : Leaves A q) : Leaves A (ite a p q) := by split_ifs <;> assumption
theorem middle_waits (x) (a : Mid Λ T N F) (w : Waits whole a.1) :
    Leaves (fun r => Waits whole r.2.1) (middle Λ T N h loads F whole e P x a) := by
  obtain ⟨k, g, l⟩ := a
  rcases x with (x | z | z | ⟨i, o⟩ | j | z | ⟨j, u⟩) | σ <;> rw [middle]
  · exact leaves_ite (leaves_seq (leaves_all _) fun _ _ => w) w
  · exact fun _ => w
  · exact fun _ => w
  · refine leaves_ite w ?_
    dsimp only
    by_cases q : whole = true ∧ k.named = false
    · rw [Desk.step, step_waits (w q.1 q.2 i), serve_pure, map_pure, pure_bind, if_neg fun a => nomatch a.1]
      intro _ _ j
      show (update k.seats i (k.seats i) j).round = 21
      rw [update_eq_self]; exact w q.1 q.2 j
    have step : Leaves (fun r => r.2.2.named = k.named) (k.step T N h loads e call P i (k.seats i) o : Base Λ _) :=
      leaves_map (leaves_all _) fun _ _ => by dsimp only; split_ifs <;> rfl
    refine leaves_seq step fun r s => ?_
    have done {k' : Desk Λ} (u : k'.named = r.2.2.named) : Waits whole k' := fun a b => (q ⟨a, s ▸ u ▸ b⟩).elim
    split
    · exact leaves_ite (done rfl) (leaves_seq (leaves_all _) fun _ _ => done rfl)
    · refine leaves_ite (done rfl) (leaves_ite ?_ ?_) <;> refine leaves_seq (leaves_all _) fun _ _ => ?_ <;>
        exact leaves_ite (leaves_seq (leaves_all _) fun _ _ => done rfl) (done rfl)
    · exact done rfl
  · refine leaves_ite w (leaves_seq (leaves_all _) fun r _ => ?_)
    cases r.1
    exacts [w, leaves_seq (leaves_all _) fun _ _ => w]
  · exact leaves_ite (fun _ => w) w
  · exact fun a b j' => by rw [seated, if_neg fun u => u.1 a]; exact w a b j'
  · exact leaves_ite w fun _ => leaves_ite nofun fun _ => nofun

/-! ## The start and the verdicts -/
theorem tied_first : Tied T N h F P (.start Λ, first T N F, []) (.start Λ) (false, Plays.lonely T N F P.draw P.streams P.keys) fun _ => none := by
  refine ⟨notMem_empty h, fallen_first.symm, rfl, rfl, rfl, ⟨fun _ => rfl, fun _ => rfl, nofun, fun j e => by simp [Desk.start, Seat.blank] at e,
      nofun, fun _ _ => nofun, by simp [Desk.start], fun _ => Subset.rfl, fun _ _ => nofun⟩,
    ⟨0, 0, fun _ => none, ?_, fun _ _ _ => rfl, nofun, nofun, fun _ _ _ => rfl, fun _ e => by simp [Desk.start, Seat.blank] at e, fun _ => rfl, nofun⟩,
    ⟨rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩, rfl, nofun, fun e => by simp [Desk.start, Seat.blank] at e, fun _ _ => rfl, fun _ _ => rfl, nofun, nofun⟩,
    rfl, fun _ _ => rfl, fun _ => rfl, nofun⟩
  refine congrArg (fun s => ({ Desk.start Λ with seats := s } : Desk Λ)) (funext fun j => ?_)
  unfold veil; split_ifs <;> rfl
theorem tied_last {a k b n} (o : Tied T N h F P a k b n) (f : Forgery types) (t : Answers) :
    win (ro dist) (verdict Λ T N h F c f a.1.seats a.2.1 a.2.2) t ≤ win (ro dist) ((solo T N h F c).last (kept N h k.fallen f) b.2 : Keygen.Code Prop) t := by
  obtain ⟨x, y, L, rfl, -⟩ := o.cover
  by_cases m : lead N (fallen T N F a.2.1) = h ∧ ∃ i, (a.1.seats i).round = 32
  swap
  · refine le_trans (mean_le _ fun r hr => ?_) zero_le
    obtain ⟨u, -, rfl⟩ := mem_lawWith_map.1 hr
    exact (ind_neg fun q => m ⟨q.1, q.2.1⟩).le
  obtain ⟨i, st⟩ := m.2
  have e : ((solo T N h F c).last (kept N h (veiled h a.1 x y L).fallen f) b.2 : Keygen.Code Prop) =
      (b.2.2.1.changed ∧ ·) <$> onQuery ((model F T N).forged 4 (c.new T N F a.2.2) f a.2.1) := by
    rw [kept, if_pos (show lead N (veiled h a.1 x y L).fallen = h from (congrArg _ o.fallen).trans m.1)]
    show (b.2.2.1.changed ∧ ·) <$> onQuery ((model F T N).forged 4 (c.new T N F b.2.2.2.2) f b.2.2.2.1) = _
    simp only [Model.forged, o.record, o.games.log]
  rw [e, verdict, win, win, mean_lawWith_map, mean_lawWith_map]
  exact mean_mono _ fun r _ => ind_mono fun q => ⟨o.sync.changed.trans (o.order.stored i st).2, q.2.2⟩

/-! ## The two orders of the hosts -/
section
variable {Q σ α : Type} {R : Q → Type} (H : (x : Q) → σ → Keygen.Code (R x × σ))
def beneath : (x : Q ⊕ Note Λ) → Notes Λ → Prog Q R (Two R (Note.Ans Λ) x × Notes Λ)
  | .inl x, t => (·, t) <$> call x | .inr x, t => noting Λ x t
def above : (x : Q ⊕ Note Λ) → σ → Base Λ (Two R (Note.Ans Λ) x × σ)
  | .inl x, b => onOver Λ (H x b) | .inr n, b => (·, b) <$> note n
theorem law_noting (x : Note Λ) (n : Notes Λ) (b : σ) (t : Answers) : lawWith (ro dist) ((noting Λ x n).serve H b) t =
    (lawWith (ro dist) (noting Λ x n : Keygen.Code _) fun _ => none).map fun r => ((r.1, b), t) := by
  rcases x with z | _ | _ | _ <;> simp only [noting]
  · cases n z
    · simp only [Option.elim_none, serve_map, serve_sample, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
    · simp only [Option.elim_some, serve_pure, lawWith_pure, PMF.pure_map]
  all_goals simp only [serve_pure, lawWith_pure, PMF.pure_map]
/-- The tables may answer below a host or above it. -/
theorem swap_hosts (p : Over Λ R α) (b : σ) (t : Answers × Notes Λ) (φ : α → σ → Answers → ℝ≥0∞) :
    mean (lawWith (ro dist) ((p.serve beneath t.2).serve H b) t.1) (fun r => φ r.1.1.1 r.1.2 r.2) =
      mean (lawWith tables (p.serve (above H) b) t) fun r => φ r.1.1 r.1.2 r.2.1 := by
  induction p generalizing b t with
  | ret a => exact (mean_pure ..).trans (Eq.symm (mean_pure ..))
  | draw l k ih => exact (mean_bind ..).trans ((mean_congr _ fun a _ => ih a b t).trans (mean_bind ..).symm)
  | ask x k ih =>
    rw [Prog.ask_eq, serve_seq, serve_seq, serve_seq, serve_call, serve_call, mean_lawWith_seq, mean_lawWith_seq]
    rcases x with x | x
    · rw [beneath, above, serve_map, serve_call, mean_lawWith_map, law_onOver, mean_map]
      exact mean_congr _ fun r _ => ih r.1.1 r.1.2 (r.2, t.2)
    · rw [beneath, above, law_noting, mean_lawWith_map, note, lawWith_call]
      simp only [tables, Keygen.Links.both, mean_map]
      exact mean_congr _ fun r _ => ih r.1.1 b (t.1, r.1.2)
end

/-! ## All calls -/
theorem keeps (others : Others) (own : Own) (stores : Stores) (fit : Plays.Fit T N h) (keep : P.keep) (point : P.point = none) :
    ∀ x : Call Λ T N F ⊕ Names, Keeps T N h loads F c e P Waits x
  | .inl (.move x) => fun w a k b t o _ => keeps_move x w a k b t o trivial
  | .inl (.stream z) => fun w a k b t o _ => keeps_stream z w a k b t o trivial
  | .inl (.hash z) => fun w a k b t o _ => keeps_hash z w a k b t o trivial
  | .inl (.look z) => fun w a k b t o _ => keeps_look z w a k b t o trivial
  | .inl (.fall j) => fun w a k b t o _ => keeps_fall j w a k b t o trivial
  | .inl (.seat j u) => fun w a k b t o _ => keeps_seat fit j u w a k b t o trivial
  | .inr σ => keeps_names fit σ
  | .inl (.order i x) => fun w a k b t o _ => by
    by_cases r : (a.1.seats i).round = 31
    · exact stores Λ T N h loads E F c e P fit keep point i x w a k b t o r
    by_cases m : i = h
    · subst m; exact own Λ T N i loads E F c e P fit keep point x w a k b t o r
    · exact others Λ T N h loads E F c e P fit keep point i x m w a k b t o r
theorem masks_of (others : Others) (own : Own) (stores : Stores) : Masks := fun Λ T N h loads E F c whole A fit e P keep point => by
  let both (x : Call Λ T N F ⊕ Names) (u : Desk Λ × Lone T N F) : Base Λ (Tamper.Named (Call.Ans Λ T N F) Names x × Desk Λ × Lone T N F) :=
    (fun r => (r.1.1, r.1.2, r.2)) <$> (serving Λ T N h loads F e whole x u.1).serve (lifted T N h F c) u.2
  have run := Keygen.Whole.Mirror.run (h := under tables (middle Λ T N h loads F whole e P)) (h' := under tables both) (Lost := fun _ => False)
    (Rel := fun u u' => u.2 = u'.2 ∧ Tied T N h F P u.1 u'.1.1 u'.1.2 u.2.2 ∧ Waits whole u.1.1) (fun _ _ => False.elim) (fun x u u' o => by
      unfold under
      rw [← o.1, lawWith_map, PMF.map_comp]
      refine Coupled.map ?_
      exact (Keygen.Whole.Mirror.with_left (keeps others own stores fit keep point x whole _ _ _ _ o.2.1 o.2.2)
        (lawWith_leaves (middle_waits x _ o.2.2) _)).mono (fun r r' a => .inr ⟨a.2.1, a.2.2.1, a.2.2.2, a.1⟩) le_rfl le_rfl) (A ())
    (s := ((.start Λ, first T N F, []), fun _ => none, fun _ => none))
    (t := ((.start Λ, false, Plays.lonely T N F P.draw P.streams P.keys), fun _ => none, fun _ => none)) ⟨rfl, tied_first, fun _ _ _ => rfl⟩
  have := run (fun r => win (ro dist) (verdict Λ T N h F c r.1 r.2.1.1.seats r.2.1.2.1 r.2.1.2.2) r.2.2.1)
    (fun r => win (ro dist) ((solo T N h F c).last (kept N h r.2.1.1.fallen r.1) r.2.1.2.2 : Keygen.Code Prop) r.2.2.1)
    (fun _ => Channels.win_le_one ..) (by
      rintro r r' (a | ⟨a, b, d, -⟩)
      · exact a.elim
      · rw [← a, ← b]; exact tied_last d ..)
  rw [one_mul, add_zero] at this
  refine le_of_eq_of_le ?_ (this.trans_eq ?_)
  · rw [win, midRun, mean_lawWith_seq, mean_lawWith_serve]
    exact mean_congr _ fun r _ => by rw [law_onOver, mean_map]; rfl
  · have same : above (Λ := Λ) ((solo T N h F c).ideal N (Keygen.others N h)) = lifted T N h F c := funext₂ fun x _ => by cases x <;> rfl
    have swap := swap_hosts ((solo T N h F c).ideal N (Keygen.others N h)) ((A ()).serve (serving Λ T N h loads F e whole) (.start Λ))
      (false, Plays.lonely T N F P.draw P.streams P.keys) (fun _ => none, fun _ => none)
      fun a b t => win (ro dist) ((solo T N h F c).last (kept N h a.2.fallen a.1) b.2 : Keygen.Code Prop) t
    erw [same] at swap
    refine Eq.symm ((mean_lawWith_seq ..).trans (Eq.trans ?_ (swap.trans ?_)))
    · exact congrArg (fun H => mean (lawWith _ (Prog.serve _ (Prog.serve H _ _) _) _) _) (funext₂ fun x _ => by cases x <;> rfl)
    · erw [serve_serve_pair]
      rw [mean_lawWith_map, mean_lawWith_serve]
      rfl
end Graupel.Adaptive.Keygen.Wire.Hide
