import Rime.Counted.Proof.Laws.Front
import Rime.Counted.Proof.Laws.Plan
import Rime.Proof.Sessions.CountWorks
noncomputable section
set_option synthInstance.maxSize 2000
namespace Rime.Counted.Laws
open Classical Function Common Rime.Keygen
open Rime
open Common (Bytes Prog call)
section
variable {I Q α β I' Q' α' I'' Q'' α'' Z Z₀ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {V : Z → Type} {V₀ : Z₀ → Type}
theorem Within.ite {P : Q → Prop} {p p' : Prog Q R β} {c : Prop} {_ : Decidable c} (h : Within P p) (h' : Within P p') :
    Within P (if c then p else p') := by split_ifs <;> assumption
theorem Within.elim {P : Q → Prop} {o : Option α} {p : Prog Q R β} {f : α → Prog Q R β} (h : Within P p) (h' : ∀ a, Within P (f a)) :
    Within P (o.elim p f) := by cases o; exacts [h, h' _]
theorem within_right {A : Q' → Prop} {P : Z → Prop} {P₀ : Z₀ → Prop} {p : Prog (Q' ⊕ Z) (Two R' V) β} (h : Within (Sum.elim A P) p) :
    Within (Sum.elim A (Sum.elim P₀ P)) (right (V₀ := V₀) p) := by
  induction p with
  | ret => trivial
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask y k ih => cases y <;> exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem within_inner {M : Layer I' R' α' I'' R'' α''} {P₀ : Z₀ → Prop} {P : M.Z → Prop} (h : ∀ x s, Within (Side P) (M.host x s))
    (p : Prog (Q' ⊕ Z₀) (Two R' V₀) β) : Within (Side P₀) p → ∀ t, Within (Side (Sum.elim P₀ P)) (p.serve (M.inner V₀) t) := by
  induction p with
  | ret => exact fun _ _ => trivial
  | draw l k ih => exact fun w t b hb => ih b (w b hb) t
  | ask y k ih =>
    intro w t
    rw [Prog.serve]
    refine Within.bind (fun r : Two R' V₀ y × M.σ => ih r.1 (w.2 _) r.2) ?_
    cases y
    exacts [within_right (h _ t), ⟨w.1, fun _ => trivial⟩]
variable {L : Layer I R α I' R' α'} {M : Layer I' R' α' I'' R'' α''}
theorem Spares.comp {P P'} (h : Spares L P) (h' : Spares M P') : Spares (L.comp M) (Sum.elim P P') :=
  ⟨fun i => (within_right (h'.first i)).seq fun _ => (within_inner h'.host _ (h.first _) _).map _,
    fun x _ => (within_inner h'.host _ (h.host x _) _).map _,
    fun a _ => (within_inner h'.host _ (h.last a _) _).seq fun _ => within_right (h'.last _ _)⟩
theorem Spares.limited {P o N d} (h : Spares L P) : Spares (_root_.Cost.limited L o N d) P :=
  ⟨fun i => (h.first i).map _, fun x _ => .ite ((h.host x _).map _) (.ite ((h.host x _).map _) trivial), fun a _ => h.last a _⟩
theorem spares_any (L : Layer I R α I' R' α') : Spares L All :=
  have (z : Q' ⊕ L.Z) : Side All z := by cases z <;> trivial
  ⟨fun _ => .all _ this, fun _ _ => .all _ this, fun _ _ => .all _ this⟩
end
variable (x : Caps) {I' Q' α' β : Type} {R' : Q' → Type}
open Rime.Share in
theorem spares_sums : Spares (Share.toSums (W := x.W) x.U) (Called x) := by
  have b (y) : Within (Side (Called x)) (_root_.Rime.Share.box (W := x.W) y) := .call trivial
  have s (y) : Within (Side (Called x)) (Share.side (W := x.W) (.s y)) := .call trivial
  have t {g i d} : Within (Side (Called x)) (Share.side (W := x.W) (.pad g i d)) := .call trivial
  have f (y) : Law.Calls Sum.isRight (fips (W := x.W) y) 0 := ⟨le_rfl, fun _ => trivial⟩
  have up {β : Type} {p : U x.ρ x.W β} {n} (e : n = 0) (h : Law.Calls Sum.isRight p n) : Within (Side (Called x)) p :=
    (Within.of_calls (e ▸ h)).mono fun | .inl _, _ => trivial | .inr _, e => by cases e
  have r (c y) : Within (Side (Called x)) (reads (W := x.W) Share.side true c y) := by
    cases y
    case commit => exact .elim ((s _).seq fun _ => .ite (t.map _) trivial) fun _ => trivial
    all_goals exact s _
  have q (g i k a room y l) : Within (Side (Called x)) (request (W := x.W) g i k a room y l) := by
    cases y with
    | offer => rw [request]; exact .ite ((Within.sample _).seq fun _ => (s _).seq fun _ => trivial) trivial
    | commit u salt =>
      rw [request]
      refine .ite (Within.seq ?_ fun _ => .elim trivial fun _ => (Within.sample _).seq fun _ => (s _).seq fun _ => trivial) trivial
      unfold Share.blank
      exact (Within.sample _).seq fun _ => .elim trivial fun _ => Within.seq (.call trivial) fun _ => (Within.sample _).seq fun _ => trivial
    | reveal u S cms sealed ctx M =>
      rw [request]
      split
      · refine .ite (.ite ((up rfl (calls_digest' f _ _)).seq fun _ => (s _).seq fun _ => .ite ?_ trivial) trivial) trivial
        extract_lets n jp
        have hj : ∀ s', Within (Side (Called x)) (jp s') := fun s' =>
          Within.seq (.each fun _ => .ite (.ite t (.pure _)) (.pure _)) fun _ => Within.seq (b _) fun _ => .elim (.pure _) fun _ =>
            Within.seq (.sample _) fun _ => .pure _
        exact .ite (hj _) (((b _).map _).seq fun _ => hj _)
      · trivial
    | sign u sd =>
      rw [request]
      split
      · refine .ite (Within.seq (.each fun _ => .ite (r _ _) (.pure _)) fun _ => .ite ?_ (.pure _)) (.pure _)
        refine Within.seq (up (by simp) (calls_picks' f ..)) fun _ => .ite ?_ (.pure _)
        refine Within.seq (s _) fun _ => Within.seq (.each fun _ => .elim (.pure _) fun _ => (b _).map _) fun _ => ?_
        refine Within.seq (b _) fun _ => .elim (.pure _) fun _ => ?_
        exact Within.seq (.each fun _ => .ite (Within.seq (s _) fun _ => Within.map _ (.elim (.sample _) fun _ => .pure _)) (.pure _)) fun _ => .pure _
      · trivial
  refine ⟨fun _ => (Within.sample _).map _, fun y a => ?_, fun _ _ => trivial⟩
  change Within _ (host (W := x.W) x.U y a)
  cases y with
  | s y => exact (r _ y).map _
  | name => trivial
  | request i l free y =>
    simp only [host]
    split
    · exact (q ..).map _
    · trivial
  | _ => exact (b _).map _
variable (r : ℕ)
theorem spares_lat (M : Solve x I' R' α') : Spares ((front x).comp ((lat₁ x r).comp (endP x M))) (Sum.elim All (Sum.elim (latP x) All)) :=
  (spares_any _).comp ((((spares_any _).comp (spares_sums x).limited).comp (spares_any _)).comp (spares_any _))
end Rime.Counted.Laws
