import Refine.GraupelReshare.Statement.Pins
import Refine.GraupelReshare.Witness.GameWon
import Refine.Graupel.Pins
/-! # The crates graupel and graupel-reshare: what pins the game -/
noncomputable section
namespace Refine.GraupelReshare.Pins
open Classical Common Common.Threshold _root_.Graupel _root_.Graupel.Control Graupel.Reshare Finset Function
open Refine.Graupel (Only)
open Refine.Graupel.Pins (kept kept_first sure_of some_did caps sum_le listed)
open Refine.GraupelReshare.Witness

theorem allowed : Allowed := fun D f w i r x h => by
  suffices ∀ l : List (Command D.τ), l.length ≤ 2 ^ 32 → D.Capped l from this _ ((listed ..).trans h)
  intro l len
  refine ⟨(sum_le _ 8 (fun c => ?_) l).trans (by omega), ?_, (sum_le _ 1 (fun c => ?_) l).trans (by omega)⟩
  · split
    · rename_i t; have := t.extra.2; omega
    · omega
  · have := (caps (τ := D.τ) (X := Digest) (A := Attempt) (fun a => a.getLeft?.bind Sum.getRight?) l).2
    simp only [Option.bind_eq_some_iff, Sum.getLeft?_eq_some_iff, Sum.getRight?_eq_some_iff, exists_eq_right, Fintype.card_fin] at this
    exact this.trans (by omega)
  · split <;> omega

variable (D : Deployment) (f : D.Steps)
/-- The test on moves, read on the machines with the step f. -/
def spares (msg : Bytes) (j : Threshold.Request D.τ → Seat D.L) : Move (D.schemeWith f) → Prop
  | .step i r x => D.Spares msg j (.step i r x)
  | _ => True
theorem passed {α : Type} {msg j} {p : Prog D.Moves Move.Reply α} (h : Only (D.Spares msg j) p) :
    Only (spares D f msg j) (p.via (D.pass f)) := by
  induction p with
  | ret a => trivial
  | draw d k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    cases x with
    | ideal _ x => exact x.elim
    | step => exact ⟨h.1, fun r => ih r (h.2 r)⟩
    | _ => exact ⟨trivial, fun r => ih r (h.2 r)⟩
theorem wonAfter : WonAfter := fun D moment C msg j P hC hj hP W => by
  refine sure_game _ _ _ _ W (fun pub => ∃ s, Opens pub.1.pk s) (Surely.map (sure_setup D W)) fun pub st u opens => sure_bind.2 ?_
  set f := D.step W
  set M := D.modelWith f
  simp only [Deployment.forgerAfter, via_bind]
  refine sure_serve_bind.2 ((sure_of (kept M _ C (fun _ _ h => h) pub (passed D f (hP _)) _
    (kept_first (spares D f msg j) C pub))).mono ?_)
  rintro ⟨_, w, st, u⟩ ⟨e, bad, ok⟩
  let x : Forgery D.τ := ⟨⟨pub.1.pk, Reshare.committee 0⟩, msg, (forged 0 0 W.signing pub.1.pk msg).sig⟩
  show Sure W (D.goal f moment x ⟨w, st, u⟩) id
  dsimp only at e bad ok
  have few (h : Holding D.τ) (h0 : ∃ p, h.com = Reshare.committee p) : #{c ∈ h.com.parties | ¬ M.Honest w h c} < h.com.T := by
    obtain ⟨p, h0⟩ := h0
    refine lt_of_le_of_lt (card_le_card fun c hc => ?_) ((hC p).trans_eq (by rw [h0]; rfl))
    obtain ⟨a, b⟩ := mem_filter.1 hc
    rw [h0] at a
    refine mem_filter.2 ⟨by_contra fun n => b ⟨⟨c, rfl, trivial⟩, fun ⟨i, a, b, _⟩ => n (a ▸ bad i b)⟩, (mem_filter.1 a).2⟩
  have moved {h new : _} (h0 : ∃ p, h.com = Reshare.committee p) : M.Agreed w (strictAt 4) h new → ∃ p, new = Reshare.committee p :=
    fun ⟨aux, a⟩ => let ⟨_, _, _, _, _, _, s⟩ := some_did M (few h h0) a; ok _ _ _ _ _ s
  have accepted : Sure W (accepts (fun x => call (Sum.inl (Oracle.H x) : Oracles)) 55 pub.1.pk msg x.sig) id := by
    have := Sure.via (g := W.signing) (g' := W) (r := fun z => call (Sum.inl z : Oracles)) (fun _ => rfl)
      (forged_accepted (T := 0) (N := 0) (msg := msg) opens)
    rwa [via_accepts'] at this
  have given : (D.schemeWith f).given w.pub ⟨pub.1.pk, Reshare.committee 0⟩ := by rw [e]
  refine sure_map.2 (sure_map.2 (accepted.mono fun _ v => ⟨⟨v, .inl given, fun h reach => few h ?_⟩, ?_⟩))
  · induction reach with
    | first => exact ⟨0, rfl⟩
    | next _ a ih => exact moved ih a
  · have new (Q : Seat D.L → Threshold.Request D.τ → Prop) (hQ : ∀ c r, Q c r → ∃ run, w.Started c run (.sign r)) :
        M.New w Q true 4 x := fun h line => by
      have : ∃ p, h.com = Reshare.committee p := by
        induction line with
        | first => exact ⟨0, rfl⟩
        | next _ a _ _ ih => exact moved ih a
      rintro ⟨r, ⟨-, same⟩, enough, all, -⟩
      obtain ⟨c, did⟩ := some_did M (few h this) enough
      obtain ⟨_, _, _, s⟩ := hQ c r did
      obtain ⟨_, _, _, s'⟩ := hQ _ r (all _ (ok _ _ _ _ _ s same).1 ⟨⟨_, rfl, trivial⟩, fun ⟨i, a, b, _⟩ => hj r (a ▸ bad i b)⟩)
      exact (ok _ _ _ _ _ s' same).2 rfl
    cases moment
    · exact fun y => new _ fun c r ⟨i, a, run, s, _⟩ => ⟨run, a ▸ s⟩
    · exact fun y => new _ fun c r ⟨_, run, _, _, s, _⟩ => ⟨run, s⟩
end Refine.GraupelReshare.Pins
