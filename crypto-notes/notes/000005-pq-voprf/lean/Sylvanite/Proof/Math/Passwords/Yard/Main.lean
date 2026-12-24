import Sylvanite.Proof.Math.Passwords.WebRaid.Hall
import Sylvanite.Proof.Math.Passwords.WebRaid.HallSlip
import Sylvanite.Proof.Math.Passwords.Yard.Costs
import Sylvanite.Proof.Math.Passwords.Yard.Lin
import Sylvanite.Proof.Math.Passwords.Yard.Plays
/-! The claims about the whole web server, from those of the raid and binding. -/
open ENNReal
namespace Sylvanite.Pw.Yard
open Final Final.Model Harden Web
variable [Raid.Channel] {Leak : Type} {M : Model Bytes H} {T : Scheme Bytes H Leak} {hard} (shape : Bytes → Option Shape)

theorem raided {Γ : Played M Leak} {o : Oprf M Leak} {work work' μ δ δ' off} (st : Stand T hard Γ)
    (hs : ∀ k, ∀ s ∈ shape k, s.resp < 2 ^ 20)
    (h : Raid.Secure Γ shape o work μ δ off) (h' : Binding Γ shape work' δ') :
    Raided shape Γ o work μ δ (fun b => δ' b.calls (work' { b.playing (2 ^ 41 * b.keys + 2 ^ 25 * b.calls) with own := b.calls }))
      (thief shape T hard) := by
  obtain ⟨ok, hM⟩ := st.point
  have cv α tenant (A : Adv M Leak Op Op.Ans α) b m t (x : Op.weights.Bounds A b) (y : Calls A (Sum.elim Op.fee fun _ => 0) m)
      (z : o.fits (Op.weights.count (b.playing m)) (Op.weights.extra (b.playing m)) t) :
      o.Covers Raid.Op.weights (b.playing m) t (thief shape T hard tenant A) :=
    ⟨quiet_bounds (cast_bounds shape T hard tenant st.affords x y), z⟩
  refine ⟨cv, fun r tenant g p A b m t y x z => ?_, fun r tenant g p A b m t y x z => ?_⟩
  · rw [st.play (guessing_linear shape r tenant g p)]
    refine (guessing_le (T := T) (hard := hard) (shape := shape) (rates := r) (tenant := tenant) (g := g) (p := p) hM st.steady hs A).trans ((hall_or T hard shape r _ (fun _ s => s.slipped) _).trans
      (add_le_add ((guessed_le T hard shape r g p _).trans ?_)
        (slipped_le shape r T hard st h' _ (cast_bounds shape T hard tenant st.affords x y))))
    rw [← st.play (Raid.guessing_linear shape r false g p)]
    exact h.guessing r false g p _ _ t nofun (cv _ tenant A b m t x y z)
  · rw [st.play (forging_linear shape r tenant g p)]
    refine (forging_le (T := T) (hard := hard) (shape := shape) (rates := r) (tenant := tenant) (g := g) (p := p) hM st.steady hs A).trans ((hall_or T hard shape r _ (fun _ s => s.slipped) _).trans
      (add_le_add ((caught_le T hard shape r g p _).trans ?_)
        (slipped_le shape r T hard st h' _ (cast_bounds shape T hard tenant st.affords x y))))
    rw [← st.play (Raid.forging_linear shape r false g p)]
    exact h.forging r false g p _ _ t nofun (cv _ tenant A b m t x y z)

end Sylvanite.Pw.Yard
