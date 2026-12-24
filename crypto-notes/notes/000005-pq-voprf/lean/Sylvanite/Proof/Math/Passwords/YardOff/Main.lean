import Sylvanite.Proof.Math.Passwords.YardOff.Ticks
import Sylvanite.Proof.Math.Passwords.YardOff.Echo
import Sylvanite.Proof.Math.Passwords.YardOff.Fair
import Sylvanite.Proof.Math.Passwords.YardOff.Hall
import Sylvanite.Proof.Math.Passwords.YardOff.HallLin
import Sylvanite.Proof.Math.Passwords.YardOff.Slip
/-! The claims about the whole web server with offline search. -/
open ENNReal
namespace Sylvanite.Pw.Yard
open Final Final.Model Final.Uc Harden Web
variable [Raid.Channel] {Leak : Type} {M : Model Bytes H} {hard : Stretch → Bytes → Bytes → Bytes}
  {shape : Bytes → Option Shape} {Γ : Played M Leak} {S : Scheme Bytes H Leak} {a c : ℕ} {ver : Bool}
  {o : Oprf M Leak} {X : Uc.Simulator M (World.rom Bytes H encD) Leak}

theorem raidedOff [Raid.Ver shape ver] (h : RomAid hard Γ S a c ver o X) (Z : Shadow hard S X ver)
    (hs : ∀ k, ∀ s ∈ shape k, s.resp < 2 ^ 20) : RaidedOff shape Γ o (Raid.raidWork a c) romTwin romErr := by
  have I : Raid.Secure (fun g => hybrid hard S Z.Y ver g) shape (.free _ _) (Raid.raidWork a c) romTwin romErr true :=
    romErr_eq ▸ Raid.secure_of terms_rom twin_rom h.one (h.ideal Z).worlds
  refine ⟨fun r t off g p A b T e => ?_, fun r t off g p A b T e => ?_⟩ <;>
    obtain ⟨mute, hb, hg, hf⟩ := hall_ideal shape r hard S ver Z.Y <;>
    have v := helped_bounds shape hard t e.1 <;>
    have s := slip_ideal hard S ver shape r Z.Y a c h.ha h.hc (h.ideal Z).1 _ _ _ v
  · have z := I.guessing r off g p _ _ T (fun _ => rfl) ⟨hb _ _ _ v, trivial⟩
    simp only [Oprf.at', Oprf.free, add_zero] at z
    have l := echo_le Z (echoesOff (rates := r) (tenant := t) hs (win := fun x s => s.slipped ∨ guessedOff off g p x s)
      (win' := fun x s => s.book.pw.map Prod.snd = some x ∧ s.book.Fair off g (g + 1) p ∧ s.first = none)
      fun _ s _ _ h x => h.stops.imp_right fun y => ⟨h.agree.pw ▸ x.1, h.agree.fairOff x.2.1, by rwa [x.2.2] at y⟩)
      Pointwise.rom (fun n _ _ _ h => h.ticked n) (guessingOff_linear shape r t off g p) (guessedOff_linear shape r off g p)
      (guessedOff_lag ..) (castFair shape t) (hallOff_junk ..) A
    refine (one_le (h.close (guessingOff_linear shape r t off g p) (yardOff_covered ..) e)
      ((l.trans ((hg ..).trans (add_le_add z s))).trans_eq (add_assoc ..))).trans_eq (add_assoc ..).symm
  · have z := I.forging r off g p _ _ T (fun _ => rfl) ⟨hb _ _ _ v, trivial⟩
    simp only [Oprf.at', Oprf.free, add_zero] at z
    have l := echo_le Z (echoesOff (rates := r) (tenant := t) hs (win := fun x s => s.slipped ∨ caughtOff off g p x s)
      (win' := fun _ s => ∃ b ∈ s.first, b.Fair off g g p) fun _ s _ _ h ⟨b, e, f⟩ => h.stops.imp_right fun y => by
        rw [show s.first = some b from e] at y
        exact y.imp fun _ y => ⟨y.1, y.2.1, y.2.2.fairOff f⟩)
      Pointwise.rom (fun n _ _ _ h => h.ticked n) (forgingOff_linear shape r t off g p) (caughtOff_linear shape r off g p)
      (caughtOff_lag ..) (castFair shape t) (hallOff_junk ..) A
    refine (one_le (h.close (forgingOff_linear shape r t off g p) (yardOff_covered ..) e)
      ((l.trans ((hf ..).trans (add_le_add z s))).trans_eq (add_assoc ..))).trans_eq (add_assoc ..).symm

end Sylvanite.Pw.Yard
