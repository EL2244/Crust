import Sylvanite.Proof.Math.Uc.MeaningBase
import Sylvanite.Proof.Math.Uc.Secure
import Sylvanite.Proof.Math.Uc.BindSuites
import Sylvanite.Proof.Math.Uc.LeakCosts
import Sylvanite.Proof.Math.Uc.QInst
import Sylvanite.Proof.Math.Leak.SecureSuites
import Sylvanite.Proof.Math.Leak.ExtraMain
import Sylvanite.Proof.Math.Passwords.ArgonInst
import Sylvanite.Proof.Math.Passwords.InstAll
/-!
The simulation bound `RomNear` in the random oracle model, and the lone, worlds and hardening claims that follow from
it.
-/
open ENNReal
namespace Sylvanite.Pw
open Final Final.Model Final.Uc Nizk
variable {Leak Leak' : Type} {E : View → Comp Bytes H (Leak → Leak')} {e : ℕ}

/-- `RomSimBy` without the count of values, which only offline guesses need. -/
def RomNear (hard : Stretch → Bytes → Bytes → Bytes) (S : Scheme Bytes H Leak) (a c : ℕ) (ver : Bool) (o : Oprf Rom Leak)
    (X : Simulator Rom World.strings Leak) : Prop := Steps X a c ∧
  ∀ n k T, o.fits n k T → 0 < n.key → Close' Class.all (fun g => g.play S hard) hard S (upSimRom X) ver o n k T

section
variable {hard : Stretch → Bytes → Bytes → Bytes} {S : Scheme Bytes H Leak} {a c : ℕ} {ver ver' off : Bool} {o o' : Oprf Rom Leak}
  {X X' : Simulator Rom World.strings Leak} {shape : Bytes → Option Shape} (h : RomNear hard S a c ver o X)
  (hV : off → Values X) (h1 : S.nOut = 1)
include h
theorem RomNear.lone : Harden.Lone (fun g => g.play S hard) S hard a c ver o Loss.rom fun T => (T + 2) ^ 2 * (1 / 2 ^ num(digestBits)) :=
  fun _ _ _ f u => ⟨_, _, _, laws_rom _, collP_rom reg_encD, Harden.lone_of (oneSecret_rom _) (by simp [Loss.rom]),
    h.1.rom, h.2 _ _ _ f u⟩
include hV
theorem RomNear.worlds : Worlds hard (fun g => g.play S hard) S a c ver o Class.all off Loss.rom
    (fun T => (T + 2) ^ 2 * (1 / 2 ^ num(digestBits))) (fun T lam => T * lam) fun _ => .rom X :=
  fun _ _ _ f u => ⟨laws_rom _, vlaws_rom _, collP_rom reg_encD, h.1.rom,
    fun x => ⟨inferInstanceAs (IsEmpty Empty), (hV x).rom⟩, h.2 _ _ _ f u⟩
include h1
theorem RomNear.hardening [Raid.Channel] [Raid.Ver shape ver] (h' : RomNear hard S a c ver' o' X')
    (hb : Harden.Binding (M := Rom) (fun g => g.play S hard) shape (Harden.rogueWork a c) fun _ T => 2 * (T ^ 2 / 2 ^ num(digestBits) : ℝ≥0∞)) :
    Hardening (M := Rom) (fun g => g.play S hard) shape o o' a c romTwin romErr off ∧
      Raid.Stretched (fun g => g.play S hard) shape o (Raid.Argon.argWork a c) romTwin Raid.Argon.argErr :=
  ⟨romErr_eq ▸ hardening_of terms_rom twin_rom h1 (h.worlds hV) (h'.worlds (off := false) nofun) h'.lone hb,
    Raid.Argon.stretched_near h1 h.1 h.2⟩
end

end Sylvanite.Pw
