import MoulinMajority.Counted.Proof.Programs.TopPartClip
import MoulinMajority.Counted.Proof.Programs.TopPartHard
import MoulinMajority.Counted.Proof.Programs.TopPartRefuse
open Cost Shared.Gauss MoulinMajority.ManyKeys
noncomputable section
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Programs
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Common (Nothing)
open scoped ENNReal
variable {G : Setup} {Q : Type} {R : Q → Type}

def Refuses (E : Library) (U : Port Q R) (o : Q → Bool) (d : (x : Q) → R x) (c : Code) : Prop :=
  ∀ x v, ¬ o x → U.call x (.inl v) → Ev E v (d x) (U.reply x) c (2 ^ 20)
theorem no_real : Made (2 ^ 12) fun c => ∀ (G : Setup) E β φ, Refuses E (realPort (G := G) β φ) ByteMove.isOra noReal c :=
  ⟨.num 0, fun _ _ _ _ x _ h _ => by cases x <;> first | exact absurd rfl h | exact Part.ev_zero ⟨rfl, by decide⟩, by decide⟩
theorem no_beneath : Made (2 ^ 18) fun c => ∀ (G : Setup) E β φ ideal,
    Refuses E (beneathPort (G := G) β φ ideal) Beneath.isOra noBeneath c :=
  ⟨_, fun _ _ _ _ _ _ _ h ⟨_, e, u, _⟩ => Part.beneath_reply h (Sum.inl.inj e ▸ u), Part.size_replies⟩
theorem no_sec : Made (2 ^ 18) fun c => ∀ (G : Setup) E β φ, Refuses E (secPort (G := G) β φ) Linking.Sec.isOra noSec c :=
  ⟨_, fun _ _ _ _ _ _ h ⟨_, e, u, _⟩ => Part.sec_reply h (Sum.inl.inj e ▸ u), Part.size_replies⟩
theorem no_ring : Made (2 ^ 12) fun c => ∀ (G : Setup) E φ, Refuses E (ringPort (G := G) φ) (fun _ => false) noRing c :=
  ⟨_, fun _ _ _ _ _ _ u => Part.ring_reply u, (Part.size_tags _ 0 (by simp)).trans (by simp [Val.size])⟩
theorem no_move : Made (2 ^ 18) fun c => ∀ (G : Setup) E β φ, Refuses E (movePort (G := G) β φ) Move.isOra noMove c :=
  ⟨_, fun _ _ _ _ _ _ h ⟨_, e, u, _⟩ => Part.move_reply h (Sum.inl.inj e ▸ u), Part.size_replies⟩
theorem no_box : Made (2 ^ 12) fun c => ∀ E β φ, Refuses E (boxPort β φ) IdealSigner.Call.isOra noBox c :=
  ⟨.num 0, fun _ _ _ x _ h _ => by cases x <;> first | exact absurd rfl h | exact Part.ev_zero rfl, by decide⟩
theorem no_ask : Made (2 ^ 12) fun c => ∀ E β φ, Refuses E (askPort β φ) Reduction.Ask.isOra noAsk c :=
  ⟨.num 0, fun _ _ _ x _ h _ => by cases x <;> first | exact absurd rfl h | exact Part.ev_zero rfl, by decide⟩

theorem clip_made : Made (2 ^ 12) fun c => ∀ (G : Setup) (k : Kit G) E (y : ManyKeys.Hosts k → Bytes),
    (code y).size ≤ 2 ^ 20 + 2 ^ 16 * G.n → G.n < 2 ^ 256 →
    Ev E (code y) (clip k y) (fun y w => w = code y ∧ ∀ h, (y h).length ≤ 4096) c (2 ^ 26 * (G.n + 1)) :=
  ⟨_, fun _ k _ y a b => Part.clip_ev k y a b, Part.size_clip⟩
theorem keys_sized {y : Party G → Bytes} {w : Val} (h : hostKeys y w) : sized (2 ^ 18 * G.n + 1) y w := Part.keys_sized h

instance : Inj (Party G → Bytes) := Part.inj_keys
instance {k : Kit G} : Inj (ManyKeys.Ask (ManyKeys.Hosts k)) := Part.inj_ask
instance : Inj Empty := ⟨fun e => e.elim⟩
instance : Inj Counted.Solution := Part.inj_forged

theorem cca_close {k : Kit G} (ok : k.Ok) (short : ∀ s, (k.K.gen s).1.length ≤ 4096)
    {D D' : (ManyKeys.Hosts k → Bytes) → Prog _ (ManyKeys.Ask.Reply (ι := ManyKeys.Hosts k)) Bool}
    (h : ∀ y, (∀ j, (y j).length ≤ 4096) → (code y).size ≤ 2 ^ 20 + 2 ^ 16 * G.n → _root_.Cost.Close (2 ^ 14) 0 (D y) (D' y)) :
    cca k.K _ k.m D ≤ cca k.K _ k.m D' := Part.cca_close ok short h
theorem mlwe_near {D D' : Mat × Vec 6 Fq → Prog Empty Nothing Bool} {ε : NNReal} {T : ℕ}
    (h : ∀ i, (code i).size ≤ 2 ^ 20 → _root_.Cost.Close (2 ^ 14) (ε * T) (D i) (D' i)) : Chain.mlwe D ≤ Chain.mlwe D' + 4 * ε * T :=
  Part.mlwe_near h
theorem target_near {D D' : Mat × Vec 6 Fq → Prog Bytes (fun _ => Out) Counted.Solution} {ε : NNReal} {T : ℕ}
    (h : ∀ i, (code i).size ≤ 2 ^ 20 → _root_.Cost.Close (2 ^ 14) (ε * T) (D i) (D' i)) :
    selfTarget D ≤ selfTarget D' + 4 * ε * T := Part.target_near h
end MoulinMajority.Counted.Programs
