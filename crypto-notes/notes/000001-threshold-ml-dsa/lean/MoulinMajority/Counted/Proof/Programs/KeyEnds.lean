import MoulinMajority.Counted.Proof.Programs.KeyUse
import MoulinMajority.Counted.Proof.Programs.Plan
open Cost Moulin.Proof.Chain
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 2100
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Programs.Key
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof Moulin.Proof.Chain Cost.Val Common MoulinMajority.Counted.Programs.Box
open Cost.Data (code)
open Moulin.Proof.Box (Stage Caps forges Finds)
open Common (Nothing)
variable {Q α : Type} {R : Q → Type} {J : Port Q R} {E : Library} {δ : ENNReal} {v : Val} {c d : Code} {a b f j m n B : ℕ}

instance evSigZ {σ : Sig} [h : Ev E v σ (sized b) c m] : Ev E v σ.z (sized 32001) (.comp (.comp .fst .snd) c) (m + 3 + 1) :=
  h.comp fun _ g => ⟨_, _, rfl, ⟨by rw [g.1]; rfl, by rw [g.1]; exact (Small.out σ.z).trans (by decide +kernel)⟩, le_rfl⟩
def solution (z : Vec 6 (ZMod 16) × Vec 5 Fq) (o : Claim) (s : Chain.State) : P (Bytes × Vec 6 (ZMod 16) × Vec 5 Fq) :=
  s.named.elim (pure (lit ([], z))) fun n => o.1.elim (pure (lit ([], z))) fun g =>
    (fun x => (x.1, x.2.1, g.2.z)) <$> recompute (Chain.read s.set) (s.pk n.2) g.1 g.2
theorem last_sis (C : Caps) (o s) : (Reduction.toSelfTarget C).last o s = upper (solution (0, 0) o s) := by
  obtain ⟨_, _, _ | _, _, _⟩ := s <;> obtain ⟨_ | _, _⟩ := o <;> rfl
theorem size_both {β : Type} [Data α] [Data β] (x : α) (y : β) : (code (x, y)).size = (code x).size + (code y).size + 1 := rfl
theorem blank_made (x : Vec 6 (ZMod 16) × Vec 5 Fq) : Made (2 ^ 16) fun c => ∀ E w,
    Ev E w (lit (([] : Bytes), x)) (sized (2 ^ 16)) c (2 ^ 16) := by
  have l : (code (([] : Bytes), x)).size ≤ 2 ^ 16 := by
    rw [size_both, show (code ([] : Bytes)).size = 2 by decide +kernel]
    exact (Nat.succ_le_succ (Nat.add_le_add_left (Small.out x) 2)).trans (by decide +kernel)
  exact ⟨_, fun E w => ⟨_, _, run_quote E w _, ⟨rfl, l⟩, l⟩, (size_quote _).trans_le l⟩
theorem wrapped_key : Made (2 ^ 10) fun c => ∀ E (x : Bytes × Vec 6 (ZMod 16) × Vec 5 Fq) w,
    _root_.Cost.both (sized 514) (_root_.Cost.both w1vec (sized 32001)) x w → Ev E w x (sized (2 ^ 16)) c (2 ^ 20) :=
  ⟨_, fun E x w h => ((ev_id h).encoded.as fun _ => sized_le (by decide +kernel)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩

abbrev Hands (E : Library) (δ : ENNReal) (J : Port Q R) (g : Bytes → Prog Q R Out) (d : Code) (B a : ℕ) : Prop :=
  ∀ t (y : Bytes), (code y).size ≤ B → _root_.Cost.Ex E δ J (pair t (code y)) (g y) out256' d (2 * (code y).size + a)
theorem through {g : Bytes → Prog Q R Out} {p : P α} {r : _root_.Cost.Rep α} (H : Hands E δ J g d B a)
    (h : _root_.Cost.Ex E δ (hashPort B (2 * B + a + 7)) v p r c m) : _root_.Cost.Ex E δ J v (p.via g) r (viaCode c (.num 0) d) (m + 1 + 6) :=
  Ex.via (H := via_hash (x := ()) (r := any) (n := 2 * B + a) ⟨_, _, rfl, trivial, le_rfl⟩ le_rfl
    fun t _ y l => (H t y l).mono (fun _ _ => id) (by omega)) (h := h)
abbrev keepCode : Code := .comp (ap .add .id (ap .shl (.num 1) (.num 2048))) (.comp (.keep 1) (.pair (.pair (.num 0) .snd) (.num 2048)))
theorem outOf_eq (x : ℕ) : outOf (num x) = bytesOf 256 x := funext fun i => Fin.ext (by
  simp only [outOf, Fin.val_ofNat, Val.nat, pow8]; exact (Nat.mod_mod _ _).symm)
theorem hands_key [F : Flips E] (h : ∀ y : Bytes, (code y).size ≤ B → E.toll (.inr (hAt y)) ≤ f) :
    Hands E δ (ontoPort E nothing 0 hAt fun _ => outOf) (fun y => call (Sum.inr y)) keepCode B (f + 2 ^ 14) := fun t y hy => by
  have K : _root_.Cost.Ex E δ (ontoPort E nothing 0 hAt fun _ => outOf) (pair t (code y)) (call (Sum.inr y)) (asBits (8 * 256) (bytesOf 256))
      (.comp (.keep 1) (.pair (.pair (.num 0) .snd) (.num 2048))) (2 * (code y).size + f + 2200) := ⟨.ask rfl fun o w ⟨e, l⟩ => by
    obtain ⟨x, l', rfl, -⟩ := bits_held (k := 2048) (d := bytesOf 256) l
    refine .ret ⟨⟨x, l', rfl, e.trans (outOf_eq x)⟩, ?_⟩
    have := h y hy; have s : Nat.size 2048 = 12 := by decide +kernel
    simp only [ontoPort, (F.bits _).2, Val.snd, Val.nat, Val.size, Nat.size_zero, s]; omega⟩
  exact (K.recode fun z => Ev.topped (N := 2048) (c' := .num 2048) (m := 13) (ev_id z.ok)
    ⟨_, _, rfl, ⟨rfl, le_rfl⟩, by decide +kernel⟩).mono (fun _ _ => id) (by norm_num [wd_eq, size_log']; omega)
end MoulinMajority.Counted.Programs.Key
