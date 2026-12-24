import MoulinTables.Statement.Fine
import MoulinTables.Statement.Two.Engine.Digested

/-! # Frazil in two rounds: the calls of the key-only forger, counted by signing moves

As in three rounds (`Fine`). The translator on messages picks once more for each step, so the count is `h + 544 s` over the ideal steps and `h + 1632 s` in all other games. -/
noncomputable section
namespace MoulinTables.Two
open Common Common.KeyOnly Finset SeedEngine SeedEngine.Setting Opened

/-- Commit, List and the later steps. -/
def Call.signs {p : Profile} : Call p → Bool | .commit .. | .list .. | .step .. => true | _ => false
/-- The same moves on messages. -/
def Wire.Move.signs {p : Profile} {R : Wire.Rings p} : Wire.Move R → Bool | .commit .. => true | .call x _ => x.signs | _ => false
/-- The same moves around the engine. -/
def Run.Frame.Turn.signs {p : Profile} {F : Run.Frame p} {C C' Z} : F.Turn C C' Z → Bool | .commit .. => true | .late x => x.signs | _ => false

/-- **Over the ideal steps.** -/
def FineCalls : Prop := ∀ (p : Profile) (C C' : Finset p.Party) (Q : ℕ) (A : Adversary p (Bytes × Sig)) (h s : ℕ),
  Law.Calls Sum.isLeft A h → Law.Calls (Sum.elim (fun _ => false) Call.signs) A s → Asks (forger C C' Q A) (h + 544 * s)
/-- **On messages.** -/
def Wire.FineCalls : Prop := ∀ (p : Profile) (R : Wire.Rings p) (C C' : Finset p.Party) (Q : ℕ) (A : Wire.Player R (Bytes × Sig)) (h s : ℕ),
  Law.Calls Sum.isLeft A h → Law.Calls (Sum.elim (fun _ => false) Wire.Move.signs) A s → Asks (forger C C' Q (Wire.translate C C' Q A)) (h + 1632 * s)
namespace Run
open _root_.MoulinTables.Two.Run.Frame
/-- **On the engine,** for the forgers of `UnforgeableOnEngine` and of `JoinedOnEngine`. -/
def FineCalls : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (N h s : ℕ),
  let Few (P : F.MailPlayer C C' (Bytes × Sig)) := P.Calls Sum.isLeft h ∧ P.Calls (Sum.elim (fun _ => false) Turn.signs) s
  (∀ P, Few P → Asks (forger C C'.1 N (Wire.translate C C'.1 N (translate X (through X P)))) (h + 1632 * s)) ∧
  ∀ P : KeyShown → _, (∀ w, Few (P w)) →
    Asks (forger C C'.1 N (Wire.translate C C'.1 N (Wire.moving (roundings p.row.n) (feigning fun w => translate X (through X (P w)))))) (h + 1632 * s)
/-- **On the engine as specified,** for the forgers of `UnforgeableAsSpecified` and of `JoinedOnDigests`. -/
def FineAsSpecified : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (V : Build (F.setting C C')) (N s : ℕ),
  (∀ (P : KeyedPlayer V (Bytes × Sig)) (h : ℕ), P.Calls Sum.isLeft h → P.Calls (Sum.elim (fun _ => false) (·.1.signs)) s →
    Asks (forger C C'.1 N (Wire.translate C C'.1 N (translate X (carried X P)))) (h + 1632 * s)) ∧
  ∀ (L : Layers V) (G : Digests L) (P : KeyShown → G.Player (Bytes × Sig)) (c : Tally) (q r : ℕ), (∀ w, G.Calls (P w) c q r) →
    (∀ w, (G.plain (P w)).Calls (Sum.elim (fun _ => false) (·.1.signs)) s) →
    Asks (forger C C'.1 N (Wire.translate C C'.1 N (Wire.moving (roundings p.row.n)
      (feigning fun w => translate X (carried X (L.unpadded (G.undigested (P w)))))))) (c.h + 1632 * s)
end Run

end MoulinTables.Two
