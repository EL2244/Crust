import MoulinTables.Statement.Engine.Digested

/-! # Frazil in three rounds: the calls of the key-only forger, counted by signing moves

The bounds end at a key-only forger, so their level depends on how often it calls the hash. `ForgerCalls` and the counts of the translators charge 544 calls for every move, also
for those that need no honest party, such as calls of `H₊`, looks at names and calls of `F`. Only Commit, List and the later steps of an honest party make the reduction call the hash.
With `h` calls of the hash and `s` such *signing moves* the forger makes at most `h + 544 s` calls over the ideal steps and `h + 1088 s` in all other games, whatever the
number of other moves. At `s ≤ 2^100` and `h = 2^128` this is under `2^128.001`. The caps of `TopNumbers` hold `s` only under the `2^127` moves, where it is about `2^137`. The work of the translators beside these calls is not counted here. -/
noncomputable section
namespace MoulinTables
open Common Common.KeyOnly Finset SeedEngine SeedEngine.Setting Opened

/-- Commit, List and the later steps. -/
def Call.signs {p : Profile} : Call p → Bool | .commit .. | .list .. | .step .. => true | _ => false
/-- The same moves on messages. -/
def Wire.Move.signs {p : Profile} {R : Wire.Rings p} : Wire.Move R → Bool | .commit .. => true | .call x _ => x.signs | _ => false
/-- The same moves around the engine. -/
def Run.Frame.Turn.signs {p : Profile} {F : Run.Frame p} {C C' Z} : F.Turn C C' Z → Bool | .commit .. => true | .late x => x.signs | _ => false
/-- The forger calls the hash at most `n` times, under each key. -/
def Asks (B : Public → P (Bytes × Sig)) (n : ℕ) : Prop := ∀ k, Law.Calls (fun _ => true) (B k) n

/-- **Over the ideal steps.** -/
def FineCalls : Prop := ∀ (p : Profile) (C C' : Finset p.Party) (Q : ℕ) (A : Adversary p (Bytes × Sig)) (h s : ℕ),
  Law.Calls Sum.isLeft A h → Law.Calls (Sum.elim (fun _ => false) Call.signs) A s → Asks (forger C C' Q A) (h + 544 * s)
/-- **On messages,** for the forger of `Wire.UnforgeableOnMessages`. -/
def Wire.FineCalls : Prop := ∀ (p : Profile) (R : Wire.Rings p) (C C' : Finset p.Party) (Q : ℕ) (A : Wire.Player R (Bytes × Sig)) (h s : ℕ),
  Law.Calls Sum.isLeft A h → Law.Calls (Sum.elim (fun _ => false) Wire.Move.signs) A s → Asks (forger C C' Q (Wire.translate C C' Q A)) (h + 1088 * s)
namespace Run
open _root_.MoulinTables.Run.Frame
/-- **On the engine,** for the forgers of `UnforgeableOnEngine` and of `JoinedOnEngine`. -/
def FineCalls : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (N h s : ℕ),
  let Few (P : F.MailPlayer C C' (Bytes × Sig)) := P.Calls Sum.isLeft h ∧ P.Calls (Sum.elim (fun _ => false) Turn.signs) s
  (∀ P, Few P → Asks (forger C C'.1 N (Wire.translate C C'.1 N (translate X (through X P)))) (h + 1088 * s)) ∧
  ∀ P : KeyShown → _, (∀ w, Few (P w)) →
    Asks (forger C C'.1 N (Wire.translate C C'.1 N (Wire.moving (roundings 17) (feigning fun w => translate X (through X (P w)))))) (h + 1088 * s)
/-- **On the engine as specified,** for the forgers of `UnforgeableAsSpecified` and of `JoinedOnDigests`. -/
def FineAsSpecified : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (V : Build (F.setting C C')) (N s : ℕ),
  (∀ (P : KeyedPlayer V (Bytes × Sig)) (h : ℕ), P.Calls Sum.isLeft h → P.Calls (Sum.elim (fun _ => false) (·.1.signs)) s →
    Asks (forger C C'.1 N (Wire.translate C C'.1 N (translate X (carried X P)))) (h + 1088 * s)) ∧
  ∀ (L : Layers V) (G : Digests L) (P : KeyShown → G.Player (Bytes × Sig)) (c : Tally) (q r : ℕ), (∀ w, G.Calls (P w) c q r) →
    (∀ w, (G.plain (P w)).Calls (Sum.elim (fun _ => false) (·.1.signs)) s) →
    Asks (forger C C'.1 N (Wire.translate C C'.1 N (Wire.moving (roundings 17)
      (feigning fun w => translate X (carried X (L.unpadded (G.undigested (P w)))))))) (c.h + 1088 * s)
end Run

end MoulinTables
