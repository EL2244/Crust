import RobustTables.Proof.Batches.Over.Relation

/-! # From the functionality to ideal batches: the steps -/
noncomputable section
namespace RobustTables.Batch.Over
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (Sort' withRounds spread gather naming)
open MoulinTables.Run.Over (nonceX shown kitOf tossOf ownOf)
open MoulinTables.Run.Laws (Fresh nonceFrom kitFrom)
open MoulinTables.Run.Touch (setAt)
open RobustTools (Extra)
open Firm
open scoped ENNReal

/-- A claim for all settings in bounds. -/
def Always (S : ∀ {p : Profile} {F : Frame p} (Y : Yard F) {C : Finset p.Party} {C' : Sets p.Party p.f} (E : Extra (F.setting C C')),
    Rules F C C' → ℕ → Prop) : Prop :=
  ∀ (p : Profile) (F : Frame p) (Y : Yard F) (C : Finset p.Party) (C' : Sets p.Party p.f) (E : Extra (F.setting C C')) (X : Rules F C C') (N : ℕ) (ε : ℝ),
    Joined Y E X ε → S Y E X N
section
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} (X : Rules F C C') (N : ℕ)
  (g : Fns Y E) (P : KeyShown → Player Y E (Bytes × Sig))
/-- The chances of a forgery under fixed oracles. -/
def valueL : ℝ≥0∞ := mean (ideal Stock.key) fun key => mean (maskedKey key.2) fun w => mean (unif (F.Dg → Finset p.Party → F.Rounds)) fun υ =>
  mean (unif (F.Dg → F.Sources × F.Values)) fun t => winL X N g key υ t (P w)
def valueR : ℝ≥0∞ := mean (ideal Stock.key) fun key => mean (maskedKey key.2) fun w => winBy g key (right X N g key) (P w)
end

/-- **It suffices to compare the games under fixed oracles,** where the hidden pieces of the masks and the hidden keys of items are drawn first. -/
def Normal : Prop := Always fun {p F} Y {C C'} E X N => ∀ (ν : Shares → PMF Pair) (P : KeyShown → Player Y E (Bytes × Sig)),
  (∀ g : Fns Y E, Shared g → mean (unif (Place F → Fin 256 → Short)) (fun ρ => valueL X N (g.lay ρ) P) ≤
    mean (unif (Place F → CoinKeys F.R × KitKeys F.R)) fun τ => valueR X N (g.keyed τ) P) →
  (E.ideal X.profile matching (lately X N ν P) True).toReal ≤ Pr (game C C'.1 N ν fun w => translate X (P w))
/-- **The secrets of items and the streams of the copy may be drawn first.** -/
def Eager : Prop := Always fun {_ F} Y {_ _} E X N => ∀ (g : Fns Y E) (key : Key) (P : Player Y E (Bytes × Sig)),
  mean (unif (Drawn F)) (fun ω => winBy g key (ahead X N g key false ω) P) ≤ winBy g key (right X N g key) P
/-- **The drawn pieces may enter the known streams at once.** -/
def Local : Prop := Always fun {_ F} Y {_ _} E X N => ∀ (g : Fns Y E) (key : Key) (ω : Drawn F) (P : Player Y E (Bytes × Sig)),
  winBy g key (ahead X N g key true ω) P ≤ winBy g key (ahead X N g key false ω) P
/-- **The first draws of the two sides can be tied,** for each guess. -/
def LawGuess : Prop := Always fun {_ F} Y {_ _} E _ _ => ∀ (g : Fns Y E) (c : Guess F),
  Coupled (fun (a : FirstL F) (b : FirstR F) => Linked ((g.lay a.1).keyed b.1) c a.2.1 a.2.2 b.2) 1 0 (unif _) (unif _)
/-- **A quiet call of the batches gets the same answer over the functionality and over its copy.** -/
def EngineStep : Prop := Always fun {_ F} _ {C C'} E X _ => ∀ (h : Hashes E) (c : Guess F) (z : E.Call) (m : E.Mem × E.Sim) (f f' : (F.setting C C').Func),
  Quiet z → Sound X f → Twin c f f' →
  Coupled (fun a b => Dead c a.2.2 ∨ (a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ Sound X a.2.2 ∧ Twin c a.2.2 b.2.2 ∧ Grows f a.2.2)) 1 0 (eng X h z (m, f)) (eng X h z (m, f'))

/-- A family of moves on which the two sides agree. -/
def AgreeOn (S : ∀ {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')}, Turn Y E → Prop) : Prop :=
  Always fun {_ _} Y {_ _} E X N => ∀ (g : Fns Y E) key c υ ω (x : Turn Y E), Shared g → S x → Agree X N g key c υ ω x
def SimSmall : Prop := AgreeOn fun | .hash _ | .key _ | .fix .. | .draw _ | .post .. => True | _ => False
def SimTouch : Prop := AgreeOn fun | .read .. | .start .. => True | _ => False
def SimCollect : Prop := AgreeOn fun | .collect .. => True | _ => False
def SimCover : Prop := AgreeOn fun | .cover _ | .move (.pass ..) => True | _ => False
def SimFront : Prop := AgreeOn fun | .move (.pass ..) | .move (.late _) => False | .move _ => True | _ => False
def SimLate : Prop := AgreeOn fun | .move (.late _) => True | _ => False

end RobustTables.Batch.Over
