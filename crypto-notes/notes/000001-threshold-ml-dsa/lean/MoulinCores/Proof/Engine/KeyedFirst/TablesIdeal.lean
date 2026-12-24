import MoulinCores.Proof.Engine.KeyedFirst.TablesForms

/-! # First kind on keys: the ideal message as a few reads of cells in the same order -/
noncomputable section
namespace MoulinCores.Run.First.Keyed
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Common.Prog Tabled
open MoulinCores.Wire (Rings Tested)
open MoulinCores.Wire.First (Label Lot Twin Tag Named Hidden Table With look cover joined tagOf tagKey testing)
open Frame.Supply (Port Post moves quiet)
open Run.Keyed (Below passed starPr)
open Run.Stack (keysOf)
variable {p : Profile} {F : Frame p} (panel : p.Crew → Finset p.Party) {C : Finset p.Party} {C' : Sets p.Party p.f} {K : F.Supply C C'} (X : F.Rules C C')
  (L : Later K) {B α : Type} {RB : B → Type} (opens : B → Option (K.setup.Id × K.setup.H × K.setup.Terms)) (Z : K.setup.Simulator B RB) (w : K.Lots Z)
  (ν : Vec 5 Short → PMF Pair) (N : Counts)

/-- Code above the functionality. -/
abbrev Above (X : F.Rules C C') := First.Code F (F.setting C C').Both (Both.Ans _)
/-- The terms of `j` in the ideal game. -/
def ownOf (key : Key) (s : First.Home F C C') (r : MoulinCores.Request p) (j : p.Party) (l : Label F.rings) (v : Hidden F.rings)
    (hand : MoulinCores.Wire.First.Products F.rings) (ξ : Twin F.rings) : (l : Label F.rings) → Finset p.Party → l.Msg :=
  ownTerm panel C'.1 ((desk s.base.toFront s.more).crew r l) (s.named r l.attempt (r.nonce l.attempt.2) l.kit) v (fun i => F.embQ (key.2.2 i))
    (s.base.points key j l.attempt (r.nonce l.attempt.2) l.kit) (s.masks j l.attempt) (s.base.noise l.attempt j) hand ξ j
/-- The keys of an answer. -/
def keysR (j : p.Party) : Label F.rings → Above X (Twin F.rings)
  | .answer a v e => (fun k : p.Party → Twin F.rings => k j) <$> look (.keys a v e) | _ => pure 0
/-- The tables, each with the type of its values. -/
def blindsR (n : ℕ) : Above X (Twin F.rings) := look (.blinds n)
@[inherit_doc blindsR] def screensR (κ : Name) : Above X (Twin F.rings × (p.Party → Twin F.rings)) := look (.screens κ)
@[inherit_doc blindsR] def handsR (y : Lot) : Above X (p.Party → p.Party → y.Msg F.rings) := look (.hands y)
@[inherit_doc blindsR] def padsR (l : Label F.rings) : Above X (Sym2 p.Party → l.Msg) := look (.pads l)
/-- The ideal message. -/
def sendI (key : Key) (u : Full Z) (r : MoulinCores.Request p) (j : p.Party) (l : Label F.rings) : Above X l.Msg :=
  let s := u.1.1; let κ := l.kit; let c := (desk s.base.toFront s.more).crew r l
  look .tagKeys >>= fun T => if Ends l then
    blindsR X κ.1 >>= fun bl => screensR X κ >>= fun sc => handsR X (.pool κ.1) >>= fun ρ₁ => handsR X (.kit κ) >>= fun ρ₂ =>
      handsR X (.nonce (r.nonce l.attempt.2)) >>= fun ρ₃ => keysR X j l >>= fun ξ => padsR X l >>= fun ρ =>
        shaped panel C c (ownOf panel key s r j l ⟨T, bl, sc.1, sc.2⟩) j l ρ ρ₁ ρ₂ ρ₃ ξ
  else padsR X l >>= fun ρ => shaped panel C c (ownOf panel key s r j l ⟨T, 0, 0, 0⟩) j l ρ 0 0 0 0
/-- The ideal deposit. -/
def giveI (key : Key) (u : Full Z) (c : p.Crew) (j : p.Party) (y : Lot) : Above X (y.Msg F.rings) :=
  let s := u.1.1; let x := lot (desk s.base.toFront s.more) y
  blindsR X x.2.1 >>= fun bl => forKit (screensR X) y >>= fun sc => handsR X y >>= fun ρ =>
    pure ((ownProducts C'.1 (panel c) (s.named ⟨.kits, c, 0, 0, fun _ _ => none⟩ 0 x.1 x.2) ⟨Classical.arbitrary _, bl, sc.1, sc.2⟩
      (Frame.Home.points { s.base with results := s.helped } key j 0 x.1 x.2) j).part y + ∑ l ∈ p.signers c \ C, ρ j l)
def wayI : Way Z (F.setting C C').Both (Both.Ans _) := ⟨call, fun _ _ => pure none, sendI panel X Z, giveI panel X Z⟩

variable {σ : Type} (h : (c : (F.setting C C').Both) → σ → PMF (Both.Ans _ c × σ))
theorem send_eq (key u r j) (l : Label F.rings) : (right panel Z).send key u r j l =
    handsR X (.pool l.kit.1) >>= fun ρ₁ => handsR X (.kit l.kit) >>= fun ρ₂ => handsR X (.nonce (r.nonce l.attempt.2)) >>= fun ρ₃ => keysR X j l >>= fun ξ =>
      screensR X l.kit >>= fun sc => look .tagKeys >>= fun T => blindsR X l.kit.1 >>= fun bl => padsR X l >>= fun ρ =>
        shaped panel C ((desk u.1.1.base.toFront u.1.1.more).crew r l) (ownOf panel key u.1.1 r j l ⟨T, bl, sc.1, sc.2⟩) j l ρ ρ₁ ρ₂ ρ₃ ξ := by
  cases l <;> rfl
theorem give_eq (key u c j) (y : Lot) : (right panel Z).give key u c j y = let s := u.1.1; let x := lot (desk s.base.toFront s.more) y
    handsR X y >>= fun ρ => screensR X x.2 >>= fun sc => look .tagKeys >>= fun T => blindsR X x.2.1 >>= fun bl =>
      pure ((ownProducts C'.1 (panel c) (s.named ⟨.kits, c, 0, 0, fun _ _ => none⟩ 0 x.1 x.2) ⟨T, bl, sc.1, sc.2⟩
        (Frame.Home.points { s.base with results := s.helped } key j 0 x.1 x.2) j).part y + ∑ l ∈ p.signers c \ C, ρ j l) := rfl
section Looks
variable {h} {S : Tab (Table.Val (R := F.rings)) × Tab (fun _ : Bytes => Out) × σ → Prop} {β : Type} (z : Table F.rings) {f : z.Val → Above X β} {x : Above X β}
theorem look_pre (l : Lasts (coded F h) (Sum.elim (Sum.elim (fun _ => False) fun _ => True) fun _ => True) S) (e : ∀ a, Lasts (coded F h) (Sum.elim (Sum.elim (fun _ => False) fun _ => True) fun _ => True) (fun s => S s ∧ Has (coded F h) s (.inr z) a) →
    BlursOn (coded F h) (fun s => S s ∧ Has (coded F h) s (.inr z) a) x (f a)) : BlursOn (coded F h) S x (look z >>= f) :=
  .pre (cells_coded cells_none) (c := .inr z) trivial l e
theorem look_skip (l : Lasts (coded F h) (Sum.elim (Sum.elim (fun _ => False) fun _ => True) fun _ => True) S) (e : ∀ a, BlursOn (coded F h) S (f a) x) : BlursOn (coded F h) S (look z >>= f) x :=
  .skip (cells_coded cells_none) (c := .inr z) trivial l e
theorem look_has (a) (l : ∀ s, S s → Has (coded F h) s (.inr z) a) (e : BlursOn (coded F h) S (f a) x) : BlursOn (coded F h) S (look z >>= f) x :=
  .fixed a (fun s q => (l s q).call) e
end Looks
theorem sendI_blurs (key u r j l) : Blurs (coded F h) ((right panel Z).send key u r j l) (sendI panel X Z key u r j l) := by
  rw [send_eq panel X]
  refine BlursOn.all (look_pre X .tagKeys lasts_true fun T l₁ => ?_)
  by_cases e : Ends l
  · rw [if_pos e]
    refine look_pre X (.blinds _) l₁ fun bl l₂ => look_pre X (.screens _) l₂ fun sc l₃ => look_pre X (.hands _) l₃ fun ρ₁ l₄ =>
      look_pre X (.hands _) l₄ fun ρ₂ l₅ => look_pre X (.hands _) l₅ fun ρ₃ l₆ => ?_
    refine look_has X (.hands _) ρ₁ (fun _ s => s.1.1.2) (look_has X (.hands _) ρ₂ (fun _ s => s.1.2) (look_has X (.hands _) ρ₃ (fun _ s => s.2) ?_))
    cases l
    case answer a v e' =>
      refine look_pre X (.keys a v e') l₆ fun ξ l₇ => look_has X (.keys a v e') ξ (fun _ s => s.2) ?_
      exact look_has X (.screens _) sc (fun _ s => s.1.1.1.1.2) (look_has X .tagKeys T (fun _ s => s.1.1.1.1.1.1.2)
        (look_has X (.blinds _) bl (fun _ s => s.1.1.1.1.1.2) (.of_eq rfl)))
    case «open» =>
      exact look_has X (.screens _) sc (fun _ s => s.1.1.1.2) (look_has X .tagKeys T (fun _ s => s.1.1.1.1.1.2)
        (look_has X (.blinds _) bl (fun _ s => s.1.1.1.1.2) (.of_eq rfl)))
    all_goals exact e.elim
  · rw [if_neg e]
    refine look_skip X (.hands _) l₁ fun _ => look_skip X (.hands _) l₁ fun _ => look_skip X (.hands _) l₁ fun _ => ?_
    cases l
    case top => exact look_skip X (.screens _) l₁ fun _ => look_has X .tagKeys T (fun _ s => s.2) (look_skip X (.blinds _) l₁ fun _ => .of_eq rfl)
    case stage => exact look_skip X (.screens _) l₁ fun _ => look_has X .tagKeys T (fun _ s => s.2) (look_skip X (.blinds _) l₁ fun _ => .of_eq rfl)
    all_goals exact absurd trivial e
theorem giveI_blurs (key u c j y) : Blurs (coded F h) ((right panel Z).give key u c j y) (giveI panel X Z key u c j y) := by
  rw [give_eq panel X]
  refine BlursOn.all (look_pre X (.blinds _) lasts_true fun bl l₁ => ?_)
  cases y
  case kit κ =>
    refine look_pre X (.screens κ) l₁ fun sc l₂ => look_pre X (.hands _) l₂ fun ρ l₃ => ?_
    exact look_has X (.hands _) ρ (fun _ s => s.2) (look_has X (.screens κ) sc (fun _ s => s.1.2)
      (look_skip X .tagKeys l₃ fun _ => look_has X (.blinds _) bl (fun _ s => s.1.1.2) (.of_eq rfl)))
  all_goals
    refine look_pre X (.hands _) l₁ fun ρ l₃ => ?_
    exact look_has X (.hands _) ρ (fun _ s => s.2) (look_skip X (.screens _) l₃ fun _ =>
      look_skip X .tagKeys l₃ fun _ => look_has X (.blinds _) bl (fun _ s => s.1.2) (.of_eq rfl))
variable {Y : Type} (show' : Vec 5 ℤ → PMF Y) (P : Y → Caller K B RB (Bytes × Sig))
/-- **The two games, each on one host with all its tables.** -/
theorem left_law (f : σ) : (lawWith h (closedMid panel X L opens Z w ν N show' P) f).map Prod.fst =
    ((lawWith (coded F (tall h)) (inner panel X L opens Z w ν N (wayT panel X L Z w) show' P)
      (fun _ => none, fun _ => none, fun _ => none, fun _ => none, f)).map Prod.fst).map (Clean L) := by
  rw [closed_law]
  refine congrArg _ (Blurs.law (inner_blurs panel X L opens Z w ν N show' P ?_ ?_ (fun key u r j l => ?_) fun key u c j y => ?_) _)
  exacts [rfl, rfl, sendT_blurs panel X L Z w h key u r j l, giveT_blurs panel X L Z w h key u c j y]
@[inherit_doc left_law] theorem right_law (f : σ) :
    (lawWith h (Prod.fst <$> playBy panel X L opens Z w ν N (right panel Z) show' P) f).map Prod.fst =
      ((lawWith (coded F h) (inner panel X L opens Z w ν N (wayI panel X Z) show' P) (fun _ => none, fun _ => none, f)).map Prod.fst).map Prod.fst := by
  rw [law_map, law_play]
  refine congrArg _ (Blurs.law (inner_blurs panel X L opens Z w ν N show' P ?_ ?_ (fun key u r j l => ?_) fun key u c j y => ?_) _)
  exacts [rfl, rfl, sendI_blurs panel X Z h key u r j l, giveI_blurs panel X Z h key u c j y]

end MoulinCores.Run.First.Keyed
