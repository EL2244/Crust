import RobustTables.Proof.Batches.Over.Law.Swaps

/-! # The first draws of the two sides, tied under a guess -/
noncomputable section
namespace RobustTables.Batch.Over.Guesses
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (Sort' withRounds spread gather naming)
open MoulinTables.Run.Over (nonceX shown kitOf tossOf ownOf)
open MoulinTables.Run.Laws (Fresh nonceFrom kitFrom)
open MoulinTables.Run.Touch (setAt)
open RobustTools (Extra)
open Firm
open scoped ENNReal
open MoulinTables.Run.Laws
open MoulinTables.Run.Over (rootOf coinBits liftedBit wideBits narrowBits keyed)
open MoulinCores.Circuits (Bit number square bitAt number_bitAt bitAt_number number_lt turn_turn square_turn parity_turn)
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f}
open MoulinCores (coupled_unif)

variable (C') in
/-- The draws of the left side that lie among those of the right side. -/
def proj (b : FirstR F) : FirstL F := (fun i => ((b.2.1 i.1 i.2.1).1.1 i.2.2).2.2.1, fun rid S => roundsOf C' (b.2.1 rid S), b.2.2)
variable (C') in
/-- The exchange of these draws. -/
def trade (z : FirstL F × FirstR F) : FirstL F × FirstR F := (proj C' z.2, z.2.1, fun rid S => let w := z.2.2.1 rid S; let υ := z.1.2.1 rid S
  ((fun a => ((w.1.1 a).1, (w.1.1 a).2.1, z.1.1 (rid, S, a), (w.1.1 a).2.2.2), fun a => (spread (C' := C') fun U => υ U a, (w.1.2.1 a).2), w.1.2.2), υ C'),
  z.1.2.2)
theorem trade_trade (ok : F.Ok) : Involutive (trade (F := F) C') := by
  rintro ⟨⟨ρ, υ, t⟩, τ, w, h⟩
  refine Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) (Prod.ext rfl (Prod.ext ?_ rfl))
  · funext rid S U a
    show (if U = C' then υ rid S C' a else gather (C' := C') (spread (C' := C') fun U => υ rid S U a) U) = υ rid S U a
    split_ifs with c
    · rw [c]
    · exact gather_spread ok _ c
  · funext rid S
    refine Prod.ext (Prod.ext rfl (Prod.ext (funext fun a => Prod.ext (spread_rounds ok _ a) rfl) rfl)) (funext fun a => ?_)
    exact if_pos rfl
theorem coupled_proj (ok : F.Ok) : Coupled (fun a b => a = proj C' b) 1 0 (unif (FirstL F)) (unif (FirstR F)) :=
  coupled_swap (trade C') (trade_trade ok) Prod.snd (fun g => (mean_const _ _).symm) fun _ => rfl

/-- The part of the draws under one name and one set. -/
def part (z : FirstR F) (rid : F.Dg) (S : Finset p.Party) : Part F := (fun a => z.1 (rid, S, a), z.2.1 rid S, z.2.2 rid)
variable (c : Guess F) (f f' : F.Streams → Bool → Part F → Part F)
/-- A map on parts, applied at the set that the guess names. -/
def at' (z : FirstR F) (rid : F.Dg) (S : Finset p.Party) : Part F := match c rid with
  | some (k, S', b) => if S = S' then f k b (part z rid S) else part z rid S
  | none => part z rid S
def along (z : FirstR F) : FirstR F := (fun i => (at' c f z i.1 i.2.1).1 i.2.2, fun rid S => (at' c f z rid S).2.1,
  fun rid => match c rid with | some (k, S, b) => (f k b (part z rid S)).2.2 | none => z.2.2 rid)
theorem part_along (z : FirstR F) {rid k S b} (e : c rid = some (k, S, b)) : part (along c f z) rid S = f k b (part z rid S) := by
  simp only [part, along, at', e, if_true]
theorem along_along (i : ∀ k b z, f' k b (f k b z) = z) (z : FirstR F) : along c f' (along c f z) = z := by
  have one (rid S) : (at' c f' (along c f z) rid S).1 = (part z rid S).1 ∧ (at' c f' (along c f z) rid S).2.1 = (part z rid S).2.1 := by
    rcases e : c rid with _ | ⟨k, S', b⟩
    · simp only [at', e, part, along, and_self]
    · by_cases s : S = S'
      · subst s
        simp only [at', e, if_true, part_along c f z e, i, and_self]
      · simp only [at', e, part, along, if_neg s, and_self]
  refine Prod.ext (funext fun y => congrFun (one y.1 y.2.1).1 y.2.2) (Prod.ext (funext₂ fun rid S => (one rid S).2) (funext fun rid => ?_))
  show (match c rid with | some (k, S, b) => (f' k b (part (along c f z) rid S)).2.2 | none => (along c f z).2.2 rid) = _
  rcases e : c rid with _ | ⟨k, S, b⟩
  · simp only [along, e]
  · simp only [part_along c f z e, i]; rfl
theorem at_keeps {β : Type} (g : Part F → β) (h : ∀ k b z, g (f k b z) = g z) (z : FirstR F) (rid S) : g (at' c f z rid S) = g (part z rid S) := by
  unfold at'
  split
  · split_ifs
    exacts [h .., rfl]
  · rfl

theorem _root_.RobustTables.Batch.Over.lawGuess : LawGuess := by
  intro p F Y C C' E X N ε J g c
  have ok := J.frame
  let e : Toss ≃ F.R.K × F.R.K := .ofBijective _ ok.coin
  have inj : Injective (along c fun k => forth C' k e) :=
    LeftInverse.injective (along_along c _ (fun k => back C' k e) fun k b z => back_forth C' k ok e b z)
  have := (coupled_proj (C' := C') ok).trans (MoulinCores.coupled_unif (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj)).symm)
  refine this.mono ?_ (by simp) (by simp)
  rintro a b ⟨m, rfl, hm⟩
  obtain rfl : m = along c (fun k => forth C' k e) b := (Equiv.symm_apply_eq _).1 hm
  have rounds (rid S) : (proj C' (along c (fun k => forth C' k e) b)).2.1 rid S = roundsOf C' (b.2.1 rid S) :=
    at_keeps c _ (fun z => roundsOf C' z.2.1) (fun k b z => forth_rounds C' k ok e b z) b rid S
  refine ⟨rounds, fun rid S a => ?_, fun rid k S t hc => ?_⟩
  · exact (setAt_at (nameOf_inj J.names) _ _ (rid, S, a)).trans
      (at_keeps c _ (fun z => (z.2.1.1.1 a).2.2.1) (fun k b z => forth_mask C' k e b z a) b rid S)
  have s : (proj C' (along c (fun k => forth C' k e) b)).2.2 rid = (forth C' k e t (part b rid S)).2.2 :=
    congrArg (·.2.2) (part_along c (fun k => forth C' k e) b hc)
  dsimp only
  rw [rounds, s, pick_eq, pick_eq]
  cases t
  · obtain ⟨h₁, h₂⟩ := forth_false C' k ok (part b rid S)
    refine ⟨nofun, h₁, fun _ a => ?_⟩
    have ck : ((g.lay (proj C' (along c (fun k => forth C' k e) b)).1).keyed b.1).right.coinKeys (Y.name rid S a) = (b.1 (rid, S, a)).1 :=
      setAt_at (nameOf_inj J.names) (fun i => (b.1 i).1) _ (rid, S, a)
    have kk : ((g.lay (proj C' (along c (fun k => forth C' k e) b)).1).keyed b.1).right.kitKeys (Y.name rid S a) = (b.1 (rid, S, a)).2 :=
      setAt_at (nameOf_inj J.names) (fun i => (b.1 i).2) _ (rid, S, a)
    rw [ck, kk]
    exact h₂ a
  · exact ⟨fun _ => rfl, fun _ _ => rfl, nofun⟩

end RobustTables.Batch.Over.Guesses
