import Rime.BoundSessions.Proof.Game.ClosedAll
import Rime.BoundSessions.Proof.Game.FlagsAll
/-! # Bound sessions with accept bits first: what Sign and Respond keep, and the bound with numbers -/
open Rime.Model.Closed
noncomputable section
namespace Rime.BoundSessions.Model.Flags
open Classical Finset Function Shared.Games Shared.GamesRime Common
/-- Sign uses up its state. If it refuses, it records and keeps nothing. Otherwise it records a pick and keeps a challenge
at exactly the attempts whose flags it sends set. -/
def Keeps : Prop := ∀ (ρ : Row) (W : World ρ.n) g a hd sd t (s : Store ρ W) f, Leaves (fun r => r.2.1.1.revealed hd = none ∧
  r.1.elim (r.2.2 = [] ∧ r.2.1.2 = f) fun b => (∃ e, r.2.1.2 = update f hd (some e) ∧ ∀ k, (e.c k).isSome = b k) ∧
    ∃ con pts, r.2.2 = [.answer con pts] ∧ ∀ k : ℕ, (∃ y, (k, y) ∈ pts) ↔ ∃ h : k < ρ.K, b ⟨k, h⟩) (signStep g a hd sd t s f)
/-- Respond uses up its state. It answers if it finds a state and at most four attempts are named, with a response for
each named attempt whose challenge Sign kept. -/
def Serves : Prop := ∀ (ρ : Row) (W : World ρ.n) a hd want (f : Dig → Option (Flagged ρ W)), Leaves (fun r => r.2 = update f hd none ∧
  (r.1.isSome ↔ (f hd).isSome ∧ #{k | want k} ≤ 4) ∧ ∀ z ∈ r.1, #{k | (z k).isSome} ≤ 4 ∧ ∃ e ∈ f hd, ∀ k, (z k).isSome ↔ want k ∧ (e.c k).isSome) (answerStep a hd want f)
theorem keeps : Keeps := by
  intro ρ W g a hd sd t s f
  unfold signStep
  split
  · have gone : update s.revealed hd none hd = none := update_self ..
    refine leaves_bind _ fun o => ?_
    split
    · refine leaves_bind _ fun t' => ?_
      split
      swap
      · exact ⟨gone, rfl, rfl⟩
      refine leaves_bind _ fun pk => ?_
      split
      · refine leaves_bind _ fun lb => leaves_and (leaves_each (P := fun k b => b = true → (pk k).isSome) fun k => ?_)
          fun b hb => ⟨gone, ⟨_, rfl, fun k => ?_⟩, _, _, rfl, fun k => ?_⟩
        · cases pk k
          · exact nofun
          · exact leaves_all (fun _ _ => rfl) _
        · have := hb k
          revert this
          dsimp only
          cases b k <;> cases pk k <;> simp [Option.filter]
        · simp only [List.mem_filterMap, List.mem_finRange, true_and, Option.map_eq_some_iff, Prod.mk.injEq]
          constructor
          · rintro ⟨y, j, p, e, rfl, -⟩
            exact ⟨j.2, (Option.filter_eq_some_iff.1 e).2⟩
          · rintro ⟨h, e⟩
            obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 (hb _ e)
            exact ⟨p.point, ⟨k, h⟩, p, Option.filter_eq_some_iff.2 ⟨hp, e⟩, rfl, rfl⟩
      · exact ⟨gone, rfl, rfl⟩
    · exact ⟨gone, rfl, rfl⟩
  · next e => exact ⟨e, rfl, rfl⟩
theorem serves : Serves := by
  intro ρ W a hd want f
  unfold answerStep
  split
  · next e he =>
    split
    · next few =>
      refine leaves_and (leaves_each (P := fun k z => z.isSome ↔ want k ∧ (e.c k).isSome) fun k => ?_) fun z hz =>
        ⟨rfl, by simp [he, few], fun _ m => ?_⟩
      · cases want k <;> cases e.c k <;> first | exact leaves_map _ fun _ => by simp | (show _ ↔ _; simp)
      · cases m
        exact ⟨(card_le_card fun k m => mem_filter.2 ⟨mem_univ _, ((hz k).1 (mem_filter.1 m).2).1⟩).trans few, e, he, hz⟩
    · next many => exact ⟨rfl, by simp [many], nofun⟩
  · next e => exact ⟨e ▸ (update_eq_self hd f).symm, by simp [e], nofun⟩
end Rime.BoundSessions.Model.Flags
namespace Rime.BoundSessions.Model
open Classical Finset Shared.Games Shared.GamesRime Common Rime.BoundSessions.Keygen Rime.BoundSessions Rime.BoundSessions.Model.Closed
open Rime.Bound (Fit)
/-- The classical bound with numbers for accept bits first, with identity keys in the game with named rnd. -/
def Flags.Closed : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) (C' : PieceSet (setting ρ W)) ld, Bound.Fit C' ld → Model.Closed.Capped W →
  ∀ (x : Tests) (k : Counts) weak q N w (A : Flags.Player (_root_.Rime.BoundSessions.Model.both (code w)) (Output ρ W)), x.Ok ρ → k.Under W → Flags.Wired w →
    (∀ i, Law.Calls Sum.isLeft (A i) q) → Sends Sum.isLeft A N → let ε := eps (Model.Closed.size ρ q N)
    (∀ a : Fin ρ.n → Advantages, (∀ h ∉ W.C, Model.Closed.Covers (W := counting W h) C' ld weak (inner h (Flags.lifted A)) ε (a h)) →
      Flags.chance x _ k True weak A ≤ ∑ h ∈ univ \ W.C, Model.Closed.side ρ W weak ε (a h)) ∧
    ∀ a, Model.Closed.Covers C' ld weak (Model.Closed.direct (Flags.lifted A)) ε a → Flags.chance x _ k False weak A ≤ Model.Closed.side ρ W weak ε a
theorem Flags.closed : Flags.Closed := fun ρ h W C' ld f cap x k weak q N w A ok u hw c n => by
  have eq := ((Flags.claims.2.1 ρ W).2 w hw).2
  have p := Flags.claims.2.2.1 ρ W _ _ A
  simp only [fun l => (eq x k l weak A).1]
  exact Model.Closed.claim ρ h W C' ld f cap x k weak q N w _ ok u ⟨hw.1, hw.2.1, .inr hw.2.2⟩ (p.2.2 q c) (p.2.1 N n)
theorem Flags.more : Flags.Keeps ∧ Flags.Serves ∧ Flags.Closed :=
  ⟨Flags.keeps, Flags.serves, Flags.closed⟩
end Rime.BoundSessions.Model
