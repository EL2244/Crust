import MoulinMajority.Witness.PackedCoordinator.PairRuns
import MoulinMajority.Witness.Runs.MoreJudgeGather
open MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.Packed.CoordinatorWitness.Pair
open Classical Finset Function MoulinMajority MoulinMajority.Packed MoulinMajority.Packed.Wit MoulinMajority.Witness MoulinMajority.Witness.More Shared.Games Moulin.Proof Common
variable {G : Setup} (t : Task G)

theorem goes_three (γ : ℕ → Broadcast G) (h : #(γ 3).audited = t.audits ∧ (γ 3).audited ⊆ range t.candidates) : Goes t γ 3 := by
  intro e he
  rcases Nat.lt_or_ge e 3 with h' | h'
  · exact goes_low γ (n := 2) le_rfl e (by omega)
  · obtain rfl : e = 3 := by omega
    unfold Test
    simp only [↓reduceIte]
    exact h

theorem after_three (ht : Ok t) (Vw : ℕ → View G) (hA : #((Vw 2).broadcast.audited) = t.audits ∧ (Vw 2).broadcast.audited ⊆ range t.candidates)
    (j : Party G) : ∃ k, Witness.after t j (LK Vw 3) = .send (sentAt t (DK t Vw 3).reply j 4) k := by
  have hs := stages G t ht t.plan j (DK t Vw 3) rfl
  have hlen : (DK t Vw 3).past.length = 3 := by simp [DK, LK_length]
  simp only [hlen] at hs
  have hr : (DK t Vw 3).reply 3 = (Vw 2).broadcast := by simp [Transcript.reply, DK, LK, List.range_succ]
  obtain ⟨k, hk⟩ := (hs.1 (by omega) (goes_three t _ (by rw [hr]; exact hA))).1
  exact ⟨k, by rw [Witness.after, ← gots_DK, hk]⟩

theorem sim_chain (ht : Ok t) (V0 V1 V2 : View G) (hA : #V2.broadcast.audited = t.audits ∧ V2.broadcast.audited ⊆ range t.candidates)
    (i : Party G) : ∃ k₀ s₁ k₁ s₂ k₂ s₃ k₃, t.plan.party t i = .send {} k₀ ∧ k₀ V0.broadcast V0.broadcast.list = .send s₁ k₁ ∧
      k₁ V1.broadcast V1.broadcast.list = .send s₂ k₂ ∧ k₂ V2.broadcast V2.broadcast.list = .send s₃ k₃ := by
  let Vw : ℕ → View G := fun n => if n = 0 then V0 else if n = 1 then V1 else V2
  obtain ⟨k₀, hk₀⟩ := member_first t i
  obtain ⟨c1, h1⟩ := after_low t ht Vw (n := 1) (by omega) i
  obtain ⟨c2, h2⟩ := after_low t ht Vw (n := 2) le_rfl i
  obtain ⟨c3, h3⟩ := after_three t ht Vw (by simpa [Vw] using hA) i
  simp only [Witness.after, LK, List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.cons_append, hk₀, PartySteps.after_fly_cons, Vw, ↓reduceIte,
    OfNat.ofNat_ne_zero, one_ne_zero, Nat.succ_ne_self] at h1 h2 h3
  rw [PartySteps.after_nil] at h1
  rw [h1, PartySteps.after_fly_cons, PartySteps.after_nil] at h2
  rw [h1, PartySteps.after_fly_cons, h2, PartySteps.after_fly_cons, PartySteps.after_nil] at h3
  exact ⟨k₀, _, c1, _, c2, _, c3, hk₀, h1, h2, h3⟩

theorem Goes.pos {B : Cheaters G} {g : Oracles} {β : Type} {c : Prop} [Decidable c] {p q : Coordinator G β} {m m' : CoordRuns G}
    {σ σ' : B.σ × GameState G} {a : β} (hc : c) (h : More.Goes g B p m σ a m' σ') :
    More.Goes g B (if c then p else q) m σ a m' σ' := by rwa [if_pos hc]

theorem early_some {B : Cheaters G} {g : Oracles} {s : Outgoing G (PartyState G)} {k : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)}
    {h : RoundLog G} {v : View G} {c : Party G → ℕ} {n : ℕ} (hn : h.rounds.length = n) (hn0 : n ≠ 0) (key : KeyInfo)
    {m m₁ : CoordRuns G} {σ σ₁ : B.σ × GameState G} {a : CorruptReply G} {w : Party G → Response G} {at' : Party G → ℕ × ℕ}
    (hg : More.Goes g B (gather t v false fun j => move (.reply (c j) v.broadcast (v.priv j))) m σ (a, w, at') m₁ σ₁)
    (hp : (sortMessages t w fun _ => True).disputes ≠ []) :
    ∃ y, More.Goes g B (coordBeforeCommit t key (.send s k) h v c) m σ (.inl y) m₁ σ₁ ∧
      y.disputes = (sortMessages t w fun _ => True).disputes ∧ y.misfit = none := by
  apply Exists.intro
  refine ⟨?hU, ?hp, ?hm⟩
  case hU =>
    rw [coordBeforeCommit, hn]
    rw [show (fun j => if n = 0 then move (.start j t) else move (.reply (c j) v.broadcast (v.priv j))) =
      fun j => move (.reply (c j) v.broadcast (v.priv j)) from funext fun j => if_neg hn0,
      show decide (n = 0) = false from decide_eq_false hn0]
    apply More.Goes.bind hg
    dsimp only
    exact Goes.pos (Or.inr (Or.inl hp)) (More.Goes.pure _ _ _)
  case hp => rfl
  case hm => rfl

theorem halfK_seats {T : Table G} {δ : Row → ℕ → Pair} {Vw : ℕ → View G} {c c' : Party G → ℕ} {n : ℕ}
    {D' : Finset (Party G)} {w : World G} (h : ∀ j ∈ hon t, c j = c' j) (hw : HalfK t T δ Vw c n D' w) :
    HalfK t T δ Vw c' n D' w :=
  ⟨fun j hj => by rw [← h j hj]; exact hw.runs j hj, hw.named, hw.table, hw.unseen, hw.tags⟩

theorem injOn_seats {c c' : Party G → ℕ} (h : ∀ j ∈ hon t, c j = c' j) (hc : Set.InjOn c (hon t)) :
    Set.InjOn c' (hon t) := fun i hi j hj e => hc hi hj (by rw [h i hi, h j hj]; exact e)
end MoulinMajority.Packed.CoordinatorWitness.Pair
