import Refine.Nunatak.Proof.Keygen.Bind.Collision
import Refine.Nunatak.Witness.KeygenPublicPlay
import Refine.Nunatak.Witness.JoinedBoundTaken
/-!
# The finder of collisions wins at a constant digest

Two honest runs in different roles answer rounds 0 and 1. Their instances hash different bytes, so a constant digest clashes on
every draw, and the finder of Statement.Collision outputs the pair.
-/
noncomputable section
namespace Refine.Nunatak.Keygen.Witness
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol
open _root_.Nunatak.Engine.Keygen Function Game MeasureTheory
open Wire (world)

/-- Rounds 0 and 1 of two runs, with the corrupt party played by the protocol. -/
def twoRoles {B : Hashes} {Yb : Type} (c : Party) (ρ ρ' : Roles) (n : Str32) (cs : Party → (kem B).Coins) : Bound.Adversary B Yb Bytes := do
  let _ ← boundRun c ρ n cs 0 2
  boundRun c ρ' n cs 1 2
/-- **The finder wins.** The constant hashes meet the premises. -/
def FinderWins : Prop := Words64 → (∀ (h : Coded) (B : Hashes) (Yb : Type) [Fintype Yb] [Nonempty Yb] (_ : Linked.Outside B)
    (F : Str32 → Name → Rec Yb × KRec field) (c : Party) (keys : Linked.Identity) ρ ρ' n (cs : Party → (kem B).Coins), ρ ≠ ρ' → Takes B → Correct B →
    Game.Expands B F → Linked.Keyed keys → Joined.Bound.Witness.Flat B →
    1 ≤ Collision.found h c keys F (Bound.toBind c (twoRoles c ρ ρ' n cs))) ∧
  ∃ (_ : Coded) (B : Hashes) (_ : Linked.Outside B) (keys : Linked.Identity) (F : Str32 → Name → Rec Unit × KRec field),
    Takes B ∧ Correct B ∧ Game.Expands B F ∧ Linked.Keyed keys ∧ Joined.Bound.Witness.Flat B

theorem two_clash (W : Words64) {B : Hashes} {Yb : Type} (C : Linked.Outside B) (T : Game.Tables B) (F : Str32 → Name → Rec Yb × KRec field)
    (c : Party) (keys : Linked.Identity) (ρ ρ' : Roles) (n : Str32) (cs : Party → (kem B).Coins) (ne : ρ ≠ ρ') (P : Game.Points B T) (t : Takes B) (k : Correct B)
    (Y : Linked.Keyed keys) (flat : Joined.Bound.Witness.Flat B) :
    Leaves (fun r => Bound.Clash B keys (r.2.runs.map (·.note))) (Bound.play c C T F keys (twoRoles c ρ ρ' n cs)) := by
  have c₁ : c + 1 ≠ c := by clear * -; revert c; decide
  unfold Bound.play twoRoles
  rw [serve_seq]
  refine Game.leaves_bind (bound_run F Keygen.bound W P t k Y [] 2 (by omega)) ?_
  rintro ⟨_, _⟩ ⟨f₀, k₀, s₀, ⟨u₀, rfl, h₀, a₀⟩, e₀, -⟩
  dsimp only
  refine Game.leaves_mono (bound_run F Keygen.bound W P t k Y [u₀] 2 (by omega)) ?_
  rintro ⟨_, _⟩ ⟨f₁, k₁, s₁, ⟨u₁, rfl, h₁, a₁⟩, e₁, -⟩
  have d₀ := a₀.peer _ c₁ (e₀ _ c₁).ge
  have d₁ := a₁.peer _ c₁ (e₁ _ c₁).ge
  refine ⟨u₀.note, by simp, u₁.note, by simp, c + 1, c + 1, by rw [d₀.2.2]; rfl, by rw [d₁.2.2]; rfl, fun same => ne ?_, ?_⟩
  · unfold Bound.hashed at same
    rw [a₀.roles, a₁.roles] at same
    simp only [runInput, List.append_assoc, List.append_cancel_left_eq, List.cons_append, List.nil_append, List.cons.injEq] at same
    have v : roleByte ρ % 256 = roleByte ρ' % 256 := congrArg Fin.val same.1
    rw [Nat.mod_eq_of_lt (roleByte_range ρ).2, Nat.mod_eq_of_lt (roleByte_range ρ').2] at v
    exact roleByte_inj v
  · simp only [Bound.hashed, runInput, List.append_assoc]
    exact flat _ _
theorem finder_wins (W : Words64) (h : Coded) {B : Hashes} {Yb : Type} [Fintype Yb] [Nonempty Yb] (C : Linked.Outside B)
    (F : Str32 → Name → Rec Yb × KRec field) (c : Party) (keys : Linked.Identity) (ρ ρ' : Roles) (n : Str32) (cs : Party → (kem B).Coins) (ne : ρ ≠ ρ') (t : Takes B)
    (k : Correct B) (x : Game.Expands B F) (Y : Linked.Keyed keys) (flat : Joined.Bound.Witness.Flat B) :
    1 ≤ Collision.found h c keys F (Bound.toBind c (twoRoles c ρ ρ' n cs)) := by
  refine le_trans ?_ (Collision.finds.2 W h B C Yb Bytes F c keys _ t x Y)
  unfold Bound.chance Game.mean
  have : ∫⁻ T, ENNReal.ofReal (world.Pr ((fun r => Bound.Clash B keys (r.2.runs.map (·.note))) <$>
      Bound.play c C T F keys (twoRoles c ρ ρ' n cs))) ∂tables B = 1 := by
    refine (lintegral_congr_ae (g := fun _ => 1) ((points (B := B)).mono fun T P =>
      (Env.ofReal_pr _ _).trans (Code.odds_of_leaves (two_clash W C T F c keys ρ ρ' n cs ne P t k Y flat)))).trans ?_
    simp
  erw [this]
  simp
theorem finderWins : FinderWins := fun W => by
  obtain ⟨D⟩ := Refine.Nunatak.Witness.wholeOutside
  exact ⟨fun h _ _ _ _ C F c keys ρ ρ' n cs ne t k x Y flat => finder_wins W h C F c keys ρ ρ' n cs ne t k x Y flat,
    coded, HH, publicOutside _ (runs D.sign), threeKeys, streams HH, takes, fun _ _ => rfl,
    ⟨fun _ _ => ⟨rfl, fun _ _ => ⟨rfl, fun _ => rfl⟩⟩, fun _ _ => by simp [HH]⟩, threeKeys_keyed, fun _ _ => rfl⟩

end Refine.Nunatak.Keygen.Witness
