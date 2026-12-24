import Rime.Reasons.Proof.Explain.Only
import Rime.Reasons.Witness.ToyWorlds
import Rime.Witness.Game.Run
open Rime.Model Rime.Witness Shared.Games.Lifted.OneH.Live
noncomputable section
namespace Rime.Reasons.Witness
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Live Rime.Witness
open Shared.Games.Lifted.OneH.Live (Path path_bind path_map)
open Shared.Games.Roster.Core.Wit (path_iff path_map_iff chance_pos)
variable {ρ : Row} {W : World ρ.n} {α : Type}

def Repeats (Φ : Face (signer ρ W)) (τ : Table ρ W) (g : (z : Φ.Z) → Φ.V z) : Prop :=
  ∀ (α : Type) (p : X (signer ρ W) α) a, (∀ w : Encoding.Wire (setting ρ W), (code w).Sound → Whole.Sizes w → ρ.t ≤ 5 → ρ.K ≤ 900 →
    (∀ z, Plain z → Whole.Good (code w) z) → Whole.Proper (Whole.Good (code w)) Whole.Rare p fun _ => True) → Lifted.OneH.Live.Path τ p a → Lifted.OneH.Live.Path g (p.via Φ.text) a
def fullTable (C : Whole.Coding (signer ρ W)) (τ : Table ρ W) : (z : Shake.Hash) → Shake.Ans C.L z
  | .inl _ => (0 : Wide.Stream) | .inr y => C.fill (C.sort y) (τ (C.sort y)) 0
theorem full_read {C : Whole.Coding (signer ρ W)} {τ : Table ρ W} (s : C.Sound) (hA : ∀ rho, τ (.a rho) = 0) (z : Ora (signer ρ W))
    (h : Whole.Good C z) : fixed (fullTable C τ) (Shake.text C z) = .pure (τ z) := by
  have k (z : Ora (signer ρ W)) (n : ∀ rho, z ≠ .a rho) (h : Whole.Good C z) :
      C.reading (Whole.stream (fullTable C τ (.inr (C.code z)))) z = τ z := by
    obtain ⟨rho, e⟩ | e := h
    · exact (n rho e).elim
    · show C.reading (Whole.stream (C.fill (C.sort (C.code z)) (τ (C.sort (C.code z))) 0)) z = τ z
      rw [e]; exact s.fill z _ _ n
  cases z with
  | a rho =>
    have one {n : ℕ} {β : Type} (f : Fin n → Shake.Code C.L β) (v : Fin n → β)
        (e : ∀ i, fixed (fullTable C τ) (f i) = .pure (v i)) : fixed (fullTable C τ) (each n f) = .pure v := by
      induction n with
      | zero => exact congrArg PMF.pure (funext fun i => i.elim0)
      | succ n ih =>
        simp only [each, Live.fixed_bind, e, ih _ _ fun i => e i.succ, PMF.pure_bind]
        exact congrArg PMF.pure (funext fun i => i.cases rfl fun _ => rfl)
    refine (Live.fixed_bind _ (Shake.reads C.L (.a rho)) _).trans ?_
    have z (p : Wide.Spot) : fixed (fullTable C τ) ((fun x => Wide.intt (Wide.rej x)) <$>
        (.ask (.inl (Shake.spot p)) .ret : Shake.Code C.L Wide.Stream)) = .pure 0 := congrArg PMF.pure Join.rej_zero
    rw [hA, Shake.reads, Wide.expandA, one _ 0 fun r => one _ 0 fun s => z _, PMF.pure_bind]; rfl
  | h x => exact congrArg PMF.pure (k (.h x) nofun h)
  | s x => exact congrArg PMF.pure (k (.s x) nofun h)
  | f y => exact congrArg PMF.pure (k (.f y) nofun h)
theorem carries (hρ : ρ ∈ allowed) (τ : Table ρ W) (hτ : ∀ z, τ z ∈ z.law.support) (hA : ∀ rho, τ (.a rho) = 0)
    (hR : ∀ z, ¬ Whole.Rare z (τ z)) :
    Readers fun (Φ : Face (signer ρ W)) _ _ => Φ.Steady ∧ ∃ g, Witness.Follows Φ τ g ∧ Repeats Φ τ g := by
  refine ⟨⟨(steadies ρ W).1, τ, follows_typed hτ, fun _ p _ _ m => (Witness.via_self p).symm ▸ m⟩, fun w wired => ?_⟩
  have n := (show ρ.n ≤ 5 ∧ ρ.t ≤ 5 ∧ ρ.K ≤ 900 by have := allowed_sizes ρ hρ; omega)
  have S := Whole.sounds.2 ρ hρ W w wired.1 wired.2.2
  have z : Whole.Sizes w := ⟨wired.1, wired.2.1, n.1, wired.2.2.short⟩
  have good (y : Ora (signer ρ W)) (h : Plain y) : Whole.Good (code w) y := by
    rcases y with x | rho | x | y
    · exact Whole.good_small S z h
    · exact .inl ⟨rho, rfl⟩
    · cases x <;> first | exact h.elim | skip
      exact Whole.good_own S (z := .s (.commit ..))
        ⟨trivial, Whole.sizeMasked n.1 n.2.1 n.2.2 wired.2.2.short (.commit ..) trivial fun _ _ _ _ _ e => nomatch e⟩
    · exact h.elim
  have rep {Φ : Face (signer ρ W)} {g : (z : Φ.Z) → Φ.V z} (h : ∀ y, Whole.Good (code w) y → fixed g (Φ.text y) = .pure (τ y)) :
      Repeats Φ τ g := fun _ _ a u m => path_iff.2 (Join.proper_carry h hR (u _ S z n.2.1 n.2.2 good) a (path_iff.1 m)).1
  refine ⟨fun whole => ⟨((steadies ρ W).2 w wired).1 whole, flatTable _ τ,
      follows S z n.2.1 n.2.2 hR ?_ ⟨.o [], _, rfl⟩ (flat_read S), rep (flat_read S)⟩,
    ⟨((steadies ρ W).2 w wired).2, Join.table _ τ, follows S z n.2.1 n.2.2 hR ?_ ⟨.inr [], _, rfl⟩ (Join.good_read S hA),
      rep (Join.good_read S hA)⟩,
    Adaptive.Narrow.full_steady _, fullTable _ τ, follows S z n.2.1 n.2.2 hR ?_ ⟨.inr [], _, rfl⟩ (full_read S hA),
    rep (full_read S hA)⟩
  · exact fun z : Whole.Hash => match z with
      | .o _ => PMF.mem_support_uniformOfFintype (α := B _) _ | .a _ => PMF.mem_support_uniformOfFintype (α := Mat) _
  · exact fun z : Wide.Spot ⊕ Whole.Hash => match z with
      | .inl _ => PMF.mem_support_uniformOfFintype (α := Wide.Stream) _
      | .inr (.o _) => PMF.mem_support_uniformOfFintype (α := B _) _ | .inr (.a _) => PMF.mem_support_uniformOfFintype (α := Mat) _
  · exact fun z : Shake.Hash => match z with
      | .inl _ => PMF.mem_support_uniformOfFintype (α := Wide.Stream) _ | .inr _ => PMF.mem_support_uniformOfFintype (α := B _) _
theorem each_of {P : ∀ (ρ : Row) (W : World ρ.n), Face (signer ρ W) → Tests → Prop} (e : ∀ ρ, Rowed ρ → ∀ C h, #C < ρ.t → h ∉ C →
    ∀ (Φ : Face (signer ρ (W0 C h))) g, Φ.Steady → Witness.Follows Φ (τ0 C h) g → Repeats Φ (τ0 C h) g → ∀ x, P ρ _ Φ x) :
    Each P := by
  intro ρ m C h few hh
  have hρ := rowed ρ m
  have n : ρ.n ≤ 99 := (hρ.fit C h).few
  obtain ⟨a, b⟩ := carries hρ.listed (τ0 C h) (toyTable_support _ _ _ Sign.M.sess_support) (fun _ => rfl)
    fun | .f y => plain_hash y | .h _ | .a _ | .s _ => id
  obtain ⟨D, s, -, d⟩ := exists_subsuperset_card_eq (subset_univ C) (Nat.le_sub_one_of_lt few) (by have := (hρ.fit C h).le; simp at this ⊢; omega)
  obtain ⟨ld, q⟩ := lead_some (G := setting ρ (W0 C h)) (hρ.fit C h).one (hρ.fit C h).le ⟨D, d⟩
  have one {Φ : Face (signer ρ (W0 C h))} (c : Φ.Steady ∧ ∃ g, Witness.Follows Φ (τ0 C h) g ∧ Repeats Φ (τ0 C h) g) :=
    c.2.elim fun g k => e ρ hρ C h few hh Φ g c.1 k.1 k.2
  refine ⟨W0 C h, rfl, rfl, toyScheme_binds, fun _ _ => rfl,
    ⟨⟨D, d⟩, ld, hh, s, q, by show 99 ≤ _; norm_num, fun x c m rnd s e => by cases e; exact decide_eq_true rfl⟩,
    ⟨n, ?_, ?_, ?_, ?_⟩, wired, one a, fun w q => ⟨fun o => one ((b w q).1 o), one (b w q).2.1, one (b w q).2.2⟩⟩ <;>
    have := hρ.five <;> simp [counts] <;> omega
theorem capped_toy (C : Finset (Fin ρ.n)) (h : Fin ρ.n) : Closed.Capped (W0 C h) :=
  ⟨(by norm_num : 99 ≤ 2 ^ 64), (by norm_num : 99 ≤ 2 ^ 94), (by norm_num : 99 ≤ 2 ^ 68), (by norm_num : 99 ≤ 2 ^ 64)⟩
theorem hedged_toy (C : Finset (Fin ρ.n)) (h : Fin ρ.n) : ∃ d, (Notion.hedged 0 d : Notion (W0 C h).identity).Ok :=
  ⟨(0, [], []), le_rfl, fun _ _ _ _ => by simp⟩
end Rime.Reasons.Witness
