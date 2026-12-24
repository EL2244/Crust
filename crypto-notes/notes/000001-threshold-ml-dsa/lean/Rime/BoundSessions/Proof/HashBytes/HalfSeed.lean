import Rime.BoundSessions.Proof.HashBytes.Plan
import Rime.BoundSessions.Proof.KeyGeneration.SeedTop
open Common.Hop Rime.Keygen
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Cost Cost.any Fit Hop calls cost_bind cost_each cost_ite cost_map cost_pure cost_via leaves_mono leaves_via n_le serve_still serve_via via_call via_each via_ite via_via width work)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Keygen.Seed
export Rime.Keygen.Seed (lazy_known serve_rel via_self)
end Rime.BoundSessions.Keygen.Seed
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
namespace Rime.BoundSessions.Whole.Halving
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Keygen
open Rime.BoundSessions.Keygen.Seed hiding played played_via seeded_played game_played toKeyed keyed_profile keyed_steps over_box late_eq early_eq
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} {w : ℕ}
abbrev Final (T : Signer G) := Forgery G → State T → X T Bool
def plain (c : Final T) := typed (T := T) fun f s => lower (c f s)
def played {Z : Type} {V : Z → Type} (c : Final T) (att : (z : Ora T) → Prog Z V z.Ans) (hon : Party G → (z : Ora T) → Prog Z V z.Ans)
    (A : BoundSessions.Attacker T) : Prog Z V Bool :=
  play (do let xi ← each G.n fun i => if Honest i then some <$> hon i (.h (.identity 0)) else pure none
           let vk := fun i => (xi i).map fun x : Key => (G.W.identity.gen x).1
           pure (vk, (⟨0, vk, none, [], [], [], fun _ => T.empty, []⟩ : State T)))
    (fun x s => (BoundSessions.answer x s).via (if x.isOra then att else hon (BoundSessions.Keygen.partyOf s x))) (fun f s => (c f s).via att) A
def hidden (c : Final T) : Game (Party G → Option G.W.identity.VK) (Call.Reply (T := T)) (Forgery G) :=
  Game.on (laws Ora.law BoundSessions.Keygen.Cell.law) (V := BoundSessions.Keygen.Below T)
    (do let xi ← each G.n fun i => if Honest i then some <$> BoundSessions.Keygen.cell (T := T) (.seed i .host) else pure none
        let vk := fun i => (xi i).map fun x => (G.W.identity.gen x).1
        pure (vk, (⟨0, vk, none, [], [], [], fun _ => T.empty, []⟩ : State T)))
    BoundSessions.Keygen.answer₁ fun f s => (c f s).via BoundSessions.Keygen.base
theorem played_via {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (r : (z : Z) → Prog Z' V' (V z)) (c : Final T) att hon (A : BoundSessions.Attacker T) :
    (played c att hon A).via r = played c (fun z => (att z).via r) (fun i z => (hon i z).via r) A := by
  unfold played; rw [via_play]; congr 1
  · simp only [Hop.via_bind, Rime.Keygen.via_each, Rime.Keygen.via_ite, Hop.via_map, Hop.via_pure]
  · funext x s; rw [Rime.Keygen.via_via]; split_ifs <;> rfl
  · funext f s; rw [Rime.Keygen.via_via]
theorem seeded_played (c : Final T) (A : BoundSessions.Attacker T) :
    (hidden c).chance A = (lazy (laws Ora.law BoundSessions.Keygen.Cell.law) (played c BoundSessions.Keygen.base BoundSessions.Keygen.priv A) (fun _ => none) true).toReal := by
  rw [hidden, chance_on]; rfl
theorem game_played (c : Final T) (hc : ∀ g f s, c f (party g s) = c f s) (A : BoundSessions.Attacker T) : (plain c).play A =
    sample (unif (Party G → Key)) >>= fun g => played c call (fun i => put (g i)) A := by
  unfold Game.play plain typed BoundSessions.game
  simp only [raise_lower]
  refine congrArg (Prog.draw _) (funext fun g => ?_)
  show (each G.n _ >>= _) >>= _ = played c call _ A
  unfold played play
  rw [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]
  refine congrArg₂ _ rfl (funext fun xi => ?_)
  refine serve_rel (party g) (fun s => s.seed = 0) (fun x s z => ⟨?_, leaves_via _ ?_⟩) (fun a s => (hc g a s).trans (Seed.via_self _).symm) _
    ⟨0, _, none, [], [], [], _, []⟩ rfl
  · by_cases o : x.isOra
    · cases x <;> first | rfl | cases o
    · rw [if_neg o]; exact answer_put g x s z o
  · exact leaves_mono (answer_keeps x s) fun _ h => h.trans z
def toKeyed (T : Signer G) (c : Final T) : Layer (Party G → Option G.W.identity.VK) (Call.Reply (T := T)) (Forgery G) Unit (KReply G) Bool where
  σ := State T
  Z := Rest T
  V := Rest.Ans
  ν z := z.1.law
  first _ := do
    let xi ← each G.n fun i => if Honest i then some <$> hon i (.h (.identity 0)) else pure none
    let vk := fun i => (xi i).map fun x : Key => (G.W.identity.gen x).1
    pure (vk, (⟨0, vk, none, [], [], [], fun _ => T.empty, []⟩ : State T))
  host x s := (BoundSessions.answer x s).via (if x.isOra then att else hon (BoundSessions.Keygen.partyOf s x))
  last f s := (c f s).via att
theorem keyed_profile (c : Final T) : (toKeyed T c).Profile Call.isOra (· matches .ask ..) fun k => max k 1 := by
  intro x s o
  cases x
  case ora z =>
    refine ⟨att z, (Hop.via_map ..).trans (congrArg _ (Rime.Keygen.via_call ..)), fun k => ?_⟩
    rcases z with x | _ | _ | _ <;> (try cases x) <;> first | exact weigh_side _ (le_max_right _ _) | exact weigh_below rfl (le_max_left _ _)
  all_goals cases o
theorem keyed_steps (fit : Fit T C' ld w) (c : Final T) (hn : ∀ f s, Cost (c f s) (G.width + 18)) (m) : (toKeyed T c).Steps Call.isOra m (fun _ => True) (work G w) := by
  refine ⟨fun _ => spends_of (Cost.any ?_ m) (leaves_true _), fun x s _ _ => spends_of (Cost.any ?_ m) (leaves_true _),
    fun a s _ => Cost.any ?_ m⟩
  · refine (cost_bind (cost_each fun _ => cost_ite (cost_map _ (cost_hon ..)) (cost_pure _)) fun _ => cost_pure _).le ?_
    have := n_le (G := G); simp only [work, Nat.max_zero]; nlinarith
  · refine (cost_via (k := 1) (BoundSessions.Keygen.cost_answer fit x s) fun z => ?_).le (by simp only [work]; omega)
    split_ifs <;> first | exact cost_att z | exact cost_hon _ z
  · exact (cost_via (hn ..) cost_att).le (by simp only [work]; nlinarith)

theorem over_box {τ : Type} (c : Final T) (t : τ) (H : (y : KCall G) → τ → Prog (KCell G) (KAns G) (KReply G y × τ))
    (e : (y : KCall G ⊕ Rest T) → Prog (Rest T ⊕ KCell G) (Two Rest.Ans (KAns G)) (Two (KReply G) Rest.Ans y))
    (ha : ∀ k x, Hop.under Rest.Ans H (.inl (.ask k x)) t = (·, t) <$> e (.inl (.ask k x)))
    (he : ∀ i x, Hop.under Rest.Ans H (.inl (.eval i x trivial)) t = (·, t) <$> e (.inl (.eval i x trivial)))
    (hz : ∀ z, e (.inr z) = call (Sum.inl z)) (A : BoundSessions.Attacker T) :
    (Hop.box (Keyed.Cell.law (BoundSessions.Keygen.SeedUse.law G)) t H fun _ => True).chance ((toKeyed T c).run A) =
      (lazy (laws (fun z : Rest T => z.1.law) (Keyed.Cell.law (BoundSessions.Keygen.SeedUse.law G))) ((played c att hon A).via e) (fun _ => none) true).toReal := by
  have one (y) (h : Hop.under Rest.Ans H y t = (·, t) <$> e y) :
      (call y : Mixed T _).serve (Hop.under Rest.Ans H) t = (·, t) <$> (call y).via e := by
    rw [Rime.Keygen.via_call, ← h]; exact bind_pure (Hop.under Rest.Ans H y t)
  have side (z : Rest T) : Hop.under Rest.Ans H (.inr z) t = (·, t) <$> e (.inr z) := by rw [hz]; rfl
  have a (z : Ora T) : (att z).serve (Hop.under Rest.Ans H) t = (·, t) <$> (att z).via e := by
    rcases z with x | _ | _ | _ <;> (try cases x) <;> first | exact one _ (side _) | exact one _ (ha ..)
  have b (i) (z : Ora T) : (hon i z).serve (Hop.under Rest.Ans H) t = (·, t) <$> (hon i z).via e := by
    rcases z with x | _ | _ | _ <;> (try cases x) <;> first | exact one _ (side _) | exact one _ (he ..)
  let V₀ : Ora T ⊕ Party G × Ora T → Type := Two Ora.Ans fun z => z.2.Ans
  let r : (z : Ora T ⊕ Party G × Ora T) → Mixed T (V₀ z) := fun | .inl z => att z | .inr z => hon z.1 z.2
  have split : played c att hon A = (played (V := V₀) c (fun z => call (Sum.inl z)) (fun i z => call (Sum.inr (i, z))) A).via r := by
    rw [played_via]; simp only [Rime.Keygen.via_call]; rfl
  have still : (played c att hon A).serve (Hop.under Rest.Ans H) t = (·, t) <$> (played c att hon A).via e := by
    rw [split, Rime.Keygen.serve_via, Rime.Keygen.via_via]; exact Rime.Keygen.serve_still (fun | .inl z => a z | .inr z => b z.1 z.2) _
  let L : Layer Unit Nothing Unit Unit (KReply G) Bool :=
    ⟨Unit, Rest T, Rest.Ans, fun z => z.1.law, fun _ => pure ((), ()), fun e => e.elim, fun _ _ => played c att hon A⟩
  refine (comp_on L _ _ _ _ fun _ => pure ()).trans ?_
  rw [chance_on]
  congr 3
  refine (congrArg (· >>= _) still).trans ?_
  rw [bind_map_left]
  exact (congrArg _ (funext fun b => by simp only [decide_true, Bool.and_true]; rfl)).trans (bind_pure _)

theorem late_eq (tl : Tools) (c : Final T) (A : BoundSessions.Attacker T) :
    (Keyed.late (may G) (BoundSessions.Keygen.SeedUse.law G)).chance ((toKeyed T c).run A) = (hidden c).chance A := by
  refine (over_box c _ _ lateRead (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) A).trans ?_
  rw [← spot_law tl, seeded_played, played_via, played_via]
  congr 4
  · funext z; rcases z with x | _ | _ | _ <;> (try cases x) <;> rfl
  · funext i z; rcases z with x | _ | _ | _ <;> (try cases x) <;> rfl
theorem early_eq (tl : Tools) (c : Final T) (hc : ∀ g f s, c f (party g s) = c f s) (A : BoundSessions.Attacker T) :
    (Keyed.early (may G) (BoundSessions.Keygen.SeedUse.law G)).chance ((toKeyed T c).run A) = (plain c).chance A := by
  refine (over_box c _ _ earlyRead (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) A).trans ?_
  rw [← spot_law tl, tl.plays.2, game_played c hc, played_via, played_via,
    ← Moment.fill_all (e := fun i : Party G => (.inr (.root i) : Ora T ⊕ BoundSessions.Keygen.Cell G)) (fun _ _ h => by simpa using h) (fun _ => rfl) (fun _ => rfl)
      roots (fun _ _ => rfl) fun g z h => by rcases z with z | z; rfl; cases z <;> first | rfl | exact (h _ rfl).elim]
  refine congrArg (fun p : PMF Bool => (p true).toReal) (congrArg _ (funext fun g => ?_))
  refine Eq.trans ?_ (tl.tables.1 _ _ _ _ (BoundSessions.Keygen.Below T) Ora.law (laws Ora.law BoundSessions.Keygen.Cell.law) Sum.inl (fun _ v => v) _ Sum.inl_injective
    fun _ => PMF.map_id _)
  refine Eq.trans (congrArg _ (funext fun z => (Option.or_none ..).symm)) ((lazy_known _ _ _ fun _ => none).symm.trans ?_)
  rw [played_via]
  refine congrArg (lazy _ · _) (Eq.trans ?_ (played_via _ c call (fun i => put (g i)) A).symm)
  congr 1
  · funext z; rcases z with x | _ | _ | _ <;> (try cases x) <;> rfl
  · funext i z; rcases z with x | _ | _ | _ <;> (try cases x) <;> rfl
theorem seeds (tl : Tools) (fit : Fit T C' ld w) (c : Final T) (hc : ∀ g f s, c f (party g s) = c f s)
    (hn : ∀ f s, Cost (c f s) (G.width + 18)) {A : BoundSessions.Attacker T} {v : Gains} {N n : ℕ} (hv : v.Bounds Call.isOra A)
    (hN : Sends Call.isOra A N) (le : calls G w N ≤ n) : Hop v n ((plain c).chance A) ((hidden c).chance A) G.n G.n 256 := by
  have : ∀ x, Countable (BoundSessions.Keygen.SeedUse.Ans G x) := fun x => by cases x <;> infer_instance
  have : Nonempty (toKeyed T c).σ := ⟨(⟨0, fun _ => none, none, [], [], [], fun _ => T.empty, []⟩ : State T)⟩
  have o := tl.owns _ _ _ _ _ _ _ _ (toKeyed T c) _ (onBelow (· matches .ask ..)) A N hN
  have own := o.2.2 _ n le (o.1 _ _ (keyed_steps fit c hn _))
  have h := tl.keyed Key (Party G) BoundSessions.Keygen.SeedUse (BoundSessions.Keygen.SeedUse.Ans G) (may G) (BoundSessions.Keygen.SeedUse.law G) G.n ((toKeyed T c).run A)
    (v.under (fun k => max k 1) n) (fun _ => by simp) (by
      convert (tl.passes _ _ _ _ _ _ _ _ (toKeyed T c) _ _ _ (keyed_profile c)).1 ‹_› A v _ own hv using 1
      funext x; cases x <;> rfl)
  have card : (Fintype.card Key : ℝ) = 2 ^ 256 := by simp only [Fintype.card_fun, Fintype.card_fin]; norm_num
  simp only [early_eq tl c hc, late_eq tl, card, Fintype.card_fin, Gains.under, max_self, one_mul, zero_add] at h
  exact h
end Rime.BoundSessions.Whole.Halving
