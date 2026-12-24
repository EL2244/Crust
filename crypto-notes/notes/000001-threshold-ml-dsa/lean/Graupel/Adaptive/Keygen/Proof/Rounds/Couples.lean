import Graupel.Adaptive.Keygen.Proof.Rounds.All
import Graupel.Adaptive.Keygen.Proof.Net.Splits
/-! # All rounds on real messages: on ideal tosses, the game for h is the static game -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Rounds
open Classical Finset Function Common Common.Threshold
open Common.Channels (win)
open Moulin.Engine (Crs draws)
open Moulin.Engine.End (stringP lawM_string)
open Graupel.Keygen.Whole.Start (merge merge_none)
open Graupel.Keygen.Program (rules)
open Net (Seat Base Far string rivals mean_draws)
open scoped ENNReal
set_option exponentiation.threshold 512
variable {T N : ℕ} {J : Joint N} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {c : Count} {n : ℕ} {h : Seat N} {s : Crs (Far N h)}

variable (loads c n s) in
/-- The same parties have fallen, h is not among them, and the fronts and the hosts below are related. -/
def Matched (u : (Front J × Finset Party) × Left T J F h) (u' : (Front J × Finset Party) × Right T J loads F c h) : Prop :=
  u'.1.2 = u.1.2 ∧ h.party ∉ u.1.2 ∧ Held loads c n s u.1.1 u'.1.1 u.2 u'.2
/-- A fall of h is refused on both sides. -/
theorem fall_own {W b z} : Both loads c n (Link loads c n s W b z) (fun a a' x x' => (a = none ∧ a' = none) ∧ Link loads c n s W b z x x')
    ((own T J F (string s)).later (.fall h.party)) ((far T J loads F c h (string s)).later (.fall h.party)) := by
  rintro _ _ ⟨v, t, g, rfl, rfl⟩
  have e : (host T J loads F c h).answer (.fall h.party) v = pure (none, v) := if_pos rfl
  refine Eq.mpr (congrArg₂ (Coupled _ 1 0) ((lawWith_call ..).trans ((congrArg (PMF.map _) (law_cells ..)).trans (PMF.map_comp ..)))
    ((lawWith_map ..).trans ((congrArg (PMF.map _) ((law_static ..).trans
      ((congrArg (PMF.map _) (remote_base ..)).trans (PMF.map_comp ..)))).trans (PMF.map_comp ..)))) ?_
  rw [e]
  exact Keygen.Whole.Mirror.map_same _ fun r m => by rw [mem_lawWith_pure.1 m]; exact ⟨⟨rfl, rfl⟩, _, _, _, rfl, rfl⟩
/-- The fallen parties after a move. -/
def fell : (x : Move T J F) → x.Ans T J F → Finset Party → Finset Party
  | .late (.fall i), some _, C => insert i C | _, _, C => C
theorem tracked_eq {Q : Type} {R : Q → Type} (P : Parts T J F R) (x u) :
    tracked n P x u = (fun r => (r.1, r.2, fell x r.1 u.2)) <$> moves n P u.2 x u.1 := by
  refine congrArg (· <$> _) (funext fun r => ?_)
  rcases x with (_ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ | _ <;> try rfl
  obtain ⟨_ | _, _⟩ := r <;> rfl
theorem matched_step (hN : N ≤ 128) (x : Move T J F) (u u') (e : Matched loads c n s u u') :
    Coupled (fun r r' => False ∨ r.1 = r'.1 ∧ Matched loads c n s r.2 r'.2) 1 0
      (under (lower T J loads F c h) (tracked n (own T J F (string s))) x u)
      (under (upper T J loads F c n h) (tracked n (far T J loads F c h (string s))) x u') := by
  obtain ⟨⟨u, C⟩, y⟩ := u
  obtain ⟨⟨u', _⟩, y'⟩ := u'
  obtain ⟨rfl, safe, τ, W, ps, b, z, e, new, link⟩ := e
  refine Coupled.map ?_
  simp only [tracked_eq, lawWith_map]
  refine Coupled.map ?_
  by_cases q : x = .late (.fall h.party)
  · subst q
    simp only [moves, lawWith_map]
    refine Coupled.map ((fall_own _ _ link).mono ?_ le_rfl le_rfl)
    rintro ⟨_, _⟩ ⟨_, _⟩ ⟨⟨rfl, rfl⟩, k⟩
    exact .inr ⟨rfl, rfl, safe, _, _, _, _, _, e, new, k⟩
  refine (moves_both hN e new Net.transports safe x _ _ link).mono ?_ le_rfl le_rfl
  rintro ⟨⟨a, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ ⟨rfl, k⟩
  refine .inr ⟨rfl, rfl, ?_, k⟩
  dsimp only [fell]
  split
  · exact fun m => (mem_insert.1 m).elim (fun f => q (f ▸ rfl)) safe
  · exact safe
variable (A : Adversary T J F)
theorem near_mean : win (Keygen.Links.both (ground J) (tossed J h false)) (near T J loads F c n h A) (fun _ => none, .init _) =
    mean (stringP (Base N)) fun s => mean (lawWith (under (lower T J loads F c h) (tracked n (own T J F s))) (A s)
      ((.start J, ∅), first T J F, fun _ => none, .init _)) fun r => win (Keygen.Links.both (ground J) (tossed J h false))
        (cells J ((host T J loads F c h).last r.1 r.2.2.1)) r.2.2.2 := by
  refine (mean_draws ..).trans ?_
  rw [lawM_string]
  refine congrArg _ (funext fun s => ?_)
  simp only [mean_lawWith_seq, mean_lawWith_serve]
  rfl
attribute [local irreducible] Moulin.Engine.crs in
theorem chance_mean : .ofReal (((afterwards T J loads F c h).real (rules N N (rivals N h) 0 n)).chance (cell T J loads F c n h A)) =
    mean (stringP (Far N h)) fun s => mean (lawWith (under (upper T J loads F c n h) (tracked n (far T J loads F c h (string s)))) (A (string s))
      ((.start J, ∅), .init _, fun _ => none, state loads c n s ⟨[], [], [], []⟩ false (first T J F) fun _ => none)) fun r =>
        win (ro (Wire.Cell.law J.late)) ((host T J loads F c h).last r.1 r.2.2.2.2.1.2.2.1.2) r.2.2.2.2.2 := by
  have e : ((afterwards T J loads F c h).real (rules N N (rivals N h) 0 n)).play (cell T J loads F c n h A) =
      (draws Moulin.Engine.crs >>= fun s => (cell T J loads F c n h A ((), s)).serve
        (stat T J loads F c n h) (state loads c n s ⟨[], [], [], []⟩ false (first T J F) fun _ => none).1 >>= fun r =>
          (decide ·) <$> (host T J loads F c h).last r.1 r.2.2.2.1.2 : Wire.Code J.late Bool) := by
    simp only [Game.play, Moulin.Engine.After.real, Moulin.Engine.After.under, Hop.raise_lower, Hop.play]
    refine (LawfulMonad.bind_assoc ..).trans (congrArg (draws Moulin.Engine.crs >>= ·) (funext fun s => ?_))
    exact congrArg ((cell T J loads F c n h A ((), s)).serve (stat T J loads F c n h)
      (state loads c n s ⟨[], [], [], []⟩ false (first T J F) fun _ => none).1 >>= ·) (funext fun r => (Functor.map_map (fun x : Prop => decide x) _
        ((host T J loads F c h).last r.1 r.2.2.2.1.2 : Wire.Code J.late Prop)).trans (congrArg (· <$> _) (funext fun x => by simp)))
  rw [Hop.chance_eq, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), lazy_eq_lawWith, ← mean_ind_eq, mean_map, e]
  refine (mean_draws (ro (Wire.Cell.law J.late)) ..).trans ?_
  rw [lawM_string]
  refine congrArg _ (funext fun s => (mean_lawWith_seq ..).trans ((mean_lawWith_serve ..).trans ?_))
  simp only [cell, aside, mean_lawWith_map, mean_lawWith_serve]
  refine congrArg _ (funext fun r => (mean_lawWith_map ..).trans (congrArg _ (funext fun y => ?_)))
  simp
theorem couples : Couples := fun T N J loads E F c n A h _ hN => by
  rw [near_mean, chance_mean, ← Net.string_law (rivals N h) ∅, mean_map]
  refine mean_mono _ fun s _ => ?_
  have run := Keygen.Whole.Mirror.run (Lost := fun _ => False) (fun _ _ => False.elim) (matched_step (loads := loads) (c := c) (n := n) (s := s) hN)
    (A (string s)) (s := ((.start J, ∅), first T J F, fun _ => none, .init _))
    (t := ((.start J, ∅), .init _, fun _ => none, state loads c n s ⟨[], [], [], []⟩ false (first T J F) fun _ => none))
    ⟨rfl, notMem_empty _, fun _ => none, ⟨[], [], [], []⟩, [], false, .init _, ⟨rfl, rfl, ⟨rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, nofun, nofun, nofun,
      nofun, fun _ q => absurd rfl q, fun _ => rfl, fun _ _ => rfl, nofun⟩, nofun, ⟨nofun, fun _ q => absurd rfl q, nofun, nofun, nofun, nofun⟩, rfl⟩,
      fun _ => rfl, _, _, _, by rw [merge_none], rfl⟩
  refine (run _ _ (fun _ => mean_le_one _ fun _ => ind_le_one _) ?_).trans_eq ((add_zero _).trans (one_mul _))
  rintro ⟨f, u, y⟩ ⟨_, u', y'⟩ (⟨⟨⟩⟩ | ⟨rfl, -, -, τ, W, ps, b, z, -, -, v, t, g, rfl, rfl⟩)
  exact ((congrArg (mean · _) (law_cells ..)).trans (mean_map ..)).le
end Graupel.Adaptive.Keygen.Rounds
