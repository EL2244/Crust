import Common.Hops.Proof.Eval
import Common.Hops.Proof.ToolsHold
import Common.Tools.Prog
import Moulin.Proof.Engine.TossCount
import Moulin.Proof.Engine.TossEarly
import Moulin.Proof.Engine.TossLate
open Common Common.Hop Shared.Gauss Moulin.Base
noncomputable section
namespace Moulin.Engine.Toss
open Classical Finset Function
open scoped ENNReal
open _root_.Common (Two Tab lazyT avg)
open Shared.Gauss.Tool.Hyb (tab val_sample avg_map avg_bind' avg_const)
variable {G : Setup} {F : Face G} {α τ Q : Type} {R : Q → Type} (K : After F α) (ρ : Rules G)
attribute [local irreducible] crs answer layer ideal

def texting (s : Crs G) : Server F
  | .pick .., z => (·, z) <$> Coin.unif Piece
  | y, z => anew ρ s y z
theorem lazyT_call (p : Point G) (T : Tab fun _ : Point G => Val G) :
    lazyT (fun _ => unif (Val G)) (call p) T = tab (fun _ => unif (Val G)) p T := by
  unfold tab
  cases h : T p with
  | some v => exact lazyT_ask_some _ h
  | none => exact lazyT_ask_none _ h
theorem kern_ask (s : Crs G) (p : Point G) (b : Book G) (w u) (g) : avg (kern 0 (up K) (anew ρ s) (.ask p) ((b, w), u)) g =
    (b.set p).elim (avg (tab (V := fun _ => Val G) (fun _ => unif _) p b.table)
      fun r => g (r.1, ({ b with table := r.2 }, w), u)) fun v => g (v, (b, w), u) := by
  rw [kern, Tool.Hyb.avg_map, anew, lawU_map, Tool.Hyb.avg_map, ← mean_avg, avg_ask]
theorem kern_pick (s : Crs G) (e d f) (z u) (g) : avg (kern 0 (up K) (texting ρ s) (.pick e d f) (z, u)) g =
    avg (unif Piece) fun x => g (x, z, u) := by
  rw [kern, Tool.Hyb.avg_map, texting, lawU_map, Tool.Hyb.avg_map, lawU_unif, Tool.Hyb.avg_map]
abbrev plainG (x : Point G) (z : Unit × Tab fun _ : Point G => Val G) : PMF (Val G × Unit × Tab fun _ : Point G => Val G) :=
  (lazyT (fun _ => unif _) ((·, z.1) <$> call x) z.2).map fun r => (r.1.1, r.1.2, r.2)
theorem serves_oracle : Serves K ρ plainG (fun z => ⟨0, fun _ => none, z.2⟩) (fun p => call (Sum.inl p))
    (fun _ => sample (unif Piece)) (texting ρ) where
  move _ _ _ := rfl
  fix _ _ _ _ _ := rfl
  ask s p t w k T g := by
    refine (val_below ..).trans (Eq.trans ?_ (kern_ask K ρ s p _ w (k, T) g).symm)
    rw [Tool.Hyb.avg_map, lazyT_map, Tool.Hyb.avg_map, lazyT_call]; rfl
  pick s e d f t w k T g := (val_sample ..).trans (kern_pick ..).symm
abbrev Held (G : Setup) := (ℕ × (Point G → Option (Val G))) × Tab fun _ : Point G => Val G
def redraw (new : Bool) : (x : Redraw.Call (Point G) Piece) → ℕ × (Point G → Option (Val G)) →
    Prog (Point G) (fun _ => Val G) (Below G x × ℕ × (Point G → Option (Val G)))
  | .ask x, s => (·, s) <$> (s.2 x).elim (call x) pure
  | .set p, s => if s.1 < 4 * ρ.nb ∧ ∀ x, (p.map fun z => x ∈ z.1) True ≤ .ofReal (1 / 2 ^ 512) then
      .draw p fun z => .draw (unif (Fin z.1.length → Val G)) fun y =>
        .ret (some z, s.1 + 1, if new then Redraw.write s.2 z.1 y else s.2)
    else .ret (none, s)
abbrev boxed (new : Bool) (x : Redraw.Call (Point G) Piece) (z : Held G) : PMF (Below G x × Held G) :=
  (lazyT (fun _ => unif _) (redraw ρ new x z.1) z.2).map fun r => (r.1.1, r.1.2, r.2)
theorem box_ask (new : Bool) (n : Held G → ℕ) (hn : ∀ t T T', n (t, T) = n (t, T')) (s p t w k T g) :
    Hop.val (Tool.Hyb.both (boxed ρ new) K.ν) (fun v z => g (v, (⟨n z.1, z.1.1.2, z.1.2⟩, w), k, z.2)) (boxAsk K p) (t, T) =
      avg (kern 0 (up K) (anew ρ s) (.ask p) ((⟨n t, t.1.2, t.2⟩, w), k, T)) g := by
  refine (val_below _ _ (Redraw.Call.ask p) ..).trans (Eq.trans ?_ (kern_ask K ρ s p _ w (k, T) g).symm)
  rw [Tool.Hyb.avg_map, redraw, lazyT_map, Tool.Hyb.avg_map]
  dsimp only
  rcases t.1.2 p with _ | v
  · simp only [Option.elim_none, lazyT_call, hn t.1 _ t.2]
  · exact avg_pure _ _
theorem box_pick (new : Bool) (f : Piece → Point G) (t : Held G) (T) (g : Piece → Held G × Tab K.V → ℝ≥0∞) :
    Hop.val (Tool.Hyb.both (boxed ρ new) K.ν) g (boxPick K f) (t, T) = avg (unif Piece) fun x =>
      if t.1.1 < 4 * ρ.nb ∧ Thin f then avg (unif (Val G)) fun y =>
        g x (((t.1.1 + 1, if new then update t.1.2 (f x) (some y) else t.1.2), t.2), T) else g x (t, T) := by
  rw [boxPick, Tool.Hyb.val_bind]
  refine (val_below _ _ (Redraw.Call.set (picks f)) ..).trans ?_
  rw [Tool.Hyb.avg_map, redraw]
  by_cases h : t.1.1 < 4 * ρ.nb ∧ Thin f
  · rw [if_pos (by exact h), lazyT_draw, avg_bind', picks, Tool.Hyb.avg_map]
    refine congrArg _ (funext fun x => ?_)
    rw [if_pos h, lazyT_draw, avg_bind']
    refine Eq.trans ?_ ((congrArg (avg · _) (Shared.Circuit.Base.uniform_map_equiv (Equiv.funUnique (Fin 1) (Val G)))).symm.trans (Tool.Hyb.avg_map ..)).symm
    refine congrArg _ (funext fun y => (avg_pure _ _).trans ((Tool.Hyb.val_pure ..).trans ?_))
    cases new
    · rfl
    · exact congrArg (fun S => g x (((_, S), _), _)) (by simp only [if_true, Redraw.write]; congr; exact Subsingleton.elim _ _)
  · rw [if_neg (by exact h), lazyT_ret, avg_pure]
    simp only [if_neg h]
    exact val_sample ..
theorem serves_old : Serves K ρ (boxed ρ false) (fun z => ⟨0, z.1.2, z.2⟩) (boxAsk K) (boxPick K) (texting ρ) where
  move _ _ _ := rfl
  fix _ _ _ _ _ := rfl
  ask s p t w k T g := box_ask K ρ false (fun _ => 0) (fun _ _ _ => rfl) s p t w k T g
  pick s e d f t w k T g := by
    rw [box_pick, kern_pick]
    simp only [Bool.false_eq_true, if_false, Tool.Hyb.avg_const, ite_self]
theorem serves_new : Serves K ρ (boxed ρ true) (fun z => ⟨z.1.1, z.1.2, z.2⟩) (boxAsk K) (boxPick K) fun s => anew ρ s where
  move _ _ _ := rfl
  fix _ _ _ _ _ := rfl
  ask s p t w k T g := box_ask K ρ true (·.1.1) (fun _ _ _ => rfl) s p t w k T g
  pick s e d f t w k T g := by
    rw [box_pick, kern, Tool.Hyb.avg_map, anew, ← mean_avg (lawU ..)]
    by_cases h : t.1.1 < 4 * ρ.nb ∧ Thin f
    · simp only [if_pos h, lawU_bind, lawU_map, lawU_unif, Base.mean_bind, Base.mean_map, if_true]; rfl
    · simp only [if_neg h, lawU_map, lawU_unif, Base.mean_map]; rfl
variable (κ : Reader G) (A : F.I × Crs G → Prog (Act F) Act.Reply α)
def caller : Caller (Below G) := (K.over κ ρ (boxAsk K) (boxPick K)).run A
abbrev game (new : Bool) := Redraw.game (X := Point G) (S := Piece) (Val G) new (4 * ρ.nb) (1 / 2 ^ 512)
theorem box_chance (new : Bool) : ENNReal.ofReal ((game ρ new).chance (caller K ρ κ A)) =
    Hop.val (boxed ρ new) (fun b _ => indB b) (caller K ρ κ A ()) ((0, fun _ => none), fun _ => none) := by
  have e : game ρ new = Hop.box (fun _ => unif _) (0, fun _ => none) (redraw ρ new) fun _ => True := by
    unfold game Redraw.game
    congr 1
    funext x s
    cases x
    · rfl
    · simp only [redraw]; congr
  rw [e, box_eq]
theorem chance_nonneg {I Q α : Type} {R : Q → Type} (Γ : Game I R α) (B) : 0 ≤ Γ.chance B := ENNReal.toReal_nonneg
theorem whole_eq : K.whole κ ρ A = (game ρ false).chance (caller K ρ κ A) := by
  unfold After.whole
  refine (ENNReal.ofReal_eq_ofReal_iff (chance_nonneg _ _) (chance_nonneg _ _)).1 ?_
  rw [box_chance, caller, over_eq κ (serves_old K ρ), oracle, box_eq, over_eq κ (serves_oracle K ρ)]
theorem new_le (hG : G.Ok) (hρ : ρ.Ok) (hK : K.IdealRules ρ.lay) :
    (game ρ true).chance (caller K ρ κ A) ≤ (K.real ρ).chance ((plain κ).run A) + 16 * ρ.nb ^ 2 / 2 ^ 512 := by
  obtain ⟨base, coins, takes, L, hl⟩ := hK
  refine (ENNReal.ofReal_le_ofReal_iff (add_nonneg (chance_nonneg _ _) (by positivity))).1 ?_
  have e : ENNReal.ofReal (16 * ρ.nb ^ 2 / 2 ^ 512) = 16 * ρ.nb ^ 2 / 2 ^ 512 := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  rw [ENNReal.ofReal_add (chance_nonneg _ _) (by positivity), e, box_chance, caller, over_eq κ (serves_new K ρ), real_eq, start, start,
    ← Tool.Hyb.avg_const (distM 0 crs) (_ / _), ← Tool.Hyb.avg_add]
  refine avg_le_avg fun s _ => ?_
  rw [← Tool.Hyb.avg_const (lazyT K.ν K.init fun _ => none) (_ / _), ← Tool.Hyb.avg_add]
  refine avg_le_avg fun y hy => ?_
  refine (late G F α κ 0 ρ s (up K) (pay K) _ _ hG hρ fun _ _ => PMF.coe_le_one _ _).trans (add_le_add ?_ le_rfl)
  simp only [← middle_eq]
  refine early G F α 0 ρ s (up K) _ _ _ _ _ _ _ hG hρ L (fun a u c => by simp only [pay, hl]) (L.init (y.1.1, y.1.2, y.2) ?_)
  rw [show distM 0 K.upper.init = _ from Bridge.lawM_ofLaw _ _]
  exact (PMF.mem_support_map_iff _ _ _).2 ⟨y, hy, rfl⟩
theorem coined : Coined := fun G F α κ K ρ o A v M hG hρ hK hP hv hM => by
  have ne : Nonempty (K.over κ ρ (boxAsk K) (boxPick K)).σ :=
    ⟨((distM 0 crs).support_nonempty.some, [], .empty, (lazyT K.ν K.init fun _ => none).support_nonempty.some.1.2)⟩
  have own := (tools.owns _ _ _ _ _ _ _ _ _ _ _ A M hM).1 _ _ (over_steps (κ := κ) K ρ o)
  have h := tools.redraws _ _ (Val G) (caller K ρ κ A) (v.under (max · 1) (1 * (M + 2))) (4 * ρ.nb) (1 / 2 ^ 512) false
    (by positivity) (by
      convert (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ (over_profile K ρ hP)).1 ne A v _ own hv using 2 with x
      · cases x <;> rfl
      · rfl)
  rw [whole_eq]
  simp only [Gains.under, max_self, one_mul, zero_add] at h
  exact h.trans (add_le_add (Real.sqrt_le_sqrt ((add_le_add (new_le K ρ κ A hG hρ hK) le_rfl).trans_eq (by ring))) le_rfl)
end Moulin.Engine.Toss
