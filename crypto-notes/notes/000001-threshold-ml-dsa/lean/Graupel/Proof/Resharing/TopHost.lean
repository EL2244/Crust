import Graupel.Proof.Resharing.BookStep
import Graupel.Proof.Resharing.KeyVault
import Graupel.Proof.Resharing.SigBridge
import Graupel.Proof.Resharing.TopRel
open Common.Hop Graupel.Proof
/-! # Graupel across resharing: the hosts of both games, for the code of one machine -/
noncomputable section
namespace Graupel.Reshare.Mirror
open Classical Finset Function Common Common.Threshold
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (beside avg_under host_on val_call)
open Graupel.Proof.Whole (code number under)
open Graupel.Reshare.Out (hashed drawn Hid)
open Graupel.Reshare.Runs
open Graupel.Mirror (Outside Under)
open scoped ENNReal
open Common (via_call via_sample via_ite)
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)} {α β : Type}

section
variable {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (ρ : (z : Z) → Prog Z' V' (V z))
theorem hidden_via {CT : Type} (n : ℕ) (read : (c : Spot L CT) → Prog Z V c.Ans) (a o x) :
    (hidden n read a o x).via ρ = hidden n (fun c => (read c).via ρ) a o x := by
  unfold hidden; split_ifs <;> first | rfl | exact via_sample ..
theorem means_via (k : Lasting L kem) (use) : Keys.Means.via (means (V := V) k use) ρ = means k fun n o x => (use n o x).via ρ := by
  simp only [Keys.Means.via, means, Hop.via_map, via_sample, Hop.via_pure]
end
variable (F C) in
/-- How the layer answers the calls of the public work of machine i. -/
def answering (k : Setting L kem) (i : Seat L) : (y : Ask E L kem.CT ⊕ Below E C) → Vault L kem.CT →
    Lower E L kem C (Two Ask.Ans Wide.Call.Reply y × Vault L kem.CT)
  | .inl (.oracle z), v => (·, v) <$> relay C z
  | .inl (.hash x), v => pure (F.hash x, v)
  | .inl (.key x), v => vault F C 6 true (means k.1 fun n o x => if (x matches .base _) ∧ k.2.Holds i then
      call (Sum.inr (Sum.inr (.inr o, x))) else steered k.2 i (fun c => call (Sum.inr (Sum.inr c))) n o x) (i, x) v
  | .inr y, v => (·, v) <$> call (Sum.inl y)
theorem fixed_calls {Z : Type} {V : Z → Type} {γ : Type} (t : (z : Oracles ⊕ Z) → Two Oracles.Ans V z) (p : Prog Z V γ) :
    fixed t (p.via fun c => call (Sum.inr c)) = fixed (fun c => t (.inr c)) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => exact ih _
namespace Tables
variable (g : Tables F C) (κ : Up.Keys engine) (k : Setting L kem) (s : Seat L)
/-- A call of the key stores in the game with cells of their own. -/
theorem sorting_key (x) (v : Vault L kem.CT) : fixed (g.cells κ) (Runs.sorting F C k.2 (s, x) (k.1, v)) =
    (g.leftKey κ k s x v).map fun y => (y.1, k.1, y.2) := by
  refine (fixed_map ..).trans (congrArg (PMF.map _) ?_)
  have e : vault F C 6 true (means k.1 (steered k.2 s Out.spot)) (s, x) v = (vault F C 6 true (means (V := Spot.Ans) k.1
      (steered k.2 s call)) (s, x) v).via fun c => call (Sum.inr c) := by
    rw [Keys.vault_via, means_via]
    unfold steered
    simp only [hidden_via, via_call]
    rfl
  rw [e, fixed_calls]
  rfl
/-- The code of machine s served in the game with cells of its own, as the host leftAsk. -/
theorem ask_val (p : Steps E L kem.CT α) (Φ) : ∀ l v, Hop.val (fun x t => fixed (g.cells κ) (Out.served F Out.cell
    (Runs.sorting F C k.2) s x t)) Φ p (l, k.1, v) = Hop.val (g.leftAsk κ k s) (fun a u => Φ a (u.1, k.1, u.2)) p (l, v) := by
  induction p with
  | ret a => intro l v; rw [val_ret, val_ret]
  | draw q f ih => intro l v; rw [val_draw, val_draw]; exact congrArg _ (funext fun y => ih y l v)
  | ask x f ih =>
    intro l v
    rw [val_ask, val_ask]
    rcases x with z | x | x
    · exact (avg_pure ..).trans ((ih _ l v).trans (avg_pure (_, l, v) fun r => Hop.val _ _ (f r.1) r.2).symm)
    · exact (avg_pure ..).trans ((ih _ _ v).trans (avg_pure (_, hashed l x, v) fun r => Hop.val _ _ (f r.1) r.2).symm)
    · refine ((congrArg (avg · _) ((fixed_map ..).trans (congrArg (PMF.map _) (g.sorting_key κ k s x v)))).trans
        ((Hyb.avg_map ..).trans (Hyb.avg_map ..))).trans (Eq.trans ?_ (Hyb.avg_map ..).symm)
      exact congrArg _ (funext fun y => ih _ _ _)
variable (moment : Moment)
/-- A step in the game with cells of their own. -/
theorem left_step (a : Players F) (v : Vault L kem.CT) (r x) (Φ) :
    avg ((g.leftGame moment κ).host (.step s r x) (a, (k.1, v), k.2)) Φ = if Allowed F a.log s r x then
    Hop.val (g.leftAsk κ k s) (fun y u => Φ (some (y.1, notes a.log.pub.1.pk y.1), Out.after F a s r x y u.1, (k.1, u.2),
      k.2.after C (a.core s) r x y)) ((a.core s).step r x) (a.trace, v) else Φ (none, a, (k.1, v), k.2) := by
  refine (congrArg (avg · _) (host_on ..)).trans ?_
  split_ifs with ok
  · refine (congrArg (fun p => avg (fixed (g.cells κ) p) Φ) (if_pos ok)).trans ?_
    refine (congrArg (avg · _) (fixed_map ..)).trans ((Hyb.avg_map ..).trans ((Graupel.Out.avg_serve ..).trans ?_))
    exact g.ask_val κ k s _ _ _ _
  · exact (congrArg (fun p => avg (fixed (g.cells κ) p) Φ) (if_neg ok)).trans (avg_pure ..)
theorem left_oracle (z) (w) (Φ) : avg ((g.leftGame moment κ).host (.oracle z) w) Φ = Φ (g.cells κ (.inl z), w) := by
  exact (congrArg (avg · _) (host_on ..)).trans (avg_pure ..)
theorem left_corrupt (i) (w) (Φ) : avg ((g.leftGame moment κ).host (.corrupt i) w) Φ = Φ (none, w) := by
  exact (congrArg (avg · _) (host_on ..)).trans (avg_pure ..)
theorem answer_key (x v) (Y) (t) : Hop.val (g.rightHost κ) Y (answering F C k s (.inl (.key x)) v) t =
    avg (g.rightKey k s x v) fun y => Y y t := by
  have e : answering F C k s (.inl (.key x)) v = (vault F C 6 true (means (V := Spot.Ans) k.1 fun n o x =>
      if (x matches .base _) ∧ k.2.Holds s then call (.inr o, x) else steered k.2 s call n o x) (s, x) v).via
      fun c => call (R := Two Wide.Call.Reply Side.Ans) (Sum.inr (Sum.inr c)) := by
    rw [Keys.vault_via, means_via]
    unfold steered
    simp only [via_ite, hidden_via, via_call]
    rfl
  rw [e]
  exact Graupel.Mirror.law_fixed (H := g.rightHost κ) (r := fun c => call (R := Two Wide.Call.Reply Side.Ans) (Sum.inr (Sum.inr c)))
    (g := fun c => g.side (.inr c)) (fun _ _ => PMF.pure_bind ..) ..
theorem right_val (p : Mixed (E := E) L kem C α) (Y) : ∀ v t, Hop.val (g.rightHost κ) Y (p.serve (answering F C k s) v) t =
    Hop.val (g.rightAsk κ k s) (fun a u => Y (a, u.1) u.2) p (v, t) := by
  induction p with
  | ret a => intro v t; rw [val_ret]; exact val_pure ..
  | draw q f ih => intro v t; rw [val_draw]; exact (val_draw ..).trans (congrArg _ (funext fun y => ih y v t))
  | ask x f ih =>
    intro v t
    rw [val_ask]
    rcases x with (z | x | x) | y
    · exact (val_bind ..).trans ((val_map ..).trans ((g.val_relay κ κ ..).trans
        ((ih _ v t).trans (avg_pure (_, v, t) fun r => Hop.val _ _ (f r.1) r.2).symm)))
    · exact (val_bind ..).trans ((val_pure ..).trans ((ih _ v t).trans (avg_pure (_, v, t) fun r => Hop.val _ _ (f r.1) r.2).symm))
    · refine Eq.trans ?_ (Hyb.avg_map ..).symm
      exact (val_bind ..).trans ((g.answer_key ..).trans (congrArg _ (funext fun y => ih _ _ _)))
    · refine Eq.trans ?_ (Hyb.avg_map ..).symm
      exact (val_bind ..).trans ((val_map ..).trans ((val_call (g.rightHost κ) (Sum.inl y) ..).trans
        (congrArg _ (funext fun y => ih _ _ _))))

/-! ## All paths, and lost states -/
theorem ask_grown (x u) : ∀ r ∈ (g.leftAsk κ k s x u).support, Grown u.1 r.2.1 := by
  intro r m
  rcases x with z | x | x
  · rw [(PMF.mem_support_pure_iff ..).1 m]; exact .refl _
  · rw [(PMF.mem_support_pure_iff ..).1 m]
    cases x
    exacts [⟨List.subset_cons_self .., List.suffix_refl _⟩, ⟨List.Subset.refl _, List.suffix_cons ..⟩]
  · obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    rcases x with _ | ⟨_, _, _ | _ | _, _⟩ | _ | _ | _ | _ | _ | _ <;>
      first | exact .refl _ | exact ⟨List.Subset.refl _, List.suffix_cons ..⟩
theorem val_dead {X : α → Trace E L × Vault L kem.CT → ℝ≥0∞} (lost : ∀ x l' v', ¬ Both F l' → X x (l', v') = 0)
    (p : Steps E L kem.CT α) (u) (dead : ¬ Both F u.1) : Hop.val (g.leftAsk κ k s) X p u = 0 :=
  Up.val_lost (fun u => ¬ Both F u.1) (fun x u d r m b => d ((g.ask_grown κ k s x u r m).both b))
    (fun a u d => lost a u.1 u.2 d) p u dead
/-- What holds on all paths may be assumed of the end. -/
theorem val_paths (hs : s ∉ C) (p : Steps E L kem.CT α) {P : α → Now E L kem.CT → Prop} (X) : ∀ l v, Hid C v →
    Paths F C s p ⟨l, v, []⟩ P → Hop.val (g.leftAsk κ k s) X p (l, v) ≤
      Hop.val (g.leftAsk κ k s) (fun a u => if P a ⟨u.1, u.2, []⟩ then X a u else 0) p (l, v) := by
  induction p with
  | ret a => intro l v _ h; rw [val_ret, val_ret, if_pos (show P a ⟨l, v, []⟩ from h)]
  | draw q f ih => intro l v hid h; rw [val_draw, val_draw]; exact avg_le_avg fun b m => ih b l v hid (h b m)
  | ask x f ih =>
    intro l v hid h
    rw [val_ask, val_ask]
    refine avg_le_avg fun r m => ?_
    rcases x with z | x | x
    · rw [(PMF.mem_support_pure_iff ..).1 m]; exact ih _ l v hid (h _ _ rfl)
    · rw [(PMF.mem_support_pure_iff ..).1 m]; exact ih _ _ v hid (h _ _ ⟨rfl, rfl⟩)
    · obtain ⟨y, my, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
      have a := Graupel.Out.leaves_fixed (fun c => g.cells κ (.inr c))
        (Out.hid_vault (level := 6) F (by decide) true (means (V := Spot.Ans) k.1 (steered k.2 s call)) (s, x) hid) y my
      have b := Graupel.Out.leaves_fixed (fun c => g.cells κ (.inr c))
        (acts_vault (F := F) (means (V := Spot.Ans) k.1 (steered k.2 s call)) hs hid x) y my
      exact ih _ _ _ a (h _ _ ⟨rfl, b, nofun⟩)
end Tables
end Graupel.Reshare.Mirror
