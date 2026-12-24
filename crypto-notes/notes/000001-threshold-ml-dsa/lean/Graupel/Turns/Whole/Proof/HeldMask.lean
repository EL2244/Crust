import Graupel.Proof.TwoUpHeldMask
import Graupel.Turns.Whole.Proof.HeldCopy
/-! The copied records on a sharing of 0, for sums with tokens. -/
open Common.Hop Graupel.Proof.Commit
namespace Graupel.Proof.Two.Up.Tokens.Held
export Graupel.Proof.Two.Up.Held (covered thin shifting K₃ val_shift yields_shifted)
end Graupel.Proof.Two.Up.Tokens.Held
noncomputable section
namespace Graupel.Proof.Two.Up.Tokens.Held
open Classical Finset Function Common
open Graupel.Proof.Games
open Common.Hop (val)
open Common (Game Layer Nothing)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Sign (Top Caps Yields)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Offsets (Rid Cell)
open scoped ENNReal
variable {α β δ : Type} {E : Engine} {S : Setup E} (R : Rosters S) (C : Caps) (H : ℕ) (g : (z : Sign.Top) → z.Ans E) (κ : Keys E)
  (h : Offsets.Cell 128 → S.Share × Values) (look : Look S α β) (v : Ends E β)

def masked := (shifting R h (S.whole κ)).under (copied R C H g κ look v) fun e => e.elim
def K₄ : (y : Call S ⊕ Offsets.Cell 128) → Keys E × State S (Vec 5 Fq) →
    PMF (Two Call.Reply (fun _ => S.Share × Values) y × Keys E × State S (Vec 5 Fq)) := beside h ((held R C H v).fix g).host
def relayedAt := ((held R C H v).fix g).under (toHeldWith R look) h
theorem val_held (x) (fin) (s : State S (Vec 5 Fq)) : Hop.val (K₄ R C H g h v) fin (asked x) (κ, s) =
    avg (fixed g (serve R C H κ.table (holding R (modq κ.k.s.1) (S.whole κ) call fun c => sample c.dist)
      (fun T ρ => ((R.weights T ρ).at (S.whole κ) + ·) <$> sample blind) x s)) fun r => fin r.1 (κ, r.2) :=
  (val_call (K₄ R C H g h v) (Sum.inl x) ..).trans ((congrArg (avg · _) ((host_on ..).trans (fixed_map ..))).trans (Hyb.avg_map ..))
theorem val_list (ρ) (fin) (s : State S (Vec 5 Fq)) : Hop.val (K₄ R C H g h v) fin ((·.getD 0) <$> asked (.list ρ)) (κ, s) =
    if Ranged ρ ∧ s.lists < H then avg (covered (S.whole κ) (R.weights (added κ.table s.e) ρ)) fun z =>
      fin z (κ, { s with lists := s.lists + 1, fixed := true }) else fin 0 (κ, s) := by
  refine (val_map ..).trans ((val_held R C H g κ h v (.list ρ) _ s).trans ?_)
  rw [serve]; split_ifs
  · rw [fixed_map, fixed_map, PadGame.fix_sample']; exact Hyb.avg_map ..
  · exact avg_pure ..
theorem val_bare (q d fin t) : Hop.val (K₄ R C H g h v) fin (bare R q d) t = avg (ans R h (thin R) q d) (fin · t) := by
  have := (Offsets.keeps_via fun c : Offsets.Cell 128 => (call (Sum.inr c) : Under S _)).answer R.targets .nothing call
    (fun ρ j => sample (thin R ρ j)) q d
  simp only [Sign.Table.via_call, Sign.Table.via_sample] at this
  rw [bare, ← this, ← fixed_answer R h _ h call fun _ => rfl]
  exact val_route (fun _ _ => law_side ..) ..
structure Tied (c : Copy S) (y : Rid 128 → Option Values) (d : Disks S) (s : State S (Vec 5 Fq)) : Prop where
  (like : Like R (S.whole κ) c.s s) (zero : c.s.fixed = false → c.s.e = 0) (seen : ∀ k, c.seen k = (y k).isSome)
  (who : Knows c.who d) (mine : c.mine = fun r n i => (d.disk r n i).map (· + R.targets.ell r i • S.whole κ))
theorem masked_fin (a) (c : Copy S) (t) : (masked R C H g κ h look v).fin a (c, t) = fixed g (verdict R H κ look v a c.s c.mine) true :=
  (val_plugged ..).trans ((congrArg _ (funext fun _ => val_pure ..)).trans (avg_true _))
theorem masked_host (x) (c : Copy S) (t F) : avg ((masked R C H g κ h look v).host x (c, t)) F =
    Hop.val (K₃ R h (S.whole κ)) (fun r t => F (r.1, r.2, t)) (copying R C g κ x c) t := avg_under ..
theorem listed_lists (c : Copy S) (p y) : c.s.lists ≤ (c.listed p y).s.lists := by cases y; exacts [le_rfl, Nat.le_add_right ..]
theorem copying_lists (x) (c : Copy S) : Leaves (fun r => c.s.lists ≤ r.2.s.lists) (copying R C g κ x c) := by
  rcases x with e | ⟨x, r, name⟩ | q | ⟨p, ρ⟩ | ⟨r, i, n⟩ <;> rw [copying]
  · show _ ≤ (c.s.add R e).2.lists; unfold State.add; split_ifs <;> rfl
  · rcases guarded_cases (R := R) c.disks r name x with ⟨y, rfl, n⟩ | ⟨-, u⟩
    · rw [guarded, if_neg n]; exact le_rfl
    · rw [u, State.sum, Hop.via_map, Functor.map_map]; exact Commit.leaves_map _ fun _ => le_rfl
  · split_ifs; · exact le_rfl
    refine Commit.leaves_bind (Commit.leaves_true _) fun y _ => ?_
    cases q <;> try exact le_rfl
    cases y; · exact le_rfl
    show Leaves _ (_ <$> _ <$> step _)
    rw [Functor.map_map]; exact Commit.leaves_map _ fun _ => le_rfl
  · split_ifs; exacts [Commit.leaves_map _ (listed_lists c p), le_rfl]
  · exact Commit.leaves_map _ fun _ => le_rfl
end Graupel.Proof.Two.Up.Tokens.Held
