import Common.Hops.Proof.Table
import Rime.Estimates.Proof.ShownDrawRoute
import Rime.Estimates.Repair.Proof.ShownDrawStep
import Rime.Proof.Tools.PrimLaw
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Shown.Late
open Rime.Estimates.Shown Rime.Estimates.Shown.Late
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Tool
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {α : Type}
export Rime.Estimates.Shown.Late (Cell Both law)
def spot : Dealt.Ora (Up ρ W) → Ora ρ W ⊕ (_ : Dig) × Cell ρ
  | .s x => .inl (tagged (M := fun _ => Ora ρ W) .inl (fun x => .inr (.s x)) x)
  | .f y => .inl (.inr (.f y))
  | .own i (.dither l) => .inr ⟨l, none, i⟩
  | .own i u => .inl (.inr (.own i u))
  | .pair i j (.dither l) => .inr ⟨l, some i, j⟩
  | .pair i j u => .inl (.inr (.pair i j u))
def read (z : Dealt.Ora (Up ρ W)) : Two (Ans ρ W) (fun _ : (_ : Dig) × Cell ρ => Strings) (spot z) → z.Ans := by
  rcases z with x | y | ⟨i, u⟩ | ⟨i, j, u⟩
  · cases x <;> exact id
  · exact id
  · cases u <;> exact id
  · cases u <;> exact id
def unspot : Ora ρ W ⊕ (_ : Dig) × Cell ρ → Dealt.Ora (Up ρ W)
  | .inl (.inl sid) => .s (.estimate sid)
  | .inl (.inr (.s x)) => .s <| match x with
    | .handle r => .handle r | .token gid i u salt => .token gid i u salt | .nonce tau k => .nonce tau k
    | .coin tau X k => .coin tau X k | .mask X k => .mask X k | .commit gid i sd => .commit gid i sd
    | .session gid mu S cms sealed => .session gid mu S cms sealed | .challenges ct cts => .challenges ct cts
  | .inl (.inr (.f y)) => .f y
  | .inl (.inr (.own i u)) => .own i u
  | .inl (.inr (.pair i j u)) => .pair i j u
  | .inr ⟨l, none, i⟩ => .own i (.dither l)
  | .inr ⟨l, some i, j⟩ => .pair i j (.dither l)
theorem spot_injective : Injective (spot (ρ := ρ) (W := W)) := LeftInverse.injective (g := unspot) fun z => by
  rcases z with x | y | ⟨i, u⟩ | ⟨i, j, u⟩
  · cases x <;> rfl
  · rfl
  · cases u <;> rfl
  · cases u <;> rfl
def wide (z : Dealt.Ora (Up ρ W)) : Prog (Ora ρ W ⊕ Dig) (Both ρ W) z.Ans :=
  (read z <$> call (spot z)).via (curried (W := fun _ => Cell ρ) (U := fun _ _ => Strings))
theorem lazy_wide (p : Prog (Dealt.Ora (Up ρ W)) Dealt.Ora.Ans α) :
    lazy (laws law fun _ => unif (Draw ρ)) (p.via wide) (fun _ => none) = lazy Dealt.Ora.law p fun _ => none := by
  have a := Moment.tables.1 _ _ _ _ _ Dealt.Ora.law (laws law fun _ : (_ : Dig) × Cell ρ => unif Strings) spot read p
    spot_injective fun z => by
      rcases z with x | y | ⟨i, u⟩ | ⟨i, j, u⟩
      · cases x <;> exact PMF.map_id _
      · exact PMF.map_id _
      · cases u <;> exact PMF.map_id _
      · cases u <;> exact PMF.map_id _
  have b := Moment.tables.2.1 _ Dig _ _ (law (ρ := ρ) (W := W)) (fun _ => Cell ρ) (fun _ _ => Strings)
    (p.via fun z => read z <$> call (spot z))
  rw [Late.via_via] at b
  rw [← a, ← b]
  congr!
theorem noDraw_wide (z : Dealt.Ora (Up ρ W)) : NoDraw (wide z) := by
  rcases z with x | y | ⟨i, u⟩ | ⟨i, j, u⟩
  · cases x <;> exact fun _ => trivial
  · exact fun _ => trivial
  · cases u <;> exact fun _ => trivial
  · cases u <;> exact fun _ => trivial
theorem noDraw_route (X : Draw ρ) (z : Dealt.Ora (Up ρ W)) : NoDraw (route X z) := by
  rcases z with x | y | ⟨i, u⟩ | ⟨i, j, u⟩
  · cases x <;> exact fun _ => trivial
  · exact fun _ => trivial
  · cases u <;> first | exact fun _ => trivial | trivial
  · cases u <;> first | exact fun _ => trivial | trivial
theorem close (g : (z : Ora ρ W ⊕ Dig) → Both ρ W z) {o : Option Dig} {X : Draw ρ} (h : ∀ l, o = some l → g (.inr l) = X)
    (z : Dealt.Ora (Up ρ W)) (hz : far o z = false) : Hop.eval g (wide z) = Hop.eval (fun z => g (.inl z)) (route X z) := by
  rcases z with x | y | ⟨i, u⟩ | ⟨i, j, u⟩
  · cases x <;> rfl
  · rfl
  · cases u
    case dither l => exact congrFun (h l (by simpa [far] using hz)) _
    all_goals rfl
  · cases u
    case dither l => exact congrFun (h l (by simpa [far] using hz)) _
    all_goals rfl
instance (z : Ora ρ W) : Countable (Ans ρ W z) := by
  rcases z with _ | x | y | ⟨i, u⟩ | ⟨i, j, u⟩
  · infer_instance
  · cases x <;> infer_instance
  · infer_instance
  · cases u <;> infer_instance
  · cases u <;> infer_instance
instance (z : Ora ρ W ⊕ Dig) : Countable (Both ρ W z) := by cases z <;> infer_instance
theorem avg_start {Q : Type} {R : Q → Type} (g : (x : Q) → R x) (Φ : Dealt.Input (Gs ρ W) × Dealt.State (Up ρ W) → ℝ≥0∞) :
    avg (fixed g start) Φ = avg (unif Key) fun rho => avg (unif Mat) fun A => avg (unif (Fin ρ.n → Key)) fun ks =>
      Φ ((rho, A, fun i => (W.identity.gen (ks i)).1), ⟨rho, A, ks, none, none, fun _ => none, false, none, fun _ => ⟨none, none⟩, []⟩) := by
  simp only [start, bind, Prog.bind, sample, fixed, Hyb.avg_bind', pure, avg_pure]
def Names (x : Dealt.Call (Up ρ W)) (s : Dealt.State (Up ρ W)) (sid : Dig) : Prop := (∃ gid vs, x = .name gid sid vs) ∧ Fires s
theorem group_answer (τ : Table ρ W) (C' : PieceSet (Gs ρ W)) (x : Dealt.Call (Up ρ W)) (s : Dealt.State (Up ρ W)) :
    ∀ r ∈ (fixed τ (Dealt.answer C' x s)).support,
      (r.2.group = s.group ∧ ∀ sid, ¬ Names x s sid) ∨ ∃ γ ∈ r.2.group, Names x s γ.sid := by
  have m {β : Type} {p : Prog (Dealt.Ora (Up ρ W)) Dealt.Ora.Ans β} {f : β → x.Reply × Dealt.State (Up ρ W)} {P : _ → Prop}
      (h : ∀ b, P (f b)) : ∀ r ∈ (fixed τ (f <$> p)).support, P r := fun r hr => by
    rw [fixed_map, PMF.mem_support_map_iff] at hr; obtain ⟨b, -, rfl⟩ := hr; exact h b
  have n {a : x.Reply × Dealt.State (Up ρ W)} {P : _ → Prop} (h : P a) :
      ∀ r ∈ (fixed τ (pure a : Prog (Dealt.Ora (Up ρ W)) Dealt.Ora.Ans _)).support, P r := fun r hr => by
    rw [fixed_pure, PMF.mem_support_pure_iff] at hr; exact hr ▸ h
  cases x with
  | s x => exact m fun _ => .inl ⟨rfl, fun _ => nofun⟩
  | f y => exact m fun _ => .inl ⟨rfl, fun _ => nofun⟩
  | tries => simp only [Dealt.answer]; split_ifs; exacts [m fun _ => .inl ⟨rfl, fun _ => nofun⟩, n (.inl ⟨rfl, fun _ => nofun⟩)]
  | deal img => exact n (.inl ⟨by split <;> rfl, fun _ => nofun⟩)
  | load i E k => exact n (.inl ⟨by split; (dsimp only; split_ifs <;> rfl); rfl, fun _ => nofun⟩)
  | name gid sid vs =>
    simp only [Dealt.answer]
    split
    · rename_i img hi
      split_ifs with c
      · exact m fun _ => .inr ⟨_, rfl, ⟨gid, vs, rfl⟩, by simp [hi], c⟩
      · exact n (.inl ⟨rfl, fun _ h => c h.2.2⟩)
    · rename_i hi
      exact n (.inl ⟨rfl, fun _ h => by simpa [hi] using h.2.1⟩)
  | request i l free x =>
    simp only [Dealt.answer]
    split
    exacts [m fun _ => .inl ⟨rfl, fun _ => nofun⟩, n (.inl ⟨rfl, fun _ => nofun⟩)]
end Rime.Estimates.Repair.Shown.Late
