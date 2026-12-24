import Rime.Estimates.Proof.Box.OneJoinBase
import Rime.Estimates.Proof.ExpandA.Game
import Rime.Estimates.Proof.HashBytes.Plan
import Rime.Estimates.Proof.HashBytes.Spec
import Rime.Estimates.Proof.KeyGeneration.ShellInvEval
import Rime.Estimates.Proof.Statement.Terms
import Rime.Proof.End.Table
import Rime.Proof.Figures.Bridge
import Rime.Proof.Tools.All
import Rime.Witness.Live.KeyZero
import Rime.Witness.Live.SignBase
open Rime.Encoding
noncomputable section
namespace Rime.Estimates.Join
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Estimates.Whole
open Rime.Live (Goes Toy ev ev_bind ev_mem fixed_lower lead_some mem_bind onGame)
section
variable {Z Z' α : Type} {V : Z → Type} {V' : Z' → Type}
theorem proper_carry {good : Z → Prop} {rare : (z : Z) → V z → Prop} {g : (z : Z') → V' z} {τ : (z : Z) → V z}
    {r : (z : Z) → Prog Z' V' (V z)} (h : ∀ z, good z → fixed g (r z) = .pure (τ z)) (n : ∀ z, ¬ rare z (τ z)) {p : Prog Z V α} {P}
    (u : Proper good rare p P) : ∀ a ∈ (fixed τ p).support, a ∈ (fixed g (p.via r)).support ∧ P a := by
  induction p with
  | ret b => intro a ha; obtain rfl := (PMF.mem_support_pure_iff ..).1 ha; exact ⟨ha, u⟩
  | draw q k ih =>
    intro a ha
    obtain ⟨b, hb, ha⟩ := (PMF.mem_support_bind_iff ..).1 ha
    exact ⟨(PMF.mem_support_bind_iff ..).2 ⟨b, hb, (ih b (u b hb) a ha).1⟩, (ih b (u b hb) a ha).2⟩
  | ask z k ih =>
    intro a ha
    have k' := ih _ ((u.2 (τ z)).resolve_left (n z)) a ha
    exact ⟨mem_bind (p := r z) (a := τ z) (by rw [h z u.1]; exact (PMF.mem_support_pure_iff ..).2 rfl) k'.1, k'.2⟩
end
variable {G : Setting}
theorem rej_zero : Wide.intt (Wide.rej 0) = 0 := by
  have : Wide.rej 0 = 0 := funext fun k => by
    have : ∀ j, Wide.triple 0 j = 0 := fun j => by simp [Wide.triple, Wide.byte]
    simp only [Wide.rej_form]; cases (Wide.taken 0)[k.val]? <;> simp [this]
  rw [this]; funext j; simp [Wide.intt_form]
theorem raise_mem {Z α : Type} {V : Z → Type} {g : (z : Z) → V z} {p : Prog (Empty ⊕ Z) (Two Nothing V) α} {a}
    (h : a ∈ (fixed (onGame g) p).support) : a ∈ (fixed g (Hop.raise p)).support := by
  rw [← fixed_lower, (tools.plays.1 _ _ _).2]; exact h
def wire (y : Toy) (suite : Fin 256) (pre : String) : Wire y.G :=
  ⟨suite, pre, fun x => x.bytes ++ .replicate 2560 0, fun _ => .replicate 1568 0, fun x => x.bytes ++ .replicate 1536 0, none⟩
theorem wired (y : Toy) (suite pre) : Wired (wire y suite pre) pre :=
  have i (k) : Injective fun x : Key => x.bytes ++ List.replicate k (0 : Fin 256) := fun _ _ e => bytes_inj.1 (List.append_cancel_right e)
  have l (k) (x : Key) : (x.bytes ++ List.replicate k (0 : Fin 256)).length = 32 + k := by simp
  ⟨⟨i _, fun _ _ _ => rfl, i _, l 2560, fun _ => List.length_replicate⟩, l 1536, rfl⟩
theorem fit_toy {y : Toy} (hy : y.Fit) (h : y.h ∉ y.C) (a : #y.C ≤ y.t - 1) : ∃ C' ld, Bound.Fit (G := y.G) C' ld := by
  obtain ⟨D, s, -, d⟩ := exists_subsuperset_card_eq (subset_univ y.C) a (by have := hy.le; simp; omega)
  obtain ⟨ld, e⟩ := lead_some (G := y.G) hy.one hy.le ⟨D, d⟩
  exact ⟨⟨D, d⟩, ld, h, s, e, by show 99 ≤ _; norm_num, fun x c m rnd s e => by cases e; exact decide_eq_true rfl⟩
end Rime.Estimates.Join
