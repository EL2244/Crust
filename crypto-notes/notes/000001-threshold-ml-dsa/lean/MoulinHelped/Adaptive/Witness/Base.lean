import MoulinHelped.Adaptive.Witness.Spec
import Moulin.Proof.Signer.Whole.Base
/-! # Paths and the ends of programs -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open MoulinHelped.Correct (Tables)
variable {G : Setup} {α β γ : Type}

theorem Path.append {g : Tables} {z z' z'' : Stand G} {xs ys} (h : Path g z xs z') (h' : Path g z' ys z'') : Path g z (xs ++ ys) z'' := by
  induction h with
  | nil => exact h'
  | cons x z r y xs _ hx _ ih => exact .cons x z r y _ _ hx (ih h')
theorem corrupt_eq (C : Finset (Party G)) : @Setup.corrupt (Bad.of C) G = C := by
  ext j; simp only [Setup.corrupt, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨i, hi, e⟩ => Fin.ext e ▸ hi, fun h => ⟨j, h, rfl⟩⟩
/-- A party outside C that is least outside a smaller set is least outside C. -/
theorem min_outside {s F C : Finset (Party G)} (h : F ⊆ C) {i : Party G} (hi : i ∉ C) (e : (s \ F).min = some i) : (s \ C).min = some i :=
  le_antisymm (min_le (mem_sdiff.2 ⟨(mem_sdiff.1 (mem_of_min e)).1, hi⟩)) (le_of_eq_of_le e.symm (min_mono (sdiff_subset_sdiff subset_rfl h)))
theorem capped_iff_at {z : Stand G} : z.Capped ↔ ∀ D ⊆ z.fallen, CappedAt z D := Iff.rfl
theorem capped_last {z : Stand G} (h : z.Capped) : CappedAt z z.fallen := capped_iff_at.1 h _ subset_rfl
/-- If no fallen party has a run or an opening, the caps at the final set give the caps at each smaller set. -/
theorem CappedAt.mono {z : Stand G} {F C : Finset (Party G)} (h : CappedAt z C) (sub : F ⊆ C) (hw : ∀ a ∈ z.w.runs, a.party ∉ C) (ho : ∀ y ∈ z.opened, y.1 ∉ C) :
    CappedAt z F := by
  refine ⟨fun t => le_trans (List.countP_mono_left fun a m u => ?_) (h.1 t), le_trans (List.Sublist.sum_le_sum (List.Sublist.map _ ?_) fun _ _ => Nat.zero_le _) h.2⟩
  · simp only [decide_eq_true_eq, Task.IsLeader, corrupt_eq] at u ⊢
    exact ⟨min_outside sub (hw a m) u.1, u.2⟩
  · rw [show z.opened.filter (fun y => decide (@Task.IsSpender (Bad.of F) G y.2.1 y.1)) = (z.opened.filter fun y => decide (@Task.IsSpender (Bad.of C) G y.2.1 y.1)).filter
        fun y => decide (@Task.IsSpender (Bad.of F) G y.2.1 y.1) from ?_]
    · exact List.filter_sublist
    · rw [List.filter_filter]
      refine List.filter_congr fun y m => ?_
      rw [Bool.eq_iff_iff]
      simp only [Task.IsSpender, corrupt_eq, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨fun u => ⟨u, min_outside sub (ho y m) u⟩, fun u => u.1⟩
theorem leaves_bind {P : β → Prop} {Q : γ → Prop} {f : β → X γ} (h : ∀ b, P b → Leaves Q (f b)) : ∀ {p : X β}, Leaves P p → Leaves Q (p >>= f)
  | .ret a, l => h a l
  | .draw _ _, l => fun b => leaves_bind h (l b)
  | .ask _ _, l => fun b => leaves_bind h (l b)
theorem leaves_map {P : β → Prop} {Q : γ → Prop} {f : β → γ} (h : ∀ b, P b → Q (f b)) {p : X β} (l : Leaves P p) : Leaves Q (f <$> p) :=
  leaves_bind (f := fun b => pure (f b)) h l
theorem leaves_any : ∀ p : X β, Leaves (fun _ => True) p
  | .ret _ => trivial
  | .draw _ _ => fun _ => leaves_any _
  | .ask _ _ => fun _ => leaves_any _
theorem leaves_fixed {P : β → Prop} (g : Tables) : ∀ {p : X β}, Leaves P p → ∀ b ∈ (fixed g p).support, P b
  | .ret a, l, b, h => by rw [(PMF.mem_support_pure_iff _ _).1 h]; exact l
  | .draw _ _, l, b, h => let ⟨a, _, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h; leaves_fixed g (l a) b h
  | .ask _ _, l, b, h => leaves_fixed g (l _) b h
theorem leaves_mono {P Q : β → Prop} (h : ∀ b, P b → Q b) : ∀ {p : X β}, Leaves P p → Leaves Q p
  | .ret a, l => h a l
  | .draw _ _, l => fun b => leaves_mono h (l b)
  | .ask _ _, l => fun b => leaves_mono h (l b)
theorem bind_congr_leaves {P : β → Prop} {f g : β → X γ} (h : ∀ b, P b → f b = g b) : ∀ {p : X β}, Leaves P p → p >>= f = p >>= g
  | .ret a, l => h a l
  | .draw p _, l => congrArg (Prog.draw p) (funext fun b => bind_congr_leaves h (l b))
  | .ask x _, l => congrArg (Prog.ask x) (funext fun b => bind_congr_leaves h (l b))
theorem leaves_and {P Q : β → Prop} : ∀ {p : X β}, Leaves P p → Leaves Q p → Leaves (fun b => P b ∧ Q b) p
  | .ret _, l, l' => ⟨l, l'⟩
  | .draw _ _, l, l' => fun b => leaves_and (l b) (l' b)
  | .ask _ _, l, l' => fun b => leaves_and (l b) (l' b)
theorem leaves_of_map {P : γ → Prop} {f : β → γ} : ∀ {p : X β}, Leaves P (f <$> p) → Leaves (fun b => P (f b)) p
  | .ret _, l => l
  | .draw _ _, l => fun b => leaves_of_map (l b)
  | .ask _ _, l => fun b => leaves_of_map (l b)
theorem leaves_of_bind {P : γ → Prop} {f : β → X γ} : ∀ {p : X β}, Leaves P (p >>= f) → Leaves (fun b => Leaves P (f b)) p
  | .ret _, l => l
  | .draw _ _, l => fun b => leaves_of_bind (l b)
  | .ask _ _, l => fun b => leaves_of_bind (l b)
end MoulinHelped.Adaptive.Witness
