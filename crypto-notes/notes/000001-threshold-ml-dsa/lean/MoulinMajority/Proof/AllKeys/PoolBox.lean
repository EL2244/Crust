import Common.Hops.Proof.Eval
import Moulin.Model.Window.Defs
import Moulin.Proof.Gauss.Core.BuiltLeaf
import MoulinMajority.Model.IdealSigner
import MoulinMajority.Model.Task
noncomputable section
namespace MoulinMajority.AllKeys.Totals
open Classical Function Shared.Games Common Moulin.Proof MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Common.Hop (leaves_bind leaves_map)
open Shared.Gauss.Core (leaves_any leaves_ite leaves_mono)
attribute [local irreducible] pickOffset
variable (C : Caps)

def nos (t : Attempts) : List ℕ := t.blocks.map (·.1)
def numbers (l : List KeyState) : List ℕ := l.flatMap fun k => nos k.tries
def firsts (l : List KeyState) : ℕ := (l.map (·.tries.mus.length)).sum
theorem numbers_length (l : List KeyState) : (numbers l).length = (l.map (·.tries.blocks.length)).sum := by
  simp only [numbers, nos, List.length_flatMap, List.length_map]
def newNos : Step → List ℕ | .use (.block no _) => [no] | _ => []
def newMus : Step → ℕ | .use (.commit ..) => 1 | _ => 0
def Adds (x : Step) (t t' : Attempts) : Prop := nos t' = nos t ++ newNos x ∧ t'.mus.length = t.mus.length + newMus x
theorem nos_put (t : Attempts) (no i τ) : nos (t.put no i τ) = nos t ++ [] := by
  rw [List.append_nil, nos, Attempts.put, List.map_map]
  exact List.map_congr_left fun b _ => by simp only [comp]; split_ifs with h; exacts [h.symm, rfl]
theorem use_adds {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out) (r s pk u t) :
    Leaves (fun v => ∀ y ∈ v, Adds (.use u) t y.2) (use C hash r s pk u t) := by
  cases u with
  | block no a =>
    simp only [use]
    exact leaves_ite (fun _ => leaves_any _ fun _ => leaves_any _ fun _ => by
      rintro _ ⟨⟩; exact ⟨List.map_append, rfl⟩) fun _ => nofun
  | commit no i x Wq =>
    simp only [use]; split
    · exact leaves_ite (fun _ => leaves_any _ fun _ => leaves_any _ fun _ => by
        rintro _ ⟨⟩; exact ⟨nos_put .., rfl⟩) fun _ => nofun
    · exact nofun
  | test no i c => simp only [use]; split; exacts [by rintro _ ⟨⟩; exact ⟨nos_put .., rfl⟩, nofun]
  | release no i =>
    simp only [use]; split
    · split_ifs <;> rintro _ ⟨⟩ <;> exact ⟨nos_put .., rfl⟩
    · exact nofun
theorem step_adds (x k) : Leaves (fun v => ∀ y ∈ v, Adds x k.tries y.2.tries) (step C x k) := by
  have same {x} (h : newNos x = []) (h' : newMus x = 0) : Adds x k.tries k.tries := ⟨by rw [h, List.append_nil], by rw [h']; rfl⟩
  cases x with
  | mask j rid => simp only [step]; exact leaves_ite (fun _ _ => by rintro _ ⟨⟩; exact same rfl rfl) fun _ => nofun
  | seed j => simp only [step]; split; exacts [fun _ => by rintro _ ⟨⟩; exact same rfl rfl, nofun]
  | sums j =>
    simp only [step]; split
    exacts [leaves_any _ fun _ => leaves_any _ fun _ y e => Option.some.inj e ▸ same rfl rfl, nofun]
  | publish =>
    simp only [step]; split
    exacts [leaves_any _ fun _ => leaves_any _ fun _ y e => Option.some.inj e ▸ same rfl rfl, nofun]
  | use u =>
    simp only [step]; split
    · exact leaves_bind (use_adds ..) fun | none, _ => nofun | some y, e => by rintro _ ⟨⟩; exact e y rfl
    · exact nofun
def Grows (new : List ℕ) (n : ℕ) (l l' : List KeyState) : Prop := (numbers l').Perm (numbers l ++ new) ∧ firsts l' = firsts l + n
theorem grows_set {x : Step} {k k' : KeyState} (h : Adds x k.tries k'.tries) : ∀ {l : List KeyState} {κ : ℕ},
    l[κ]? = some k → Grows (newNos x) (newMus x) l (l.set κ k')
  | a :: l, 0, e => by
    obtain rfl : a = k := Option.some.inj e
    simp only [Grows, numbers, firsts, List.set_cons_zero, List.flatMap_cons, List.map_cons, List.sum_cons, h.1, h.2,
      List.append_assoc]
    exact ⟨List.perm_append_comm.append_left _, by omega⟩
  | a :: l, κ + 1, e => by
    obtain ⟨h1, h2⟩ := grows_set h (l := l) (κ := κ) e
    simp only [Grows, numbers, firsts, List.set_cons_succ, List.flatMap_cons, List.map_cons, List.sum_cons,
      List.append_assoc] at h1 h2 ⊢
    exact ⟨h1.append_left _, by omega⟩
theorem under_adds (κ x l) : Leaves (fun v => v = (none, l) ∨ Grows (newNos x) (newMus x) l v.2)
    (answer C (step C) (.under κ x) l) := by
  simp only [answer]; split
  · next k e => exact leaves_bind (step_adds C x k) fun | none, _ => .inl rfl | some y, u => .inr (grows_set (u y rfl) e)
  · exact .inl rfl
theorem grows_refl (l : List KeyState) : Grows [] 0 l l := ⟨by rw [List.append_nil], rfl⟩
def stepOf : Call → Step | .under _ x => x | _ => .publish
theorem answer_adds (x l) : Leaves (fun v => Grows [] 0 l v.2 ∨ Grows (newNos (stepOf x)) (newMus (stepOf x)) l v.2)
    (answer C (step C) x l) := by
  cases x with
  | ora z => exact leaves_map _ fun _ => .inl (grows_refl l)
  | key cls =>
    simp only [answer]
    exact leaves_ite (fun _ _ => .inl ⟨by simp [numbers, nos], by simp [firsts]⟩) fun _ => .inl (grows_refl l)
  | under κ x => exact leaves_mono (under_adds C κ x l) fun v h => h.imp_left fun (e : v = _) => by rw [e]; exact grows_refl l
end MoulinMajority.AllKeys.Totals
