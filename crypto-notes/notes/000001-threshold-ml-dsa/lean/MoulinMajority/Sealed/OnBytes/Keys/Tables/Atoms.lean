import MoulinMajority.Sealed.OnBytes.Keys.Tables.Plan
import MoulinMajority.Sealed.OnBytes.Tables.Atoms
/-! # An input names one atom, of one of the two families -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Keys.Making
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup plain Coins
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type}
open MoulinMajority.Byte
variable {T : Site} {pk : Party G → Bytes} {cx : Bytes} {f : Fun}
def further : List String := ["pair", "sealed coins", "source", "draw", "pad"]
theorem further_apart : (further.map label).Nodup ∧ (∀ w ∈ spellings, ∀ w' ∈ further, label w ≠ label w') ∧ ∀ w ∈ spellings, label w ≠ label "cohort" := by
  decide +kernel
def labelOf : Fun → Option Bytes | .hash _ => none | .g w _ => some w | .prf _ w _ => some w
def Atom.word : Atom G → String
  | whole (.half ..) => "pair" | whole (.coins ..) => "sealed coins" | whole (.source _) => "source" | wide .. => "draw" | _ => "pad"
theorem Atom.word_mem (a : Atom G) : a.word ∈ further := by
  rcases a with (_ | _ | _ | _ | _) | _ | _ <;> simp [Atom.word, further]
theorem Atom.label_of {a : Atom G} (e : a.input T pk cx = some f) : labelOf f = some (label a.word) := by
  rcases a with (_ | _ | _ | _ | _) | _ | _
  all_goals simp only [Atom.input, Site.input] at e
  all_goals first | (obtain ⟨-, rfl⟩ := ite_some e; rfl) | (cases e; rfl) | cases e
theorem enc_inj {l l' : List Bytes} (n : l.length ≤ 2 ^ 64) (h : ∀ p ∈ l, p.length < 2 ^ 64) (e : encode l = encode l') : l = l' :=
  encode_inj _ _ (encode_short n h) e
theorem enc_tail {p : Bytes} {l l' : List Bytes} (e : encode (p :: l) = encode (p :: l')) : encode l = encode l' := by
  simp only [encode_form, List.flatMap_cons] at e ⊢; exact List.append_cancel_left e
/-- No atom of the first family has this input. -/
theorem Atom.apart {a : Atom G} (e : a.input T pk cx = some f) : ¬ ∃ b : OnBytes.Atom G, b.input (T.setting pk) = some f := fun ⟨b, h⟩ => by
  obtain ⟨ok, v⟩ := OnBytes.Atom.of_input h
  have g := OnBytes.Atom.good ok; have l := Atom.label_of e
  generalize b.spell (T.setting pk) = s at g v
  subst v
  cases s with
  | h => cases l
  | x w _ => exact further_apart.2.1 w g.1 _ a.word_mem (Option.some.inj l)
  | p _ w _ => exact further_apart.2.1 w g.1 _ a.word_mem (Option.some.inj l)
theorem cohort_first : ¬ ∃ b : OnBytes.Atom G, b.input (T.setting pk) = some (T.cohortIn pk) := fun ⟨b, h⟩ => by
  obtain ⟨ok, v⟩ := OnBytes.Atom.of_input h
  have g := OnBytes.Atom.good ok
  generalize b.spell (T.setting pk) = s at g v
  cases s with
  | h w l =>
    have := enc_inj (l := label w :: l) (by have := g.2.1; simp only [List.length_cons]; omega) (fun p m => (List.mem_cons.1 m).elim
      (fun u => u ▸ (spellings_apart.2 _ g.1).trans (by norm_num)) (g.2.2 p)) (Fun.hash.inj v)
    exact further_apart.2.2 w g.1 (List.cons.inj this).1
  | x => cases v
  | p => cases v
theorem cohort_second : ¬ ∃ a : Atom G, a.input T pk cx = some (T.cohortIn pk) := fun ⟨_, e⟩ => by cases Atom.label_of e
def keyOf' : Fun → Bytes | .prf k .. => k | _ => []
def partsOf : Fun → Bytes | .hash y | .g _ y | .prf _ _ y => y
def Atom.rank : Atom G → ℕ | whole (.half ..) => 0 | whole (.coins ..) => 1 | whole (.source _) => 2 | wide .. => 3 | _ => 4
theorem Atom.rank_eq (a : Atom G) : further.idxOf a.word = a.rank := by
  rcases a with (_ | _ | _ | _ | _) | _ | _ <;> simp only [Atom.word, Atom.rank] <;> decide +kernel
variable (T pk cx) in
/-- The premise, the key and the parts of an input. -/
def Atom.Spelt (f : Fun) : Atom G → Prop
  | whole (.half k a b h) => (h.1 = .keygen T.home ∧ (T.setting pk).Names [a, b]) ∧ keyOf' f = List.ofFn k ∧
      partsOf f = encode [part a, part b, cx, List.ofFn h.2.1, List.ofFn h.2.2]
  | whole (.coins sv t a b) => (t = .keygen T.home ∧ (T.setting pk).Names [a, b]) ∧ keyOf' f = List.ofFn sv ∧
      partsOf f = encode [encode (T.making (G := G) cx), num a, num b, (T.setting pk).key b]
  | whole (.source s) => partsOf f = encode [List.ofFn s, [], le 8 3]
  | wide s j => partsOf f = encode [List.ofFn s, text "wide", le 2 j]
  | pad k rid a b h => (T.setting pk).Names [a, b] ∧ keyOf' f = List.ofFn k ∧ partsOf f = encode [List.ofFn rid, part a, part b, le 8 (modulus h)]
  | _ => False
theorem Atom.spelt {a : Atom G} (e : a.input T pk cx = some f) : a.Spelt T pk cx f := by
  rcases a with (_ | _ | _ | _ | _) | _ | _
  all_goals simp only [Atom.input, Site.input] at e
  all_goals first | (obtain ⟨n, rfl⟩ := ite_some e; exact ⟨n, rfl, rfl⟩) | (cases e; rfl) | cases e
theorem short_of {l : List Bytes} (h : l.all (·.length ≤ 2000)) (p) (m : p ∈ l) : p.length < 2 ^ 64 :=
  (of_decide_eq_true (List.all_eq_true.1 h p m)).trans_lt (by norm_num)
theorem Atom.one (hG : G.Ok) (hc : cx.length = 64) (a a' : Atom G) (f) (e : a.input T pk cx = some f) (e' : a'.input T pk cx = some f) : a = a' := by
  have w : a.rank = a'.rank := by
    rw [← a.rank_eq, ← a'.rank_eq, List.inj_on_of_nodup_map further_apart.1 a.word_mem a'.word_mem
      (Option.some.inj ((Atom.label_of e).symm.trans (Atom.label_of e')))]
  have k (j) : ((T.setting pk).key j).length ≤ 2000 := (key_length j).trans (by norm_num)
  have two {x y : Party G} (n : (T.setting pk).Names [x, y]) : x ∈ G.members (T.setting pk).home ∧ y ∈ G.members (T.setting pk).home :=
    ⟨n.1 x List.mem_cons_self, n.1 y (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  have five : (text "wide").length = 4 := by decide +kernel
  replace e := Atom.spelt e; replace e' := Atom.spelt e'
  rcases a with (⟨k₁, a₁, b₁, t₁, l₁, h₁⟩ | ⟨s₁, t₁, a₁, b₁⟩ | s₁ | _ | _) | ⟨s₁, j₁⟩ | ⟨k₁, r₁, a₁, b₁, h₁⟩
  all_goals first | exact e.elim | skip
  all_goals rcases a' with (⟨k₂, a₂, b₂, t₂, l₂, h₂⟩ | ⟨s₂, t₂, a₂, b₂⟩ | s₂ | _ | _) | ⟨s₂, j₂⟩ | ⟨k₂, r₂, a₂, b₂, h₂⟩
  all_goals first | exact e'.elim | cases w
  · obtain ⟨⟨rfl, n⟩, u₁, u₂⟩ := e; obtain ⟨⟨rfl, n'⟩, v₁, v₂⟩ := e'
    have := enc_inj (by simp only [List.length_cons, List.length_nil]; omega) (short_of (by simp only [List.all_cons, List.all_nil, part, le_length, hc, List.length_ofFn]; decide)) (u₂.symm.trans v₂)
    simp only [List.cons.injEq, List.ofFn_inj, and_true, true_and] at this
    rw [List.ofFn_injective (u₁.symm.trans v₁), part_inj hG (two n).1 (two n').1 this.1, part_inj hG (two n).2 (two n').2 this.2.1, this.2.2.1, this.2.2.2]
  · obtain ⟨⟨rfl, n⟩, u₁, u₂⟩ := e; obtain ⟨⟨rfl, n'⟩, v₁, v₂⟩ := e'
    have := enc_inj (by simp only [List.length_cons, List.length_nil]; omega) (short_of (by simp only [List.all_cons, List.all_nil, num, le_length, decide_eq_true (k _)]; decide)) (enc_tail (u₂.symm.trans v₂))
    simp only [List.cons.injEq] at this
    rw [List.ofFn_injective (u₁.symm.trans v₁), num_inj hG (two n).1 (two n').1 this.1, num_inj hG (two n).2 (two n').2 this.2.1]
  · have := enc_inj (by simp only [List.length_cons, List.length_nil]; omega) (short_of (by simp only [List.all_cons, List.all_nil, le_length, List.length_ofFn, List.length_nil]; decide)) (e.symm.trans e')
    rw [List.ofFn_injective (List.cons.inj this).1]
  · have := enc_inj (by simp only [List.length_cons, List.length_nil]; omega) (short_of (by simp only [List.all_cons, List.all_nil, le_length, List.length_ofFn, five]; decide)) (e.symm.trans e')
    simp only [List.cons.injEq, List.ofFn_inj, and_true, true_and] at this
    rw [this.1, fin_inj (by norm_num) this.2]
  · obtain ⟨n, u₁, u₂⟩ := e; obtain ⟨n', v₁, v₂⟩ := e'
    have := enc_inj (by simp only [List.length_cons, List.length_nil]; omega) (short_of (by simp only [List.all_cons, List.all_nil, part, le_length, List.length_ofFn]; decide)) (u₂.symm.trans v₂)
    simp only [List.cons.injEq, List.ofFn_inj, and_true] at this
    rw [List.ofFn_injective (u₁.symm.trans v₁), this.1, part_inj hG (two n).1 (two n').1 this.2.1, part_inj hG (two n).2 (two n').2 this.2.2.1, modulus_inj this.2.2.2]
end MoulinMajority.Sealed.OnBytes.Keys.Making
