import MoulinMajority.Sealed.OnBytes.Chosen.Tables.Plan
import MoulinMajority.Sealed.OnBytes.Tables.Atoms
/-! # An input names one atom, of one of the two families -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Chosen.Making
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup plain Coins
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type}
open MoulinMajority.Byte
variable {T : Site} {pk : Party G → Bytes} {f : Fun}
def further : List String := ["pair", "sealed coins", "source", "draw", "pad", "cohort"]
theorem further_apart : (further.map label).Nodup ∧ (∀ w ∈ spellings, ∀ w' ∈ further, label w ≠ label w') ∧ (label "cohort").length < 64 := by
  decide +kernel
def labelOf : Fun → Option Bytes | .hash _ => none | .g w _ => some w | .prf _ w _ => some w
def Atom.word : Atom G → String
  | whole (.half ..) => "pair" | whole (.coins ..) => "sealed coins" | whole (.source _) => "source" | wide .. => "draw" | whole (.cohort _) => "cohort" | _ => "pad"
theorem Atom.word_mem (a : Atom G) : a.word ∈ further := by
  rcases a with (_ | _ | _ | _ | _ | _) | _ | _ <;> simp [Atom.word, further]
theorem Atom.label_of {a : Atom G} (e : a.input T pk = some f) : labelOf f = some (label a.word) ∧ a.word ≠ "cohort" ∨
    ∃ y, a = .whole (.cohort y) ∧ y.length < 2 ^ 64 ∧ f = hashIn "cohort" [y] := by
  rcases a with (_ | _ | _ | _ | _ | y) | _ | _
  all_goals simp only [Atom.input, Site.input] at e
  case whole.cohort => obtain ⟨n, rfl⟩ := ite_some e; exact .inr ⟨y, rfl, n.2.2 y List.mem_cons_self, rfl⟩
  all_goals first | (obtain ⟨-, rfl⟩ := ite_some e; exact .inl ⟨rfl, by simp [Atom.word]⟩) | (cases e; exact .inl ⟨rfl, by simp [Atom.word]⟩) | cases e
theorem enc_inj {l l' : List Bytes} (n : l.length ≤ 2 ^ 64) (h : ∀ p ∈ l, p.length < 2 ^ 64) (e : encode l = encode l') : l = l' :=
  encode_inj _ _ (encode_short n h) e
/-- No atom of the first family has this input. -/
theorem Atom.apart {a : Atom G} (e : a.input T pk = some f) : ¬ ∃ b : OnBytes.Atom G, b.input (T.setting pk) = some f := fun ⟨b, h⟩ => by
  obtain ⟨ok, v⟩ := OnBytes.Atom.of_input h
  have g := OnBytes.Atom.good ok
  generalize b.spell (T.setting pk) = s at g v
  obtain ⟨l, -⟩ | ⟨y, -, -, rfl⟩ := Atom.label_of e
  · subst v
    cases s with
    | h => cases l
    | x w _ => exact further_apart.2.1 w g.1 _ a.word_mem (Option.some.inj l)
    | p _ w _ => exact further_apart.2.1 w g.1 _ a.word_mem (Option.some.inj l)
  cases s with
  | h w l =>
    have := enc_inj (l := label w :: l) (by have := g.2.1; simp only [List.length_cons]; omega) (fun p m => (List.mem_cons.1 m).elim
      (fun u => u ▸ (spellings_apart.2 _ g.1).trans (by norm_num)) (g.2.2 p)) (Fun.hash.inj v)
    exact further_apart.2.1 w g.1 "cohort" (by simp [further]) (List.cons.inj this).1
  | x => cases v
  | p => cases v
def keyOf' : Fun → Bytes | .prf k .. => k | _ => []
def partsOf : Fun → Bytes | .hash y | .g _ y | .prf _ _ y => y
def Atom.rank : Atom G → ℕ | whole (.half ..) => 0 | whole (.coins ..) => 1 | whole (.source _) => 2 | wide .. => 3 | whole (.cohort _) => 5 | _ => 4
theorem Atom.rank_eq (a : Atom G) : further.idxOf a.word = a.rank := by
  rcases a with (_ | _ | _ | _ | _ | _) | _ | _ <;> simp only [Atom.word, Atom.rank] <;> decide +kernel
variable (T pk) in
/-- The premise, the key and the parts of an input. -/
def Atom.Spelt (f : Fun) : Atom G → Prop
  | whole (.half k a b h) => (h.1.2 = 0 ∧ (T.setting pk).Names [a, b] [h.1.1]) ∧ keyOf' f = List.ofFn k ∧
      partsOf f = encode [part a, part b, h.1.1, List.ofFn h.2.1, List.ofFn h.2.2]
  | whole (.coins sv d a b) => (d.t = .keygen T.home ∧ (T.setting pk).Names [a, b] (encode d.parts :: d.key :: d.parts)) ∧ keyOf' f = List.ofFn sv ∧
      partsOf f = encode [encode d.parts, num a, num b, d.key]
  | whole (.source s) => partsOf f = encode [List.ofFn s, [], le 8 3]
  | whole (.cohort y) => (T.setting pk).Names [] [y] ∧ partsOf f = encode [label "cohort", y]
  | wide s j => partsOf f = encode [List.ofFn s, text "wide", le 2 j]
  | pad k rid a b h => (T.setting pk).Names [a, b] ∧ keyOf' f = List.ofFn k ∧ partsOf f = encode [List.ofFn rid, part a, part b, le 8 (modulus h)]
  | _ => False
theorem Atom.spelt {a : Atom G} (e : a.input T pk = some f) : a.Spelt T pk f := by
  rcases a with (_ | _ | _ | _ | _ | _) | _ | _
  all_goals simp only [Atom.input, Site.input] at e
  all_goals first | (obtain ⟨n, rfl⟩ := ite_some e; exact ⟨n, rfl, rfl⟩) | (obtain ⟨n, rfl⟩ := ite_some e; exact ⟨n, rfl⟩) | (cases e; rfl) | cases e
theorem short_of {l : List Bytes} (h : l.all (·.length ≤ 2000)) (p) (m : p ∈ l) : p.length < 2 ^ 64 :=
  (of_decide_eq_true (List.all_eq_true.1 h p m)).trans_lt (by norm_num)
theorem Atom.one (hG : G.Ok) (a a' : Atom G) (f) (e : a.input T pk = some f) (e' : a'.input T pk = some f) : a = a' := by
  have w : a.rank = a'.rank := by
    obtain ⟨l, -⟩ | ⟨y, rfl, -, v⟩ := Atom.label_of e <;> obtain ⟨l', -⟩ | ⟨y', rfl, -, v'⟩ := Atom.label_of e'
    · rw [← a.rank_eq, ← a'.rank_eq, List.inj_on_of_nodup_map further_apart.1 a.word_mem a'.word_mem (Option.some.inj (l.symm.trans l'))]
    · subst v'; cases l
    · subst v; cases l'
    · rfl
  have two {x y : Party G} {u} (n : (T.setting pk).Names [x, y] u) : x ∈ G.members (T.setting pk).home ∧ y ∈ G.members (T.setting pk).home :=
    ⟨n.1 x List.mem_cons_self, n.1 y (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  have five : (text "wide").length = 4 := by decide +kernel
  have small {y : Bytes} (h : y.length ≤ 2000) : y.length < 2 ^ 64 := h.trans_lt (by norm_num)
  replace e := Atom.spelt e; replace e' := Atom.spelt e'
  rcases a with (⟨k₁, a₁, b₁, ⟨c₁, o₁⟩, l₁, h₁⟩ | ⟨s₁, ⟨t₁, p₁, q₁⟩, a₁, b₁⟩ | s₁ | _ | _ | y₁) | ⟨s₁, j₁⟩ | ⟨k₁, r₁, a₁, b₁, h₁⟩
  all_goals first | exact e.elim | skip
  all_goals rcases a' with (⟨k₂, a₂, b₂, ⟨c₂, o₂⟩, l₂, h₂⟩ | ⟨s₂, ⟨t₂, p₂, q₂⟩, a₂, b₂⟩ | s₂ | _ | _ | y₂) | ⟨s₂, j₂⟩ | ⟨k₂, r₂, a₂, b₂, h₂⟩
  all_goals first | exact e'.elim | cases w
  · obtain ⟨⟨rfl, n⟩, u₁, u₂⟩ := e; obtain ⟨⟨rfl, n'⟩, v₁, v₂⟩ := e'
    have := enc_inj (by simp only [List.length_cons, List.length_nil]; omega) (fun p m => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      obtain e | e | e | e | e := m <;> rw [e]
      exacts [small (by simp [part, le_length]), small (by simp [part, le_length]), n.2.2 _ List.mem_cons_self, small (List.length_ofFn.trans_le (by norm_num)),
        small (List.length_ofFn.trans_le (by norm_num))]) (u₂.symm.trans v₂)
    obtain ⟨w₁, this⟩ := List.cons.inj this; obtain ⟨w₂, this⟩ := List.cons.inj this; obtain ⟨w₃, this⟩ := List.cons.inj this; obtain ⟨w₄, this⟩ := List.cons.inj this
    rw [List.ofFn_injective (u₁.symm.trans v₁), part_inj hG (two n).1 (two n').1 w₁, part_inj hG (two n).2 (two n').2 w₂, show c₁ = c₂ from w₃, show l₁ = l₂ from List.ofFn_injective w₄,
      show h₁ = h₂ from List.ofFn_injective (List.cons.inj this).1]
  · obtain ⟨⟨rfl, n⟩, u₁, u₂⟩ := e; obtain ⟨⟨rfl, n'⟩, v₁, v₂⟩ := e'
    have := enc_inj (by simp only [List.length_cons, List.length_nil]; omega) (fun p m => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      obtain rfl | rfl | rfl | rfl := m
      exacts [n.2.2 _ List.mem_cons_self, small (by simp [num, le_length]), small (by simp [num, le_length]), n.2.2 _ (.tail _ (.head _))]) (u₂.symm.trans v₂)
    simp only [List.cons.injEq, and_true] at this
    have ps : p₁ = p₂ := enc_inj (by have := n.2.1; simp only [List.length_cons] at this; omega) (fun p m => n.2.2 p (.tail _ (.tail _ m))) this.1
    rw [List.ofFn_injective (u₁.symm.trans v₁), num_inj hG (two n).1 (two n').1 this.2.1, num_inj hG (two n).2 (two n').2 this.2.2.1, ps, this.2.2.2]
  · have := enc_inj (by simp only [List.length_cons, List.length_nil]; omega) (short_of (by simp only [List.all_cons, List.all_nil, le_length, List.length_ofFn, List.length_nil]; decide)) (e.symm.trans e')
    rw [List.ofFn_injective (List.cons.inj this).1]
  · have := enc_inj (by simp only [List.length_cons, List.length_nil]; omega) (fun p m => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      obtain rfl | rfl := m
      exacts [further_apart.2.2.trans (by norm_num), e.1.2.2 _ List.mem_cons_self]) (e.2.symm.trans e'.2)
    rw [(List.cons.inj (List.cons.inj this).2).1]
  · have := enc_inj (by simp only [List.length_cons, List.length_nil]; omega) (short_of (by simp only [List.all_cons, List.all_nil, le_length, List.length_ofFn, five]; decide)) (e.symm.trans e')
    simp only [List.cons.injEq, List.ofFn_inj, and_true, true_and] at this
    rw [this.1, fin_inj (by norm_num) this.2]
  · obtain ⟨n, u₁, u₂⟩ := e; obtain ⟨n', v₁, v₂⟩ := e'
    have := enc_inj (by simp only [List.length_cons, List.length_nil]; omega) (short_of (by simp only [List.all_cons, List.all_nil, part, le_length, List.length_ofFn]; decide)) (u₂.symm.trans v₂)
    simp only [List.cons.injEq, List.ofFn_inj, and_true] at this
    rw [List.ofFn_injective (u₁.symm.trans v₁), this.1, part_inj hG (two n).1 (two n').1 this.2.1, part_inj hG (two n).2 (two n').2 this.2.2.1, modulus_inj this.2.2.2]
end MoulinMajority.Sealed.OnBytes.Chosen.Making
