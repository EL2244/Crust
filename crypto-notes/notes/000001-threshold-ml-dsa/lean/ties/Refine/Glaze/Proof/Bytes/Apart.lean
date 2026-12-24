import Refine.Glaze.Proof.Bytes.Base
import Refine.Glaze.Witness.Carried.Hash
import Refine.GlazeProof.Proof.ExactApart
/-! # No stream serves two points -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
open Reader
variable {Y : Setup}

/-- The kind of a point, which the label of each of its streams shows. -/
def kind : Y.Point → ℕ
  | .inl (.inr (.inl (.inl z))) => match z with | .padCommit .. => 1 | .cellPad .. => 2 | .content .. => 3 | .mask .. => 17
  | .inl (.inr (.inl (.inr z))) => match z with
    | .tossCommit .. => 4 | .checkCommit .. => 5 | .toss .. => 6 | .link _ => 7 | .tossOut .. => 8 | .checkSeed .. => 9 | .view .. => 10
    | .checkPad .. => 11 | .shareCommit .. => 12 | .weights .. => 18 | _ => 0
  | .inl (.inr (.inr (.tree ..))) => 13
  | .inl (.inr (.inr _)) => 19
  | .inr (.salt ..) => 14 | .inr (.commit ..) => 15 | .inr (.score ..) => 16
  | _ => 0
def labelKind (l : String) : ℕ := ((["glaze/pad-commit", "glaze/cell-pad", "glaze/content", "glaze/toss-commit", "glaze/check-toss-commit",
  "glaze/toss", "glaze/link", "glaze/toss-out", "glaze/check", "glaze/check-view", "glaze/check-pad", "glaze/check-commit", "glaze/tree",
  "glaze/check-salt", "glaze/commit", "glaze/score", "glaze/mask", "glaze/check-coefficients"].idxOf? l).map (· + 1)).getD (if l ∈ ["glaze/rotation", "glaze/rotation-round"] then 8 else
    if l ∈ ["glaze-proof/leaf", "glaze-proof/node", "glaze-proof/block", "glaze-proof/block-commitment", "glaze-proof/attempt-leaf",
      "glaze-proof/transcript"] then 19 else 0)
theorem in_one {c : Prop} {y y' : Spot} (h : y ∈ (if c then [y'] else [])) : c ∧ y = y' := by
  split at h
  · exact ⟨‹_›, List.mem_singleton.1 h⟩
  · cases h
theorem in_turn {seed : Dig} {i : Party Y.ρ} {n : ℕ} {y} (h : y ∈ spots (Y := Y) (.inl (.inr (.inl (.inr (.tossOut seed i n)))))) : n < 2 ^ 64 ∧
    (y = ("glaze/toss-out", Glaze.strings [str seed, eight i, eight n]) ∨ y = ("glaze/rotation", Glaze.strings [str seed, eight i, eight n]) ∨
      y = ("glaze/rotation-round", Glaze.strings [[str seed, eight i, eight n].flatMap fun b => eight b.length ++ b])) := by
  rcases List.mem_append.1 h with h | h
  · rcases List.mem_append.1 h with h | h
    exacts [⟨(in_one h).1, .inl (in_one h).2⟩, ⟨(in_one h).1, .inr (.inl (in_one h).2)⟩]
  · exact ⟨(in_one h).1, .inr (.inr (in_one h).2)⟩
theorem in_arg {c : Prop} {l : List Spot} {y} (h : y ∈ (if c then l else [])) : c ∧ y ∈ l := by
  split at h
  · exact ⟨‹_›, h⟩
  · cases h
theorem kind_eq {z : Y.Point} {y} (h : y ∈ spots z) : labelKind y.1 = kind z ∧ kind z ≠ 0 := by
  rcases z with (x | (z | z) | z) | z
  · cases h
  all_goals cases z <;> first
    | (rcases (in_turn h).2 with rfl | rfl | rfl <;> exact ⟨by dsimp only [kind]; decide +kernel, by dsimp only [kind]; decide⟩)
    | (obtain ⟨-, rfl⟩ := in_one h; exact ⟨by dsimp only [kind]; decide +kernel, by dsimp only [kind]; decide⟩)
    | (obtain rfl := List.mem_singleton.1 h; exact ⟨by dsimp only [kind]; decide +kernel, by dsimp only [kind]; decide⟩)
    | (rcases List.mem_cons.1 (in_arg h).2 with rfl | h <;> [skip; obtain rfl := List.mem_singleton.1 h] <;>
        exact ⟨by dsimp only [kind]; decide +kernel, by dsimp only [kind]; decide⟩)
    | cases h

/-- A form that serves each table of wishes is one to one. -/
theorem same_of {α : Type} {P : α → Prop} {enc : α → Bytes}
    (h : ∀ v : α → Flow → Prop, (∀ a, ∃ f, v a f) → ∃ t : Bytes → Flow, ∀ a, P a → v a (t (enc a))) {a b} (ha : P a) (hb : P b) (e : enc a = enc b) :
    a = b := by
  obtain ⟨t, ht⟩ := h (fun x f => f 0 = if x = a then 1 else 0) fun x => ⟨fun _ => _, rfl⟩
  have h1 := ht a ha
  have h2 := ht b hb
  rw [← e, h1, if_pos rfl] at h2
  by_contra n
  rw [if_neg (Ne.symm n)] at h2
  cases h2

theorem listed_same (hN : Y.ρ.N < 2 ^ 16) {β : Type} {form : ℕ × β → List Bytes} {a b a' b' : Bytes} {l l' : Party Y.ρ → Option β}
    (e : Glaze.strings ([a, b] ++ (given (G := Y.G) l).flatMap form) = Glaze.strings ([a', b'] ++ (given (G := Y.G) l').flatMap form))
    (w : ℕ) (hw : 0 < w) (len : ∀ x, (form x).length = w) (short : ∀ x, ∀ y ∈ form x, y.length < 2 ^ 61)
    (inj : ∀ x y, x.1 < 2 ^ 16 → y.1 < 2 ^ 16 → form x = form y → x = y) (h : a.length ≤ 64 ∧ b.length ≤ 64) (h' : a'.length ≤ 64 ∧ b'.length ≤ 64) :
    a = a' ∧ b = b' ∧ l = l' := by
  simpa only [Prod.mk.injEq] using same_of (listed_parts hN hw form len short inj) (a := (a, b, l)) (b := (a', b', l')) h h' e
section
variable (hN : Y.ρ.N < 2 ^ 16) (hK : Y.ρ.K < 2 ^ 16)
include hN hK
theorem same₁ (z z' : Ora Y.G) {y} (h : y ∈ spots (Y := Y) (.inl (.inr (.inl (.inl z))))) (h' : y ∈ spots (Y := Y) (.inl (.inr (.inl (.inl z'))))) : z = z' := by
  have pa {a b : Party Y.ρ} (e : two a = two b) : a = b := party_same (G := Y.G) hN e
  have k := (kind_eq h).1.symm.trans (kind_eq h').1
  have k0 := (kind_eq h).2
  cases z <;> first | exact (k0 rfl).elim | skip
  all_goals cases z' <;> first | exact (Nat.ne_of_beq_eq_false rfl k).elim | skip
  all_goals clear k k0
  all_goals
    obtain ⟨c, rfl⟩ := in_one h
    obtain ⟨c', h'⟩ := in_one h'
    have e := (Prod.mk.inj h').2
    clear h h'
  · cases same_of (named_parts hN · · true) (a := (_, _, _, _)) (b := (_, _, _, _)) c c' e; rfl
  · have := parts e
    simp only [List.cons.injEq, and_true] at this
    rw [str_same this.1, pa this.2.1, two_same c c' this.2.2.1, str_same this.2.2.2.1, Fin.ext (eight_same (by omega) (by omega) this.2.2.2.2)]
  · cases same_of (content_parts hN hK) (a := (_, _, _, _, _, _)) (b := (_, _, _, _, _, _)) c c' e; rfl
  · have := parts e
    simp only [List.cons.injEq, and_true] at this
    rw [str_same this.1, str_same this.2.1, eight_same c c' this.2.2]
omit hK
theorem same₂ (z z' : Ora₂ Y.G) {y} (nw : ¬ Point.Weighs (Y := Y) (.inl (.inr (.inl (.inr z))))) (h : y ∈ spots (Y := Y) (.inl (.inr (.inl (.inr z))))) (h' : y ∈ spots (Y := Y) (.inl (.inr (.inl (.inr z'))))) : z = z' := by
  have pa {a b : Party Y.ρ} (e : two a = two b) : a = b := party_same (G := Y.G) hN e
  have k := (kind_eq h).1.symm.trans (kind_eq h').1
  have k0 := (kind_eq h).2
  cases z <;> first | exact (k0 rfl).elim | exact (nw rfl).elim | skip
  all_goals cases z' <;> first | exact (Nat.ne_of_beq_eq_false rfl k).elim | skip
  all_goals clear k k0 nw
  case tossOut.tossOut s i n s' i' n' =>
    obtain ⟨c, h⟩ := in_turn h
    obtain ⟨c', h'⟩ := in_turn h'
    have e (tag : Bool) := fun e => same_of (turn_parts hN · · tag) (a := (s, i, n)) (b := (s', i', n')) c c' e
    rcases h with rfl | rfl | rfl <;> rcases h' with h' | h' | h' <;> simp only [Prod.mk.injEq, String.reduceEq, false_and, true_and] at h'
    · cases e false h'; rfl
    · cases e false h'; rfl
    · cases e true h'; rfl
  all_goals
    obtain ⟨c, rfl⟩ := in_one h
    obtain ⟨c', h'⟩ := in_one h'
    have e := (Prod.mk.inj h').2
    clear h h'
  · have := parts e
    simp only [List.cons.injEq, and_true] at this
    rw [str_same this.1, pa this.2.1, str_same this.2.2]
  · have := parts e
    simp only [List.cons.injEq, and_true] at this
    rw [str_same this.1, pa this.2.1, str_same this.2.2]
  · have := listed_same hN e 4 (by norm_num) (fun ⟨_, _⟩ => rfl) (fun ⟨_, _⟩ => by simp) (fun ⟨_, _⟩ ⟨_, _⟩ hx hy e => by
        simp only [List.cons.injEq, and_true] at e
        exact Prod.ext (two_same hx hy e.1) (Prod.ext (str_same e.2.1) (Prod.ext (str_same e.2.2.1) (str_same e.2.2.2))))
      ⟨c.le, by simp⟩ ⟨c'.le, by simp⟩
    rw [this.1, str_same this.2.1, this.2.2]
  · rw [str_same (List.head_eq_of_cons_eq (parts e))]
  · have := listed_same hN e 3 (by norm_num) (fun ⟨_, _⟩ => rfl) (fun ⟨_, _⟩ => by simp) (fun ⟨_, _⟩ ⟨_, _⟩ hx hy e => by
        simp only [List.cons.injEq, and_true] at e
        exact Prod.ext (two_same hx hy e.1) (Prod.ext (str_same e.2.1) (str_same e.2.2))) ⟨by simp, by simp⟩ ⟨by simp, by simp⟩
    rw [str_same this.1, str_same this.2.1, this.2.2]
  · have := parts e (by simp [fours_len]; omega) (by simp [fours_len]; omega)
    simp only [List.cons.injEq, and_true] at this
    rw [str_same this.1, str_same this.2.1, fours_same this.2.2]
  · have := parts e
    simp only [List.cons.injEq, and_true] at this
    rw [str_same this.1, str_same this.2.1, str_same this.2.2.1, pa this.2.2.2.1, pa this.2.2.2.2]
  · have := parts e (by simp [putF3, putF_len]) (by simp [putF3, putF_len])
    simp only [List.cons.injEq, and_true] at this
    rw [str_same this.1, pa this.2.1, ext_same this.2.2.1, str_same this.2.2.2]
theorem same₅ (z z' : Streams.Ora₅ Y.G) {y} (h : y ∈ spots (Y := Y) (.inr z)) (h' : y ∈ spots (Y := Y) (.inr z')) : z = z' := by
  have pa {a b : Party Y.ρ} (e : two a = two b) : a = b := party_same (G := Y.G) hN e
  have k := (kind_eq h).1.symm.trans (kind_eq h').1
  have k0 := (kind_eq h).2
  cases z <;> first | exact (k0 rfl).elim | skip
  all_goals cases z' <;> first | exact (Nat.ne_of_beq_eq_false rfl k).elim | skip
  all_goals clear k k0
  all_goals
    obtain ⟨c, rfl⟩ := in_one h
    obtain ⟨c', h'⟩ := in_one h'
    have e := (Prod.mk.inj h').2
    clear h h'
  · have := parts e
    simp only [List.cons.injEq, and_true] at this
    rw [str_same this.1, str_same this.2.1, pa this.2.2]
  · cases same_of (named_parts hN · · false) (a := (_, _)) (b := (_, _)) c c' e; rfl
  · cases same_of (named_parts hN · · false) (a := (_, _)) (b := (_, _)) c c' e; rfl
theorem same₃ (z z' : Ora₃ Y.G) {y} (h : y ∈ spots (Y := Y) (.inl (.inr (.inr z)))) (h' : y ∈ spots (Y := Y) (.inl (.inr (.inr z')))) : z = z' := by
  have k := (kind_eq h).1.symm.trans (kind_eq h').1
  have arg {z : Ora₃ Y.G} (h : y ∈ spots (Y := Y) (.inl (.inr (.inr z)))) :
      (∃ l r, z = .tree l r) ∨ kind (Y := Y) (.inl (.inr (.inr z))) = 19 ∧ Argument.Formed z ∧ y ∈ Argument.streamsOf (naming Y) z := by
    cases z <;> first | exact .inl ⟨_, _, rfl⟩ | exact .inr ⟨rfl, in_arg h⟩
  rcases arg h with ⟨_, _, rfl⟩ | a <;> rcases arg h' with ⟨_, _, rfl⟩ | a'
  · obtain ⟨e1, e2⟩ := List.append_inj (Prod.mk.inj ((List.mem_singleton.1 h).symm.trans (List.mem_singleton.1 h'))).2 (by simp)
    rw [str_same e1, str_same e2]
  · cases k.trans a'.1
  · cases k.symm.trans a.1
  · exact Argument.streams_apart (K := naming Y) (fun _ => by simp [naming]) (fun _ => by simp [naming, named, context])
      (fun _ _ a b e => context_same hN a b e) a.2.1 a'.2.1 a.2.2 a'.2.2
end
/-- The family of oracles of a kind. -/
def family (k : ℕ) : ℕ := if k ≤ 3 ∨ k = 17 then 1 else if k ≤ 12 ∨ k = 18 then 2 else if k = 13 ∨ k = 19 then 3 else 5
theorem family_eq {z : Y.Point} (h : kind z ≠ 0) : family (kind z) = match z with
    | .inl (.inl _) => 0 | .inl (.inr (.inl (.inl _))) => 1 | .inl (.inr (.inl (.inr _))) => 2 | .inl (.inr (.inr _)) => 3 | .inr _ => 5 := by
  rcases z with (x | (z | z) | z) | z
  · exact (h rfl).elim
  all_goals cases z <;> first | exact (h rfl).elim | rfl

theorem apart (row : Y.ρ ∈ rows) : Apart₆ Y := by
  have hN : Y.ρ.N < 2 ^ 16 ∧ Y.ρ.K < 2 ^ 16 := by
    simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at row
    rcases row with e | e | e | e | e | e | e | e | e | e | e | e <;> rw [e] <;> norm_num
  have points (z z' : Y.Point) (y) (n : ¬ Point.Weighs z) (h : y ∈ spots z) (h' : y ∈ spots z') : z = z' := by
    have k := (family_eq (kind_eq h).2).symm.trans ((congrArg family ((kind_eq h).1.symm.trans (kind_eq h').1)).trans (family_eq (kind_eq h').2))
    rcases z with (x | (z | z) | z) | z <;> rcases z' with (x | (z' | z') | z') | z' <;>
      first | exact (Nat.ne_of_beq_eq_false rfl k).elim | exact ((kind_eq h).2 rfl).elim | skip
    exacts [by rw [same₁ hN.1 hN.2 z z' h h'], by rw [same₂ hN.1 z z' n h h'], by rw [same₃ hN.1 z z' h h'], by rw [same₅ hN.1 z z' h h']]
  refine ⟨?_, fun z y h c => ?_⟩
  · rintro (z | s) (z' | s') y h h'
    · rw [points z z' y (Place.mem_inl h).1 (Place.mem_inl h).2 (Place.mem_inl h').2]
    · exact ((Place.mem_inl h).1 (by rw [points z (weightAt s' 0) y (Place.mem_inl h).1 (Place.mem_inl h).2 h']; rfl)).elim
    · exact ((Place.mem_inl h').1 (by rw [points z' (weightAt s 0) y (Place.mem_inl h').1 (Place.mem_inl h').2 h]; rfl)).elim
    · rw [Place.spots_inr, List.mem_singleton] at h h'
      rw [str_same (List.head_eq_of_cons_eq (parts (Prod.mk.inj (h.symm.trans h')).2))]
  · have := kind_eq h
    rw [c] at this
    exact this.2 (this.1.symm.trans (by decide +kernel))

end Refine.Glaze.Play
