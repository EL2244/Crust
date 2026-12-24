import Refine.GlazeNamed.Witness.Carried.Forms
import Refine.GlazeNamed.Witness.Carried.Rotation
/-! # A hash that reads a table -/
noncomputable section
namespace Refine.Glaze.Play.Reader
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape
variable {Y : Setup}

/-- The parts of a call are read back from its input. -/
theorem parts {l l' : List Bytes} (e : Glaze.strings l = Glaze.strings l') (h : ∀ x ∈ l, x.length < 2 ^ 61 := by simp)
    (h' : ∀ x ∈ l', x.length < 2 ^ 61 := by simp) : l = l' := strings_inj h h' e
def labels : Fin 22 → String := !["glaze/pad-commit", "glaze/cell-pad", "glaze/content", "glaze/mask", "glaze/toss-commit",
  "glaze/check-toss-commit", "glaze/toss", "glaze/link", "glaze/toss-out", "glaze/rotation", "glaze/rotation-round", "glaze/check",
  "glaze/check-coefficients", "glaze/check-view", "glaze/check-pad", "glaze/check-commit", "glaze/tree", "glaze/pool", "glaze/check-salt",
  "glaze/commit", "glaze/score", "glaze/pick-view"]

section
variable (hN : Y.ρ.N < 2 ^ 16) (B : Order Y.G) (hK : B.K < 2 ^ 16)
include hN
theorem named_parts (v : B32 × Name Y.G → Flow → Prop) (ex : ∀ a, ∃ f, v a f) (swap : Bool) : ∃ t : Bytes → Flow, ∀ a, a.2.2.2 < 2 ^ 16 →
    v a (t (Glaze.strings (if swap then [str a.2.1, two a.2.2.1, two a.2.2.2, str a.1] else [str a.1, str a.2.1, two a.2.2.1, two a.2.2.2]))) :=
  exists_table (fun a : B32 × Name Y.G => a.2.2.2 < 2 ^ 16) _ v (fun a b ha hb e => by
    have := parts e (by cases swap <;> simp) (by cases swap <;> simp)
    cases swap <;> simp only [List.cons.injEq, and_true, if_true, Bool.false_eq_true, if_false] at this
    · exact Prod.ext (str_same this.1) (Prod.ext (str_same this.2.1) (Prod.ext (party_same (G := Y.G) hN this.2.2.1) (two_same ha hb this.2.2.2)))
    · exact Prod.ext (str_same this.2.2.2) (Prod.ext (str_same this.1) (Prod.ext (party_same (G := Y.G) hN this.2.1) (two_same ha hb this.2.2.1))))
    fun a _ => ex a
theorem three_parts (v : B32 × B32 × Party Y.ρ → Flow → Prop) (ex : ∀ a, ∃ f, v a f) (swap : Bool) : ∃ t : Bytes → Flow,
    ∀ a, v a (t (Glaze.strings (if swap then [str a.2.1, two a.2.2, str a.1] else [str a.1, str a.2.1, two a.2.2]))) := by
  obtain ⟨t, e⟩ := exists_table (fun _ : B32 × B32 × Party Y.ρ => True) _ v (fun a b _ _ e => by
    have := parts (l := if swap then [str a.2.1, two a.2.2, str a.1] else [str a.1, str a.2.1, two a.2.2])
      (l' := if swap then [str b.2.1, two b.2.2, str b.1] else [str b.1, str b.2.1, two b.2.2]) e (by cases swap <;> simp) (by cases swap <;> simp)
    cases swap <;> simp only [List.cons.injEq, and_true, if_true, Bool.false_eq_true, if_false] at this
    · exact Prod.ext (str_same this.1) (Prod.ext (str_same this.2.1) (party_same (G := Y.G) hN this.2.2))
    · exact Prod.ext (str_same this.2.2) (Prod.ext (str_same this.1) (party_same (G := Y.G) hN this.2.1))) fun a _ => ex a
  exact ⟨t, fun a => e a trivial⟩
theorem turn_parts (v : Dig × Party Y.ρ × ℕ → Flow → Prop) (ex : ∀ a, ∃ f, v a f) (tag : Bool) : ∃ t : Bytes → Flow, ∀ a, a.2.2 < 2 ^ 64 →
    v a (t (Glaze.strings (if tag then [[str a.1, eight a.2.1, eight a.2.2].flatMap fun b => eight b.length ++ b]
      else [str a.1, eight a.2.1, eight a.2.2]))) :=
  exists_table (fun a : Dig × Party Y.ρ × ℕ => a.2.2 < 2 ^ 64) _ v (fun a b ha hb e => by
    have := parts e (by cases tag <;> simp) (by cases tag <;> simp)
    have key : str a.1 = str b.1 ∧ eight a.2.1 = eight b.2.1 ∧ eight a.2.2 = eight b.2.2 := by
      cases tag <;> simp only [List.cons.injEq, and_true, if_true, Bool.false_eq_true, if_false] at this
      · exact this
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, str_len, eight_len, List.append_assoc,
          List.append_cancel_left_eq] at this
        obtain ⟨e1, e⟩ := List.append_inj this (by simp)
        obtain ⟨e2, e⟩ := List.append_inj (List.append_cancel_left e) (by simp)
        exact ⟨e1, e2, List.append_cancel_left e⟩
    exact Prod.ext (str_same key.1) (Prod.ext (Fin.ext (eight_same (by omega) (by omega) key.2.1)) (eight_same ha hb key.2.2)))
    fun a _ => ex a
theorem listed_parts {β : Type} {w : ℕ} (hw : 0 < w) (form : ℕ × β → List Bytes) (len : ∀ x, (form x).length = w)
    (short : ∀ x, ∀ y ∈ form x, y.length < 2 ^ 61) (inj : ∀ x y, x.1 < 2 ^ 16 → y.1 < 2 ^ 16 → form x = form y → x = y)
    (sn : List Bytes) (small : ∀ y ∈ sn, y.length < 2 ^ 61)
    (v : Bytes × Bytes × (Party Y.ρ → Option β) → Flow → Prop) (ex : ∀ a, ∃ f, v a f) : ∃ t : Bytes → Flow,
    ∀ a, a.1.length ≤ 64 ∧ a.2.1.length ≤ 64 → v a (t (Glaze.strings (a.1 :: sn ++ [a.2.1] ++ (given (G := Y.G) a.2.2).flatMap form))) :=
  exists_table _ _ v (fun a b ha hb e => by
    have s (a : Bytes × Bytes × (Party Y.ρ → Option β)) (ha : a.1.length ≤ 64 ∧ a.2.1.length ≤ 64) :
        ∀ x ∈ a.1 :: sn ++ [a.2.1] ++ (given (G := Y.G) a.2.2).flatMap form, x.length < 2 ^ 61 := fun x hx => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hx
      rcases hx with ((rfl | hx) | rfl) | ⟨y, -, hx⟩
      · omega
      · exact small _ hx
      · omega
      · exact short _ _ hx
    have := parts e (s a ha) (s b hb)
    simp only [List.cons_append, List.nil_append, List.cons.injEq, List.append_assoc, List.append_cancel_left_eq] at this
    exact Prod.ext this.1 (Prod.ext this.2.1 (given_same (G := Y.G)
      (flatMap_inj hw form len (·.1 < 2 ^ 16) inj (given_lt (G := Y.G) hN _) (given_lt (G := Y.G) hN _) this.2.2)))) fun a _ => ex a
include hK
theorem content_parts (T : ℕ) (v : B32 × Dig × ℕ × Bytes × (Party Y.ρ → Option Dig) × (ℕ → Pad 11) → Flow → Prop)
    (ex : ∀ a, ∃ f, v a f) : ∃ t : Bytes → Flow, ∀ a, a.2.2.1 < 2 ^ 16 ∧ (given (G := Y.G) a.2.2.2.2.1).length = T ∧ a.2.2.2.1.length = 64 ∧
      a.2.2.2.2.2 = B.read a.2.2.2.2.2 →
    v a (t (Glaze.strings ([str a.1, str a.2.1, two a.2.2.1] ++ (given (G := Y.G) a.2.2.2.2.1).map (two ·.1) ++ [a.2.2.2.1] ++
      (given (G := Y.G) a.2.2.2.2.1).map (str ·.2) ++ [padded B a.2.2.2.2.2]))) :=
  exists_table _ _ v (fun ⟨id, tag, b, mu, cms, sums⟩ ⟨id', tag', b', mu', cms', sums'⟩ ha hb e => by
    have pl (x : (ℕ → Pad 11)) : (padded B x).length < 2 ^ 61 := by
      have : B.K * (6 * 256) * width B.rules.ten ≤ B.K * (6 * 256) * 11 := Nat.mul_le_mul_left _ (by unfold width; split <;> omega)
      rw [padded, pack_length, cells_len]; omega
    dsimp only at ha hb e
    have s (id : B32) (tag : Dig) (b) (mu : Bytes) (l : List (ℕ × Dig)) (sums : (ℕ → Pad 11)) (h : mu.length = 64) :
        ∀ x ∈ [str id, str tag, two b] ++ l.map (two ·.1) ++ [mu] ++ l.map (str ·.2) ++ [padded B sums], x.length < 2 ^ 61 := fun x hx => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hx
      rcases hx with ((((rfl | rfl | rfl) | ⟨_, -, rfl⟩) | rfl) | ⟨_, -, rfl⟩) | rfl
      all_goals first | exact pl _ | omega | simp
    have := parts e (s _ _ _ _ _ _ ha.2.2.1) (s _ _ _ _ _ _ hb.2.2.1)
    generalize hp : padded B sums = p at this
    generalize hp' : padded B sums' = p' at this
    obtain ⟨this, e6⟩ := List.append_inj' this rfl
    obtain ⟨this, e5⟩ := List.append_inj' this (by simp [ha.2.1, hb.2.1])
    obtain ⟨this, e4⟩ := List.append_inj' this rfl
    obtain ⟨this, e3⟩ := List.append_inj this rfl
    simp only [List.cons.injEq, and_true] at this e4 e6
    have g : given (G := Y.G) cms = given (G := Y.G) cms' := List.ext_getElem (ha.2.1.trans hb.2.1.symm) fun n h1 h2 => by
      have a := congrArg (·[n]?) e3
      have b := congrArg (·[n]?) e5
      simp only [List.getElem?_map, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.map_some, Option.some.injEq] at a b
      exact Prod.ext (two_same (given_lt (G := Y.G) hN _ _ (List.getElem_mem h1)) (given_lt (G := Y.G) hN _ _ (List.getElem_mem h2)) a)
        (str_same b)
    rw [str_same this.1, str_same this.2.1, two_same ha.1 hb.1 this.2.2, e4, given_same g,
      ha.2.2.2.trans ((padded_same (hp.trans (e6.trans hp'.symm))).trans hb.2.2.2.symm)]) fun a _ => ex a
end

end Refine.Glaze.Play.Reader
