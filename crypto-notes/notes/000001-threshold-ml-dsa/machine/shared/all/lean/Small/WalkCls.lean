import Small.WalkMem
/-! Classes, where paths join. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir
attribute [local irreducible] load store
variable {x : Scope} {E E0 : Num} {s : Ir.St} {m : State}

/-- The numbers of the classes are tags, or distinct multiples of 4 above 0 and below n. -/
structure Cls.Ok (cl : Cls) (n : Nat) : Prop where
  top : n % 4 = 0 ∧ 0 < n
  has : ∀ c ∈ cl, c.1 < 2 ^ 72 ∧ (c.1 % 4 = 0 → 0 < c.1 ∧ c.1 < n)
  apart : cl.Pairwise fun c d => c.1 % 4 = 0 → c.1 ≠ d.1
theorem classes_spec (E : Num) (k h n : Nat) (hn : n % 4 = 0) : (classes E k h n).2.2 = n + 4 * k ∧
    (∀ c ∈ (classes E k h n).1, (c.1 % 4 ≠ 0 ∧ c.1 < 2 ^ 72) ∨ (n ≤ c.1 ∧ c.1 < n + 4 * k ∧ c.1 % 4 = 0)) ∧
    (classes E k h n).1.Pairwise fun c d => c.1 % 4 = 0 → c.1 ≠ d.1 := by
  induction k generalizing h n with
  | zero => exact ⟨rfl, nofun, .nil⟩
  | succ k ih =>
    simp only [classes, force_eq]
    generalize digits (h >>> 16 % 65536) (h >>> 32) = xs
    generalize digits (xs.2 % 65536) (xs.2 >>> 16) = ls
    obtain ⟨a, b, c⟩ := ih ls.2 (n + 4) (by omega)
    have o : E.first xs.1 ls.1 < 2 ^ 72 := by
      unfold Num.first; split; exact fget_lt; exact fget_lt; decide
    generalize E.first xs.1 ls.1 = old at o ⊢
    have g : ((if h % 65536 = 1 ∧ tagged old = true then old else n) % 4 ≠ 0 ∧ (if h % 65536 = 1 ∧ tagged old = true then old else n) < 2 ^ 72) ∨
        (if h % 65536 = 1 ∧ tagged old = true then old else n) = n := by
      split
      · rename_i j; exact .inl ⟨tagged_iff.1 j.2, o⟩
      · exact .inr rfl
    generalize (if h % 65536 = 1 ∧ tagged old = true then old else n) = z at g ⊢
    refine ⟨by omega, fun d hd => ?_, List.pairwise_cons.2 ⟨fun d hd => ?_, c⟩⟩
    · rcases List.mem_cons.1 hd with rfl | hd
      · dsimp only; omega
      · have := b d hd; omega
    · have := b d hd; dsimp only; omega
theorem classes_ok (p : Pos) (E0 : Num) : (p.classes E0).1.Ok (p.classes E0).2.1 ∧ (p.classes E0).2.1 < 2 ^ 64 := by
  obtain ⟨a, b, c⟩ := classes_spec E0 (p.H % 65536) (p.H >>> 16) 4 rfl
  simp only [Pos.classes]
  exact ⟨⟨by omega, fun d hd => by have := b d hd; omega, c⟩, by omega⟩
theorem fit_val {val : Nat → Nat} (y : Val x val E s m) (cl : Cls) (hp : cl.Pairwise fun c d => c.1 % 4 = 0 → c.1 ≠ d.1)
    (e : cl.fit E = true) : ∃ w, ∀ c ∈ cl, (∀ v ∈ c.2.1, s.var v = x.den w c.1) ∧
      ∀ l ∈ c.2.2, x.loc m l = x.den w c.1 ∧ (96 ≤ l → 8 * (l - 96) + 8 ≤ x.gap) := by
  induction cl with
  | nil => exact ⟨val, nofun⟩
  | cons c cl ih =>
    obtain ⟨k, xs, ls⟩ := c
    rw [Cls.fit, List.all_cons, Bool.and_eq_true] at e
    obtain ⟨w, hw⟩ := ih (List.pairwise_cons.1 hp).2 e.2
    have e1 := e.1
    dsimp only at e1
    generalize ho : (if tagged k = true then k else E.first xs ls) = old at e1
    simp only [Bool.and_eq_true, bne_iff_ne, List.all_eq_true, beq_iff_eq] at e1
    have here : ∀ w, x.den w k = x.den val old → (∀ v ∈ xs, s.var v = x.den w k) ∧
        ∀ l ∈ ls, x.loc m l = x.den w k ∧ (96 ≤ l → 8 * (l - 96) + 8 ≤ x.gap) := fun w j =>
      ⟨fun v i => by rw [j, ← e1.1.2 v i]; exact y.var v (e1.1.2 v i ▸ e1.1.1),
        fun l i => by rw [j, ← e1.2 l i]; exact y.loc l (e1.2 l i ▸ e1.1.1)⟩
    by_cases t : k % 4 = 0
    · refine ⟨upd w k (x.den val old), fun d hd => ?_⟩
      rcases List.mem_cons.1 hd with rfl | hd
      · exact here _ (by rw [Scope.den, if_neg (by omega), if_neg (by omega), if_neg (by omega), upd, if_pos rfl])
      · have g : x.den (upd w k (x.den val old)) d.1 = x.den w d.1 := by
          have := (List.pairwise_cons.1 hp).1 d hd t
          simp only [Scope.den, upd, if_neg (Ne.symm this)]
        rw [g]; exact hw d hd
    · refine ⟨w, fun d hd => ?_⟩
      rcases List.mem_cons.1 hd with rfl | hd
      · rw [if_pos (tagged_iff.2 t)] at ho
        exact here _ (ho ▸ x.den_tag _ _ t)
      · exact hw d hd
theorem num_from (all cl : Cls) (hs : ∀ c ∈ cl, c ∈ all) (hb : ∀ c ∈ all, c.1 < 2 ^ 72) (n : Nat) (E : Num) (hn : E.n = n)
    (hA : ∀ v, fget E.A v = 0 ∨ ∃ c ∈ all, fget E.A v = c.1 ∧ v ∈ c.2.1) (hB : ∀ l, fget E.B l = 0 ∨ ∃ c ∈ all, fget E.B l = c.1 ∧ l ∈ c.2.2) :
    let E' := cl.foldl (fun E (k, xs, ls) => ⟨xs.foldl (fset · · k) E.A, ls.foldl (fset · · k) E.B, n⟩) E
    E'.n = n ∧ (∀ v, fget E'.A v = 0 ∨ ∃ c ∈ all, fget E'.A v = c.1 ∧ v ∈ c.2.1) ∧
      ∀ l, fget E'.B l = 0 ∨ ∃ c ∈ all, fget E'.B l = c.1 ∧ l ∈ c.2.2 := by
  induction cl generalizing E with
  | nil => exact ⟨hn, hA, hB⟩
  | cons c cl ih =>
    have i := hs c List.mem_cons_self
    refine ih (fun d hd => hs d (List.mem_cons_of_mem _ hd)) _ rfl (fun v => ?_) fun l => ?_
    · show fget (c.2.1.foldl (fset · · c.1) E.A) v = 0 ∨ ∃ d ∈ all, fget (c.2.1.foldl (fset · · c.1) E.A) v = d.1 ∧ _
      rw [fget_foldl _ (hb c i)]
      split
      · exact .inr ⟨c, i, rfl, ‹_›⟩
      · exact hA v
    · show fget (c.2.2.foldl (fset · · c.1) E.B) l = 0 ∨ ∃ d ∈ all, fget (c.2.2.foldl (fset · · c.1) E.B) l = d.1 ∧ _
      rw [fget_foldl _ (hb c i)]
      split
      · exact .inr ⟨c, i, rfl, ‹_›⟩
      · exact hB l
theorem Inv.fit {cl : Cls} {n : Nat} (h : Inv x E s m) (hc : cl.Ok n) (hn : n < 2 ^ 64) (e : cl.fit E = true) : Inv x (cl.num n) s m := by
  obtain ⟨b, val, y⟩ := h
  obtain ⟨w, hw⟩ := fit_val y cl hc.apart e
  obtain ⟨p, q, r⟩ := num_from cl cl (fun _ k => k) (fun c k => (hc.has c k).1) n ⟨0, 0, n⟩ rfl (fun _ => .inl fget_zero) fun _ => .inl fget_zero
  change (cl.num n).n = n at p
  have has : ∀ {k}, (k = 0 ∨ ∃ c ∈ cl, k = c.1) → (cl.num n).Has k := fun {k} g => by
    have := hc.top
    rcases g with rfl | ⟨c, i, rfl⟩
    · exact ⟨by decide, fun _ => by rw [p]; exact this.2⟩
    · exact ⟨(hc.has c i).1, fun j => by rw [p]; exact ((hc.has c i).2 j).2⟩
  refine ⟨b, w, fun v k => ?_, fun l k => ?_, by have := hc.top; omega, fun v => has ((q v).imp id fun ⟨c, i, j, _⟩ => ⟨c, i, j⟩),
    fun l => has ((r l).imp id fun ⟨c, i, j, _⟩ => ⟨c, i, j⟩)⟩
  · obtain ⟨c, i, j, g⟩ := (q v).resolve_left k
    exact j ▸ (hw c i).1 v g
  · obtain ⟨c, i, j, g⟩ := (r l).resolve_left k
    exact j ▸ (hw c i).2 l g

end Small
