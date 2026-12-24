import NistP.Cores.P521Avx2.Retab
import NistP.Cores.P521Avx2.NarrowSound
/-! # `retab` keeps the function -/
namespace NistP.Halves
open Isa Isa.Sym

variable {F : Calls} {σ τ : Nat → W}

def Dep.Is (σ : Nat → W) (w : W) (x : Dep) : Prop := (σ x.m).toNat < 32 ∧ w = x.tab.getD (σ x.m).toNat 0

def Deps (σ : Nat → W) (d : Trie Dep) : Prop := ∀ k x, d.get k = some x → x.Is σ (σ k)

/-- Every node among the atoms has a table over `m`. -/
def Over (d : Trie Dep) (m : Nat) (l : List Atom) : Prop := ∀ k, .n k ∈ l → ∃ x, d.get k = some x ∧ x.m = m

theorem common_some {d m} : ∀ {l : List Atom} {y}, common d l (some y) = some m → y = m ∧ Over d m l
  | [], _, e => ⟨by cases e; rfl, nofun⟩
  | .c _ :: r, _, e => by
    obtain ⟨a, b⟩ := common_some (l := r) e
    exact ⟨a, fun k hk => b k (by simpa using hk)⟩
  | .n j :: r, y, e => by
    simp only [common] at e
    cases g : d.get j with
    | none => rw [g] at e; cases e
    | some x =>
      rw [g] at e
      dsimp only at e
      split at e
      · rename_i q
        obtain ⟨a, b⟩ := common_some (l := r) e
        refine ⟨a, fun k hk => ?_⟩
        rcases List.mem_cons.1 hk with h | h
        · cases h; exact ⟨x, g, q.trans a⟩
        · exact b k h
      · cases e

theorem common_none {d m} : ∀ {l : List Atom}, common d l none = some m → Over d m l ∧ ∃ k, .n k ∈ l
  | [], e => by cases e
  | .c _ :: r, e => by
    obtain ⟨a, k, b⟩ := common_none (l := r) e
    exact ⟨fun k hk => a k (by simpa using hk), k, List.mem_cons_of_mem _ b⟩
  | .n j :: r, e => by
    simp only [common] at e
    cases g : d.get j with
    | none => rw [g] at e; cases e
    | some x =>
      rw [g] at e
      obtain ⟨a, b⟩ := common_some (l := r) e
      refine ⟨fun k hk => ?_, j, List.mem_cons_self ..⟩
      rcases List.mem_cons.1 hk with h | h
      · cases h; exact ⟨x, g, a⟩
      · exact b k h

theorem catNat_on : ∀ {l : List Slice}, (∀ a ∈ l.map (·.src), a.eval σ = a.eval τ) → catNat σ l = catNat τ l
  | [], _ => Eq.refl _
  | s :: r, h => by
    simp only [catNat, h s.src (List.mem_cons_self ..), catNat_on fun a m => h a (List.mem_cons_of_mem _ m)]

theorem pureVal_on {s : Stmt} (h : ∀ a ∈ s.atoms, a.eval σ = a.eval τ) : pureVal σ s = pureVal τ s := by
  cases s with
  | op o a b c => simp only [pureVal, h a (by simp [Stmt.atoms]), h b (by simp [Stmt.atoms]), h c (by simp [Stmt.atoms])]
  | cat l => simp only [pureVal, catEval, catNat_on h]
  | sel x alts =>
    simp only [pureVal, h x (List.mem_cons_self ..), List.getD]
    cases g : alts[(x.eval τ).toNat]? with
    | none => rfl
    | some y => exact h y (List.mem_cons_of_mem _ (List.mem_of_getElem? g))
  | app => rfl
  | assert => rfl

theorem digits_getD {α : Type} (f : Nat → α) (z : α) {v : Nat} (h : v < 32) : (digitsUpTo32.map f).getD v z = f v := by
  simp [digitsUpTo32, List.getD, List.getElem?_range h]

theorem table_is {d m i} {s : Stmt} (h : Deps σ d) (e : common d s.atoms none = some m) (a : σ i = pureVal σ s) :
    Dep.Is σ (σ i) ⟨m, digitsUpTo32.map fun v => pureVal (valueAt d v) s⟩ := by
  obtain ⟨o, k, hk⟩ := common_none e
  obtain ⟨x, g, rfl⟩ := o k hk
  have lt := (h k x g).1
  refine ⟨lt, ?_⟩
  show σ i = _
  rw [digits_getD _ _ lt, a]
  refine pureVal_on fun t ht => ?_
  cases t with
  | c v => rfl
  | n j =>
    obtain ⟨y, gy, q⟩ := o j ht
    show σ j = valueAt d _ j
    rw [valueAt, gy, ← q]
    exact (h j y gy).2

theorem retabStmt_sound {d i} {s : Stmt} (h : Deps σ d) (a : s.Sat F σ i) :
    (retabStmt d i s).1.Sat F σ i ∧ (retabStmt d i s).1.width = s.width ∧
      ∀ x, (retabStmt d i s).2 = some x → x.Is σ (σ i) := by
  cases s with
  | app => exact ⟨a, Eq.refl _, nofun⟩
  | assert => exact ⟨a, Eq.refl _, nofun⟩
  | op o x y z =>
    simp only [retabStmt]
    split
    · rename_i m e
      exact ⟨a, Eq.refl _, fun _ q => by cases q; exact table_is h e a⟩
    · split
      case h_3 k b c q =>
        cases q
        dsimp only
        split
        · rename_i t
          obtain ⟨u, g, t⟩ := Option.any_eq_true _ _ |>.mp t
          obtain ⟨lt, v⟩ := h k u g
          have n : σ k ≠ 0 := by rw [v]; simpa using List.all_eq_true.1 t _ (List.mem_range.2 lt)
          refine ⟨?_, Eq.refl _, nofun⟩
          show σ i = catEval σ _
          rw [show σ i = (if σ k = 0 then z.eval σ else y.eval σ) from a, if_neg n]
          simp [catEval, catNat, Nat.mod_eq_of_lt (y.eval σ).isLt]
        · exact ⟨a, Eq.refl _, nofun⟩
      case h_4 => exact ⟨a, Eq.refl _, nofun⟩
      all_goals (rename_i q; cases q)
  | cat l =>
    simp only [retabStmt]
    split
    · rename_i m e
      exact ⟨a, Eq.refl _, fun _ q => by cases q; exact table_is h e a⟩
    · refine ⟨a, Eq.refl _, fun x q => ?_⟩
      dsimp only at q
      split at q <;> cases q
      rename_i b
      have lt : catNat σ l < 32 := by
        unfold isDigit at b
        split at b
        · rename_i x lo v k _
          obtain rfl : v = 1 := by simpa using b
          have h1 : ((x.eval σ).toNat >>> lo) % 2 ^ 4 < 2 ^ 4 := Nat.mod_lt _ (by decide)
          have h2 : 1 % 2 ^ k ≤ 1 := Nat.mod_le _ _
          show ((x.eval σ).toNat >>> lo) % 2 ^ 4 + 2 ^ 4 * (1 % 2 ^ k + 2 ^ k * 0) < 32
          omega
        · have := catNat_lt (τ := σ) l
          rwa [show bits l = 5 by simpa using b] at this
      have v : (σ i).toNat < 32 := by
        rw [show σ i = _ from a, catEval, BitVec.toNat_ofNat]; omega
      refine ⟨v, ?_⟩
      show σ i = _
      rw [digits_getD _ _ v, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  | sel x alts =>
    simp only [retabStmt]
    split
    · rename_i m e
      exact ⟨a, Eq.refl _, fun _ q => by cases q; exact table_is h e a⟩
    · cases x with
      | c v => exact ⟨a, Eq.refl _, nofun⟩
      | n k =>
        dsimp only
        cases g : d.get k with
        | none => exact ⟨a, Eq.refl _, nofun⟩
        | some y =>
          refine ⟨?_, Eq.refl _, nofun⟩
          obtain ⟨lt, v⟩ := h k y g
          show σ i = Atom.eval σ (List.getD _ (σ y.m).toNat _)
          rw [digits_getD _ _ lt, ← v]
          exact a

theorem retabBody_sound : ∀ (l : List Stmt) (d : Trie Dep) (i : Nat) (acc : List Stmt), Deps σ d → Sat F σ i l →
    ∃ n, retabBody l d i acc = acc.reverse ++ n ∧ Sat F σ i n ∧ width n = width l
  | [], _, _, _, _, _ => ⟨[], by simp [retabBody], trivial, Eq.refl _⟩
  | s :: r, d, i, acc, h, a => by
    obtain ⟨h1, h2, h3⟩ := retabStmt_sound h a.1
    have hm : Deps σ (match (retabStmt d i s).2 with | some k => d.set i k | none => d) := by
      split
      · rename_i k e
        intro j x g
        rw [Trie.get_set] at g
        split at g
        · cases g; subst j; exact h3 _ e
        · exact h j x g
      · exact h
    obtain ⟨n, e, t, w⟩ := retabBody_sound r _ (i + s.width) ((retabStmt d i s).1 :: acc) hm a.2
    refine ⟨(retabStmt d i s).1 :: n, e.trans (by simp), ⟨h1, h2 ▸ t⟩, ?_⟩
    simp only [width, h2, w]

/-- STATUS: Rewriting choices whose index depends on a five-bit word as choices by that word does not change the function. -/
theorem retab_sound {F f g} (e : retab f = some g) (x : List W) : g.eval F x = f.eval F x := by
  unfold retab at e
  dsimp only at e
  cases c : wfBody f.nIn f.body && wfBody f.nIn (retabBody f.body .nil f.nIn []) &&
    f.outs.all (·.lt (f.nIn + width f.body)) <;> rw [c] at e
  · cases e
  simp only [Bool.and_eq_true] at c
  obtain ⟨n, e1, s, w⟩ := retabBody_sound (F := F) (σ := f.nodes F.fn x) f.body .nil f.nIn []
    (fun _ _ h => by simp at h) (f.nodes_sat F x c.1.1)
  simp only [List.reverse_nil, List.nil_append] at e1
  rw [e1] at e c
  rw [Word.flatten_sound (Word.Inlines.nil F) e]
  have ag := sat_agree n f.nIn c.1.2 s (Fn.nodes_sat F ⟨f.nIn, n, f.outs⟩ x c.1.2) fun k hk => by
    rw [f.nodes_in F x k hk, Fn.nodes_in F ⟨f.nIn, n, f.outs⟩ x k hk]
  rw [w] at ag
  exact List.map_congr_left fun a ha => (atom_agree ag (List.all_eq_true.1 c.2 a ha)).symm

end NistP.Halves
