import NistP.GoSmall.Trace.Marks
import NistP.GoSmall.Trace.Meaning
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Factorial
/-! # Values of the unknowns -/
namespace NistP.GoSmall.Trace
variable {p : ℕ} (D : Ideal) (ι : ℕ → List ℕ) (ρ : ℕ → ZMod p) (κ : ℕ → List (List ℕ))

def mono (m : ℕ) : ZMod p := if m = 0 then 0 else (m.primeFactorsList.map ρ).prod
def Poly.eval : Poly → ZMod p
  | [] => 0
  | a :: q => a.1 * mono ρ a.2 + Poly.eval q
def DT.eval : DT → List ℕ
  | .inp h => ι h | .num n => [n] | .get q => [(q.eval ρ).val] | .out i j => (κ i).getD j [] | _ => []

theorem mono_one : mono ρ 1 = 1 := by simp [mono]
theorem mono_prime {q} (h : q.Prime) : mono ρ q = ρ q := by simp [mono, h.ne_zero, Nat.primeFactorsList_prime h]
theorem mono_mul (m k) : mono ρ (m * k) = mono ρ m * mono ρ k := by
  by_cases a : m = 0; · simp [mono, a]
  by_cases b : k = 0; · simp [mono, b]
  simp only [mono, a, b, mul_eq_zero, or_self, if_false]
  rw [((Nat.perm_primeFactorsList_mul a b).map ρ).prod_eq, List.map_append, List.prod_append]

theorem code_inj {s t : String} (e : code s = code t) : s = t := by
  have : ∀ l r : List UInt8, l.foldl (fun n x => 256 * n + x.toNat) 1 = r.foldl (fun n x => 256 * n + x.toNat) 1 → l = r := by
    have pos (l : List UInt8) : 1 ≤ l.foldl (fun n x => 256 * n + x.toNat) 1 := by induction l using List.reverseRecOn <;> simp; omega
    intro l
    induction l using List.reverseRecOn with
    | nil => intro r e; induction r using List.reverseRecOn with
      | nil => rfl
      | append_singleton r x => have := pos r; simp at e; omega
    | append_singleton l y ih => intro r e; induction r using List.reverseRecOn with
      | nil => have := pos l; simp at e; omega
      | append_singleton r x =>
        simp only [List.foldl_append, List.foldl_cons, List.foldl_nil] at e
        have := x.toNat_lt; have := y.toNat_lt
        rw [ih r (by omega), UInt8.toNat_inj.1 (show y.toNat = x.toNat by omega)]
  exact String.toByteArray_inj.1 (ByteArray.ext (Array.ext' (this _ _ e)))

theorem Poly.same_eq : ∀ {a b : Poly}, a.same b → a = b
  | [], [], _ => rfl
  | (_, _) :: _, (_, _) :: _, e => by simp only [same, Bool.and_eq_true, Nat.beq_eq] at e; rw [e.1, e.2.1, same_eq e.2.2]
theorem DT.same_eq {a b : DT} (e : a.same b) : a = b ∧ a.good := by
  cases a <;> cases b <;> simp_all [same, good]; exact Poly.same_eq e
theorem sames_eq : ∀ {a b}, sames a b → a = b ∧ a.all (·.good)
  | [], [], _ => ⟨rfl, rfl⟩
  | _ :: _, _ :: _, e => by
    simp only [sames, Bool.and_eq_true, List.all_cons] at e ⊢
    exact ⟨by rw [(DT.same_eq e.1).1, (sames_eq e.2).1], (DT.same_eq e.1).2, (sames_eq e.2).2⟩

theorem Poly.eval_add : ∀ a b : Poly, (a.add p b).eval ρ = a.eval ρ + b.eval ρ
  | [], _ => by simp [add, eval]
  | (c, m) :: a, b => by
    induction b with
    | nil => simp [add, addTo, eval]
    | cons x b ih =>
      simp only [add, addTo, Bool.cond_eq_ite, Nat.beq_eq] at ih ⊢
      split
      · rename_i e
        split
        · rename_i z
          have : (c : ZMod p) + x.1 = 0 := by rw [← Nat.cast_add, ← ZMod.natCast_mod, z, Nat.cast_zero]
          simp only [eval, eval_add a, ← e]; linear_combination (-mono ρ m) * this
        · simp only [eval, eval_add a, ← e, ZMod.natCast_mod, Nat.cast_add]; ring
      · split <;> simp only [eval, eval_add a, ih] <;> ring

theorem Poly.eval_sub [NeZero p] (a b : Poly) : (a.sub p b).eval ρ = a.eval ρ - b.eval ρ := by
  have : ∀ b : Poly, (b.neg p).eval ρ = -b.eval ρ := by
    intro b; induction b with
    | nil => simp [neg, eval]
    | cons x b ih => simp only [neg, eval, ih]; rw [Nat.cast_sub (Nat.mod_lt _ (NeZero.pos p)).le]; simp; ring
  rw [sub, eval_add, this]; ring

theorem Poly.eval_times {g} : ∀ {a b : Poly}, times p g a b → b.eval ρ = g * a.eval ρ
  | [], [], _ => by simp [eval]
  | (_, _) :: _, (_, _) :: _, e => by
    simp only [times, Bool.and_eq_true, Nat.beq_eq] at e
    simp only [eval, eval_times e.2.2, ← e.1, ← e.2.1, ZMod.natCast_mod, Nat.cast_mul]; ring

/-- What atom number `i` with the name `q` stands for. -/
def Atom.Is (i q : ℕ) : Atom → Prop
  | .poly r => q.Prime ∧ ρ q = r.eval ρ
  | .cast d => q.Prime ∧ ρ q = (((d.eval ι ρ κ).headD 0 : ℕ) : ZMod p)
  | .call f l => κ i = D.fn f (l.map (·.eval ι ρ κ))

section
variable {ρ κ} {σ : ℕ → ZMod p} {μ : ℕ → List (List ℕ)} {c i : ℕ} (c0 : c ≠ 0) (h : ∀ r, r.Prime → r ∣ c → ρ r = σ r) (h' : ∀ k < i, κ k = μ k)
include c0 h
theorem Poly.eval_congr : ∀ q : Poly, q.divides c → q.eval ρ = q.eval σ
  | [], _ => rfl
  | (_, m) :: q, e => by
    simp only [divides, Bool.and_eq_true, Nat.beq_eq] at e
    simp only [eval, eval_congr q e.2, mono]
    rw [List.map_congr_left fun r hr => h r (Nat.prime_of_mem_primeFactorsList hr) ((Nat.dvd_of_mem_primeFactorsList hr).trans (Nat.dvd_of_mod_eq_zero e.1))]
include h'
theorem DT.eval_congr (d : DT) (e : d.under c i) : d.eval ι ρ κ = d.eval ι σ μ := by
  cases d <;> simp only [eval]
  · rw [Poly.eval_congr c0 h _ e]
  · rw [h' _ (Nat.blt_eq ▸ e)]
end

theorem product_lt {q r} (hr : r.Prime) : ∀ l, product q l ≠ 0 → r ∣ product q l → r < q
  | [], _, d => absurd (Nat.dvd_one.1 d) hr.ne_one
  | a :: l, z, d => by
    simp only [product, Bool.cond_eq_ite, Nat.blt_eq] at z d
    split at z; swap; · exact absurd rfl z
    rw [if_pos ‹_›] at d
    rcases (Nat.Prime.dvd_mul hr).1 d with d | d
    · exact (Nat.le_of_dvd (Nat.pos_of_ne_zero (left_ne_zero_of_mul z)) d).trans_lt ‹_›
    · exact product_lt hr l (right_ne_zero_of_mul z) d

theorem prime_of {q} (a : 4096 < q) (b : q < 16777216) (c : Nat.gcd q (factorial 4096) = 1) : q.Prime := by
  have f : ∀ n, factorial n = n.factorial := fun n => by induction n <;> simp [factorial, Nat.factorial, *]
  by_contra h
  have := Nat.minFac_sq_le_self (by omega) h
  have := (Nat.coprime_factorial_iff (by omega)).1 (f _ ▸ c : q.Coprime (Nat.factorial 4096))
  have := Nat.pow_le_pow_left this.le 2
  omega

/-- The entries from `i` on are in order. -/
theorem from_spec {T : Book} : ∀ {n i last}, T.from n (i, last) → ∀ k < n, ∃ l, last ≤ l ∧ (T.atom (i + k)).fine (i + k) l ∧
    ∀ j < k, (T.atom (i + j)).name ≤ l
  | n + 1, i, last, e, k, hk => by
    simp only [Book.from, Book.turn, Bool.cond_eq_ite, Option.any_eq_true, Option.ite_none_right_eq_some, Option.some.injEq] at e
    obtain ⟨_, ⟨f, rfl⟩, e⟩ := e
    cases k with
    | zero => exact ⟨last, le_rfl, f, nofun⟩
    | succ k =>
      obtain ⟨l, a, b, c⟩ := from_spec e k (by omega)
      have : last < (T.atom i).name := by simp only [Entry.fine, Bool.and_eq_true, Nat.blt_eq] at f; exact f.1
      refine ⟨l, by omega, by rwa [Nat.add_right_comm, Nat.add_assoc] at b, fun j hj => ?_⟩
      cases j with
      | zero => exact a
      | succ j => have := c j (by omega); rwa [Nat.add_right_comm, Nat.add_assoc] at this

theorem exists_values (T : Book) (h : T.fine) : ∃ (ρ : ℕ → ZMod p) (κ : ℕ → List (List ℕ)), ∀ i < T.count, (T.atom i).atom.Is D ι ρ κ i (T.atom i).name := by
  simp only [Book.fine, Bool.and_eq_true] at h
  have w := from_spec h.2
  simp only [Nat.zero_add] at w
  suffices ∀ n ≤ T.count, ∃ (ρ : ℕ → ZMod p) (κ : ℕ → List (List ℕ)), ∀ i < n, (T.atom i).atom.Is D ι ρ κ i (T.atom i).name from this _ le_rfl
  intro n
  induction n with
  | zero => exact fun _ => ⟨0, fun _ => [], nofun⟩
  | succ n ih =>
    intro hn
    obtain ⟨ρ, κ, H⟩ := ih (by omega)
    obtain ⟨ln, -, fn, bn⟩ := w n hn
    generalize en : T.atom n = e at fn
    let σ := Function.update ρ e.name (match e.atom with | .poly r => r.eval ρ | .cast d => (((d.eval ι ρ κ).headD 0 : ℕ) : ZMod p) | _ => 0)
    let μ := Function.update κ n (match e.atom with | .call f l => D.fn f (l.map (·.eval ι ρ κ)) | _ => [])
    have top : ln < e.name := by simp only [Entry.fine, Bool.and_eq_true, Nat.blt_eq] at fn; exact fn.1
    refine ⟨σ, μ, fun i hi => ?_⟩
    obtain ⟨l, l0, f, -⟩ := w i (by omega)
    have le : (T.atom i).name ≤ e.name ∧ (i < n → (T.atom i).name < e.name) := by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with c | rfl
      · have := bn i c; omega
      · exact ⟨en ▸ le_rfl, fun c => absurd c (lt_irrefl _)⟩
    have old := fun c => H i c
    have now : i = n → T.atom i = e := fun c => c ▸ en
    generalize T.atom i = x at *
    simp only [Entry.fine, Bool.and_eq_true, Nat.blt_eq] at f
    have c0 := f.2.1.ne'
    have same : ∀ r, r.Prime → r ∣ product x.name x.factors ^ 24 → ρ r = σ r := fun r hr d => by
      have := product_lt hr _ (by rintro z; simp [z] at c0) (hr.dvd_of_dvd_pow d)
      exact (Function.update_of_ne (by omega) ..).symm
    have same' : ∀ k < i, κ k = μ k := fun k hk => (Function.update_of_ne (by omega) ..).symm
    have g := f.2.2
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with c | c
    · have := old c
      have a : σ x.name = ρ x.name := Function.update_of_ne (le.2 c).ne ..
      have b : μ i = κ i := Function.update_of_ne c.ne ..
      revert this g
      cases x.atom <;> simp only [Atom.Is, Bool.and_eq_true, List.all_eq_true] <;> intro t g
      · rw [a, ← Poly.eval_congr c0 same _ t.1]; exact g
      · rw [a, ← DT.eval_congr ι c0 same same' _ t.1]; exact g
      · rw [b, g, List.map_congr_left fun d hd => DT.eval_congr ι c0 same same' d (t d hd)]
    · obtain rfl := now c
      subst c
      have a : σ x.name = _ := Function.update_self ..
      have b : μ i = _ := Function.update_self ..
      revert a b g
      cases x.atom <;> simp only [Atom.Is, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq, Nat.beq_eq] <;> intro g a b
      · exact ⟨prime_of (by omega) g.2.1 g.2.2, by rw [a, Poly.eval_congr c0 same _ g.1]⟩
      · exact ⟨prime_of (by omega) g.2.1 g.2.2, by rw [a, DT.eval_congr ι c0 same same' _ g.1]⟩
      · rw [b, List.map_congr_left fun d hd => DT.eval_congr ι c0 same same' d (g d hd)]

/-- What the run relies on. -/
structure Oracle.Right (O : Oracle) : Prop where
  poly : ∀ {r y}, O.look (.poly r) = some y → r.eval ρ = (r.headD default).1 * mono ρ y.2
  cast : ∀ {d y}, O.look (.cast d) = some y → mono ρ y.2 = (((d.eval ι ρ κ).headD 0 : ℕ) : ZMod p)
  call : ∀ {f l y}, O.look (.call f l) = some y → κ y.1 = D.fn f (l.map (·.eval ι ρ κ))
  once : ∀ {f l g r y z}, O.look (.call f l) = some y → O.look (.call g r) = some z → y.1 = z.1 → f = g ∧ l = r
  good : ∀ {f l y}, O.look (.call f l) = some y → l.all (·.good)
  put : ∀ {v q}, O.put v q → O.value v = q

theorem among_spec {T : Book} {a y} : ∀ {l s}, T.among p a l s = some y → y.1 < T.count ∧ (T.atom y.1).name = y.2 ∧ (T.atom y.1).atom.fits p a
  | _ :: l, s, e => by
    simp only [Book.among, forced_eq, forcedC, Bool.cond_eq_ite, Bool.and_eq_true, Nat.blt_eq] at e
    split at e
    · cases e; exact ⟨‹_ ∧ _›.1, rfl, ‹_ ∧ _›.2⟩
    · split at e; · cases e
      exact among_spec e

theorem right_of {T : Book} (H : ∀ i < T.count, (T.atom i).atom.Is D ι ρ κ i (T.atom i).name) : (T.oracle p).Right D ι ρ κ := by
  have call {f l y} (e : (T.oracle p).look (.call f l) = some y) : (T.atom y.1).atom = .call f l ∧ l.all (·.good) := by
    have := (among_spec e).2.2
    revert this
    cases (T.atom y.1).atom <;> simp only [Atom.fits, Bool.and_eq_true, Nat.beq_eq, Bool.false_eq_true, false_imp_iff]
    exact fun t => ⟨by rw [code_inj t.1, (sames_eq t.2).1], (sames_eq t.2).1 ▸ (sames_eq t.2).2⟩
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun a b e => ?_, fun e => (call e).2, fun e => Poly.same_eq e⟩
  iterate 2
    obtain ⟨a, b, c⟩ := among_spec e
    have := H _ a
    revert this c
    cases (T.atom _).atom <;> simp only [Atom.fits, Atom.Is, Bool.false_eq_true, false_imp_iff, b]
    intro c t
    first | rw [Poly.eval_times ρ c, mono_prime ρ t.1, t.2] | rw [mono_prime ρ t.1, t.2, (DT.same_eq c).1]
  · have := H _ (among_spec e).1
    rwa [(call e).1] at this
  · have := (call a).1.symm.trans (e ▸ (call b).1)
    cases this; exact ⟨rfl, rfl⟩

/-- What the checker knows of the functions on data. -/
structure Ideal.Basic (p : ℕ) : Prop where
  set : ∀ n, D.fn "set" [[n]] = [[n]]
  table : ∀ l, D.fn "table" l = [l.flatten]
  residue : ∀ a : ZMod p, D.pre "set" [[a.val]]

variable {D ι ρ κ} {O : Oracle} (H : O.Right D ι ρ κ)
include H

theorem factor_eval {q x} (e : factor O q = some x) : x.1 * mono ρ x.2 = q.eval ρ := by
  match q with
  | [] => cases e; simp [Poly.eval]
  | (c, m) :: q =>
    simp only [factor, Bool.cond_eq_ite, Bool.and_eq_true, List.isEmpty_iff] at e
    split at e
    · rename_i z; cases e; rw [z.1]; simp [Poly.eval]
    · obtain ⟨y, h, rfl⟩ := Option.map_eq_some_iff.1 e
      exact (H.poly h).symm

theorem mul_eval {a b r} (e : Poly.mul O p a b = some r) : r.eval ρ = a.eval ρ * b.eval ρ := by
  simp only [Poly.mul, Bool.cond_eq_ite, Nat.beq_eq] at e
  split at e
  · rename_i z; cases e; rw [Poly.same_eq z]; simp [Poly.eval, mono_one]
  split at e; · cases e
  split at e; · cases e
  rename_i x m hx _ y k hy
  rw [← factor_eval H hx, ← factor_eval H hy]
  split at e <;> cases e
  · rename_i z
    have : (x : ZMod p) * y = 0 := by rw [← Nat.cast_mul, ← ZMod.natCast_mod, z, Nat.cast_zero]
    simp only [Poly.eval]; linear_combination (-(mono ρ m * mono ρ k)) * this
  · simp only [Poly.eval, mono_mul, ZMod.natCast_mod, Nat.cast_mul]; ring

theorem castOf_eval [NeZero p] {d q} (e : castOf O p d = some q) : q.eval ρ = (((d.eval ι ρ κ).headD 0 : ℕ) : ZMod p) := by
  cases d <;> simp only [castOf, Option.map_eq_some_iff, Option.some.injEq, reduceCtorEq, Bool.cond_eq_ite, Nat.beq_eq] at e
  case num k =>
    subst e; split
    · rename_i z; simp only [Poly.eval, DT.eval, List.headD_cons]; rw [← ZMod.natCast_mod, z, Nat.cast_zero]
    · simp [Poly.eval, DT.eval, mono_one]
  case get => subst e; simp [DT.eval]
  all_goals obtain ⟨y, h, rfl⟩ := e; simp [Poly.eval, H.cast h]

theorem callOf_eval (B : D.Basic p) {f j l} (g : (callOf O f j l).good) : (callOf O f j l).eval ι ρ κ = (D.fn f (l.map (·.eval ι ρ κ))).getD j [] := by
  unfold callOf at g ⊢
  split
  · rename_i d e
    rw [e] at g
    simp only [Bool.cond_eq_ite, Nat.beq_eq] at g ⊢
    split; swap; · simp [*, DT.good] at g
    subst j
    unfold plain at e
    split at e <;> simp only [Bool.cond_eq_ite, Nat.beq_eq, Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq] at e <;>
      obtain ⟨c, rfl⟩ := e <;> rw [code_inj c] <;> simp [DT.eval, B.set]
  · rename_i e
    rw [e] at g
    split
    · rw [DT.eval, H.call ‹_›]
    · simp [*, DT.good] at g

end NistP.GoSmall.Trace
