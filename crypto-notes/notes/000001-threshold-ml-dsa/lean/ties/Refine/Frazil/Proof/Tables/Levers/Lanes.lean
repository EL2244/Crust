import Refine.Frazil.Statement.Levers
import Refine.Frazil.Proof.Tables.Values.Scripts
/-! # Scripts on vectors of lanes -/
namespace Refine.Frazil.Tables.Proof
open Aeneas Aeneas.Std Result Rust frazil
open frazil.tables.levers (Lanes)
open _root_.MoulinCores.Circuits (Bit)
variable {α C B S D : Type}

/-- What the script x returns from the state c keeps all values and meets P. -/
abbrev Wt (all : C → D → Bit → Prop) (x : StateT C Result α) (c : C) (P : C → α → Prop) : Prop := Tr False all (fun _ => True) x c P
variable {all : C → D → Bit → Prop} {x : StateT C Result α} {c : C} {P Q : C → α → Prop}
theorem Wt.of (h : ∀ r, x c = ok r → Le all c r.2 ∧ P r.2 r.1) : Wt all x c P := fun _ => ⟨False.elim, fun r e => ⟨trivial, h r e⟩⟩
theorem Wt.out (h : Wt all x c P) {r} (e : x c = ok r) : Le all c r.2 ∧ P r.2 r.1 := ((h trivial).2 r e).2
theorem Wt.and (h : Wt all x c P) {all' : C → Unit → Bit → Prop} (h' : Wt all' x c Q) : Wt all x c fun c' r => P c' r ∧ Q c' r :=
  .of fun _ e => ⟨(h.out e).1, (h.out e).2, (h'.out e).2⟩
/-- No values are tracked. -/
abbrev Any : C → Unit → Bit → Prop := fun _ _ _ => True
theorem Wt.any : Wt Any x c fun _ _ => True := .of fun _ _ => ⟨fun _ _ _ => trivial, trivial⟩
/-- What holds in each of n runs holds in all. -/
theorem Wt.runs {H : ℕ → C → B → Bit → Prop} {P : ℕ → C → α → Prop} {n : ℕ} (h0 : 0 < n)
    (h : ∀ i < n, Tr False (H i) (Le all c) x c (P i)) : Wt all x c fun c' r => ∀ i < n, P i c' r :=
  .of fun r e => ⟨((h 0 h0 (Le.refl c)).2 r e).1, fun i hi => ((h i hi (Le.refl c)).2 r e).2.2⟩
theorem Wt.run {H : C → B → Bit → Prop} (h : Tr False H (Le all c) x c P) : Wt all x c P :=
  .of fun r e => ⟨((h (Le.refl c)).2 r e).1, ((h (Le.refl c)).2 r e).2.2⟩

variable (all) in
/-- H i c b v says that run i of wire b holds v, and Sh the same of a public vector. The calls compute in each run. -/
structure Wired (o : Wide (StateT C Result) B S) (H : ℕ → C → B → Bit → Prop) (Sh : ℕ → C → S → Bit → Prop) : Prop where
  up : ∀ {c c'} i, Le all c c' → Le (H i) c c'
  seen : ∀ {c c'} i, Le all c c' → Le (Sh i) c c'
  sum : ∀ c l one, l.length ≤ 2 ^ 31 → Wt all (o.sum l one) c fun c' r => ∀ i v, All (H i) c l v → H i c' r (v.sum + bit (one = true))
  keep : ∀ c p x, p.length ≤ 2 ^ 31 → Wt all (o.keep p x) c fun c' r =>
    ∀ i v y, Pairs (H i) c p v → Option.Rel (H i c) x y → H i c' r (dot v + y.getD 0)
  «open» : ∀ c x, Wt all (o.open x) c fun c' r => ∀ i v, H i c x v → Sh i c' r v
  times : ∀ c x e, Wt all (o.times x e) c fun c' r => ∀ i v u, H i c x v → Sh i c e u → H i c' r (v * u)
variable (all) in
/-- A join of whole runs of g lanes moves their values. -/
def Joins (o : Wide (StateT C Result) B S) (g : ℕ) (H : ℕ → C → B → Bit → Prop) : Prop :=
  ∀ c (x : List (B × ℕ × ℕ)), x.length ≤ 64 → (∀ y ∈ x, y.2.1 ≤ 64 ∧ y.2.2 ≤ 64) →
    Wt all (o.join (x.map fun y => (y.1, g * y.2.1, g * y.2.2))) c fun c' r =>
      ∀ k, ∀ y ∈ x[k]?, ∀ i < y.2.2, ∀ v, H (y.2.1 + i) c y.1 v → H (((x.take k).map (·.2.2)).sum + i) c' r v

variable {o : Wide (StateT C Result) B S} {H : ℕ → C → B → Bit → Prop} {Sh : ℕ → C → S → Bit → Prop} {g : ℕ}
theorem Wired.law (W : Wired all o H Sh) (i : ℕ) (c₀ : C) : Law False (H i) (Le all c₀) o.toOps :=
  ⟨fun c l v one _ hl h u => ⟨False.elim, fun _ e => let ⟨a, b⟩ := (W.sum c l one hl).out e; ⟨u.trans a, W.up i a, b i v h⟩⟩,
    fun c p v x y _ hl h hx u => ⟨False.elim, fun _ e => let ⟨a, b⟩ := (W.keep c p x hl).out e; ⟨u.trans a, W.up i a, b i v y h hx⟩⟩⟩
theorem Wired.top (W : Wired all o H Sh) : Wired all o (fun _ _ _ _ => True) fun _ _ _ _ => True :=
  ⟨fun _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial, fun c l one h => (W.sum c l one h).mono fun _ _ _ _ _ _ _ => trivial,
    fun c p x h => (W.keep c p x h).mono fun _ _ _ _ _ _ _ _ _ => trivial, fun c x => (W.open c x).mono fun _ _ _ _ _ _ _ => trivial,
    fun c x e => (W.times c x e).mono fun _ _ _ _ _ _ _ _ _ => trivial⟩
theorem Wired.add (W : Wired all o H Sh) (c : C) (a b : B) (one : Bool) :
    Wt all (o.sum [a, b] one) c fun c' r => ∀ i u v, H i c a u → H i c b v → H i c' r (u + v + bit (one = true)) :=
  (W.sum c _ one (by simp)).mono fun _ _ _ p i u v h h' => by simpa using p i [u, v] (.cons h (.cons h' .nil))
theorem Wired.mul (W : Wired all o H Sh) (c : C) (a b : B) :
    Wt all (o.keep [(a, b)] none) c fun c' r => ∀ i u v, H i c a u → H i c b v → H i c' r (u * v) :=
  (W.keep c _ none (by simp)).mono fun _ _ _ p i u v h h' => by simpa [dot] using p i [(u, v)] none (.cons ⟨h, h'⟩ .nil) .none
/-- The first m runs of a, and then the first n runs of b. -/
theorem Joins.two (J : Joins all o g H) (c : C) (a b : B) (m n : ℕ) (hm : m ≤ 64) (hn : n ≤ 64) {x} (hx : x = [(a, 0, g * m), (b, 0, g * n)]) :
    Wt all (o.join x) c fun c' r => (∀ i < m, ∀ v, H i c a v → H i c' r v) ∧ ∀ i < n, ∀ v, H i c b v → H (m + i) c' r v := by
  subst hx
  refine (J c [(a, 0, m), (b, 0, n)] (by simp) (by simp [hm, hn])).mono fun c' r _ p => ⟨fun i hi v h => ?_, fun i hi v h => ?_⟩
  · simpa using p 0 _ rfl i hi v (by simpa using h)
  · simpa using p 1 _ rfl i hi v (by simpa using h)
/-- Run i is a run of a wire that f names. -/
theorem Joins.each (J : Joins all o g H) (c : C) (n : ℕ) (f : ℕ → B × ℕ) (hn : n ≤ 64) (hf : ∀ i < n, (f i).2 ≤ 64) {x}
    (hx : x = (List.range n).map fun i => ((f i).1, g * (f i).2, g)) :
    Wt all (o.join x) c fun c' r => ∀ i < n, ∀ v, H (f i).2 c (f i).1 v → H i c' r v := by
  have := J c ((List.range n).map fun i => ((f i).1, (f i).2, 1)) (by simpa) (by simpa using hf)
  rw [List.map_map] at this
  simp only [Function.comp_def, mul_one] at this
  subst hx
  refine this.mono fun c' r _ p i hi v h => ?_
  simpa [← List.map_take, Function.comp_def, hi.le] using p i ((f i).1, (f i).2, 1) (by simp [hi]) 0 one_pos v h

/-! ## The lanes of the code -/
/-- All lanes of wires and of public vectors. -/
def both (holds : C → B → ℕ → Bit → Prop) (shows : C → S → ℕ → Bit → Prop) (c : C) : (B × ℕ) ⊕ (S × ℕ) → Bit → Prop
  | .inl b => holds c b.1 b.2
  | .inr e => shows c e.1 e.2
variable {L : Lanes C S B} {holds shows Keeps} (h : InLanes L holds shows Keeps)
include h
theorem InLanes.iff {c c' : C} : Keeps c c' ↔ Le (both holds shows) c c' :=
  (h.keeps c c').trans ⟨fun p d v => by cases d; exacts [p.1 _ _ v, p.2 _ _ v], fun p => ⟨fun b l => p (.inl (b, l)), fun e l => p (.inr (e, l))⟩⟩
theorem InLanes.wired (f : ℕ → ℕ) : Wired (both holds shows) (wide L) (fun i c b => holds c b (f i)) fun i c e => shows c e (f i) := by
  have big : 2 ^ 31 ≤ Usize.max := by scalar_tac
  refine ⟨fun i u b => u (.inl (b, f i)), fun i u e => u (.inr (e, f i)), fun c l one hl => .of fun r e => ?_, fun c p x hl => .of fun r e => ?_,
    fun c x => .of fun r e => ?_, fun c x y => .of fun r e => ?_⟩
  · have s : (slice l).val = l := by simp [slice, List.take_of_length_le (hl.trans big)]
    exact (h.sum c (slice l) one r e).imp (InLanes.iff h).1 fun p i v hv => p _ v (by rwa [s])
  · have s : (vector p).val = p := by simp [vector, List.take_of_length_le (hl.trans big)]
    exact (h.keep c (vector p) x r e).imp (InLanes.iff h).1 fun q i v y hv hx => q _ v y (by rwa [s]) hx
  · exact (h.open c x r e).imp (InLanes.iff h).1 fun p i => p _
  · exact (h.times c x y r e).imp (InLanes.iff h).1 fun p i => p _
theorem InLanes.joins_top (g : ℕ) : Joins (both holds shows) (wide L) g fun _ _ _ _ => True :=
  fun c _ _ _ => .of fun r e => ⟨(InLanes.iff h).1 (h.join c _ r e).1, fun _ _ _ _ _ _ _ => trivial⟩
theorem InLanes.joins (W : SeedEngine.Words64) {g k : ℕ} (hg : g < 2 ^ 32) (hk : k < g) :
    Joins (both holds shows) (wide L) g fun i c b => holds c b (g * i + k) := by
  intro c x hl hx
  refine .of fun r e => (h.join c _ r e).imp (InLanes.iff h).1 fun p j y hy i hi v hv => ?_
  have big : 64 ≤ Usize.max := by scalar_tac
  have word (n : ℕ) (hn : n ≤ 64) : (⟨.ofNat _ (g * n)⟩ : Usize).val = g * n := by
    show (BitVec.ofNat _ _).toNat = _
    rw [BitVec.toNat_ofNat, show UScalarTy.Usize.numBits = 64 from W]
    exact Nat.mod_eq_of_lt (by nlinarith)
  obtain ⟨y1, y2⟩ := hx y (List.mem_of_getElem? hy)
  simp only [slice, Slice.from_val, List.map_map] at p
  rw [List.take_of_length_le (by simpa using hl.trans big)] at p
  have := p j (y.1, ⟨.ofNat _ (g * y.2.1)⟩, ⟨.ofNat _ (g * y.2.2)⟩) (by simp [Option.mem_def.1 hy]) (g * i + k)
    (by rw [word _ y2]; nlinarith) v (by rw [word _ y1, ← add_assoc, ← mul_add]; exact hv)
  rw [← List.map_take, List.map_map, List.map_congr_left (g := fun z => g * z.2.2) ?_, List.sum_map_mul_left, ← add_assoc, ← mul_add] at this
  exacts [this, fun z hz => word _ (hx z (List.mem_of_mem_take hz)).2]

end Refine.Frazil.Tables.Proof
