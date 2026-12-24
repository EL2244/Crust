import Selection.Proof.MqomOne.Heap
/-! One repetition: the verifier's equation, and the streams of the hidden leaf from the answers. -/
namespace Selection.MqomOne
open Faest Selection.Mqom
variable {α β : Type} {P : Mqom.Params} {d : Nat}

theorem treeOfFn_congr {f g : Nat → α} (h : ∀ j < 2 ^ d, f j = g j) : treeOfFn d f = treeOfFn d g := by
  induction d generalizing f g with
  | zero => simp [treeOfFn, h 0 (by decide)]
  | succ d ih =>
    rw [treeOfFn, treeOfFn, ih fun j hj => h j (by omega), ih fun j hj => h (j + 2 ^ d) (by omega)]
theorem map_treeOfFn (g : α → β) (f : Nat → α) : (treeOfFn d f).map g = treeOfFn d fun j => g (f j) := by
  induction d generalizing f <;> simp [treeOfFn, Tree.map, *]
theorem get_treeOfFn (f : Nat → α) {j} (hj : j < 2 ^ d) : (treeOfFn d f).get j = f j := by
  induction d generalizing f j with
  | zero => rw [show j = 0 by omega]; rfl
  | succ d ih =>
    by_cases h : j < 2 ^ d
    · rw [treeOfFn, Tree.get_node_left _ _ h, ih _ h]
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 ^ d := ⟨j - 2 ^ d, by omega⟩
      rw [treeOfFn, Tree.get_node_right _ _ (by omega), ih _ (by omega)]

theorem total_update {M : Type} [Add M] [Std.Associative (α := M) (· + ·)] [Std.Commutative (α := M) (· + ·)]
    {f g : Nat → α} {i} (hi : i < 2 ^ d) (h : ∀ j, j ≠ i → f j = g j) (F : Nat → α → M) :
    (treeOfFn d f).total F + F i (g i) = (treeOfFn d g).total F + F i (f i) := by
  induction d generalizing f g F i with
  | zero => rw [show i = 0 by omega]; simp only [treeOfFn, Tree.total]; ac_rfl
  | succ d ih =>
    simp only [treeOfFn, Tree.total]
    by_cases c : i < 2 ^ d
    · rw [treeOfFn_congr (g := fun j => g (j + 2 ^ d)) fun j _ => h _ (by omega)]
      have sw (a b c : M) : a + b + c = a + c + b := by ac_rfl
      rw [sw, ih c h, sw]
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 ^ d := ⟨i - 2 ^ d, by omega⟩
      rw [treeOfFn_congr (g := g) fun j _ => h _ (by omega), Std.Associative.assoc (op := (· + ·)),
        ih (f := fun j => f (j + 2 ^ d)) (g := fun j => g (j + 2 ^ d)) (i := k) (by omega) (fun j _ => h _ (by omega))
          fun j => F (j + 2 ^ d), ← Std.Associative.assoc (op := (· + ·))]

theorem sum_map_eq_total (g : α → K) (t : Tree α d) : (t.map g).sum = t.total fun _ a => g a := by
  induction t <;> simp [Tree.map, Tree.sum, Tree.total, *]

instance : Std.Commutative (α := K) (· + ·) := ⟨GF.add_comm⟩
instance : Std.Commutative (α := L P) (· + ·) := ⟨L.add_comm⟩
instance : Std.Associative (α := L P) (· + ·) := ⟨L.add_assoc⟩

theorem det_leaf (salt e u) : Deterministic (leaf (P := P) salt e u) :=
  det_bind (det_dm _ _) fun _ => det_bind (det_dm _ _) fun _ => det_bind (det_dm _ _) fun _ =>
    det_bind (det_dm _ _) fun _ => det_bind (det_dm _ _) fun _ => trivial
theorem det_leavesWith (salt s hd) : Deterministic (leavesWith (P := P) salt s hd) :=
  det_tabulate fun _ => det_mapM (fun u => by cases u; trivial; exact det_leaf _ _ _) _
theorem det_line (eqs w salt e t) : Deterministic (line (P := P) eqs w salt e t) :=
  det_bind (det_hash _ _) fun _ => det_bind (det_gamma _) fun _ => trivial
theorem det_evalLine (eqs y salt e i t aux a) : Deterministic (evalLine (P := P) eqs y salt e i t aux a) :=
  det_bind (det_hash _ _) fun _ => det_bind (det_gamma _) fun _ => trivial

variable (f : Fns P)

def x₀ (t : Tree Leaf P.ell) : Vector (L P) P.n := .ofFn fun c => t.total fun i s => omega i * coord s.w.1 s.w.2 c
def u₀ (t : Tree Leaf P.ell) : Vector (L P) P.eta := .ofFn fun c => t.total fun i s => omega i * elem (maskShare P s.w.2 s.v).val c
def u₁ (t : Tree Leaf P.ell) : Vector (L P) P.eta := .ofFn fun c => t.total fun _ s => elem (maskShare P s.w.2 s.v).val c

theorem ev_line (eqs w salt e) (t : Tree Leaf P.ell) : ev f (line eqs w salt e t) =
    let aux := (w[0] + (t.map (·.w.1)).sum, cut P (w[1] + (t.map (·.w.2)).sum))
    let com₁ := ev f (lineCommit salt e (t.map (·.com)) aux)
    ⟨t.map (·.com), aux, com₁, ⟨pack (u₀ t + mulVec (ev f (gamma com₁)) (z₀ eqs (x₀ t))) 128⟩,
      ⟨pack (u₁ t + mulVec (ev f (gamma com₁)) (z₁ eqs (solution w) (x₀ t))) 128⟩⟩ := by
  simp only [line, ev_bind, ev_pure]; rfl

theorem evalLine_line (eqs : Equations P) (w salt e i) (t t' : Tree Leaf P.ell)
    (hc : t'.map (·.com) = t.map (·.com))
    (hw : ∀ φ : Leaf → L P, (t'.total fun j s => (omega i + omega j) * φ s) = t.total fun j s => (omega i + omega j) * φ s) :
    ev f (evalLine eqs (eqs.map fun q => dot (mulVec q.A (solution w) + q.b) (solution w)) salt e i t'
      (ev f (line eqs w salt e t)).aux (ev f (line eqs w salt e t)).α₁) = ev f (line eqs w salt e t) := by
  simp only [ev_line, evalLine, ev_bind, ev_pure, hc, hw]
  generalize ev f (gamma _) = Γ
  congr 3
  have hx : (Vector.ofFn fun c => omega i * coord (w[0] + (t.map (·.w.1)).sum) (cut P (w[1] + (t.map (·.w.2)).sum)) c +
      t.total fun j s => (omega i + omega j) * coord s.w.1 s.w.2 c) = x₀ t + scale (omega i) (solution w) := by
    ext c hc : 1
    simp only [Vector.getElem_ofFn, L.add_mul, Tree.total_add, Tree.total_mul, Tree.total_coord, x₀, scale, solution,
      Vector.getElem_add, Vector.getElem_map, coord_cut, coord_add]
    grind
  have hz : ∀ vx, vx = x₀ t + scale (omega i) (solution w) → (Vector.ofFn fun j : Fin P.m =>
      dot (mulVec eqs[j].A vx + scale (omega i) eqs[j].b) vx +
        (eqs.map fun q => dot (mulVec q.A (solution w) + q.b) (solution w))[j] * (omega i * omega i)) =
      z₀ eqs (x₀ t) + scale (omega i) (z₁ eqs (solution w) (x₀ t)) := by
    rintro _ rfl
    ext j hj : 1
    simp only [Vector.getElem_ofFn, Fin.getElem_fin, Vector.getElem_map, quadratic_eval, z₀, z₁, Vector.getElem_add,
      scale.eq_1 _ (Vector.map _ _)]
  rw [hz _ hx, mulVec_add, mulVec_scale]
  ext c hc : 1
  have := elem_pack (u₁ t + mulVec Γ (z₁ eqs (solution w) (x₀ t))) ⟨c, hc⟩
  simp only [Fin.getElem_fin, Vector.getElem_add] at this
  simp only [Vector.getElem_ofFn, L.add_mul, Tree.total_add, Tree.total_mul, scale, Vector.getElem_add,
    Vector.getElem_map, this]
  simp only [u₀, u₁, Vector.getElem_ofFn]
  grind

/-- The leaves of a repetition: `hd` in place `i` and `g j` elsewhere. -/
def rep (P : Mqom.Params) (i : Nat) (g : Nat → Leaf) (hd : Leaf) : Tree Leaf P.ell :=
  treeOfFn P.ell fun j => if j = i then hd else g j

variable {i : Nat} (hi : i < 2 ^ P.ell) (g : Nat → Leaf)
include hi

theorem total_rep {M : Type} [Add M] [Std.Associative (α := M) (· + ·)] [Std.Commutative (α := M) (· + ·)]
    (hd hd' : Leaf) (F : Nat → Leaf → M) : (rep P i g hd).total F + F i hd' = (rep P i g hd').total F + F i hd := by
  simpa only [ite_true, rep] using total_update (f := fun j => if j = i then hd else g j)
    (g := fun j => if j = i then hd' else g j) hi (fun j hj => by simp [hj]) F

theorem get_rep (hd) : (rep P i g hd).get i = hd := by rw [rep, get_treeOfFn _ hi, ite_eq_left rfl]

omit hi in
theorem com_rep (c a b a' b') : (rep P i g ⟨c, a, b⟩).map (·.com) = (rep P i g ⟨c, a', b'⟩).map (·.com) := by
  simp only [rep, map_treeOfFn, apply_ite Leaf.com]

theorem evalLine_rep (eqs w salt e c a b) :
    ev f (evalLine eqs (eqs.map fun q => dot (mulVec q.A (solution w) + q.b) (solution w)) salt e i
      (rep P i g ⟨c, (0, 0), 0⟩) (ev f (line eqs w salt e (rep P i g ⟨c, a, b⟩))).aux
      (ev f (line eqs w salt e (rep P i g ⟨c, a, b⟩))).α₁) = ev f (line eqs w salt e (rep P i g ⟨c, a, b⟩)) := by
  refine evalLine_line f eqs w salt e i _ _ (com_rep ..) fun φ => ?_
  have := total_rep hi g ⟨c, (0, 0), 0⟩ ⟨c, a, b⟩ fun j s => (omega i + omega j : L P) * φ s
  grind

theorem line_rep_inj (eqs w salt e c) {a a' : K × K} {b b' : K}
    (h1 : (ev f (line eqs w salt e (rep P i g ⟨c, a, b⟩))).aux = (ev f (line eqs w salt e (rep P i g ⟨c, a', b'⟩))).aux)
    (h2 : (ev f (line eqs w salt e (rep P i g ⟨c, a, b⟩))).α₁ = (ev f (line eqs w salt e (rep P i g ⟨c, a', b'⟩))).α₁)
    (h3 : b + cut P b = b' + cut P b') : a = a' ∧ b = b' := by
  simp only [ev_line] at h1 h2
  have ha : a.1 = a'.1 ∧ cut P a.2 = cut P a'.2 := by
    have e1 := total_rep hi g ⟨c, a, b⟩ ⟨c, a', b'⟩ fun _ s => s.w.1
    have e2 := total_rep hi g ⟨c, a, b⟩ ⟨c, a', b'⟩ fun _ s => s.w.2
    replace e2 := congrArg (cut P) e2
    simp only [sum_map_eq_total, Prod.mk.injEq, cut_add] at h1 e2
    exact ⟨by grind, by grind⟩
  refine (stream_ext ha.2 (eq_of_elem (P := P) fun j => ?_) h3).imp_left (Prod.ext ha.1)
  have hx : x₀ (rep P i g ⟨c, a, b⟩) = x₀ (rep P i g ⟨c, a', b'⟩) := by
    ext k hk : 1
    have := total_rep hi g ⟨c, a, b⟩ ⟨c, a', b'⟩ fun i s => (omega i * coord s.w.1 s.w.2 ⟨k, hk⟩ : L P)
    have e := coord_cut a.1 a.2 ⟨k, hk⟩
    rw [ha.2, coord_cut, ha.1] at e
    rw [ha.1] at this
    simp only [x₀, Vector.getElem_ofFn]; grind
  have := total_rep hi g ⟨c, a, b⟩ ⟨c, a', b'⟩ fun _ s => (elem (maskShare P s.w.2 s.v).val j : L P)
  have h2 := congrArg (fun x : K => (elem x.val j : L P)) h2
  simp only [elem_pack, h1, hx, com_rep g c a b a' b', Fin.getElem_fin, Vector.getElem_add, u₁,
    Vector.getElem_ofFn] at h2
  grind

end Selection.MqomOne
