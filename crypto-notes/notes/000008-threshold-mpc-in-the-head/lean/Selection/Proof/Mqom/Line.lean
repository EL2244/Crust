import Selection.Proof.Mqom.Table
/-! One repetition: the verifier's equation, and the streams of the hidden leaf from the answers. -/
namespace Selection.Mqom
open Faest
variable {P : Params} (f : Fns P)

def x₀ (t : Tree Leaf P.ell) : Vector (L P) P.n := .ofFn fun c => t.total fun i s => omega i * coord s.seed s.w c
def u₀ (t : Tree Leaf P.ell) : Vector (L P) P.eta := .ofFn fun c => t.total fun i s => omega i * elem (maskShare P s.w s.v).val c
def u₁ (t : Tree Leaf P.ell) : Vector (L P) P.eta := .ofFn fun c => t.total fun _ s => elem (maskShare P s.w s.v).val c
def z₀ (eqs : Equations P) (x₀ : Vector (L P) P.n) := eqs.map fun q => dot (mulVec q.A x₀) x₀
def z₁ (eqs : Equations P) (x x₀ : Vector (L P) P.n) :=
  eqs.map fun q => dot (mulVec q.A x₀) x + dot (mulVec q.A x + q.b) x₀

theorem ev_line (eqs w salt e) (t : Tree Leaf P.ell) : ev f (line eqs w salt e t) =
    let aux := cut P (w[1] + (t.map (·.w)).sum)
    let com₁ := ev f (lineCommit salt e (t.map (·.com)) aux)
    ⟨t.map (·.com), aux, com₁, ⟨pack (u₀ t + mulVec (ev f (gamma com₁)) (z₀ eqs (x₀ t))) 128⟩,
      ⟨pack (u₁ t + mulVec (ev f (gamma com₁)) (z₁ eqs (solution w) (x₀ t))) 128⟩⟩ := by
  simp only [line, ev_bind, ev_pure]; rfl

theorem evalLine_line (eqs : Equations P) (w salt e i) (t t' : Tree Leaf P.ell)
    (hc : t'.map (·.com) = t.map (·.com)) (hs : (t.map (·.seed)).sum = w[0])
    (hw : ∀ φ : Leaf → L P, (t'.total fun j s => (omega i + omega j) * φ s) = t.total fun j s => (omega i + omega j) * φ s) :
    ev f (evalLine eqs (eqs.map fun q => dot (mulVec q.A (solution w) + q.b) (solution w)) salt e i t'
      (ev f (line eqs w salt e t)).aux (ev f (line eqs w salt e t)).α₁) = ev f (line eqs w salt e t) := by
  simp only [ev_line, evalLine, ev_bind, ev_pure, hc, hw]
  generalize ev f (gamma _) = Γ
  congr 3
  have hx : (Vector.ofFn fun c => omega i * coord 0 (cut P (w[1] + (t.map (·.w)).sum)) c +
      t.total fun j s => (omega i + omega j) * coord s.seed s.w c) = x₀ t + scale (omega i) (solution w) := by
    ext c hc : 1
    have := coord_add (P := P) 0 (w[1] + (t.map (·.w)).sum) w[0] (t.map (·.w)).sum ⟨c, hc⟩
    rw [GF.zero_add, GF.add_assoc, GF.add_self, GF.add_zero] at this
    rw [Vector.getElem_ofFn, coord_cut]
    simp only [Vector.getElem_ofFn, L.add_mul, Tree.total_add, Tree.total_mul, Tree.total_coord, hs, x₀, scale, solution,
      Vector.getElem_add, Vector.getElem_map, this]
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

variable (salt : K) (e i : Nat) (z : Vector K P.ell)

theorem ev_leavesWith (hd : Leaf) : ev f (leavesWith salt e i z hd) =
    (opened f (nodeKey P salt e) i (z.getD · 0) P.ell).map (·.elim hd fun u => ev f (leaf salt e u)) := by
  simp only [leavesWith, ev_bind, ev_mapM, opened]
  congr 1; funext u; cases u <;> rfl

theorem seed_leaf (u : K) : (ev f (leaf salt e u)).seed = u := by simp [leaf]

theorem map_leavesWith {β : Type} (g : Leaf → β) (hd : Leaf) : (ev f (leavesWith salt e i z hd)).map g =
    (opened f (nodeKey P salt e) i (z.getD · 0) P.ell).map (·.elim (g hd) fun u => g (ev f (leaf salt e u))) := by
  rw [ev_leavesWith, Tree.map_map]; congr 1; funext u; cases u <;> rfl

theorem seeds_leavesWith (hd : Leaf) : (ev f (leavesWith salt e i z hd)).map (·.seed) =
    (opened f (nodeKey P salt e) i (z.getD · 0) P.ell).map (·.getD hd.seed) := by
  rw [map_leavesWith]; congr 1; funext u; cases u <;> simp [seed_leaf]

theorem sum_seeds (δ : K) (c a b) :
    ((ev f (leavesWith salt e i z ⟨δ + z.toList.sum, c, a, b⟩)).map (·.seed)).sum = δ := by
  have : (List.range P.ell).map (z.getD · 0) = z.toList := by
    apply List.ext_getElem (by simp); intro j h1 h2; simp at h1; simp [Vector.getD, h1]
  rw [seeds_leavesWith, sum_fill, this]; grind

theorem get_leavesWith (hd : Leaf) : (ev f (leavesWith salt e i z hd)).get i = hd := by
  rw [ev_leavesWith, Tree.get_map, get_opened]; rfl

theorem total_leavesWith (hi : i < 2 ^ P.ell) (hd hd' : Leaf) (F : Nat → Leaf → L P) :
    (ev f (leavesWith salt e i z hd)).total F + F i hd = (ev f (leavesWith salt e i z hd')).total F + F i hd' := by
  have := total_opened f (nodeKey P salt e) i (z.getD · 0) P.ell
    (fun j u => F j (u.elim hd fun u => ev f (leaf salt e u))) (fun j u => F j (u.elim hd' fun u => ev f (leaf salt e u)))
    fun _ _ => rfl
  simpa only [ev_leavesWith, Tree.total_map, Nat.mod_eq_of_lt hi, Option.elim_none] using this

/-- The signer's repetition with given values at the hidden leaf. -/
def lineWith (eqs : Equations P) (w : Vector K 2) (c : K × K) (a b : K) : Line P :=
  ev f (line eqs w salt e (ev f (leavesWith salt e i z ⟨w[0] + z.toList.sum, c, a, b⟩)))

theorem evalLine_lineWith (hi : i < 2 ^ P.ell) (eqs w c a b) :
    ev f (evalLine eqs (eqs.map fun q => dot (mulVec q.A (solution w) + q.b) (solution w)) salt e i
      (ev f (leavesWith salt e i z ⟨0, c, 0, 0⟩)) (lineWith f salt e i z eqs w c a b).aux
      (lineWith f salt e i z eqs w c a b).α₁) = lineWith f salt e i z eqs w c a b := by
  refine evalLine_line f eqs w salt e i _ _ (by rw [map_leavesWith, map_leavesWith]) (sum_seeds ..) fun φ => ?_
  have := total_leavesWith f salt e i z hi ⟨0, c, 0, 0⟩ ⟨w[0] + z.toList.sum, c, a, b⟩
    fun j s => (omega i + omega j) * φ s
  grind

theorem lineWith_inj (hi : i < 2 ^ P.ell) (eqs w c) {a b a' b' : K}
    (h1 : (lineWith f salt e i z eqs w c a b).aux = (lineWith f salt e i z eqs w c a' b').aux)
    (h2 : (lineWith f salt e i z eqs w c a b).α₁ = (lineWith f salt e i z eqs w c a' b').α₁)
    (h3 : b + cut P b = b' + cut P b') : a = a' ∧ b = b' := by
  simp only [lineWith, ev_line] at h1 h2
  have ha : cut P a = cut P a' := by
    rw [map_leavesWith, map_leavesWith, sum_opened, sum_opened _ _ _ _ _ _ a'] at h1
    simp only [cut_add] at h1; grind
  refine stream_ext ha (eq_of_elem (P := P) fun j => ?_) h3
  have hx : x₀ (ev f (leavesWith salt e i z ⟨w[0] + z.toList.sum, c, a, b⟩)) =
      x₀ (ev f (leavesWith salt e i z ⟨w[0] + z.toList.sum, c, a', b'⟩)) := by
    ext k hk : 1
    have := total_leavesWith f salt e i z hi ⟨w[0] + z.toList.sum, c, a, b⟩ ⟨w[0] + z.toList.sum, c, a', b'⟩
      fun i s => omega i * coord s.seed s.w ⟨k, hk⟩
    have e := coord_cut (w[0] + z.toList.sum) a ⟨k, hk⟩
    rw [ha, coord_cut] at e
    simp only [x₀, Vector.getElem_ofFn]; grind
  have := total_leavesWith f salt e i z hi ⟨w[0] + z.toList.sum, c, a, b⟩ ⟨w[0] + z.toList.sum, c, a', b'⟩
    fun _ s => elem (maskShare P s.w s.v).val j
  have h2 := congrArg (fun x : K => (elem x.val j : L P)) h2
  simp only [elem_pack, h1, hx, map_leavesWith f salt e i z (·.com), Fin.getElem_fin, Vector.getElem_add, u₁,
    Vector.getElem_ofFn] at h2
  grind

end Selection.Mqom
