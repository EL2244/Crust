import Glaze.Game.Quantum.At228.Proof.Argument.Honest
import Glaze.Game.Proof.Argument.Complete
/-! # The argument accepts honest proofs -/
namespace Glaze.Game.At228.Argument
export Glaze.Game.Argument (climb_path noDraw_grow)
end Glaze.Game.At228.Argument
namespace Glaze.Game.At228.Argument.Honest
export Glaze.Game.Argument.Honest (leaf_not_key mem_after mem_bind mem_each mem_pure mem_sample)
end Glaze.Game.At228.Argument.Honest
noncomputable section
namespace Glaze.Game.At228.Argument.Honest
open Common hiding Vec
open Common.Hop Common.Threshold Polynomial Function Classical Matrix
open Finset hiding image
variable {Γ : Setting} (g : (z : Ora₃ Γ) → z.Ans)

attribute [local irreducible] HashTree.grow HashTree.climb each NoDraw pointAt work

theorem eval_check (π : Proof) (b : Name Γ) (s d x) {t : Start Γ} (ht : t = (b, s, d, x, π.root, π.test, π.later)) {e w}
    (he : g (.points t π.q) = e) (hw : g (.finish t π.q π.v π.nonce) = w) : eval g (π.check b s d x) ↔
    (∀ k, |s.2.2.1 k| ≤ 1) ∧ g (.block b π.root π.test) = d ∧ w.1 = 0 ∧ (∀ p ∈ w.2, ∃ y ∈ π.shown p,
      eval g (HashTree.climb (fun l r => ora₃ (.node l r)) 13 p
        (g (.leaf b p (leafValues (g (.degree b π.root)) π.test e π.v p y.1) y.2.1)) y.2.2) = some π.root) ∧
      Identities t (g (.mix t)) π.q e π.v.1 := by
  subst ht he hw
  simp only [Proof.check, eval_bind, eval_each, eval_pure]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_left fun _ =>
    forall₂_congr fun p hp => ?_
  rw [if_pos hp]
  cases π.shown p with
  | none => simp
  | some y => simp only [Option.elim, eval_bind, Option.mem_def, Option.some.injEq, exists_eq_left']; rfl

/-- The messages of an honest proof on a fixed table. -/
def startOf (x : Sealed) (f : Front) (b : Name Γ) (s : Shown) (leaf : Opened) (w : Spot → Score) : Start Γ :=
  (b, s, f.digest, leaf, f.tree.top, f.test, fun c => w c - held x.col c)
def quotientsOf (x : Sealed) (t : Start Γ) : Quotients :=
  let col (g) := poly (x.col g); let rows (r : Fin 146) := col (r.castLE (by norm_num)) + added t.2.2.2.1 t.2.2.2.2.2.2 r
  (fun j => coeffs 183 (maskOne X col j + (g (.mix t) j).rules rows /ₘ vanish),
    fun j => coeffs 59 (maskTwo X col j + spread ((g (.mix t) j).laws Γ.ρ t.2.1) basis rows).divX)
def valuesOf (x : Sealed) (e : Fin 7 → Score) : Values :=
  (fun i c => (poly (x.col (c.castLE (by norm_num)))).eval (e i), fun i k u => ∑ r, e i ^ r.val * x.more u k r)
theorem mem_ora {β : Type} {z : Ora₃ Γ} {f : z.Ans → Code₃ Γ β} {b : β} (m : b ∈ (fixed g (ora₃ z >>= f)).support) :
    b ∈ (fixed g (f (g z))).support := mem_after (noDraw_ora _) m
theorem mem_prove {x : Sealed} {f : Front} {b : Name Γ} {s leaf w} {π : Proof} (hπ : π ∈ (fixed g (x.prove f b s leaf w)).support)
    {t q e} (ht : startOf x f b s leaf w = t) (hq : quotientsOf g x t = q) (he : g (.points t q) = e) :
    ∃ n y, eval g (work t q (valuesOf x e) (2 ^ 20) n) = y ∧ π = ⟨f.tree.top, f.test, t.2.2.2.2.2.2, q, valuesOf x e, y.1, fun p => if p ∈ y.2 then
      some (fun k r => (x.row k (r.castLE (by norm_num))).eval (pointAt p), x.salt p, f.tree.path 13 p) else none⟩ := by
  subst ht hq he
  unfold Sealed.prove at hπ
  have h₁ := mem_ora g hπ
  have h₂ := mem_ora g h₁
  obtain ⟨start, -, h₃⟩ := mem_bind h₂
  have h₄ := mem_after (noDraw_work _ _ _ (2 ^ 20) start) h₃
  generalize hy : eval g (work _ _ _ (2 ^ 20) start) = y at h₄
  obtain ⟨a, S⟩ := y
  unfold quotientsOf valuesOf startOf
  exact ⟨start, (a, S), by with_reducible exact hy, by with_reducible exact mem_pure h₄⟩

theorem eval_front (b : Name Γ) (l t) {f : Front} (hf : eval g (front b l t) = f) :
    f.tree = eval g (HashTree.grow (fun l r => ora₃ (.node l r)) 13 fun p => l (Fin.ofNat _ p)) ∧
    f.test = t (g (.degree b f.tree.top)) ∧ g (.block b f.tree.top f.test) = f.digest := by
  simp only [front, eval_bind, eval_pure] at hf
  generalize eval g (HashTree.grow (fun l r => ora₃ (Γ := Γ) (.node l r)) 13 fun p => l (Fin.ofNat _ p)) = tr at *
  subst hf
  exact ⟨rfl, rfl, rfl⟩
theorem eval_commit (x : Sealed) (b : Name Γ) : let f := eval g (x.commit b)
    f.tree = eval g (HashTree.grow (fun l r => ora₃ (.node l r)) 13 fun p => g (.leaf b (Fin.ofNat _ p)
      (fun k r => (x.row k r).eval (pointAt (Fin.ofNat _ p)), fun j => (poly (x.mask j)).eval (pointAt (Fin.ofNat _ p))) (x.salt (Fin.ofNat _ p)))) ∧
    (f.test = fun j => coeffs 91 (poly (x.mask j) + ∑ k, ∑ r, g (.degree b f.tree.top) j k r • x.row k r)) ∧
    g (.block b f.tree.top f.test) = f.digest :=
  eval_front g b (fun p => g (.leaf b p (fun k r => (x.row k r).eval (pointAt p), fun j => (poly (x.mask j)).eval (pointAt p)) (x.salt p)))
    (fun γ j => coeffs 91 (poly (x.mask j) + ∑ k, ∑ r, γ j k r • x.row k r)) (by rw [Sealed.commit, eval_bind, eval_each]; rfl)

/-- All tests but the identities pass for each matrix, and these hold on honest gaps. -/
theorem block_tests (sup : ∀ z, g z ∈ z.law.support) (x : Sealed) {κ} (fair : Fair κ x.col)
    (b : Name Γ) (s : Shown) (leaf : Opened) (w : Spot → Score) (hter : ∀ k, |s.2.2.1 k| ≤ 1) {π : Proof}
    (hπ : π ∈ (fixed g (x.prove (eval g (x.commit b)) b s leaf w)).support) (shown : ∃ p, π.shown p ≠ none)
    {t' : Start Γ} (ht' : t' = (b, s, (eval g (x.commit b)).digest, leaf, π.root, π.test, π.later)) {e'} (he' : g (.points t' π.q) = e') :
    (eval g (π.check b s (eval g (x.commit b)).digest leaf) ↔ Identities t' (g (.mix t')) π.q e' π.v.1) ∧
    (HonestGaps → Points → (Solves Γ.ρ s fun c => held x.col c + offset leaf (fun c => w c - held x.col c) c) →
      Identities t' (g (.mix t')) π.q e' π.v.1) := by
  obtain ⟨tree, test, digest⟩ := eval_commit g x b
  generalize eval g (x.commit b) = f at *
  obtain ⟨tr, te, dg⟩ := f
  dsimp only at tree test digest ht' ⊢
  obtain ⟨t, ht⟩ : ∃ t, startOf x ⟨tr, te, dg⟩ b s leaf w = t := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, quotientsOf g x t = q := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, g (.points t q) = e := ⟨_, rfl⟩
  obtain ⟨n, y, hy, hn⟩ := mem_prove g hπ ht hq he
  have done := work_done g t q (valuesOf x e) (2 ^ 20) n
  rw [hy] at done
  obtain ⟨p₀, hp₀⟩ := shown
  obtain ⟨inj, ne⟩ := points_ok (he ▸ sup (.points t q))
  have ident (hG : HonestGaps) (hP : Points)
      (sol : Solves Γ.ρ s fun c => held x.col c + offset leaf (fun c => w c - held x.col c) c) : Identities t (g (.mix t)) q e (valuesOf x e).1 := by
    refine ((hP Γ t x.col (g (.mix t)) q).1 e).2 fun j i => ?_
    have zero : gaps t x.col (g (.mix t) j) j (q.1 j) (q.2 j) = 0 := by
      subst hq; exact hG Γ t κ x.col (g (.mix t) j) j fair (by subst ht; exact sol)
    rw [zero]
    exact ⟨eval_zero, eval_zero⟩
  have climbs (p : Fin 8192) : eval g (HashTree.climb (fun l r => ora₃ (.node l r)) 13 p (g (.leaf b p (leafValues (g (.degree b tr.top)) te e
      (valuesOf x e) p fun k r => (x.row k (r.castLE (by norm_num))).eval (pointAt p)) (x.salt p))) (tr.path 13 p)) = some tr.top := by
    have vals := leafValues_true x fair.2.2 (g (.degree b tr.top)) inj ne p
    rw [← test] at vals
    have := climb_path g (node := fun l r => ora₃ (Γ := Γ) (.node l r)) 13 (fun p => g (.leaf b (Fin.ofNat _ p)
      (fun k r => (x.row k r).eval (pointAt (Fin.ofNat _ p)), fun j => (poly (x.mask j)).eval (pointAt (Fin.ofNat _ p))) (x.salt (Fin.ofNat _ p)))) p p.2
    rw [← tree, show Fin.ofNat 8192 p = p from Fin.ext (Nat.mod_eq_of_lt p.2), ← vals] at this
    exact this
  have some : y.2 ≠ ∅ := ne_empty_of_mem (a := p₀) (by_contra fun c => hp₀ (by rw [hn]; exact if_neg c))
  dsimp only at hn
  subst hn
  have g₁ : t = (b, s, dg, leaf, tr.top, te, t.2.2.2.2.2.2) := by subst ht; rfl
  have e₁ : t' = t := ht'.trans g₁.symm
  rw [e₁] at he' ⊢
  rw [show e' = e from he'.symm.trans he]
  refine ⟨?_, ident⟩
  refine (eval_check g _ b s dg leaf g₁ he (done some)).trans ⟨fun h => h.2.2.2.2, fun h => ⟨hter, digest, rfl, fun p hp => ?_, h⟩⟩
  exact ⟨_, if_pos hp, climbs p⟩

theorem block_complete (hG : HonestGaps) (hP : Points) (sup : ∀ z, g z ∈ z.law.support) (x : Sealed) {κ} (fair : Fair κ x.col)
    (b : Name Γ) (s : Shown) (leaf : Opened) (w : Spot → Score) (hter : ∀ k, |s.2.2.1 k| ≤ 1)
    (sol : Solves Γ.ρ s fun c => held x.col c + offset leaf (fun c => w c - held x.col c) c) {π : Proof}
    (hπ : π ∈ (fixed g (x.prove (eval g (x.commit b)) b s leaf w)).support) (shown : ∃ p, π.shown p ≠ none) :
    eval g (π.check b s (eval g (x.commit b)).digest leaf) :=
  (block_tests g sup x fair b s leaf w hter hπ shown rfl rfl).1.2 ((block_tests g sup x fair b s leaf w hter hπ shown rfl rfl).2 hG hP sol)

theorem narrow_widen (x : Dig) : narrow (widen x) = x := funext fun i => dif_pos i.2

theorem fair_of_mem {κ} {x : Sealed} (some : ∃ col, Fair κ col) (h : x ∈ (sealing κ).support) : Fair κ x.col := by
  simp only [sealing, bind, PMF.mem_support_bind_iff] at h
  obtain ⟨col, hc, _, -, _, -, _, -, h⟩ := h
  obtain rfl := (PMF.mem_support_pure_iff ..).1 h
  obtain ⟨c, fc⟩ := some
  exact given_passes (test := Fair κ) (fun z => (PMF.toOuterMeasure_apply_eq_zero_iff ..).1 z |>.notMem_of_mem_left
    (PMF.mem_support_uniformOfFintype c) fc) hc

/-- The committed matrix and the sent entries add up to the witness. -/
theorem witness_eq {col} {x : Leaf} (fair : Fair x.1.κ col) (y : Later) :
    (fun c => held col c + offset (fun c => x.entries c - held col c) (fun c => x.witness y c - held col c) c) = x.witness y := by
  funext c
  by_cases l : IsLeaf c
  · simp [offset, Leaf.witness, l, leaf_not_key l]
  by_cases a : IsLater c
  · simp [offset, l, a]
  · simp only [offset, dif_neg l, dif_neg a, add_zero, fair.1 c l a, Leaf.witness]

theorem complete_of (hG : HonestGaps) (hP : Points) (hL : Lifts) (some : ∀ κ, ∃ col, Fair κ col) : Complete := by
  intro Γ g id i B e s r row sup tame hter lt same proves m hm o ho
  have K : 0 < Γ.ρ.K := Nat.pos_of_ne_zero fun z => by simp [z] at lt
  have hb : s.n / Γ.ρ.K < B := (Nat.div_lt_iff_lt_mul K).2 lt
  unfold commitPool at hm
  obtain ⟨blocks, hblocks, hm⟩ := mem_bind hm
  obtain ⟨leaves, hleaves, hm⟩ := mem_bind hm
  have hm' := mem_after (noDraw_grow noDraw_tree _ _) hm
  obtain rfl := mem_pure hm'
  clear hm hm'
  obtain ⟨x, hx, hf⟩ := mem_bind (mem_each hblocks ⟨_, hb⟩)
  have hf' := mem_after (noDraw_commit _ _) hf
  have hf : blocks ⟨_, hb⟩ = (x, eval g (x.commit (id, i, s.n / Γ.ρ.K))) := mem_pure hf'
  obtain ⟨salt, -, hl⟩ := mem_bind (mem_each hleaves ⟨_, lt⟩)
  have hl' := mem_after (noDraw_ora _) hl
  have hl := mem_pure hl'
  clear hl' hf'
  have eX : (fun c : {c // IsLeaf c} => (e s.n).entries c - (if h : s.n / Γ.ρ.K < B then Option.some (blocks ⟨s.n / Γ.ρ.K, h⟩) else none).elim 0
      fun y => held y.1.col c) = fun c => (e s.n).entries c - held x.col c := by simp only [dif_pos hb, hf, Option.elim_some]
  dsimp only at hl
  rw [eX] at hl
  have fair : Fair (e s.n).1.κ x.col := same ▸ fair_of_mem (some _) (mem_sample hx)
  have able := And.intro lt (And.intro proves ((hL Γ s row tame hter).2 _ r proves))
  unfold Made.prove at ho
  rw [dif_pos able] at ho
  simp only [dif_pos hb, dif_pos lt, hf, hl, Option.elim] at ho
  obtain ⟨π, hπ, ho⟩ := mem_bind ho
  obtain rfl := mem_pure ho
  refine ⟨_, rfl, fun shown => ?_⟩
  rw [fixed_eval g (noDraw_opening _ _ _ _)]
  refine congrArg _ (eq_true ?_)
  have deep : B + B * Γ.ρ.K ≤ 2 ^ depth Γ B := Nat.le_pow_clog (by norm_num) _
  have climb := climb_path g (node := fun l r => ora₃ (Γ := Γ) (.tree l r)) (depth Γ B)
    (poolLeaves B _ (fun b => (blocks b).2.digest) fun n => (leaves n).2)
  have c₁ := climb (B + s.n) (by omega)
  have c₂ := climb (s.n / Γ.ρ.K) (by omega)
  rw [poolLeaves, dif_neg (by omega), dif_pos (by simpa using lt)] at c₁
  rw [poolLeaves, dif_pos hb, hf] at c₂
  simp only [Nat.add_sub_cancel_left, hl] at c₁
  simp only [Opening.check, eval_bind, eval_pure, narrow_widen]
  exact ⟨lt, c₁, c₂, block_complete g hG hP sup x fair _ _ _ _ hter ((witness_eq fair _).symm ▸ able.2.2.choose_spec.1) hπ shown⟩

theorem identitiesNeeded_of (some : ∀ κ, ∃ col, Fair κ col) : IdentitiesNeeded := by
  intro Γ g κ b s leaf w sup hter x hx f hf π hπ shown
  rw [fixed_eval g (noDraw_commit _ _)] at hf
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hf
  intro t
  rw [fixed_eval g (noDraw_check _ _ _ _ _)]
  exact congrArg _ (propext (block_tests g sup x (fair_of_mem (some κ) hx) b s leaf w hter hπ shown rfl rfl).1)

end Glaze.Game.At228.Argument.Honest
