import Ml87.Glaze.Centred.Game.Proof.Argument.Honest
import Ml87.Glaze.Centred.Game.Proof.Argument.Paths
import Ml87.Glaze.Centred.Game.Proof.Premises.Blocks
import Ml87.Glaze.Joined.Proof.Argument.Blind
import Ml87.Glaze.Joined.Proof.Argument.HidesWitness
import Ml87.Glaze.Joined.Proof.Relation.Key
-- A copy of `Glaze.Joined.Proof.Runs.Complete` at the constants of ML-DSA-87.
/-! # Honest proofs check on each table, unless the work ran out of tries -/
noncomputable section
namespace Glaze.Game.Joined
open Common hiding Vec
open Common.Hop Common.Threshold Function Classical Matrix
open Finset hiding image
open Glaze.Game.Argument (noDraw_grow noDraw_climb climb_path anyOf_spec far_zero poly_of_coeffs poly_degree_lt coeffs_poly)
open Glaze.Game.Argument.Honest (mem_after mem_bind mem_pure mem_sample mem_each)
open Joined.Argument Joined.Argument.Blinding Joined.Argument.Hiding
variable {Γ : Setting} {κ : Kind} (g : (z : Ora₃ Γ) → z.Ans)

/-- A counter of the work reached its cap. -/
def Proof.Capped (π : Proof κ) : Prop := 2 ^ 24 ≤ π.n ∨ 2 ^ 24 ≤ π.n'
theorem counter_zero {W : ℕ} {β : Type} (a : ℕ → Fin (W + 1) × β) : ∀ k n, counter a k n < n + k → (a (counter a k n)).1 = 0
  | 0, n, h => absurd h (lt_irrefl n)
  | k + 1, n, h => by
    rw [counter] at h ⊢
    split_ifs at h ⊢ with c
    exacts [c, counter_zero a k (n + 1) (by omega)]
attribute [local irreducible] HashTree.grow HashTree.climb each NoDraw pointAt counter

/-! ## Programs with no draw -/
theorem noDraw_ora (z : Ora₃ Γ) : NoDraw (ora₃ z) := noDraw_call z
theorem noDraw_fork (l r : Seed) : NoDraw (ora₃ (Γ := Γ) (.fork l r)) := noDraw_ora _
theorem noDraw_tree (b : Name Γ) (l r : Seed) : NoDraw (ora₃ (.tree b l r)) := noDraw_ora _
theorem eval_ora (z : Ora₃ Γ) : eval g (ora₃ z) = g z := rfl
theorem noDraw_commit (x : Sealed κ) (b : Name Γ) : NoDraw (x.commit b) :=
  noDraw_bind (noDraw_each fun _ => noDraw_ora _) fun _ => noDraw_bind (noDraw_grow noDraw_fork _ _) fun _ => noDraw_bind (noDraw_ora _) fun _ => noDraw_pure _
theorem noDraw_check (π : Proof κ) (b : Name Γ) (s) : NoDraw (π.check b s) := by
  unfold Proof.check
  refine noDraw_bind (noDraw_ora _) fun _ => noDraw_bind (noDraw_ora _) fun _ => noDraw_bind (noDraw_ora _) fun _ =>
    noDraw_bind (noDraw_ora _) fun _ => noDraw_bind (noDraw_ora _) fun w => noDraw_bind (noDraw_each fun p => ?_) fun _ => noDraw_pure _
  cases (if p ∈ w.2 then π.shown p else none) with
  | none => exact noDraw_pure _
  | some y => exact noDraw_bind (noDraw_ora _) fun _ => noDraw_climb noDraw_fork _ _ _ _
theorem noDraw_opening (o : Opening) (r : Node Γ) (K s) : NoDraw (o.check r K s) := by
  unfold Opening.check
  refine noDraw_bind (noDraw_ora _) fun _ => noDraw_bind (noDraw_check ..) fun d => noDraw_bind (noDraw_ora _) fun _ =>
    noDraw_bind (noDraw_climb (noDraw_tree _) _ _ _ _) fun root => noDraw_bind ?_ fun _ => noDraw_pure _
  cases (d.bind fun d => root.map (d, ·)) with
  | none => exact noDraw_pure _
  | some y => exact noDraw_map _ (noDraw_ora _)

/-! ## One proof -/
theorem eval_commit (x : Sealed κ) (b : Name Γ) {f} (hf : eval g (x.commit b) = f) :
    f.tree = eval g (HashTree.grow (fun l r => ora₃ (.fork l r)) 14 fun p => g (.leaf κ b (Fin.ofNat _ p) (x.at (Fin.ofNat _ p)))) ∧
    f.test = x.test (g (.degree κ b f.tree.top)) := by
  simp only [Sealed.commit, front, eval_bind, eval_each, eval_pure, eval_ora] at hf
  subst hf
  exact ⟨rfl, rfl⟩
theorem remask_test (x : Sealed κ) (γ) : remask x γ (x.test γ) = x := congrArg (Sealed.mk x.col x.more) (funext fun j => by
  rw [Sealed.test, poly_of_coeffs ((Polynomial.degree_add_le ..).trans_lt (max_lt (poly_degree_lt _) (lines_degree ..))), add_sub_cancel_right, coeffs_poly])
theorem eval_check (π : Proof κ) (b : Name Γ) (s) {t : Start Γ κ} (ht : t = ⟨b, π.root, π.test, s⟩) {e : Fin 256 × (Fin 5 → Score)} {v : Values κ}
    {w : Fin 16384 × Finset (Fin 16384)} (he : g (.points κ t π.q π.n) = e) (hv : (fun i => solved Γ s (g (.mix κ t)) π.q (e.2 i) (π.v.1 i), π.v.2) = v)
    (hw : g (.finish κ t π.q π.n v π.n') = w) (h₁ : e.1 = 0) (h₂ : w.1 = 0) (h₃ : ∀ p ∈ w.2, ∃ y, π.shown p = some y ∧
      eval g (HashTree.climb (fun l r => ora₃ (.fork l r)) 14 p (g (.leaf κ b p (leafValues (g (.degree κ b π.root)) π.test e.2 v p y.1))) y.2) = some π.root) :
    eval g (π.check b s) = some (g (.digest κ b π.root π.test)) := by
  subst ht he hv hw
  simp only [Proof.check, eval_bind, eval_each, eval_pure, eval_ora]
  refine if_pos ⟨h₁, h₂, fun p hp => ?_⟩
  obtain ⟨y, hy, h⟩ := h₃ p hp
  rw [if_pos hp, hy, Option.elim_some, eval_bind]
  exact h
theorem eval_opening (o : Opening) (b : Name Γ) {K} {s : Shown} {G : Wide} {d root : Seed} (hG : G = g (.matrix ⟨b, o.proof.root, o.proof.test, .early s o.leaf o.salt o.y⟩))
    (hd : eval g (o.proof.check b ⟨s, o.leaf, o.salt, o.y, G, o.z, o.later, o.bits⟩) = some d)
    (hr : eval g (HashTree.climb (fun l r => ora₃ (.tree b l r)) (Nat.clog 2 K) (s.n % K) (g (.entries b s.n o.salt o.leaf)) o.path) = some root)
    (h₁ : s.n / K = b.2.2) (h₂ : ∀ k, |s.pick.2 k| ≤ 1) (h₃ : Bounded o.z) : eval g (o.check (b.1, b.2.1, b.2.2, g (.node b d root)) K s) := by
  subst hG
  simp only [Opening.check, eval_bind, eval_pure]
  refine ⟨h₁, h₂, h₃, ?_⟩
  erw [hd, hr]
  rfl
variable {g}
theorem mem_prove {x : Sealed κ} {f : Front κ} {b : Name Γ} {s π} (hπ : π ∈ (fixed g (x.prove f b s)).support) : π = proofOf g ⟨b, f.tree.top, f.test, s⟩ f.tree x := by
  rwa [fixed_prove, PMF.mem_support_pure_iff] at hπ
/-- The check of an honest proof gives the digest of the block. -/
theorem proof_checks (hg : ∀ z, g z ∈ z.law.support) {x : Sealed κ} {P} (fair : Fair P x.col) {b : Name Γ} {s} (solves : Solves Γ s (held x.col + offset s)) {f}
    (hf : eval g (x.commit b) = f) {π} (hπ : π ∈ (fixed g (x.prove f b s)).support) (free : ¬ π.Capped) :
    eval g (π.check b s) = some (g (.digest κ b f.tree.top f.test)) := by
  obtain ⟨tree, test⟩ := eval_commit g x b hf
  obtain ⟨t, ht⟩ : ∃ t : Start Γ κ, t = ⟨b, f.tree.top, f.test, s⟩ := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = quotients Γ s (g (.mix κ t)) x.col := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = valuesAt (pointsOf g t q) x := ⟨_, rfl⟩
  obtain rfl : π = ⟨f.tree.top, f.test, q, first g t q, v, second g t q v, fun p => if p ∈ placesOf g t q v then
      some (fun k r => (x.at p).1 k (r.castLE (by norm_num)), f.tree.path 14 p) else none⟩ := by subst ht hq hv; exact mem_prove hπ
  have same : (fun i => solved Γ s (g (.mix κ t)) q (pointsOf g t q i) (v.1 i), v.2) = v := by
    subst hv
    exact Prod.ext (funext fun i => hq ▸ honest_solved _ solves (w := held x.col) ⟨rfl, fair.2⟩ _) rfl
  obtain ⟨n₁, n₂⟩ := not_or.1 free
  refine eval_check g _ b s ht rfl same rfl (counter_zero (fun n => g (.points κ t q n)) (2 ^ 24) 0 ((not_le.1 n₁).trans_eq (zero_add _).symm))
    (counter_zero (fun n => g (.finish κ t q (first g t q) v n)) (2 ^ 24) 0 ((not_le.1 n₂).trans_eq (zero_add _).symm)) fun p hp => ⟨_, if_pos hp, ?_⟩
  have apart := points_apart g t hg q (first g t q)
  have vals := leafValues_true x (g (.degree κ b f.tree.top)) f.test apart.1 (fun i => far_zero (apart.2 i)) p
  have path := climb_path g (node := fun l r => ora₃ (Γ := Γ) (.fork l r)) 14 (fun p => g (.leaf κ b (Fin.ofNat _ p) (x.at (Fin.ofNat _ p)))) p p.2
  rw [← tree, Fin.ofNat_val_eq_self, ← remask_test x (g (.degree κ b f.tree.top)), ← test, ← vals] at path
  subst hv
  exact path

/-! ## Pools -/
/-- What a page holds on the table `g`. -/
structure Page.On (p : Page) (g : (z : Ora₃ Γ) → z.Ans) (b : Name Γ) (K : ℕ) (y : Sheet) : Prop where
  masked : Fair (Masked y.hat y.ν) p.sealed.col
  front : eval g (p.sealed.commit b) = p.front
  leaf : ∀ k < K, (p.leaf k).1 = fun c => (y.leaf (b.2.2 * K + k)).elim 0 (·.entries c) - held p.sealed.col c
  tree : eval g (growing b K fun k => g (.entries b (b.2.2 * K + k) (p.leaf k).2 (p.leaf k).1)) = p.tree
  node : g (.node b (g (.digest .block b p.front.tree.top p.front.test)) p.tree.top) = p.node
/-- What a party keeps of a pool, on the table `g`. -/
structure Made.On (m : Made) (g : (z : Ora₃ Γ) → z.Ans) (id : Sid) (i : Party Γ.ρ) (K B : ℕ) (k : (Fin 128 → ℤ) × Four) (e : ℕ → Option Leaf) : Prop where
  size : m.K = K
  key : m.key = k
  sheet : m.sheet = sheetOf k e
  full : ∀ b < B, m.page b ≠ none
  pages : ∀ b, ∀ p ∈ m.page b, b < B ∧ p.On g (id, i, b) K (sheetOf k e) ∧ m.listed.1.getD b 0 = p.node
  keyed : Fair (Keyed k) m.sealed.col
  front : eval g (m.sealed.commit (id, i, 0)) = m.front
  digest : g (.digest .key (id, i, 0) m.front.tree.top m.front.test) = m.listed.2
theorem page_on {b : Name Γ} {K y p} (hp : p ∈ (fixed g (commitBlock b K y)).support) : p.On g b K y := by
  unfold commitBlock at hp
  obtain ⟨x, hx, h₁⟩ := mem_bind hp
  obtain ⟨l, hl, h₂⟩ := mem_bind (mem_after (noDraw_ora _) (mem_after (noDraw_commit _ _) h₁))
  have h₃ := mem_after (noDraw_ora _) (mem_after (noDraw_grow (noDraw_tree b) _ _) h₂)
  obtain rfl := mem_pure h₃
  have one (k : Fin K) : (l k).1.1 = (fun c => (y.leaf (b.2.2 * K + k)).elim 0 (·.entries c) - held x.col c) ∧
      (l k).2 = g (.entries b (b.2.2 * K + k) (l k).1.2 (l k).1.1) := by
    obtain ⟨salt, -, h⟩ := mem_bind (mem_each hl k)
    rw [(PMF.mem_support_pure_iff ..).1 h]
    exact ⟨rfl, rfl⟩
  refine ⟨(seals _ _ (masked_exists ..)).2.1 x (mem_sample hx), rfl, fun k hk => ?_, ?_, rfl⟩
  · exact (congrArg Prod.fst (padWith_lt _ _ hk)).trans (one ⟨k, hk⟩).1
  · exact congrArg (fun f => eval g (growing b K f)) (funext fun k => by rw [(one k).2]; dsimp only; rw [padWith_fin])
theorem made_on {id i K B k e m} (hm : m ∈ (fixed g (commitPool id i K B k e)).support) : m.On g id i K B k e := by
  unfold commitPool at hm
  obtain ⟨pages, hp, h₁⟩ := mem_bind hm
  obtain ⟨x, hx, h₂⟩ := mem_bind h₁
  have h₃ := mem_after (noDraw_ora _) (mem_after (noDraw_commit _ _) h₂)
  obtain rfl := mem_pure h₃
  refine ⟨rfl, rfl, rfl, fun b hb => ?_, fun b p h => ?_, (seals _ _ (keyed_exists k)).2.1 x (mem_sample hx), rfl, rfl⟩
  · exact (padWith_lt none (fun b => some (pages b)) hb).trans_ne (Option.some_ne_none _)
  · have lt : b < B := lt_of_padWith_ne none (fun b => some (pages b)) (Option.ne_none_iff_exists'.2 ⟨p, h⟩)
    obtain rfl : pages ⟨b, lt⟩ = p := Option.some.inj ((padWith_lt none (fun b => some (pages b)) lt).symm.trans h)
    exact ⟨lt, page_on (mem_each hp ⟨b, lt⟩), by simp [lt]⟩

/-! ## Openings and the key block -/
theorem mem_trials {β : Type} {one : Code₃ Γ (Option β)} {x : ℕ × β} : ∀ left count, some x ∈ (fixed g (trials one left count)).support → some x.2 ∈ (fixed g one).support
  | 0, _, h => by cases mem_pure h
  | left + 1, _, h => by
    rw [trials] at h
    obtain ⟨_ | y, hy, h⟩ := mem_bind h
    · exact mem_trials left _ h
    · cases mem_pure h; exact hy
theorem mem_trial {p : Page} {b : Name Γ} {s o a x} (h : some x ∈ (fixed g (p.trial b s o a)).support) : ∃ y : Fin 70 → ℤ,
    x.1 = (fun j => y j - held p.sealed.col (spot (533 + j))) ∧ x.2.1 = g (.matrix ⟨b, p.front.tree.top, p.front.test, .early s o.1 o.2 x.1⟩) ∧
    x.2.2 = y + x.2.1 *ᵥ a ∧ Within x.2.2 := by
  unfold Page.trial at h
  obtain ⟨y, -, h₁⟩ := mem_bind h
  obtain ⟨c, hc, h₂⟩ := mem_bind (mem_after (noDraw_ora _) h₁)
  obtain ⟨c', -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (mem_sample hc)
  have h₃ := mem_pure h₂
  split_ifs at h₃ with kept
  cases h₃
  exact ⟨y, rfl, rfl, rfl, (of_decide_eq_true kept).2⟩
variable (hg : ∀ z, g z ∈ z.law.support) {id i K B k e} {m : Made} (hm : m.On g id i K B k e)
include hg hm
/-- **An honest opening checks**, unless a counter reached its cap. -/
theorem opening_checks (pos : 0 < K) {s : FullClaim Γ} (hter : ∀ k, |s.pick.2 k| ≤ 1) {r o} (ho : some o ∈ (fixed g (m.prove id i s r)).support) (free : ¬ o.2.proof.Capped) :
    fixed g (o.2.check (id, i, s.n / K, m.listed.1.getD (s.n / K) 0) K s.shown) = pure True := by
  unfold Made.prove at ho
  rw [hm.size, hm.sheet] at ho
  dsimp only at ho
  rcases hp : m.page (s.n / K) with _ | p <;> rw [hp] at ho
  · cases mem_pure ho
  rcases hx : anyOf (Able Γ (sheetOf k e) s r) with _ | ⟨x, w⟩ <;> rw [hx] at ho
  · cases mem_pure ho
  obtain ⟨_ | ⟨count, d, G, z⟩, ht, h₁⟩ := mem_bind ho
  · cases mem_pure h₁
  obtain ⟨π, hπ, h₂⟩ := mem_bind h₁
  cases mem_pure h₂
  obtain ⟨y, hd, hG, hz, within⟩ := mem_trial (mem_trials _ _ ht)
  obtain ⟨-, page, node⟩ := hm.pages _ p hp
  obtain ⟨proves, wit⟩ := anyOf_spec hx
  have lt := Nat.mod_lt s.n pos
  have leaf : (p.leaf (s.n % K)).1 = fun c : {c // IsLeaf c} => w c - held p.sealed.col c := by
    rw [page.leaf _ lt, Nat.div_add_mod', proves.1]
    exact funext fun c => congrArg (· - _) (wit.2.1 c).symm
  have solves := solves_sent wit page.masked.1 y (p.leaf (s.n % K)).2 G
  dsimp only [sent] at solves hd hG hz within free ⊢
  rw [← leaf, ← hd, ← hz] at solves
  have checks := proof_checks hg page.masked solves page.front hπ free
  have top : π.root = p.front.tree.top ∧ π.test = p.front.test := by rw [mem_prove hπ]; exact ⟨rfl, rfl⟩
  have path := climb_path g (node := fun l r => ora₃ (.tree (id, i, s.n / K) l r)) (Nat.clog 2 K)
    (padWith 0 fun k : Fin K => g (.entries (id, i, s.n / K) (s.n / K * K + k) (p.leaf k).2 (p.leaf k).1)) (s.n % K) (lt.trans_le (Nat.le_pow_clog one_lt_two K))
  rw [padWith_lt _ _ lt, Nat.div_add_mod', show eval g (HashTree.grow _ _ _) = p.tree from page.tree] at path
  rw [← top.1, ← top.2] at hG
  rw [fixed_eval g (noDraw_opening ..), node, ← page.node]
  exact congrArg _ (eq_true (eval_opening g _ (id, i, s.n / K) hG checks path rfl hter within.1))
/-- **An honest proof on the key block checks**, unless a counter reached its cap. -/
theorem key_checks {s π} (hπ : some π ∈ (fixed g (m.proveKey id i s)).support) (free : ¬ π.Capped) : fixed g (π.checkKey (id, i, m.listed.2) s) = pure True := by
  unfold Made.proveKey at hπ
  split_ifs at hπ with holds
  swap
  · cases mem_pure hπ
  obtain ⟨π', hπ', h⟩ := mem_bind hπ
  cases mem_pure h
  have solves : Solves Γ (κ := .key) s (held m.sealed.col + offset (κ := .key) s) :=
    (Relation.keyLifts Γ s).2 k _ (hm.key ▸ holds) fun n hn => (add_zero _).trans (hm.keyed.1 n hn)
  rw [Proof.checkKey, fixed_eval g (noDraw_map _ (noDraw_check ..)), eval_map, proof_checks hg hm.keyed solves hm.front hπ' free, hm.digest]
  exact congrArg _ (eq_self _)
omit hg in
/-- The party gives a proof on the key block if the relation holds. -/
theorem key_given {s o} (holds : s.Holds k) (ho : o ∈ (fixed g (m.proveKey id i s)).support) : ∃ π, o = some π := by
  rw [Made.proveKey, if_pos (hm.key ▸ holds)] at ho
  exact (mem_bind ho).imp fun _ h => mem_pure h.2

end Glaze.Game.Joined
