import Glaze.Centred.Game.Statement.Relayed
import Glaze.Centred.Game.Proof.Engine.Played
-- A copy of `Glaze.Game.Witness.Engine` for lists of rows, files and three widths.
/-! # Accounts exist, and a relayed pool passes -/
noncomputable section
namespace Glaze.Game.OnEngine.Witness
open Common hiding Vec
open Function Classical Sign Fresh
open Finset hiding image
open Moulin (Fp)
open Moulin.Engine (Cell Results Setup Heard Var Task Account Outputs honest distM)
open MoulinUnaided.Engine (Consistent)
open MoulinUnaided.Engine.Witness (relays Plain Lives All Runs truly)
variable {Γ : Setting} {C : Finset (Party Γ.ρ)} {R : ℕ}

/-- **Each order has a number**, which gives it back but for the file, if the count of blocks fits two bytes and the row one. -/
def Codes : Prop := ∀ Γ (B : Order Γ), B.blocks < 2 ^ 16 → B.row < 256 → (.ofNat B.code : Order Γ) = { B with file := [] }
/-- **Each accepted request has a consistent account**, so the claims on the redraw speak of each pool. -/
def Accounts : Prop := ∀ (Γ : Setting) C R S (B : Order Γ), Γ.ρ ∈ rows → Γ.Δ.OnRows → #C < Γ.ρ.T → B.row < 256 → #S = (Γ.row B.row).T' →
  (Row.request (Γ.row B.row) B.size).Accepted →
  ∃ a u out, a.t = poolTask S B ∧ Consistent (layout (Γ := Γ) (C := C) (R := R)) [] a u out
/-- **A relayed session among honest members passes and gives true coins.** For all values `x` that the ideal coins can draw, the session
stores shares that sum to `x` with a positive chance. -/
def Hands : Prop := ∀ (Γ : Setting) C R Qa Qs Qr r S (B : Order Γ) id, Γ.ρ ∈ rows → Γ.Δ.OnRows → 0 < R → Γ.ρ.N ≤ r → #C < Γ.ρ.T → Disjoint S C → B.row < 256 →
  #S = (Γ.row B.row).T' → (Row.request (Γ.row B.row) B.size).Accepted → ∀ x ∈ (each B.size fun _ => (Γ.row B.row).values).support, let t := poolTask S B
  0 < Moulin.Engine.chance 0 (rules r) ((rest (P := glaze Γ) C R (model₃ Γ Qa Qs Qr)).after layout).upper
    (fun _ _ => relays t (layout t) (max ((Γ.row B.row).chain - 1) 6 + 7) id) fun _ w =>
      ∃ p ∈ w.1.1.shared.coins id, p.set = S ∧ p.order = { B with file := [] } ∧ p.taken = ∅ ∧ ∃ u ∈ p.shares, ∀ k, ∑ i ∈ S, u k.val i = x k
/-- **A pool reads the matrix of each party** on each string. Control: from the empty state of the channel code it finds none, and does not start. -/
def Reads : Prop := ∀ Γ C R (s : Moulin.Engine.Crs (setup Γ C R)) S B, Γ.ρ ∈ rows → #C < Γ.ρ.T →
  (OnWire.desk s).matrices OnWire.limits s.W (poolTask S B) = some s.W ∧
  ({ OnWire.desk s with seeded := fun _ => none }).matrices OnWire.limits s.W (poolTask S B) = none

theorem reads : Reads := fun Γ C R s S B h hC => by
  refine ⟨?_, rfl⟩
  simp only [MoulinUnaided.EngineWire.Desk.matrices, poolTask, OnWire.desk, OnWire.limits, Nat.mod_one, zero_add, if_true, Option.map_some]
  congr; funext j
  have : j.val < 128 := ((setup_ok (R := R) h hC).1 j).2
  simp [Moulin.Engine.nth, this]
theorem rows_signers : ∀ ρ ∈ rows, ρ.T ≤ ρ.T' := by decide +kernel
theorem codes : Codes := fun Γ ⟨b, r, name, _⟩ hb hr => by
  have digits (d : Dig) : (fun i => Fin.ofNat _ ((∑ i, (d i).val * 256 ^ i.val) / 256 ^ i.val)) = d :=
    (funext fun i => Fin.ext (by rw [← finFunctionFinEquiv_apply]; rfl)).trans (finFunctionFinEquiv.symm_apply_apply d)
  have parts (x : ℕ) : let n := b + 2 ^ 16 * r + 2 ^ 24 * x; n % 2 ^ 16 = b ∧ n / 2 ^ 16 % 256 = r ∧ n / 2 ^ 24 = x := by
    dsimp only at hb hr ⊢; omega
  simp only [Order.ofNat, Order.code, parts]
  cases name with
  | none => rfl
  | some d => rw [Option.elim_some, if_neg (by omega), Nat.add_sub_cancel_left, digits]
variable {S : Finset (Party Γ.ρ)} {B : Order Γ}
theorem order_task (h : Γ.Δ.OnRows) (hB : B.row < 256) (ok : (Row.request (Γ.row B.row) B.size).Accepted) :
    order (poolTask S B : Task (setup Γ C R)) = { B with file := [] } :=
  codes Γ B ((Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left ok.1)).trans_lt ((Main.hasRoom _ (h _) _).2 ok)) hB
theorem order_bare (h : Γ.Δ.OnRows) (hB : B.row < 256) (bare : B.file = []) (ok : (Row.request (Γ.row B.row) B.size).Accepted) :
    order (poolTask S B : Task (setup Γ C R)) = B := (order_task h hB ok).trans (by rw [← bare])
theorem task_ok (h : Γ.Δ.OnRows) (hS : #S = (Γ.row B.row).T') : (poolTask S B : Task (setup Γ C R)).Ok :=
  ⟨nofun, fun j _ => by simp [Setup.on], (rows_signers _ (h _)).trans hS.ge, by decide⟩
theorem layout_task (h : Γ.Δ.OnRows) (hB : B.row < 256) (hS : #S = (Γ.row B.row).T') (ok : (Row.request (Γ.row B.row) B.size).Accepted) :
    layout (poolTask S B : Task (setup Γ C R)) = (Row.request (Γ.row B.row) B.size).layout True _ := by
  rw [layout, order_task h hB ok]
  exact congrArg (Request.layout _ · _) (eq_true ⟨hS, ok⟩)
theorem leads (h : Γ.Δ.OnRows) (hC : #C < Γ.ρ.T) (hS : #S = (Γ.row B.row).T') :
    ∃ i, (honest (poolTask S B : Task (setup Γ C R)).old).head? = some i := by
  rw [← Option.ne_none_iff_exists', Ne, List.head?_eq_none_iff, honest, ← List.length_eq_zero_iff, length_sort, card_eq_zero,
    sdiff_eq_empty_iff_subset]
  exact fun e => absurd (card_le_card e) (by have : Γ.ρ.T ≤ _ := (rows_signers _ (h _)).trans hS.ge; show ¬ #S ≤ #C; omega)
theorem accounts : Accounts := fun Γ C R S B h sized hC hB hS ok => by
  let r := Row.request (Γ.row B.row) B.size; let t : Task (setup Γ C R) := poolTask S B
  obtain ⟨i₀, hi⟩ := leads (R := R) sized hC hS
  obtain ⟨seen, last, out, h1, h2⟩ := rounds_true (G := setup Γ C R) r 1 ((layout t).exact 1)
    ((List.range (max (r.n - 1) 6)).map fun s => opens r.n s ×ˢ List.range r.A) 0 ⟨0, 0, []⟩
  refine ⟨⟨t, layout t, i₀, 1, 0, seen, last, 0, 0, 0⟩, (1, 0), out, rfl, rfl,
    ⟨setup_ok h hC, task_ok sized hS, Main.layoutFits _ _ _ _ (task_ok sized hS), (mem_sort _).1 (List.mem_of_mem_head? hi), fun _ _ => ⟨rfl, rfl⟩, ?_⟩,
    hi, rfl, ⟨fun p c _ => (exact_one ..).symm, h2, nofun⟩, nofun⟩
  show ((layout t).run 1 0).Ran ⟨0, 0, []⟩ seen (some out) last
  rw [layout_task sized hB hS ok, show (Request.layout _ True _).run 1 0 = r.program 1 from if_pos trivial, Request.program, if_pos]
  exacts [h1, fun _ _ _ _ => root_one]
/-- Fresh values on which the program does not halt, and whose outputs sum to the values `x`. -/
theorem fresh_for (h : Γ.Δ.OnRows) (hC : #C < Γ.ρ.T) (hd : Disjoint S C) (hB : B.row < 256)
    (hS : #S = (Γ.row B.row).T') (ok : (Row.request (Γ.row B.row) B.size).Accepted) {x} (hx : x ∈ (each B.size fun _ => (Γ.row B.row).values).support) :
    let t := poolTask (R := R) S B
    ∃ z, (∀ (D : Moulin.Engine.Scene (setup Γ C R)) y, D.t = t → D.L = layout t → MoulinUnaided.Engine.Witness.fresh D y = z →
      ¬ MoulinUnaided.Engine.Witness.Halts D 0 y) ∧ ∀ o : Outputs (setup Γ C R), (∃ (D : Moulin.Engine.Scene (setup Γ C R)) (y : _) (out : _)
      (σ : Moulin.Engine.Party (setup Γ C R) → Var → Fp), o.t = t ∧ D.t = t ∧ D.L = layout t ∧ MoulinUnaided.Engine.Witness.fresh D y = z ∧
      (MoulinUnaided.Engine.Witness.ran D 0 y).1 = some out ∧ (∀ j ∈ t.old, o.shares j = out.held.map (D.share j (σ j))) ∧
      ∀ v, MoulinUnaided.Engine.Witness.InRun D.L v → (∀ p c, v = .inr (p, c) → ¬ D.L.Shown t p c) → ∑ j ∈ t.old, σ j v = D.L.exact z v) →
      ∀ k, ∑ i ∈ S, coinAt ((MoulinUnaided.Engine.honestPart o).shares i) k.val = x k := by
  intro t
  let q := Row.request (Γ.row B.row) B.size
  have e : layout t = q.layout True _ := layout_task h hB hS ok
  rw [← drawn, Ladder.each_map _ _ fun _ => coinOf (Γ.row B.row), Ladder.each_unif, PMF.mem_support_map_iff] at hx
  obtain ⟨f, -, rfl⟩ := hx
  obtain ⟨z, hz⟩ := exists_fresh (r := q) ok f
  obtain ⟨-, inside, prod⟩ := placing q (setup Γ C R) ok
  obtain ⟨-, -, -, sq, -⟩ := masking q.n ok.2.1
  let cells (p c) : Fp := if (q.layout True (setup Γ C R)).Shown t p c then (q.layout True (setup Γ C R)).exact z (.inr (p, c)) else 0
  have one (k) (hk : k < q.A) (a) (ha : a ∈ signs q.n) : q.rt cells k a = root 1 := congrArg root <|
    (if_pos ⟨trivial, k, hk, a, ha, rfl⟩).trans (((prod k hk _ _ (sq a ha)).2 z).trans (((hz ⟨k, hk⟩).1 a ha).trans (root_sq root_one)))
  have good : ∀ k < q.A, ∀ a ∈ signs q.n, root (uncurry cells (q.square k a)) ≠ 0 := fun k hk a ha => (one k hk a ha).trans_ne root_one
  have run (D : Moulin.Engine.Scene (setup Γ C R)) (x) (hD : D.L = q.layout True _) (ht : D.t = t) (hx : MoulinUnaided.Engine.Witness.fresh D x = z) :
      ∃ g y, ∃ h₀ : Heard (setup Γ C R), (MoulinUnaided.Engine.Witness.ran D 0 x).1 = (truly ((q.layout True (setup Γ C R)).exact z) g y (q.rounds cells
        ((List.range (max (q.n - 1) 6)).map fun s => opens q.n s ×ˢ List.range q.A) 0) h₀).1 := by
    unfold MoulinUnaided.Engine.Witness.ran Moulin.Engine.program
    simp only [hx, hD, ht]
    rw [show ∀ cells g, (q.layout True (setup Γ C R)).run cells g = q.program cells from fun _ _ => if_pos trivial, Request.program,
      if_pos good]
    exact ⟨_, _, _, rfl⟩
  refine ⟨z, fun D x ht hD hx c => ?_, fun o ⟨D, x, out, σ, he, ht, hD, hx, ho, sh, sums⟩ k => ?_⟩
  · obtain ⟨g, y, h₀, e'⟩ := run D x (hD.trans e) ht hx
    exact rounds_live _ _ _ _ _ _ _ _ (e'.symm.trans c)
  obtain ⟨g, y', h₀, e'⟩ := run D x (hD.trans e) ht hx
  obtain ⟨seen, last, ran, true⟩ := rounds_truly cells _ _ _ _ _ _ _ (e'.symm.trans ho)
  obtain ⟨roots, t', rfl, opened⟩ := running masking reading q _ cells h₀ last seen out ok.2.1 (by
    rw [Request.program, if_pos good]; exact ran)
  have tr : q.True (setup Γ C R) cells t' z := ⟨fun k hk a ha => (one k hk a ha).symm ▸ (hz ⟨k, hk⟩).1 a ha, (opened _).1 true⟩
  obtain ⟨i₀, hi⟩ := leads (R := R) h hC hS
  have old : D.t.old = S := by rw [ht]; rfl
  have some : D.t.old.Nonempty := ⟨i₀, old ▸ (mem_sdiff.1 ((mem_sort _).1 (List.mem_of_mem_head? hi))).1⟩
  have each (i) (hi : i ∈ S) : coinAt ((MoulinUnaided.Engine.honestPart o).shares i) k = coinOn ((List.range (23 * q.A)).map fun i =>
      (q.wires cells t' (i / 23)).output q.n q.far (i % 23)) k (D.share i (σ i)) :=
    congrArg (coinAt · k) ((if_pos (he ▸ mem_sdiff.2 ⟨hi, disjoint_left.1 hd hi⟩)).trans (sh i hi))
  rw [sum_congr rfl each, ← map_sum]
  refine .trans (congrArg (coinAt · k) (List.map_congr_left fun F hF => ?_)) ((outputs_true placing valued _ ok roots tr k.2).trans
    (congrArg _ (.trans ?_ (hz k).2)))
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hF
    have hk : i / 23 < q.A := by have := List.mem_range.1 hi; omega
    rw [Finset.sum_apply, ← old, sum_share D some, old]
    have at' (v) (h1 : MoulinUnaided.Engine.Witness.InRun (q.layout True (setup Γ C R)) v)
        (h2 : ∀ p c, v = .inr (p, c) → ¬ (q.layout True (setup Γ C R)).Shown t p c) :
        ev (∑ j ∈ S, σ j) (Moulin.Engine.one v) = ev ((q.layout True (setup Γ C R)).exact z) (Moulin.Engine.one v) := by
      rw [ev_one, ev_one, Finset.sum_apply, ← e, ← show D.L = layout t from hD]
      exact sums v ((hD.trans e).symm ▸ h1) ((hD.trans e).symm ▸ h2)
    refine output_mem (far := q.far) ok.2.1 (q.wires cells t' (i / 23)) (LinearMap.eqLocus (ev (∑ j ∈ S, σ j)) (ev ((q.layout True (setup Γ C R)).exact z)))
      ((ev_const _).trans (ev_const _).symm) (fun y hy => at' (.inl (q.spot _ y)) ((inside _ hk y hy).trans_eq (if_pos trivial).symm)
        fun _ _ c => (Sum.inl_ne_inr c).elim) (fun y y' hp ne => at' (.inr (q.product _ y y')) ?_ ?_) (Nat.mod_lt i (by norm_num : 23 > 0))
    · exact (prod _ hk y y' hp).1.trans_eq (by simp [Request.layout])
    · rintro p c e' ⟨-, k', hk', a, ha, e''⟩
      exact apart ok hk hp ne hk' ha (e''.symm.trans (Sum.inr.inj e').symm)
  · refine Prod.ext (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) rfl
    · exact congrArg (fun c => decide (z (q.spot k (source (bit i))) = c)) (one k k.2 _ (mem_signs.2 (.inl ⟨i, rfl⟩)))
    · exact congrArg (fun c => decide (z (q.spot k (source (index i))) = c)) (one k k.2 _ (mem_signs.2 (.inr ⟨i, rfl⟩)))
theorem hands : Hands := by
  intro Γ C R Qa Qs Qr r S B id h sized h0 hr hC hd hB hS ok x hx t
  let K := rest (P := glaze Γ) C R (model₃ Γ Qa Qs Qr)
  obtain ⟨y, hy⟩ := (distM 0 (K.after layout).upper.init).support_nonempty
  have empty : y.2.1.1.shared.coins id = none := by
    have := (K.law_step layout _ _).symm.trans (rfl : _ = distM 0 (K.after layout).upper.init) ▸ hy
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 this
    iterate 3 obtain ⟨_, -, hz⟩ := (PMF.mem_support_bind_iff ..).1 hz
    cases (PMF.mem_support_pure_iff ..).1 hz; rfl
  obtain ⟨z, live, sums⟩ := fresh_for (R := R) sized hC hd hB hS ok hx
  refine relayed_on (U := (K.after layout).upper) (ρ := rules r) id (setup_ok h hC) (task_ok sized hS) hr
    (by simpa [t, poolTask, Task.old, Task.new, Task.to] using hd) (MoulinUnaided.Joined.Witness.ruled K layout) (Main.layoutFits _ _ _ _ (task_ok sized hS))
    (by rw [show (rules r).lay (poolTask S B) = _ from layout_task sized hB hS ok]; exact plain ok rfl) z live h0 (fun _ _ => _root_.id) hy
    fun o D x out σ he ht hD hx ho sh sum w hw => ?_
  have h1 := (K.law_step layout (K.handOver id o _) _).symm.trans (rfl : _ = distM 0 ((K.after layout).upper.enter id o _)) ▸ hw
  obtain ⟨i₀, hi⟩ := leads (R := R) sized hC hS
  have h2 : K.handOver id o y.2.1 = pure (some (), store id t (fun k i => coinAt ((MoulinUnaided.Engine.honestPart o).shares i) k) y.2.1.1, y.2.1.2) :=
    (if_pos trivial).trans (by rw [show t = o.t from he.symm]; rfl)
  rw [h2] at h1
  cases (PMF.mem_support_pure_iff ..).1 (K.law_pure _ _ ▸ h1)
  show ∃ p ∈ (store id t _ y.2.1.1).shared.coins id, _
  simp only [store, empty, show (honest t.old).head? = some i₀ from hi, update_self]
  exact ⟨_, rfl, rfl, order_task (C := C) (R := R) (S := S) sized hB ok, rfl, _, rfl, sums o ⟨D, x, out, σ, he, ht, hD, hx, ho, sh, sum⟩⟩

end Glaze.Game.OnEngine.Witness
