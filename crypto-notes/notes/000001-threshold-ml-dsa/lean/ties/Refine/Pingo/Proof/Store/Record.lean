import Refine.Pingo.Proof.Store.Base
import Refine.Pingo.Proof.Store.Public
/-! # The record of a key -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq Pair)
open _root_.Pingo
open Refine.Mldsa (Gives read Took AllRed Red)
open Refine.Glaze (Flow label cshake stream digest two Runs)
open Coin (Row)
open Finset
namespace Sto

/-- n polynomials hold the listed values. -/
def Grid (v : List Mldsa.Poly) (n : ℕ) (t : ℕ → ℕ) : Prop := v.length = n ∧ ∀ c < 256 * n, (cell v (c / 256) (c % 256)).val = t c
theorem Grid.at {v n t} (h : Grid v n t) {j i : ℕ} (hj : j < n) (hi : i < 256) : (cell v j i).val = t (256 * j + i) := by
  rw [← h.2 _ (by omega)]; congr 2 <;> omega
theorem Grid.red {v n t} (h : Grid v n t) (ht : ∀ c < 256 * n, t c < Common.q) : AllRed v n :=
  ⟨h.1.ge, fun j hj i hi => (h.at hj hi).trans_lt (ht _ (by omega))⟩

theorem image_spec (hw : Words64) (b : Slice U8) : key.image b ⦃ r => Res (fun v t => Grid v.val 6 (t[·]!) ∧ t.length = 1536 ∧ ∀ x ∈ t, x < Common.q) r
    ((getBits (.replicate 1536 23) (bytes b.val)).elim (.error .Malformed) fun t => if ∀ v ∈ t, v < Common.q then .ok t else .error .Malformed) ⦄ := by
  unfold key.image
  simp only [Dr.K_eq, bind_tc_ok]
  step as ⟨n, en⟩
  step with unpack_spec hw 23#u32 (by decide) b n (by rw [en]; decide) as ⟨r, hr⟩
  rw [show n.val = 1536 from en] at hr
  cases e : getBits (.replicate 1536 23) (bytes b.val) with
  | none =>
    rw [e] at hr
    rcases r with _ | r
    · exact hr.elim
    · simp only [branch_err, bind_tc_ok, residual_err]; exact (spec_ok _).2 hr
  | some t =>
    rw [e] at hr
    rcases r with v | r
    swap; · exact hr.elim
    have lt : t.length = 1536 := (getBits_some e).2.1.trans List.length_replicate
    have hv : nats v.val = t := hr
    have lv : v.val.length = 1536 := by rw [← lt, ← hv]; simp [nats]
    have g (c : ℕ) (hc : c < 1536) : (v.val[c]!).val = t[c]! := by
      rw [← hv, nats, getElem!_pos v.val c (by omega), getElem!_pos _ c (by simp; omega), List.getElem_map]
    simp only [branch_ok, bind_tc_ok, Option.elim]
    step with grid_spec (inst := core.clone.CloneU32) (fun _ => rfl) 0#u32 6#usize as ⟨o, lo, _⟩
    step as ⟨m, em⟩
    unfold key.image_loop
    refine span_loop stepsSize _ (fun k (o : alloc.vec.Vec Mldsa.Poly) => o.val.length = 6 ∧ ∀ c < k, t[c]! < Common.q ∧ (cell o.val (c / 256) (c % 256)).val = t[c]!)
      _ _ _ _ ⟨lo, nofun⟩ ?_ ?_
    · rintro c it it' o _ hc e ⟨h1, h2⟩
      have hc' : c.val < 1536 := by omega
      simp only [key.image_loop.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
      step with uget v c (by omega) as ⟨x, ex⟩
      have vx : x.val = t[c.val]! := ex ▸ g _ hc'
      split
      · next big =>
        refine (spec_ok _).2 (.inr ⟨_, rfl, ?_⟩)
        rw [if_neg fun a => absurd (a _ (List.getElem_mem (by omega : c.val < t.length))) (by
          rw [← getElem!_pos t, ← vx, ← Q_val]; scalar_tac)]
        rfl
      · next small =>
        step with uget v c (by omega) as ⟨x', ex'⟩
        step as ⟨j, ej⟩
        step with umut o j (by omega) as ⟨a, back, ea, eb⟩
        step as ⟨i, ei⟩
        step as ⟨a', ea'⟩
        refine .inl ⟨_, rfl, by rw [eb]; simpa using h1, fun u hu => ?_⟩
        rw [eb, ea', ea, cell_set _ _ _ (by omega) (by omega)]
        by_cases d : u = c.val
        · subst d; rw [if_pos ⟨ej.symm, ei.symm⟩, ex', ← ex]; exact ⟨by rw [← vx, ← Q_val]; scalar_tac, vx⟩
        · rw [if_neg (by omega)]; exact h2 u (by omega)
    · rintro it it' o e ⟨h1, h2⟩
      simp only [key.image_loop.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
      have h3 (c : ℕ) (hc : c < 1536) := h2 c (by simp; omega)
      have all : ∀ x ∈ t, x < Common.q := fun x hx => by
        obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hx
        rw [← getElem!_pos t]; exact (h3 c (by omega)).1
      exact (spec_ok _).2 ⟨_, rfl, by rw [if_pos all]; exact ⟨⟨h1, fun c hc => (h3 c hc).2⟩, lt, all⟩⟩

theorem fraction_spec (s : Slice U32) (hl : 1280 ≤ s.val.length) (hs : ∀ x ∈ s.val, x.val < 1024) : key.fraction s ⦃ v =>
    v.length = 5 ∧ AllRed v.val 5 ∧ flat v.val = fun c => (((nats s.val)[c.val]! : ℕ) : Fq) * (1024 : Fq)⁻¹ ⦄ := by
  unfold key.fraction
  simp only [Dr.L_eq, bind_tc_ok]
  step with grid_spec (inst := core.clone.CloneU32) (fun _ => rfl) 0#u32 5#usize as ⟨o, lo, _⟩
  have G : ramp.GRID.val = 10 := by simp [ramp.GRID]
  step as ⟨p, ep, _⟩
  have vp : p.val = 1024 := by rw [ep, G]; simp [U32.size, U32.numBits]
  step with inverse_spec p (by rw [vp]; decide) (by omega) as ⟨w, w1, w2⟩
  step as ⟨m, em⟩
  unfold key.fraction_loop
  refine index_loop _ (fun k (o : alloc.vec.Vec Mldsa.Poly) => o.val.length = 5 ∧ ∀ c < k, (cell o.val (c / 256) (c % 256)).val < Common.q ∧
    ((cell o.val (c / 256) (c % 256)).val : Fq) = (((nats s.val)[c]! : ℕ) : Fq) * (1024 : Fq)⁻¹) _ _ _ _ (by simp) ⟨lo, nofun⟩ ?_ ?_
  · rintro c it it' o hc e ⟨h1, h2⟩
    have hc' : c.val < 1280 := by omega
    simp only [key.fraction_loop.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
    step as ⟨x, ex⟩
    step with Mldsa.mul_spec x w ((hs _ (ex ▸ List.getElem_mem _)).trans (by decide)) w1 as ⟨y, y1, y2⟩
    step as ⟨j, ej⟩
    step with umut o j (by omega) as ⟨a, back, ea, eb⟩
    step as ⟨i, ei⟩
    step as ⟨a', ea'⟩
    refine ⟨_, rfl, by rw [eb]; simpa using h1, fun u hu => ?_⟩
    rw [eb, ea', ea, cell_set _ _ _ (by omega) (by omega)]
    by_cases d : u = c.val
    · subst d
      rw [if_pos ⟨ej.symm, ei.symm⟩, y2, w2, vp, ex, nats, getElem!_pos _ c.val (by simp; omega), List.getElem_map]; exact ⟨y1, rfl⟩
    · rw [if_neg (by omega)]; exact h2 u (by omega)
  · rintro it it' o e ⟨h1, h2⟩
    simp only [key.fraction_loop.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
    refine (spec_ok _).2 ⟨_, rfl, h1, ⟨h1.ge, fun j hj i hi => ?_⟩, funext fun c => (h2 c (by have := c.2; omega)).2⟩
    have := (h2 (256 * j + i) (by omega)).1
    rwa [show (256 * j + i) / 256 = j by omega, show (256 * j + i) % 256 = i by omega] at this

theorem split_spec (t : Mldsa.Poly) (h : Red t) (a b) : key.split t a b ⦃ a b => ∀ i < 256,
    ((a.val[i]!).val, (b.val[i]!).val) = Fips204.power2Round (t.val[i]!).val ∧ 0 ≤ (a.val[i]!).val ∧ (a.val[i]!).val < 2 ^ 10 ∧ |(b.val[i]!).val| ≤ 2 ^ 12 ⦄ := by
  unfold key.split key.split_loop
  step with Mldsa.power2rounds_spec t h as ⟨hi, lo, h1, h2, h3, h4⟩
  refine index_loop _ (fun k (s : Std.Array I64 256#usize × Std.Array I64 256#usize) => ∀ i < k,
    (s.1.val[i]!).val = (hi.val[i]!).val ∧ (s.2.val[i]!).val = (lo.val[i]!).val) _ _ _ _ (by simp) nofun ?_ ?_
  · rintro i it it' ⟨a, b⟩ hi' e h5
    simp only [key.split_loop.body, e, bind_tc_ok, lift]
    step with aget hi i hi' as ⟨x, ex⟩
    step as ⟨a', ea⟩
    step with aget lo i hi' as ⟨y, ey⟩
    step as ⟨b', eb⟩
    refine ⟨_, rfl, fun u hu => ?_⟩
    have hi'' : i.val < 256 := hi'
    simp only [ea, eb, Array.set_val_eq]
    rw [bang_set _ _ _ _ (by simpa using hi''), bang_set _ _ _ _ (by simpa using hi'')]
    split
    · subst u; rw [← ex, ← ey]; exact ⟨hcast32 x, by scalar_tac⟩
    · exact h5 u (by omega)
  · rintro it it' ⟨a, b⟩ e h5
    simp only [key.split_loop.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
    refine (spec_ok _).2 ⟨_, rfl, fun i hi' => ?_⟩
    obtain ⟨e1, e2⟩ := h5 i hi'
    have a1 := congrArg (·[i]) h2
    have a2 := congrArg (·[i]) h4
    simp only [Mldsa.ri, Mldsa.si, Mldsa.rq, Vector.getElem_ofFn, Vector.getElem_map] at a1 a2
    have b1 := h1 i hi'
    have : ((Mldsa.si lo)[i]).natAbs ≤ 4096 := (Mldsa.norm1_le ..).1 h3 ⟨i, hi'⟩
    simp only [Mldsa.si, Vector.getElem_ofFn] at this
    dsimp only at e1 e2 ⊢
    rw [e1, e2]
    exact ⟨Prod.ext a1 a2, by omega, by omega, by rw [abs_le]; omega⟩

instance : Nonempty glaze.session.Group := ⟨by repeat' first | exact default | exact alloc.vec.Vec.new _ | constructor⟩

theorem public_spec (rho) (t : Slice Mldsa.Poly) (x : Record) (hr : bytes rho.val = x.rho) (ht : Grid t.val 6 (x.t[·]!)) (hq : ∀ c < 1536, x.t[c]! < Common.q) :
    key.public rho t ⦃ p => p.format = params.FORMAT ∧ Mldsa.IsMatrix p.a (matrix x.rho) ∧ bytes p.pk.val = x.pk ∧ bytes p.tr.val = Fips204.real.h x.pk 64 ∧
      (p.t0.val.flatMap (ints ·.val) = (List.range 1536).map fun c => (x.high c).2) ∧ p.t0.length = 6 ∧ (∀ v ∈ p.t0.val, ∀ y ∈ v.val, |y.val| ≤ 2 ^ 12) ∧
      bytes p.rho.val = x.rho ∧ (p.t1.val.flatMap (nats ·.val)).map Nat.cast = (List.range 1536).map fun c => (x.high c).1 ⦄ := by
  unfold key.public
  simp only [Dr.K_eq, bind_tc_ok]
  step with grid_spec (inst := core.clone.CloneI64) (fun _ => rfl) 0#i64 6#usize as ⟨a, la, _⟩
  step with grid_spec (inst := core.clone.CloneI64) (fun _ => rfl) 0#i64 6#usize as ⟨b, lb, _⟩
  have loop : key.public_loop ⟨0#usize, 6#usize⟩ t a b ⦃ a b => a.val.length = 6 ∧ b.val.length = 6 ∧ ∀ j < 6, ∀ i < 256,
      ((cell a.val j i).val, (cell b.val j i).val) = x.high (256 * j + i) ∧ 0 ≤ (cell a.val j i).val ∧ (cell a.val j i).val < 2 ^ 10 ∧ |(cell b.val j i).val| ≤ 2 ^ 12 ⦄ := by
    unfold key.public_loop
    refine index_loop _ (fun k (s : alloc.vec.Vec (Std.Array I64 256#usize) × alloc.vec.Vec (Std.Array I64 256#usize)) => s.1.val.length = 6 ∧ s.2.val.length = 6 ∧ ∀ j < k, ∀ i < 256,
      ((cell s.1.val j i).val, (cell s.2.val j i).val) = x.high (256 * j + i) ∧ 0 ≤ (cell s.1.val j i).val ∧ (cell s.1.val j i).val < 2 ^ 10 ∧ |(cell s.2.val j i).val| ≤ 2 ^ 12)
      _ _ _ _ (by simp) ⟨la, lb, nofun⟩ ?_ ?_
    · rintro j it it' ⟨a, b⟩ hj e ⟨h1, h2, h3⟩
      have hj' : j.val < 6 := hj
      dsimp only at h1 h2 h3
      simp only [key.public_loop.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
      step with sget t j (by rw [ht.1]; exact hj') as ⟨p, ep⟩
      step with umut a j (by omega) as ⟨a1, back, _, eb⟩
      step with umut b j (by omega) as ⟨a2, back', _, eb'⟩
      step with split_spec p (ep ▸ (ht.red hq).2 j.val hj') a1 a2 as ⟨u, w, hs⟩
      refine ⟨_, rfl, by simpa [eb] using h1, by simpa [eb'] using h2, fun l hl i hi => ?_⟩
      simp only [cell, eb, eb']
      rw [bang_set _ _ _ _ (by omega), bang_set _ _ _ _ (by omega)]
      split
      · subst l; rw [Record.high, ← ht.at hj' hi, cell, ← ep]; exact hs i hi
      · exact h3 l (by omega) i hi
    · rintro it it' ⟨a, b⟩ e h
      simp only [key.public_loop.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  step with loop as ⟨a, b, l1, l2, h⟩
  have F : params.FORMAT = .MlDsa65 := by simp [params.FORMAT]
  rw [F]
  have mem {v : alloc.vec.Vec (Std.Array I64 256#usize)} (l : v.val.length = 6) {p} (hp : p ∈ v.val) {y} (hy : y ∈ p.val) : ∃ j < 6, ∃ i < 256, y = cell v.val j i := by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    exact ⟨j, by omega, i, by simpa using hi, by rw [cell, getElem!_pos v.val j, getElem!_pos]⟩
  have small : ∀ p ∈ a.deref.val, ∀ v ∈ Glaze.ip p, 0 ≤ v ∧ v < 2 ^ 10 := fun p hp v hv => by
    obtain ⟨i, hi, rfl⟩ := Vector.getElem_of_mem hv
    obtain ⟨j, hj, i', hi', e⟩ := mem l1 (by simpa [deref_val] using hp) (List.getElem_mem (l := p.val) (n := i) (by simpa using hi))
    simp only [Glaze.ip, Vector.getElem_ofFn]
    rw [getElem!_pos _ i (by simpa using hi), e]; exact ⟨(h j hj i' hi').2.1, (h j hj i' hi').2.2.1⟩
  have k6 : (Mldsa.par (Glaze.setOf .MlDsa65)).k ≤ a.deref.length := by simp [deref_val, l1]; decide
  obtain ⟨p, ep, p1, p2, p3, -, p5⟩ := spec_imp_exists (Glaze.publics .MlDsa65 rho a.deref b.deref k6 small)
  have more := Glaze.Steer.publics_more .MlDsa65 rho a.deref b.deref k6 small
  rw [ep, spec_ok] at more ⊢
  obtain ⟨m1, m2, m3⟩ := more
  obtain ⟨g⟩ : Nonempty glaze.session.Group := inferInstance
  have pub := p5 { g with «public» := p, row := { g.row with format := .MlDsa65 }, centre := none } rfl rfl nofun
  rw [deref_val] at p2 p3
  have pk : bytes p.pk.val = x.pk := by
    refine p3.trans ?_
    rw [hr, Record.pk]
    refine congrArg (Fips204.pkEncode Fips204.ml65 x.rho) (congrArg Vector.ofFn (funext fun j => congrArg Vector.ofFn (funext fun i => ?_)))
    exact congrArg Prod.fst (h j j.2 i i.2).1
  refine ⟨p1, hr ▸ pub.matrix, pk, pk ▸ pub.tr, ?_, by simpa [p2] using l2, fun v hv y hy => ?_, m1 ▸ hr, ?_⟩
  · rw [p2]
    have ll (v : Std.Array I64 256#usize) : (ints v.val).length = 256 := by simp [ints]
    refine List.ext_getElem? fun c => ?_
    by_cases hc : c < 1536
    · have := flat_at b.val (ints ·.val) 256 ll (c / 256) (c % 256) (by omega) (by omega)
      rw [show c / 256 * 256 + c % 256 = c by omega] at this
      rw [this, List.getElem?_map, List.getElem?_range hc, ints, List.getElem?_map, List.getElem?_eq_getElem (by simp; omega)]
      have := congrArg Prod.snd (h (c / 256) (by omega) (c % 256) (by omega)).1
      dsimp only [cell] at this
      rw [show 256 * (c / 256) + c % 256 = c by omega, getElem!_pos b.val (c / 256) (by omega), getElem!_pos _ (c % 256) (by simp; omega)] at this
      exact congrArg some this
    · rw [List.getElem?_eq_none (by rw [flat_len _ _ 256 ll, l2]; omega), List.getElem?_eq_none (by simp; omega)]
  · obtain ⟨j, hj, i, hi, rfl⟩ := mem l2 (p2 ▸ hv) hy
    exact (h j hj i hi).2.2.2
  · have ll (v : Mldsa.Poly) : (nats v.val).length = 256 := by simp [nats]
    have m2 : p.t1.val.length = 6 := m2
    refine List.ext_getElem? fun c => ?_
    by_cases hc : c < 1536
    · have := flat_at p.t1.val (nats ·.val) 256 ll (c / 256) (c % 256) (by omega) (by omega)
      rw [show c / 256 * 256 + c % 256 = c by omega] at this
      rw [List.getElem?_map, this, List.getElem?_map, List.getElem?_range hc, nats, List.getElem?_map, List.getElem?_eq_getElem (by simp; omega)]
      have m3 : Mldsa.vi p.t1.val 6 = .ofFn fun r : Fin 6 => Glaze.ip a.deref.val[r.val]! := m3
      have e := congrArg (fun v : Vector Fips204.R 6 => (v[c / 256]'(by omega))[c % 256]'(by omega)) m3
      dsimp only [Mldsa.vi, Mldsa.ri, Glaze.ip] at e
      rw [Vector.getElem_ofFn, Vector.getElem_ofFn, Vector.getElem_ofFn, Vector.getElem_ofFn, deref_val] at e
      have := congrArg Prod.fst (h (c / 256) (by omega) (c % 256) (by omega)).1
      dsimp only [cell] at this
      rw [show 256 * (c / 256) + c % 256 = c by omega, ← e, getElem!_pos p.t1.val (c / 256) (by omega), getElem!_pos _ (c % 256) (by simp; omega)] at this
      exact congrArg some this
    · rw [List.getElem?_eq_none (by rw [List.length_map, flat_len _ _ 256 ll, m2]; omega), List.getElem?_eq_none (by simp; omega)]

theorem kid_spec (b : Slice U8) : key.kid b ⦃ r => bytes r.val = hashed "pingo/key-id" (bytes b.val) 64 ⦄ := by
  unfold key.kid
  simp only [lift, bind_tc_ok]
  step with Mldsa.labelled_spec as ⟨x, hx⟩
  step with Mldsa.with_spec x b hx as ⟨y, hy⟩
  refine spec_mono (Mldsa.digest64_spec y hy) fun r hr => hr.trans ?_
  rw [Mldsa.labelled_eq _ _ (by decide)]; rfl

theorem read_then {α γ : Type} {R : α → Bytes → Prop} {n r s} {x : Result (core.result.Result α Abort × wire.Reader)}
    (h : x ⦃ y r' => Read R n some r s y r' ⦄) {f : core.result.Result α Abort × wire.Reader → Result γ} {Q : γ → Prop}
    (bad : ¬ n ≤ s.length → f (.Err .Malformed, r) ⦃ Q ⦄) (good : ∀ a r', n ≤ s.length → R a (s.take n) → Left r' (s.drop n) → f (.Ok a, r') ⦃ Q ⦄) :
    (x >>= f) ⦃ Q ⦄ := by
  refine spec_bind h ?_
  rintro ⟨y, r'⟩ ⟨-, h⟩
  split at h
  · rcases y with a | e
    · exact good a r' ‹_› h.1 h.2
    · exact h.1.elim
  · obtain ⟨rfl, rfl⟩ := h; exact bad ‹_›
theorem run_pure' {β : Type} (a : β) (s : Bytes) : (StateT.pure (m := ExceptT Abort Option) a s).run = some (.ok (a, s)) := rfl
theorem row_listed (x : params.Row) (hx : x ∈ params.ROWS.val) : params.row x.t x.n x.active = ok (some x) ∧
    core.cmp.PartialEq.ne.trait_default (core.option.Option.Insts.CoreCmpPartialEqOption params.Row.Insts.CoreCmpPartialEqRow) (some x) (some x) = ok false := by
  obtain ⟨o, e, ho⟩ := spec_imp_exists (derives.2.1 x.t x.n x.active)
  have : ∀ x ∈ params.ROWS.val, (params.ROWS.val.find? fun y => y.t = x.t ∧ y.n = x.n ∧ y.active = x.active) = some x := by
    have u : ∀ a ∈ params.ROWS.val.zipIdx, ∀ b ∈ params.ROWS.val.zipIdx, a.1.t = b.1.t → a.1.n = b.1.n → a.1.active = b.1.active → a.2 = b.2 := by
      unfold params.ROWS; decide +kernel
    intro x hx
    rcases e : params.ROWS.val.find? _ with _ | y
    · exact absurd (by simp) (List.find?_eq_none.1 e x hx)
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_of_find?_eq_some e)
      have p := List.find?_some e
      simp only [decide_eq_true_eq] at p
      have := u (_, j) (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hj)) (_, i) (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hi)) p.1 p.2.1 p.2.2
      subst this; rfl
  refine ⟨by rw [e, ho, this x hx], ?_⟩
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, core.option.Option.Insts.CoreCmpPartialEqOption.eq, params.Row.Insts.CoreCmpPartialEqRow.eq]
theorem derive_listed {d ρ} (h : OnRow d ρ) (hx : d.row ∈ params.ROWS.val) : params.derive d.row ⦃ e => e.row = d.row ∧ OnRow e ρ ⦄ := by
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem hx
  have l := derives.1.length_eq
  have := List.forall₂_iff_get.1 derives.1 |>.2 i hi (l ▸ hi)
  simp only [List.get_eq_getElem, e] at this
  refine spec_mono this fun e ⟨h1, h2⟩ => ⟨h1, ?_⟩
  have u : ∀ a ∈ Coin.rows.take 10, ∀ b ∈ Coin.rows.take 10, a.T = b.T → a.N = b.N → a.active = b.active → a = b := by decide +kernel
  rwa [u _ h.2 _ h2.2 (by rw [← h.1.T, ← h2.1.T, h1]) (by rw [← h.1.N, ← h2.1.N, h1]) (by rw [← h.1.active, ← h2.1.active, h1])]

end Sto
open Sto
theorem records : Records := by
  intro hw tab d ρ h hr did b
  unfold key.Group.read
  step with reader_new_spec b as ⟨r, _, h0⟩
  generalize hs : bytes b.val = s at h0
  refine read_then (array_spec h0 64#usize) (fun c => ?_) fun a1 r1 c1 e1 h1 => ?_
  · simp only [uncurry_apply_pair, branch_err, residual_err, bind_tc_ok, record', run_bind, run_take, if_neg (show ¬ 64 ≤ s.length from c), Option.bind_eq_bind, Option.bind_some, spec_ok]
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine read_then (array_spec h1 64#usize) (fun c => ?_) fun a2 r2 c2 e2 h2 => ?_
  · simp only [show (64#usize).val = 64 from rfl] at c c1
    simp only [uncurry_apply_pair, branch_err, residual_err, bind_tc_ok, record', run_bind, run_take, if_pos c1, if_neg c, Option.bind_eq_bind, Option.bind_some, spec_ok]
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine read_then (take_spec h2 64#usize) (fun c => ?_) fun a3 r3 c3 e3 h3 => ?_
  · simp only [show (64#usize).val = 64 from rfl] at c c1 c2
    simp only [uncurry_apply_pair, branch_err, residual_err, bind_tc_ok, record', run_bind, run_take, if_pos c1, if_pos c2, if_neg c, Option.bind_eq_bind, Option.bind_some, spec_ok]
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine read_then (array_spec h3 64#usize) (fun c => ?_) fun a4 r4 c4 e4 h4 => ?_
  · simp only [show (64#usize).val = 64 from rfl] at c c1 c2 c3
    simp only [uncurry_apply_pair, branch_err, residual_err, bind_tc_ok, record', run_bind, run_take, if_pos c1, if_pos c2, if_pos c3, if_neg c, Option.bind_eq_bind, Option.bind_some, spec_ok]
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine read_then (array_spec h4 32#usize) (fun c => ?_) fun a5 r5 c5 e5 h5 => ?_
  · simp only [show (64#usize).val = 64 from rfl, show (32#usize).val = 32 from rfl] at c c1 c2 c3 c4
    simp only [uncurry_apply_pair, branch_err, residual_err, bind_tc_ok, record', run_bind, run_take, if_pos c1, if_pos c2, if_pos c3, if_pos c4, if_neg c, Option.bind_eq_bind, Option.bind_some, spec_ok]
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, fraction_eq, size_eq, image_eq]
  simp only [show (64#usize).val = 64 from rfl, show (32#usize).val = 32 from rfl] at c1 c2 c3 c4 c5 e1 e2 e3 e4 e5 h5
  simp only [record', image', run_bind, run_take, if_pos c1, if_pos c2, if_pos c3, if_pos c4, if_pos c5, Option.bind_eq_bind, Option.bind_some]
  refine read_then (take_spec h5 3520#usize) (fun c => ?_) fun a6 r6 c6 e6 h6 => ?_
  · simp only [uncurry_apply_pair, branch_err, residual_err, bind_tc_ok, if_neg (show ¬ 3520 ≤ _ from c), spec_ok, Option.bind_some]
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, if_pos (show 3520 ≤ _ from c6), run_bind, run_orElse, Option.bind_eq_bind, Option.bind_some]
  have G : ramp.GRID = 10#u32 := by simp [ramp.GRID]
  rw [G]
  step with unpack_spec hw 10#u32 (by decide) a6 2816#usize (by decide) as ⟨u, hu⟩
  rw [e6] at hu
  simp only [show (3520#usize).val = 3520 from rfl] at c6 e6 h6 hu
  generalize g6 : getBits _ (List.take 3520 _) = o at hu
  rcases o with _ | steps <;> rcases u with u | u
  · exact hu.elim
  · cases (show u = _ from hu); simp only [branch_err, residual_err, bind_tc_ok, Option.elim, spec_ok, Option.bind_some]
  swap; · exact hu.elim
  simp only [branch_ok, bind_tc_ok, Option.elim, run_bind, run_take, Option.bind_eq_bind, Option.bind_some]
  refine read_then (take_spec h6 4416#usize) (fun c => ?_) fun a7 r7 c7 e7 h7 => ?_
  · simp only [uncurry_apply_pair, branch_err, residual_err, bind_tc_ok, if_neg (show ¬ 4416 ≤ _ from c), spec_ok, Option.bind_some]
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, if_pos (show 4416 ≤ _ from c7), run_bind, run_orElse, Option.bind_eq_bind, Option.bind_some]
  step with image_spec hw a7 as ⟨w, hw'⟩
  rw [e7] at hw'
  simp only [show (4416#usize).val = 4416 from rfl] at c7 e7 h7 hw'
  generalize g7 : getBits _ (List.take 4416 _) = o at hw'
  rcases o with _ | t
  · rcases w with w | w
    · exact hw'.elim
    · cases (show w = _ from hw'); simp only [branch_err, residual_err, bind_tc_ok, Option.elim, spec_ok, Option.bind_some]
  simp only [Option.elim, run_bind, run_need, Option.bind_eq_bind, Option.bind_some] at hw' ⊢
  by_cases cq : ∀ v ∈ t, v < Common.q
  swap
  · rw [if_neg cq] at hw' ⊢
    rcases w with w | w
    · exact hw'.elim
    · cases (show w = _ from hw'); simp only [branch_err, residual_err, bind_tc_ok, spec_ok, Option.bind_some]
  rw [if_pos cq] at hw' ⊢
  rcases w with w | w
  swap; · exact hw'.elim
  obtain ⟨w1, w2, -⟩ := hw'
  simp only [branch_ok, bind_tc_ok, run_pure', run_done, Option.bind_some]
  step with done_spec h7 as ⟨o, ho⟩
  split at ho <;> rename_i ce <;> subst ho
  swap; · simp only [branch_err, residual_err, bind_tc_ok, spec_ok, if_neg ce]
  simp only [branch_ok, bind_tc_ok, if_pos ce, run_pure']
  generalize hx : Record.mk _ _ _ _ _ steps t = x
  simp only [array_ne, bind_tc_ok]
  have : decide (a1 ≠ did) = true ↔ List.take 64 s ≠ bytes did.val := by rw [← e1, decide_eq_true_eq, ne_eq, ne_eq, bytes_inj, Array.eq_iff]
  split
  · next cc => exact (spec_ok _).2 (by rw [if_neg (this.1 cc)])
  next cc =>
  simp only [if_pos (not_not.1 (mt this.2 cc))]
  simp only [(row_listed _ hr).1, (row_listed _ hr).2, bind_tc_ok, Bool.false_eq_true, if_false]
  have hu' : nats u.val = x.steps := hx ▸ hu
  obtain ⟨l6, b6, p6⟩ := (getBits_iff ..).1 g6
  obtain ⟨l7, -, p7⟩ := (getBits_iff ..).1 g7
  rw [List.length_replicate] at l6 b6
  have lu : u.val.length = 2816 := by rw [← l6, ← show nats u.val = steps from hu]; simp [nats]
  step with fraction_spec u.deref (by rw [deref_val]; omega) (fun y hy => by
    rw [deref_val] at hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    have := b6 i (by omega)
    rwa [← show nats u.val = steps from hu, nats, getElem!_pos _ i (by simpa using hi), List.getElem_map, getElem!_pos (List.replicate 2816 10) i (by rw [List.length_replicate]; omega),
      List.getElem_replicate] at this) as ⟨fr, f1, f2, f3⟩
  step with public_spec a5 w.deref x (hx ▸ e5) (by rw [deref_val, ← hx]; exact w1) (fun c hc => by
    rw [← hx, getElem!_pos t c (by omega)]; exact cq _ (List.getElem_mem _)) as ⟨p, p1, p2, p3, p4, p5, p6', p7', p8, p9⟩
  step with derive_listed h hr as ⟨e, d1, d2⟩
  step with kid_spec b as ⟨kid, hk⟩
  have dv : ∀ r ∈ Coin.rows.take 10, 0 < r.dev2 ∧ r.dev2 ≤ 50000 := by decide +kernel
  obtain ⟨T, eT⟩ := tab p d.row.dev2 _ p2 p6' p7' (by rw [h.1.dev2]; exact_mod_cast (dv ρ h.2).1) (by rw [h.1.dev2]; exact_mod_cast (dv ρ h.2).2)
  obtain ⟨sm, es, -⟩ := spec_imp_exists (Nc.new_spec h)
  obtain ⟨g, eg⟩ := ramp_exists h
  simp only [eT, es, eg, bind_tc_ok, core.option.Option.ok_or, branch_ok, spec_ok]
  have xb : x.bytes = s := by
    rw [← hx, Record.bytes, ← p6, ← p7]
    dsimp only
    have t7 := List.take_append_drop 4416 (List.drop 3520 (List.drop 32 (List.drop 64 (List.drop 64 (List.drop 64 (List.drop 64 s))))))
    rw [ce, List.append_nil] at t7
    simp only [t7, List.append_assoc, List.take_append_drop]
  rw [deref_val, hu'] at f3
  exact ⟨_, rfl, ⟨d2, d1 ▸ eg⟩, ⟨hx ▸ e2, hx ▸ e4, by rw [xb, ← hs]; exact hk⟩, ⟨d1 ▸ es, p1, p2⟩, ⟨p3, p4, p5⟩, ⟨f1, f2, f3⟩, ⟨d1 ▸ eT, p8, p9⟩, hx ▸ e1⟩
namespace Sto

end Sto

end Refine.Pingo
