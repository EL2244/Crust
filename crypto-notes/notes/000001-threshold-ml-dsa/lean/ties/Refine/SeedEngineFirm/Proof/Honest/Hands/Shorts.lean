import Refine.SeedEngineFirm.Proof.Honest.Hands.Loads
/-! # The rows of vectors modulo p -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Honest.Hold
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test)
open Common (Bytes)
open Prove (Rows Grid Star Book Six)
open Account Refine.SeedEngineFirm.Proof Refine.SeedEngineFirm.Proof.Sheet
open Run (Online Staged Carries Kind)
variable {A : ℕ} {B : Plan} {x : ℕ → Mem} {word : ℕ → ℕ → ℕ → Vec} {j : ℕ} {views : Slice (Array U8 64#usize)}
  {msg : ℕ → ℕ → Bytes} {check : Option ℕ} {ld : Load} {st : store.Store} {a : ℕ} {tests : List Test}

section
variable (T : Cast A B x word) {d : Dot} (fits : DotFits B .Short d)
include T fits
theorem grid_in {lin : In A → List Fs} (hl : Each (At B A pointS) lin) (ends reads : Option ℕ) (right : reads = none → SideOk B .Short d d.right) :
    GridIn (At B A pointS) fun l => (scene B x j views msg word check l).grid d (lin l) ends reads := by
  have L := lin_curve pointS B.terms.f.val A
  have side {v} (h : SideOk B .Short d v) (n : ℕ) : Each (At B A pointS) fun l => Batch.laid ((x l).points v.wire.val).ss v n d.inner.val d.outer.val :=
    Each.map_const _ fun _ _ => each_side (T.ss h.1 h.2.1) L ..
  refine ⟨⟨_, _, _, _, _, _, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩, hl, side fits.2.2.2.2 _, ?_⟩
  cases reads with
  | none => exact side (right rfl) _
  | some _ => simpa [Scene.grid] using Each.map_const (S := At B A pointS) (f := fun _ _ => 0) (List.range _) fun _ _ => L.zero
omit T in
theorem grid_ok (c : Scene) {lin : List Fs} (hl : lin.length = d.rows.val * d.cols.val * d.outer.val) {ends reads : Option ℕ} {n : ℕ}
    (h1 : ∀ a ∈ ends, a + d.rows.val * d.cols.val * d.outer.val ≤ n) (h2 : ∀ a ∈ reads, a + d.cols.val * d.inner.val * d.outer.val ≤ n) :
    (c.grid d lin ends reads).Ok n := by
  have r : (c.grid d lin ends reads).right.length = d.cols.val * d.inner.val * d.outer.val := by
    simp only [Scene.grid]; split <;> simp [Batch.laid]
  exact ⟨fits.2.1.sizes.1.1, fits.2.1.sizes.2.2.1.1, fits.2.2.1.trans_eq (if_neg nofun), by simp [Scene.grid, Batch.laid], r, hl, hl ▸ h1, r ▸ h2⟩
theorem inputs_yield (right : SideOk B .Short d d.right) : Yields (Inv A B tests) (fun l : In A => (scene B x j views msg word check l).inputs d)
    fun c n => c + d.rows.val * d.cols.val * d.outer.val ≤ n := fun w c w' k e => by
  obtain ⟨n, I, same⟩ := k.same
  have e (l) := Prod.mk.inj (Option.some.inj (e l))
  simp only [fun l => (same l).2] at e
  cases f : I.find? (·.1 = d) with
  | some y =>
    simp only [f] at e
    obtain rfl : w = w' := funext fun l => (e l).2
    have := List.find?_some f
    exact ⟨k, fun _ => le_rfl, y.2, fun l => ⟨(Except.ok.inj (e l).1).symm, of_decide_eq_true this ▸
      (k.good l).2 y ((same l).2 ▸ List.mem_of_find?_eq_some f)⟩⟩
  | none =>
    simp only [f] at e
    have g := k.grid (g := fun l => (scene B x j views msg word check l).grid d (.replicate (d.rows.val * d.cols.val * d.outer.val) 0) (some n) none)
      (grid_in T fits (by simpa using Each.map_const (S := At B A pointS) (f := fun _ _ => 0) (List.range _) fun _ _ => (lin_curve ..).zero) _ _ fun _ => right)
      (d.rows.val * d.cols.val * d.outer.val) (fun s => [(d, s)]) (fun l => grid_ok fits _ (by simp) (by simp [(same l).1]) nofun) (by simp)
    rw [← funext fun l => (e l).2]
    simp only [fun l => (same l).1, fun l => (same l).2] at g e ⊢
    exact ⟨g, fun _ => Nat.le_add_right .., n, fun l => ⟨(Except.ok.inj (e l).1).symm, le_rfl⟩⟩
end
theorem short_rows (T : Cast A B x word) (car : Carries (scene B x j views msg word check a) st ld) (hr : ld.ring = .Short) {lin : In A → List Fs}
    (hl : Each (At B A pointS) lin) (len : ∀ l, (lin l).length = ld.count) :
    Keeps (Inv A B tests) fun l : In A => (scene B x j views msg word check l).shortRows ld (lin l) := fun w w' k e => by
  have L := lin_curve pointS B.terms.f.val A
  simp only [Scene.shortRows, (scene_eq ..).1, (scene_eq ..).2.1] at e
  generalize hd : ((ld.places B).filterMap fun a => (step B a.1).dot.map (a, ·)) = dots at e
  have dot {y} (m : y ∈ dots) : y.1 ∈ ld.places B ∧ y.2 ∈ (step B y.1.1).dot := by
    obtain ⟨a, ha, e⟩ := List.mem_filterMap.1 (hd ▸ m)
    obtain ⟨d, ed, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨ha, ed⟩
  obtain ⟨later, u, e1, e2⟩ := ok_bind (b := fun _ => ()) e
  refine (Yields.mapM (I := Inv A B tests) dots (Q := fun y c n => ∀ z ∈ c, (bare B j views check).Shared ld y.1.1 y.2 ∧
      z.1 = y.1.2.2 ∧ z.2.1 = (step B y.1.1).count.val ∧ z.2.2.1 + z.2.1 ≤ n)
    (fun _ _ _ _ h le z m => let ⟨a, b, c, d⟩ := h z m; ⟨a, b, c, d.trans le⟩) (fun ⟨y, d⟩ m w c w' k e => ?_) w later u k e1).elim
    fun k1 ⟨_, c, q⟩ => ?_
  swap
  · have e2 (l) := (Prod.mk.inj (Option.some.inj (e2 l))).2
    obtain ⟨n, hn⟩ := k1.book.rows.2.2.1.2.1.length
    simp only [fun l => (q l).1, show ∀ l, (u l).book.p.lin.length = n from hn] at e2
    rw [← funext e2]
    refine k1.p (rows_on k1.book.rows.2.2.1 (Each.map_const _ fun i _ => curve_map (AdjoinRoot.of _) (hl.getD L.zero i)))
      (fun l => ⟨longer_rows .., closed_rows (k1.good l).1.rows.2.2.1 (k1.good l).1.closed.2.2.1 _⟩) _ fun l b m => ?_
    obtain ⟨z, mz, m⟩ := List.mem_flatMap.1 m
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 m
    obtain ⟨s, ms, mz⟩ := List.mem_flatten.1 mz
    obtain ⟨y, my, r⟩ := (q l).2 s ms
    obtain ⟨sh, z1, z2, z3⟩ := r z mz
    have hi := List.mem_range.1 hi
    refine ⟨?_, by dsimp only; omega⟩
    have room := (car.places _ (dot my).1).2.2.2
    rw [if_neg (by simp [hr])] at room
    have size (f : List ℕ) (m : z.1 + i ∈ f) : n + (if z.1 + i ∈ f then f.idxOf (z.1 + i) else 0) <
        (rowsOn (u l).book.p (f.map fun i => inP ((lin l).getD i 0))).lin.length := by
      rw [(size_rows ..).2, show (u l).book.p.lin.length = n from hn l, List.length_map, if_pos m]
      exact Nat.add_lt_add_left (List.idxOf_lt_length_iff.2 m) _
    · refine size _ ?_
      refine List.mem_filter.2 ⟨List.mem_range.2 (by dsimp only at room; omega), decide_eq_true fun y' my' => ?_⟩
      by_cases one : 1 < ld.slots.2
      · refine .inl ⟨?_, .inl one⟩
        cases e : (step B y'.1.1).inner with
        | none => exact e
        | some t =>
          have := ((T.plan.ruled (car.places _ (dot my').1).1).2.sizes _ (dot my').2 t e).1
          simpa [this] using car.many one _ (dot my').1
      by_cases same : y'.1 = y.1
      · obtain rfl : y' = y := Prod.ext same (Option.mem_unique (same ▸ (dot my').2) (dot my).2)
        exact .inl sh
      have := (car.apart (by omega)).imp (S := fun e e' : ℕ × ℕ × ℕ => e.2.2 + (step B e.1).count.val ≤ e'.2.2 ∨ e'.2.2 + (step B e'.1).count.val ≤ e.2.2) .inl
      have := @List.Pairwise.forall _ _ _ ⟨fun _ _ => Or.symm⟩ this _ (dot my').1 _ (dot my).1 same
      omega
  obtain ⟨m1, m2⟩ := dot m
  obtain ⟨lt, r, -, room⟩ := car.places _ m1
  rw [if_neg (by simp [hr])] at room
  obtain ⟨-, -, -, -, -, -, -, -, dt, inner, -⟩ := (T.plan.place lt).rules
  obtain ⟨fits, cnt, -, right⟩ := dt d m2
  rw [r.trans hr] at fits right
  dsimp only at e cnt room
  split at e
  · next sh =>
    obtain ⟨b, v, e1, e⟩ := ok_bind e
    have e (l) := Prod.mk.inj (Option.some.inj (e l))
    obtain rfl : v = w' := funext fun l => (e l).2
    obtain ⟨k1, m, b', q⟩ := inputs_yield T fits (right sh.1) w b v k e1
    exact ⟨k1, m, _, fun l => ⟨by rw [← Except.ok.inj (e l).1, (q l).1], by simpa [cnt, sh] using (q l).2⟩⟩
  obtain ⟨b, v, e1, e⟩ := ok_bind e
  obtain ⟨_, v', e2, e⟩ := ok_bind e
  have e (l) := Prod.mk.inj (Option.some.inj (e l))
  obtain rfl : v' = w' := funext fun l => (e l).2
  obtain ⟨k1, m, b', q⟩ : Inv A B tests v ∧ (∀ l, (w l).book.shorts ≤ (v l).book.shorts) ∧ ∃ c, ∀ l, b l = c ∧
      (c = none → (step B y.1).inner = none) ∧ ∀ a ∈ c, a + d.cols.val * d.inner.val * d.outer.val ≤ (v l).book.shorts := by
    cases i : (step B y.1).inner with
    | none =>
      simp only [i] at e1
      have e1 (l) := Prod.mk.inj (Option.some.inj (e1 l))
      exact ⟨(funext fun l => (e1 l).2 : w = v) ▸ k, fun l => (e1 l).2 ▸ le_rfl, none, fun l => ⟨(Except.ok.inj (e1 l).1).symm, fun _ => rfl, nofun⟩⟩
    | some t =>
      simp only [i, Option.mapM_some, map_eq_pure_bind] at e1
      obtain ⟨b1, v1, e3, e1⟩ := ok_bind e1
      have e1 (l) := Prod.mk.inj (Option.some.inj (e1 l))
      obtain rfl : v1 = v := funext fun l => (e1 l).2
      obtain ⟨k1, m, c, q⟩ := inputs_yield T (inner t i).2.2.1 (inner t i).2.2.2 w b1 v1 k e3
      exact ⟨k1, m, some c, fun l => ⟨by rw [← Except.ok.inj (e1 l).1, (q l).1], nofun, by
        rintro _ ⟨⟩; rw [((T.plan.ruled lt).2.sizes d m2 t i).2]; exact (q l).2⟩⟩
  have e2 (l) := (Prod.mk.inj (Option.some.inj (e2 l))).2
  rcases isEmpty_or_nonempty (In A) with _ | ⟨⟨i⟩⟩
  · exact ⟨(funext fun l => isEmptyElim l : v = v') ▸ k1, fun l => isEmptyElim l, [], fun l => isEmptyElim l⟩
  have g := k1.grid (grid_in (j := j) (views := views) (msg := msg) (check := check) T fits (((hl.drop y.2.2).take (step B y.1).count.val).map
    (f := fun _ => (· * Ring.inverse ((bare B j views check).factor ld y.2.1).s)) fun _ c => L.right c _) none b' fun c => right ((q i).2.1 c)) 0
    (fun _ => []) (fun l => grid_ok fits _ (by simp [len, ← cnt]; omega) nofun (q l).2.2) nofun
  simp only [fun l => (q l).1] at e2
  rw [← funext e2]
  exact ⟨by simpa only [Nat.add_zero, List.append_nil] using g, m, [], fun l => ⟨(Except.ok.inj (e l).1).symm, nofun⟩⟩

end Refine.SeedEngineFirm.Honest.Hold
