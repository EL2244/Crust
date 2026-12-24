import Refine.GlazeJoined.Proof.Base.Hash
/-! # The coefficients of links and ties -/
noncomputable section
namespace Refine.GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)
open Glaze (draw_new_spec two_bytes draws drawF below four)
attribute [local irreducible] Glaze.Runs

/-- One draw below P, as an element. -/
def oneF (f : Flow) (j : ℕ) : Option (F × ℕ) := (below Moulin.P f j).map fun (x, k) => ((x : F), k)
theorem drawF_eq (f : Flow) (n i : ℕ) : drawF f n i = draws (oneF f) n i := rfl
/-- The three lines that draw an element. -/
theorem one_runs {γ δ : Type} {f j} (d) (h : Gives d f j) (k : Fp → glaze.draw.Draw → Result γ) (g : F × ℕ → Option δ)
    (R : γ → δ → Prop) (hk : ∀ x d' j', Canon x → Gives d' f j' → Runs (k x d') (g (fp x, j')) R) :
    Runs (do let i ← glaze.params.P; let (i1, d1) ← glaze.draw.Draw.below d i; let x ← glaze_proof.field.Fp.new i1; k x d1)
      (oneF f j >>= g) R := by
  refine Runs.step ?_; step as ⟨p, hp⟩
  have r := Glaze.below_runs d p h (by rw [hp]; decide) (by rw [hp]; decide)
  rw [hp] at r
  rw [oneF, Option.map_eq_bind, Option.bind_eq_bind, Option.bind_assoc]
  refine Runs.bind r ?_
  rintro ⟨x, d1⟩ ⟨y, j'⟩ - ⟨hx, hd⟩
  refine Runs.step ?_; step as ⟨z, c, hz⟩
  dsimp only at hx hd
  simpa [← hx, ← hz] using hk z d1 j' c hd
theorem draws_succ' {α : Type} (draw : ℕ → Option (α × ℕ)) (n i : ℕ) :
    draws draw (n + 1) i = draws draw n i >>= fun p => draw p.2 >>= fun q => some (p.1 ++ [q.1], q.2) := rfl
theorem draws_add {α : Type} (draw : ℕ → Option (α × ℕ)) (n m i : ℕ) :
    draws draw (n + m) i = draws draw n i >>= fun p => (draws draw m p.2).map fun q => (p.1 ++ q.1, q.2) := by
  induction m with
  | zero => cases h : draws draw n i <;> simp [draws, h]
  | succ m ih =>
    rw [← Nat.add_assoc, draws_succ', ih]
    cases draws draw n i with
    | none => rfl
    | some p =>
      simp only [Option.bind_eq_bind, Option.bind_some, draws_succ']
      cases draws draw m p.2 with
      | none => rfl
      | some q => cases h : draw q.2 <;> simp [h]
theorem draws_mul {α : Type} (draw : ℕ → Option (α × ℕ)) (m n i : ℕ) :
    draws draw (m * n) i = (draws (draws draw m) n i).map fun p => (p.1.flatten, p.2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, draws_add, ih, draws_succ']
    cases draws (draws draw m) n i with
    | none => rfl
    | some p => cases h : draws draw m p.2 <;> simp [h]
theorem flatten_part {α : Type} (m : ℕ) (L : List (List α)) (h : ∀ x ∈ L, x.length = m) :
    ((List.range L.length).map fun j => (L.flatten.drop (m * j)).take m) = L := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    have hx := h x (by simp)
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.flatten_cons, Nat.mul_zero, List.drop_zero, List.take_left' hx]
    congr 1
    refine Eq.trans (List.map_congr_left fun i _ => ?_) (ih fun y hy => h y (by simp [hy]))
    rw [Function.comp, Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one, Nat.add_comm, ← List.drop_drop, List.drop_left' hx]
theorem rows_hold {N : Usize} {v : List (Std.Array Fp N)} {x : List (List F)} (h : List.Forall₂ (fun a x => Holds a.val x) v x) :
    v.map (·.val.map fp) = x ∧ Words (v.flatMap (·.val)) := by
  induction h with
  | nil => simp [Words]
  | cons a _ ih => exact ⟨by rw [List.map_cons, a.2, ih.1], fun w m => (List.mem_append.1 m).elim (a.1 w) (ih.2 w)⟩
theorem lambda_row {f j} (d) (hd : Gives d f j) (out : Std.Array (Std.Array Fp 4#usize) 4#usize) (p : Usize) (hp : p.val < 4) :
    Runs (toss.lambda_loop0_loop0 ⟨0#usize, 4#usize⟩ d out p) (draws (oneF f) 4 j) fun r y => Gives r.1 f y.2 ∧
      ∃ a : Std.Array Fp 4#usize, r.2.val = out.val.set p.val a ∧ Holds a.val y.1 := by
  unfold toss.lambda_loop0_loop0
  refine Runs.draws_loop _ _ (fun xs j s => Gives s.1 f j ∧ ∃ a : Std.Array Fp 4#usize, s.2.val = out.val.set p.val a ∧ Holds (a.val.take xs.length) xs) _
    4#usize _ j ⟨hd, out.val[p.val]'(by simpa using hp), by simp, by simp [Holds]⟩ ?_ ?_
  · rintro k it it' ⟨s, o⟩ xs j hk e hx ⟨h1, a, h2, h3⟩
    dsimp only at h1 h2 h3
    have hk : k.val < 4 := hk
    simp only [toss.lambda_loop0_loop0.body, e, bind_tc_ok]
    rw [← Option.bind_fun_some (oneF f j)]
    refine one_runs s h1 _ _ _ fun x d1 j1 c g => ?_
    refine Runs.step ?_; step as ⟨b, hb, hback⟩
    refine Runs.step ?_; step as ⟨b1, hb1⟩
    have eb : b.1 = a := by rw [hb]; simp only [h2]; exact List.getElem_set_self _
    refine Runs.ok ⟨_, rfl, g, b1, by simp [hback, h2], ?_⟩
    rw [List.length_append, List.length_singleton, hx, hb1, Array.set_val_eq, List.take_add_one, List.take_set_of_le le_rfl,
      List.getElem?_set_self (by simpa using hk), eb, ← hx]
    exact ⟨fun w m => (List.mem_append.1 m).elim (h3.1 w) fun m => by simpa [List.mem_singleton.1 m] using c, by rw [List.map_append, h3.2]; rfl⟩
  · rintro it it' ⟨s, o⟩ xs j e hx ⟨h1, a, h2, h3⟩
    simp only [toss.lambda_loop0_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, h1, a, h2, by rwa [List.take_of_length_le (by simp [hx])] at h3⟩
theorem lambda_rows {f} (d) (hd : Gives d f 0) (out : Std.Array (Std.Array Fp 4#usize) 4#usize) :
    Runs (toss.lambda_loop0 ⟨0#usize, 4#usize⟩ d out) (draws (draws (oneF f) 4) 4 0) fun r y => List.Forall₂ (fun a x => Holds a.val x) r.val y.1 := by
  unfold toss.lambda_loop0
  refine Runs.draws_loop _ _ (fun xs j s => Gives s.1 f j ∧ List.Forall₂ (fun a x => Holds a.val x) (s.2.val.take xs.length) xs) _
    4#usize _ 0 ⟨hd, by simp⟩ ?_ ?_
  · rintro k it it' ⟨s, o⟩ xs j hk e hx ⟨h1, h2⟩
    dsimp only at h1 h2
    have hk : k.val < 4 := hk
    simp only [toss.lambda_loop0.body, e, bind_tc_ok]
    rw [← Option.bind_fun_some (draws (oneF f) 4 j)]
    refine Runs.bind (lambda_row s h1 o k hk) ?_
    rintro ⟨d1, o1⟩ y - ⟨g, a, e1, e2⟩
    refine Runs.ok ⟨_, rfl, g, ?_⟩
    dsimp only at e1 ⊢
    rw [List.length_append, List.length_singleton, hx, e1, List.take_add_one, List.take_set_of_le le_rfl, List.getElem?_set_self (by simpa using hk), ← hx]
    exact List.rel_append h2 (.cons e2 .nil)
  · rintro it it' ⟨s, o⟩ xs j e hx ⟨-, h2⟩
    simp only [toss.lambda_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp [hx])] at h2⟩
theorem upsilon_row {f j} (d) (hd : Gives d f j) (out : Std.Array (Std.Array Fp 128#usize) 4#usize) (p : Usize) (hp : p.val < 4) :
    Runs (toss.upsilon_loop0_loop0 ⟨0#usize, 128#usize⟩ d out p) (draws (oneF f) 128 j) fun r y => Gives r.1 f y.2 ∧
      ∃ a : Std.Array Fp 128#usize, r.2.val = out.val.set p.val a ∧ Holds a.val y.1 := by
  unfold toss.upsilon_loop0_loop0
  refine Runs.draws_loop _ _ (fun xs j s => Gives s.1 f j ∧ ∃ a : Std.Array Fp 128#usize, s.2.val = out.val.set p.val a ∧ Holds (a.val.take xs.length) xs) _
    128#usize _ j ⟨hd, out.val[p.val]'(by simpa using hp), by simp, by simp [Holds]⟩ ?_ ?_
  · rintro k it it' ⟨s, o⟩ xs j hk e hx ⟨h1, a, h2, h3⟩
    dsimp only at h1 h2 h3
    have hk : k.val < 128 := hk
    simp only [toss.upsilon_loop0_loop0.body, e, bind_tc_ok]
    rw [← Option.bind_fun_some (oneF f j)]
    refine one_runs s h1 _ _ _ fun x d1 j1 c g => ?_
    refine Runs.step ?_; step as ⟨b, hb, hback⟩
    refine Runs.step ?_; step as ⟨b1, hb1⟩
    have eb : b.1 = a := by rw [hb]; simp only [h2]; exact List.getElem_set_self _
    refine Runs.ok ⟨_, rfl, g, b1, by simp [hback, h2], ?_⟩
    rw [List.length_append, List.length_singleton, hx, hb1, Array.set_val_eq, List.take_add_one, List.take_set_of_le le_rfl,
      List.getElem?_set_self (by simpa using hk), eb, ← hx]
    exact ⟨fun w m => (List.mem_append.1 m).elim (h3.1 w) fun m => by simpa [List.mem_singleton.1 m] using c, by rw [List.map_append, h3.2]; rfl⟩
  · rintro it it' ⟨s, o⟩ xs j e hx ⟨h1, a, h2, h3⟩
    simp only [toss.upsilon_loop0_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, h1, a, h2, by rwa [List.take_of_length_le (by simp [hx])] at h3⟩
theorem upsilon_rows {f} (d) (hd : Gives d f 0) (out : Std.Array (Std.Array Fp 128#usize) 4#usize) :
    Runs (toss.upsilon_loop0 ⟨0#usize, 4#usize⟩ d out) (draws (draws (oneF f) 128) 4 0) fun r y => List.Forall₂ (fun a x => Holds a.val x) r.val y.1 := by
  unfold toss.upsilon_loop0
  refine Runs.draws_loop _ _ (fun xs j s => Gives s.1 f j ∧ List.Forall₂ (fun a x => Holds a.val x) (s.2.val.take xs.length) xs) _
    4#usize _ 0 ⟨hd, by simp⟩ ?_ ?_
  · rintro k it it' ⟨s, o⟩ xs j hk e hx ⟨h1, h2⟩
    dsimp only at h1 h2
    have hk : k.val < 4 := hk
    simp only [toss.upsilon_loop0.body, e, bind_tc_ok]
    rw [← Option.bind_fun_some (draws (oneF f) 128 j)]
    refine Runs.bind (upsilon_row s h1 o k hk) ?_
    rintro ⟨d1, o1⟩ y - ⟨g, a, e1, e2⟩
    refine Runs.ok ⟨_, rfl, g, ?_⟩
    dsimp only at e1 ⊢
    rw [List.length_append, List.length_singleton, hx, e1, List.take_add_one, List.take_set_of_le le_rfl, List.getElem?_set_self (by simpa using hk), ← hx]
    exact List.rel_append h2 (.cons e2 .nil)
  · rintro it it' ⟨s, o⟩ xs j e hx ⟨-, h2⟩
    simp only [toss.upsilon_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp [hx])] at h2⟩
theorem four_take (x : List F) : four (x.take 4) = four x := by
  funext j; simp [four, List.getElem!_eq_getElem?_getD, List.getElem?_take, j.isLt]
theorem lambda_runs (_ : Words64) (seed : Digest) : Runs (toss.lambda seed) (lambda cshake (bytes seed.val)) fun r y =>
    r.val.map fourOf = y ∧ Words (r.val.flatMap (·.val)) := by
  unfold toss.lambda
  simp only [lift, bind_tc_ok]
  refine Runs.step (spec_mono (draw_new_spec (named _ (by simp)) _ (by simp)) fun d hd => ?_)
  simp only [parts, to_slice_val, Array.make, List.map_cons, List.map_nil, Array.from_val] at hd
  rw [lambda, drawF_eq, show 16 = 4 * 4 from rfl, draws_mul, Option.map_map, ← bind_pure (toss.lambda_loop0 ..)]
  refine Runs.map (lambda_rows d hd _) fun r y e h => (spec_ok _).2 ⟨?_, (rows_hold h).2⟩
  have l : y.1.length = 4 := Glaze.draws_length e
  have := flatten_part 4 y.1 (by rw [← (rows_hold h).1]; simp)
  rw [l] at this
  have e2 : r.val.map fourOf = y.1.map four := by rw [← (rows_hold h).1, List.map_map]; rfl
  rw [e2]; conv_lhs => rw [← this]
  simp only [List.map_map, Function.comp_def, four_take]
theorem upsilon_runs (_ : Words64) (seed : Digest) (i : Usize) : Runs (toss.upsilon seed i) (upsilon cshake (bytes seed.val) i.val) fun r y =>
    rowsOf r = y ∧ RowWords r := by
  unfold toss.upsilon
  simp only [lift, bind_tc_ok]
  refine Runs.step (spec_mono (draw_new_spec (named _ (by simp)) _ (by simp)) fun d hd => ?_)
  simp only [parts, to_slice_val, Array.make, List.map_cons, List.map_nil, Array.from_val, two_bytes] at hd
  rw [upsilon, drawF_eq, show 512 = 128 * 4 from rfl, draws_mul, Option.map_map, ← bind_pure (toss.upsilon_loop0 ..)]
  refine Runs.map (upsilon_rows d hd _) fun r y e h => (spec_ok _).2 ⟨?_, (rows_hold h).2⟩
  have l : y.1.length = 4 := Glaze.draws_length e
  have := flatten_part 128 y.1 (by rw [← (rows_hold h).1]; simp)
  rw [l] at this
  exact (rows_hold h).1.trans this.symm

end Refine.GlazeJoined
