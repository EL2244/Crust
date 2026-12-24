import Refine.PingoHelped.Proof.Ahead.Names
import Refine.PingoHelped.Statement.AheadDesk
import Refine.PingoHelped.Proof.Desk.Pools
import Refine.PingoHelped.Proof.Desk.Blocks
/-! # Helpers ahead: small facts for the coordinator -/
noncomputable section
namespace Refine.PingoHelped.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo ControlFlow
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range finRange ofFn)
open glaze_helped (ahead.binary.Big ahead.Sizes)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes)
open glaze_helped.ahead
open glaze_helped.ahead.coordinator (Coordinator Committed Session)
variable {Γ : Family} {H : Holder Γ} {B : fold.Basis → Prop} {co : Coordinator} {D : Desk H.τ}

theorem IsDesk.facts (h : IsDesk B co H D) : Γ.row.f + 1 ≤ Γ.row.active ∧ Γ.row.active ≤ Γ.row.T ∧ 5 ≤ Γ.row.T ∧ Γ.row.T ≤ 17 ∧ Γ.row.N ≤ 25 := h.group.1.facts
theorem IsDesk.row (h : IsDesk B co H D) : OnRow co.group.val.d Γ.row := h.group.1.row.1
theorem IsDesk.active (h : IsDesk B co H D) : H.K.active = (nats co.order.val).take Γ.row.active := by
  rw [Signer.active, if_pos h.group.2.1, h.group.2.2.1]
theorem IsDesk.order (h : IsDesk B co H D) : co.order.val.length = Γ.row.T := by simpa using congrArg List.length h.group.2.2.1
theorem after_spec (hw : Words64) (x : Usize) (s : Slice U8) (hs : s.val.length < 2 ^ 60) :
    coordinator.after x s ⦃ r => bytes r.val = two x.val ++ bytes s.val ∧ r.val.length = 2 + s.val.length ⦄ := by
  have := hw.max
  unfold coordinator.after
  step as ⟨a, ha⟩
  simp only [lift, bind_tc_ok]
  step as ⟨o, ho⟩
  step with extend_spec o s (by simp [ho]; omega) as ⟨r, hr⟩
  exact ⟨by rw [hr, bytes_append, ho, to_slice_val, ha], by simp [hr, ho]⟩
theorem without_spec (head : Slice U8) (x : Slice (alloc.vec.Vec U8)) (p : Usize) (h : head.val.length + (owned x.val).flatten.length ≤ Usize.max) :
    coordinator.without head x p ⦃ r => bytes r.val = bytes head.val ++ ((owned x.val).eraseIdx p.val).flatten ⦄ := by
  unfold coordinator.without coordinator.without_loop
  step as ⟨o0, h0⟩
  refine index_loop _ (fun k (o : alloc.vec.Vec U8) => bytes o.val = bytes head.val ++ (((owned x.val).take k).eraseIdx p.val).flatten) _ _ _ _ (by simp)
    (by simp [h0]) ?_ ?_
  · intro i it it' o hi e ho
    have hi : i.val < x.val.length := by simpa using hi
    have t := owned_take x.val i.val hi
    have lt : ((owned x.val).take i.val).length = i.val := by simp; omega
    simp only [coordinator.without_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    split
    · have ne : i.val ≠ p.val := by scalar_tac
      have u : ((owned x.val).take (i.val + 1)).eraseIdx p.val = ((owned x.val).take i.val).eraseIdx p.val ++ [bytes x.val[i.val].val] := by
        rw [t]
        rcases Nat.lt_or_gt_of_ne ne with c | c
        · rw [List.eraseIdx_of_length_le (by simp; omega), List.eraseIdx_of_length_le (by omega)]
        · rw [List.eraseIdx_append_of_lt_length (by omega)]
      step as ⟨v, hv⟩
      have l := (((List.eraseIdx_sublist _ p.val).trans (List.take_sublist (i.val + 1) (owned x.val))).flatten).length_le
      rw [u, List.flatten_append, ← hv] at l
      have lo := congrArg List.length ho
      step with extend_spec o v.deref (by simp at l lo ⊢; simp at h; omega) as ⟨o', ho'⟩
      exact ⟨_, rfl, by rw [u, List.flatten_append, ← hv, ho', bytes_append, ho]; simp⟩
    · have q : p.val = i.val := by scalar_tac
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [ho, t, List.eraseIdx_append_of_length_le (by omega), List.eraseIdx_of_length_le (by omega), q, lt]; simp
  · intro it it' o e ho
    simp only [coordinator.without_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at ho⟩
theorem counted_flat {m : List Bytes} {c n : ℕ} (h : Counted m c n) : m.flatten.length = c * n := by
  obtain ⟨rfl, h⟩ := h
  induction m with
  | nil => simp
  | cons a m ih => rw [List.flatten_cons, List.length_append, ih fun x hx => h x (.tail _ hx), h a (.head _), List.length_cons]; ring
theorem others_spec (hw : Words64) (head : Slice U8) (x : Slice (alloc.vec.Vec U8)) {c n} (h : Counted (owned x.val) c n) (hc : c ≤ 17) (hn : n < 2 ^ 32)
    (hh : head.val.length < 2 ^ 32) : coordinator.others head x ⦃ r => owned r.val = others (bytes head.val) (owned x.val) ⦄ := by
  have := hw.max
  have l : (owned x.val).flatten.length ≤ 17 * 2 ^ 32 := by rw [counted_flat h]; exact Nat.mul_le_mul hc hn.le
  have lx : x.val.length = c := by simpa using h.1
  unfold coordinator.others coordinator.others_loop
  refine index_loop _ (fun k (o : alloc.vec.Vec (alloc.vec.Vec U8)) => owned o.val = (range k).map fun p => bytes head.val ++ ((owned x.val).eraseIdx p).flatten)
    _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' o hi e ho
    have hi : i.val < x.val.length := by simpa using hi
    have lo : o.val.length = i.val := by simpa using congrArg List.length ho
    simp only [coordinator.others_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step with without_spec head x i (by omega) as ⟨v, hv⟩
    step as ⟨o', ho'⟩
    exact ⟨_, rfl, by rw [ho', owned_snoc, ho, hv, List.range_succ, List.map_append]; rfl⟩
  · intro it it' o e ho
    simp only [coordinator.others_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa [others] using ho⟩
theorem owns_eq (h : IsDesk B co H D) {c y} (hc : IsSummed H c y) : Coordinator.owns co c = ok (if y.pid = D.pid then .Ok () else .Err .Refused) := by
  have p : c.pid = co.pid ↔ y.pid = D.pid := by
    rw [← hc.1, ← h.names.1, bytes_inj]; exact ⟨fun e => e ▸ rfl, Std.Array.ext _ _⟩
  simp only [Coordinator.owns, array_eq, bind_tc_ok, decide_eq_true_eq, p]
  split <;> rfl
/-- The two tests with which each call on a session begins. -/
theorem opens_run {β : Type} (m : List Bytes) (len : ℕ) (f : Asked → Q Asked β) (y : Asked) : (H.opens' m D len >>= f).run.run y =
    if y.block.pid = D.pid then if Counted m Γ.row.active len then (f y).run.run y else (.error .Malformed, y) else (.error .Refused, y) := by
  unfold Holder.opens'
  simp only [bind_assoc, pure_bind]
  rw [Q.get_bind, Q.must_bind, Q.must_bind]
  congr
theorem opens_did {α β : Type} {R : α → β → Prop} (h : IsDesk B co H D) {s y} (hs : IsAsked H s y) (x : Slice (alloc.vec.Vec U8)) (len : ℕ) (f : Asked → Q Asked β)
    (g : Result (core.result.Result α Abort × Session)) (e1 : y.block.pid ≠ D.pid → g = ok (.Err .Refused, s))
    (e2 : y.block.pid = D.pid → ¬ Counted (owned x.val) Γ.row.active len → g ⦃ r => r = (.Err .Malformed, s) ⦄)
    (e3 : y.block.pid = D.pid → Counted (owned x.val) Γ.row.active len → g ⦃ Did R (IsAsked H) (f y) y ⦄) :
    g ⦃ Did R (IsAsked H) (H.opens' (owned x.val) D len >>= f) y ⦄ := by
  unfold Did
  rw [opens_run]
  split_ifs with a b
  · exact e3 a b
  · exact spec_mono (e2 a b) fun r e => e ▸ ⟨rfl, hs⟩
  · rw [e1 a]; exact (spec_ok _).2 ⟨rfl, hs⟩

/-! ## Readings that end -/

def Ends {β : Type} (p : P β) : Prop := ∀ s, (p s).run ≠ none
theorem Ends.bind {β δ : Type} {p : P β} {f : β → P δ} (h : Ends p) (g : ∀ a, Ends (f a)) : Ends (p >>= f) := fun s => by
  rw [run_bind]
  rcases e : (p s).run with _ | _ | v
  exacts [absurd e (h s), nofun, g _ _]
theorem ends_take (n) : Ends (take n) := fun s => by rw [run_take]; nofun
theorem ends_else {β : Type} (e) (x : Option β) : Ends (orElse e x) := fun s => by rw [run_orElse]; nofun
theorem ends_need (c e) : Ends (need c e) := fun s => by rw [run_need]; nofun
theorem ends_pure {β : Type} (a : β) : Ends (pure a) := fun _ => nofun
theorem ends_sure {β : Type} (x : Except Abort β) : Ends (sure' x) := fun _ => nofun
theorem ends_signed (w) : Ends (signed w) := (ends_take _).bind fun _ => ends_else _ _
theorem read_roots_ends {Z : Form} : Ends (Z.readRoots Γ) := (ends_signed _).bind fun _ => (ends_take _).bind fun _ => ends_pure _
theorem read_proofs_ends {Z : Form} : Ends (readProof Z Γ) := (ends_take _).bind fun _ => (ends_take _).bind fun _ => (ends_signed _).bind fun _ =>
  Ends.bind (Ends.bind (fun s => by rw [run_num]; nofun) fun _ => (ends_need _ _).bind fun _ => ends_pure _) fun _ =>
    (ends_take _).bind fun _ => (ends_sure _).bind fun _ => ends_pure _
def wholeOf {β : Type} (b : Bytes) (p : P β) : Except Abort β := ((within b p []).run.getD (.error .Malformed)).map (·.1)
theorem whole_spec {α β : Type} {R : α → β → Prop} {x : Result (core.result.Result α Abort)} {b} {p : P β}
    (h : Runs x (within b p []).run (Res fun a y => R a y.1 ∧ y.2 = [])) (he : Ends p) : x ⦃ r => Res R r (wholeOf b p) ⦄ := by
  unfold wholeOf
  rcases e : (within b p []).run with _ | y
  · rw [run_within, Option.map_eq_none_iff] at e; exact absurd e (he _)
  rw [e] at h
  refine spec_mono (show x ⦃ _ ⦄ from h) fun r hr => ?_
  rcases r with _ | _ <;> rcases y with _ | _ <;> first | exact hr | exact hr.1
def walk {σ β : Type} (p : P β) (f : β → σ → σ) (m : List Bytes) : Q σ PUnit :=
  forIn m PUnit.unit fun x _ => whole x p >>= fun y => modify (f y) >>= fun _ => pure (.yield PUnit.unit)
theorem walk_cons {σ β : Type} (p : P β) (f : β → σ → σ) (x m) (s : σ) : (walk p f (x :: m)).run.run s =
    match wholeOf x p with | .ok y => (walk p f m).run.run (f y s) | .error e => (.error e, s) := by
  unfold walk whole
  rw [List.forIn_cons, bind_assoc, Q.lift_bind]
  unfold wholeOf
  generalize Except.map _ _ = w
  cases w <;> rfl
theorem read_roots_walk (hw : Words64) {d z Z} (hd : OnRow d Γ.row) (hz : IsSizes z Γ Z) (x : Slice (alloc.vec.Vec U8)) (hx : x.length ≤ 17) {σ : Type}
    (put : List (List ℤ × List Bytes) → σ) (f : (List ℤ × List Bytes) → σ → σ) (hf : ∀ l y, f y (put l) = put (l ++ [y])) : coordinator.read_roots d z x (alloc.vec.Vec.new _) ⦃ r v =>
      ∃ l, List.Forall₂ (IsRoots Z) v.val l ∧ l.length ≤ x.length ∧ (walk (Z.readRoots Γ) f (owned x.val)).run.run (put []) =
        (match r with | .Ok _ => .ok ⟨⟩ | .Err e => .error e, put l) ∧ (r = .Ok () → l.length = x.length) ⦄ := by
  have := hw.max
  unfold coordinator.read_roots coordinator.read_roots_loop
  refine span_loop stepsSize _ (fun k (v : alloc.vec.Vec _) => ∃ l, List.Forall₂ (IsRoots Z) v.val l ∧ l.length = k ∧
    (walk (Z.readRoots Γ) f (owned x.val)).run.run (put []) = (walk (Z.readRoots Γ) f ((owned x.val).drop k)).run.run (put l)) _ _ _ _ ⟨[], .nil, rfl, rfl⟩ ?_ ?_
  · rintro i it it' v - hi e ⟨l, h1, h2, h3⟩
    have hi : i.val < x.val.length := by simpa using hi
    have lv := h1.length_eq
    simp only [coordinator.read_roots_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨u, hu⟩
    rw [List.drop_eq_getElem_cons (by simpa using hi), walk_cons, show (owned x.val)[i.val]'(by simpa using hi) = bytes u.deref.val by simp [owned, hu]] at h3
    refine spec_bind (whole_spec (read_roots_spec hw hd hz u.deref []) read_roots_ends) fun r hr => ?_
    rcases r with a | a <;> rcases ey : wholeOf (bytes u.deref.val) (Z.readRoots Γ) with b | y <;> rw [ey] at hr h3 <;> try exact hr.elim
    · simp only [branch_ok, bind_tc_ok]
      step as ⟨w, hw'⟩
      exact .inl ⟨_, rfl, l ++ [y], hw' ▸ List.rel_append h1 (.cons hr .nil), by simp [h2], by rw [h3, ← hf]⟩
    · cases (show a = b from hr)
      simp only [branch_err, bind_tc_ok, residual_err, spec_ok]
      exact .inr ⟨_, rfl, l, h1, by simp at hx ⊢; omega, h3, nofun⟩
  · rintro it it' v e ⟨l, h1, h2, h3⟩
    simp only [coordinator.read_roots_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    have m : max (0#usize).val x.len.val = x.length := by simp
    rw [m] at h2 h3
    rw [List.drop_of_length_le (by simp)] at h3
    exact ⟨_, rfl, l, h1, h2.le, h3, fun _ => h2⟩
theorem read_proofs_walk (hw : Words64) {d z Z} (hd : OnRow d Γ.row) (hz : IsSizes z Γ Z) (x : Slice (alloc.vec.Vec U8)) (hx : x.length ≤ 17) {σ : Type}
    (put : List Proof → σ) (f : Proof → σ → σ) (hf : ∀ l y, f y (put l) = put (l ++ [y])) : coordinator.read_proofs d z x (alloc.vec.Vec.new _) ⦃ r v =>
      ∃ l, List.Forall₂ (IsProof Z) v.val l ∧ l.length ≤ x.length ∧ (walk (readProof Z Γ) f (owned x.val)).run.run (put []) =
        (match r with | .Ok _ => .ok ⟨⟩ | .Err e => .error e, put l) ∧ (r = .Ok () → l.length = x.length) ⦄ := by
  have := hw.max
  unfold coordinator.read_proofs coordinator.read_proofs_loop
  refine span_loop stepsSize _ (fun k (v : alloc.vec.Vec _) => ∃ l, List.Forall₂ (IsProof Z) v.val l ∧ l.length = k ∧
    (walk (readProof Z Γ) f (owned x.val)).run.run (put []) = (walk (readProof Z Γ) f ((owned x.val).drop k)).run.run (put l)) _ _ _ _ ⟨[], .nil, rfl, rfl⟩ ?_ ?_
  · rintro i it it' v - hi e ⟨l, h1, h2, h3⟩
    have hi : i.val < x.val.length := by simpa using hi
    have lv := h1.length_eq
    simp only [coordinator.read_proofs_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨u, hu⟩
    rw [List.drop_eq_getElem_cons (by simpa using hi), walk_cons, show (owned x.val)[i.val]'(by simpa using hi) = bytes u.deref.val by simp [owned, hu]] at h3
    refine spec_bind (whole_spec (read_proof_spec hw hd hz u.deref []) read_proofs_ends) fun r hr => ?_
    rcases r with a | a <;> rcases ey : wholeOf (bytes u.deref.val) (readProof Z Γ) with b | y <;> rw [ey] at hr h3 <;> try exact hr.elim
    · simp only [branch_ok, bind_tc_ok]
      step as ⟨w, hw'⟩
      exact .inl ⟨_, rfl, l ++ [y], hw' ▸ List.rel_append h1 (.cons hr .nil), by simp [h2], by rw [h3, ← hf]⟩
    · cases (show a = b from hr)
      simp only [branch_err, bind_tc_ok, residual_err, spec_ok]
      exact .inr ⟨_, rfl, l, h1, by simp at hx ⊢; omega, h3, nofun⟩
  · rintro it it' v e ⟨l, h1, h2, h3⟩
    simp only [coordinator.read_proofs_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    have m : max (0#usize).val x.len.val = x.length := by simp
    rw [m] at h2 h3
    rw [List.drop_of_length_le (by simp)] at h3
    exact ⟨_, rfl, l, h1, h2.le, h3, fun _ => h2⟩

/-! ## Values in both fields -/

theorem get_flat {m : List Bytes} {n : ℕ} (h : Counted m n 32) : getAll n m.flatten = formed (m.mapM getF) := by
  have e : m = (range n).map fun x => (m.flatten.drop (32 * x)).take 32 := by
    obtain ⟨rfl, h⟩ := h
    induction m with
    | nil => rfl
    | cons a m ih =>
      have la := h a (.head _)
      rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.flatten_cons]
      congr 1
      · simp [← la]
      · refine (ih fun x hx => h x (.tail _ hx)).trans (List.map_congr_left fun x _ => ?_)
        simp only [Function.comp, Nat.mul_succ]
        rw [Nat.add_comm, ← la, List.drop_length_add_append]
  rw [getAll, if_pos (by rw [counted_flat h, Nat.mul_comm])]
  conv_rhs => rw [e, List.mapM_map]
  rfl
theorem add_both_spec (hw : Words64) (τ : Tower) (v : Slice field.Fe) (t : Slice U8) (a : Slice field.Fe) (b : Slice binary.Big) {V A C} (hv : Holds v.val V)
    (ha : Holds a.val A) (lv : V.length = A.length) (hb : HoldsL τ b.val C) (lt : t.val.length = 32 * C.length) : coordinator.add_both v t a b ⦃ a' b' =>
      Holds a'.val (List.zipWith (· + ·) A V) ∧ HoldsL τ b'.val (List.zipWith (· + ·) C ((cut C.length 32 (bytes t.val)).map τ.get)) ⦄ := by
  have := hw.max; have la := ha.length; have := hv.length
  have lb : b.val.length = C.length := by rw [← hb, List.length_map]
  have big : t.val.length ≤ Usize.max := t.property
  unfold coordinator.add_both coordinator.add_both_loop0 coordinator.add_both_loop1
  refine spec_bind (index_loop _ (fun k (u : Slice field.Fe) => Holds u.val (A.mapIdx fun i y => if i < k then y + V[i]! else y))
    (fun u : Slice field.Fe => Holds u.val (List.zipWith (· + ·) A V)) _ _ _ (by simp)
    ((congrArg _ (List.ext_getElem (by simp) fun _ _ _ => by simp)).mp ha) ?_ ?_) fun a' ha' => ?_
  · intro i it it' u hi e hu
    have hi : i.val < A.length := by simpa [la] using hi
    have lu : u.val.length = A.length := by simpa using hu.length
    simp only [coordinator.add_both_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨f, hf⟩
    step as ⟨g, hg⟩
    step with add_is (hf ▸ hu.get i.val (by omega)) (hg ▸ hv.get i.val (by omega)) as ⟨w, hw'⟩
    step as ⟨u', hu'⟩
    refine ⟨_, rfl, fun y hy => ?_, ?_⟩
    · rw [hu'] at hy
      exact (List.mem_or_eq_of_mem_set (by simpa using hy)).elim (hu.1 y) (· ▸ hw'.1)
    · rw [hu', Slice.set_val_eq, List.map_set, hu.2, hw'.2]
      refine List.ext_getElem (by simp) fun j j1 j2 => ?_
      rw [List.getElem_set]
      split
      · subst j; simp [hi]
      · simp only [List.getElem_mapIdx]; congr 1; apply propext; omega
  · intro it it' u e hu
    simp only [coordinator.add_both_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, (congrArg _ (List.ext_getElem (by simp [lv]) fun j j1 j2 => ?_)).mp hu⟩
    have : j < A.length := by simpa using j1
    have : j < V.length := by omega
    simp [*]
  set G := (cut C.length 32 (bytes t.val)).map τ.get with eG
  have lG : G.length = C.length := by simp [eG, cut]
  refine spec_bind (index_loop _ (fun k (u : Slice binary.Big) => HoldsL τ u.val (C.mapIdx fun i y => if i < k then y + G.getD i 0 else y))
    (fun u : Slice binary.Big => HoldsL τ u.val (List.zipWith (· + ·) C G)) _ _ _ (by simp)
    (hb.trans (List.ext_getElem (by simp) fun _ _ _ => by simp)) ?_ ?_) fun b' hb' => (spec_ok _).2 ⟨ha', hb'⟩
  · intro i it it' u hi e hu
    have hi : i.val < C.length := by simpa [lb] using hi
    have lu : u.val.length = C.length := by simpa using congrArg List.length hu
    simp only [coordinator.add_both_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨f, hf⟩
    step as ⟨j, hj⟩
    step as ⟨s, hs, ls⟩
    step with decode_spec τ s (by simp at ls ⊢; omega) as ⟨g, hg⟩
    step with plus_spec τ f g as ⟨w, hw'⟩
    step as ⟨u', hu'⟩
    refine ⟨_, rfl, ?_⟩
    have ef : bigVal τ f = C[i.val] := by have := congrArg (·[i.val]?) hu; simpa [hf, hi, lu] using this
    rw [HoldsL, hu', Slice.set_val_eq, List.map_set, hu, hw', ef, hg]
    refine List.ext_getElem (by simp) fun k j1 j2 => ?_
    rw [List.getElem_set]
    split
    · subst k; simp [hi, eG, cut, hs, hj, bytes]
    · simp only [List.getElem_mapIdx]; congr 1; apply propext; omega
  · intro it it' u e hu
    simp only [coordinator.add_both_loop1.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, hu.trans (List.ext_getElem (by simp [lG]) fun j j1 j2 => ?_)⟩
    have : j < C.length := by simpa using j1
    simp [lb, this, lG]
theorem pair_run (τ : Tower) (n n' : ℕ) (s : Bytes) : (pair τ n n' s).run = some (if 32 * n ≤ s.length then
    (getAll n (s.take (32 * n))).bind fun v => if 32 * n' ≤ (s.drop (32 * n)).length then
      .ok ((v, (cut n' 32 ((s.drop (32 * n)).take (32 * n'))).map τ.get), (s.drop (32 * n)).drop (32 * n')) else .error .Malformed else .error .Malformed) := by
  simp only [pair, run_bind, run_take, Option.bind_eq_bind, Option.bind_some]
  by_cases c : 32 * n ≤ s.length <;> simp only [c, if_true, if_false]
  · rw [show ∀ x t, (sure' (β := List F) x t).run = some (x.map (·, t)) from fun _ _ => rfl]
    cases getAll n _
    · rfl
    · simp only [Except.map, Option.bind_some, Except.bind]; split_ifs <;> rfl
/-- add reads a pair and adds it. -/
theorem add_spec (hw : Words64) (τ : Tower) {r s} (h : Left r s) (a : Slice field.Fe) (b : Slice binary.Big) {A C} (ha : Holds a.val A) (hb : HoldsL τ b.val C)
    (l1 : A.length < 2 ^ 40) (l2 : C.length < 2 ^ 40) : coordinator.add r a b ⦃ y r' a' b' => ∃ w, (pair τ A.length C.length s).run = some w ∧
      Res (fun _ v => Left r' v.2 ∧ v.1.1.length = A.length ∧ v.1.2.length = C.length ∧ Holds a'.val (List.zipWith (· + ·) A v.1.1) ∧
        HoldsL τ b'.val (List.zipWith (· + ·) C v.1.2)) y w ⦄ := by
  have := hw.max; have la := ha.length
  have lb : b.val.length = C.length := by rw [← hb, List.length_map]
  simp only [pair_run, Option.some.injEq, exists_eq_left']
  unfold coordinator.add
  step as ⟨i, hi⟩
  have hi : i.val = 32 * A.length := by simpa [la] using hi
  refine spec_bind (take_spec h i) ?_
  rintro ⟨r1, r2⟩ ⟨-, h3⟩
  rw [hi] at h3
  by_cases c : 32 * A.length ≤ s.length <;> simp only [c, if_true, if_false] at h3 ⊢
  swap
  · obtain rfl : r1 = .Err .Malformed := h3.1
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, spec_ok]; rfl
  rcases r1 with u | e <;> try exact h3.1.elim
  obtain ⟨eu, h4⟩ := h3
  have eu : bytes u.val = s.take (32 * A.length) := eu
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine spec_bind (read_spec hw u a.len (by simpa [la] using l1)) fun q hq => ?_
  rw [show a.len.val = A.length by simp [la], eu] at hq
  rcases q with q | e <;> rcases ey : getAll A.length (s.take (32 * A.length)) with e' | V <;> rw [ey] at hq <;> try exact hq.elim
  swap
  · simp only [branch_err, bind_tc_ok, residual_err, spec_ok]; exact hq
  simp only [branch_ok, bind_tc_ok, Except.bind]
  step as ⟨j, hj⟩
  have hj : j.val = 32 * C.length := by simpa [lb] using hj
  refine spec_bind (take_spec h4 j) ?_
  rintro ⟨r3, r4⟩ ⟨-, h5⟩
  rw [hj] at h5
  by_cases d : 32 * C.length ≤ (s.drop (32 * A.length)).length <;> simp only [d, if_true, if_false] at h5 ⊢
  swap
  · obtain rfl : r3 = .Err .Malformed := h5.1
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, spec_ok]; rfl
  rcases r3 with t | e <;> try exact h5.1.elim
  obtain ⟨et, h6⟩ := h5
  have et : bytes t.val = (s.drop (32 * A.length)).take (32 * C.length) := et
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  step with add_both_spec hw τ q.deref t a b (by rw [deref_val]; exact hq.1) ha hq.2 hb
    (by rw [← bytes_length, et, List.length_take]; omega) as ⟨a', b', g1, g2⟩
  exact ⟨h6, hq.2, by simp [cut], g1, et ▸ g2⟩

end Refine.PingoHelped.Ahead
