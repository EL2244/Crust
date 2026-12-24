import Refine.GlazeJoined.Proof.Ntt.Fn
import Refine.GlazeProof.Proof.HashDraws
/-! # Loops that count and draw -/
noncomputable section
namespace Refine.GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)
open Glaze.Argument (push_loop getD_map_range map_range_getD)
open ControlFlow
open Glaze (draws)
open Glaze.Argument (Reads many sample)

variable {I σ τ γ δ α : Type} {next : I → Result (Option Usize × I)}
/-- The iterator gives a, a + 1, … , n numbers in all. -/
inductive Counts (next : I → Result (Option Usize × I)) : I → ℕ → ℕ → Prop
  | stop {it it' a} : next it = ok (none, it') → Counts next it a 0
  | more {it it' n} {i : Usize} : next it = ok (some i, it') → Counts next it' (i.val + 1) n → Counts next it i.val (n + 1)
theorem counts_range (a b : Usize) {n : ℕ} (h : a.val + n = b.val) : Counts nextOf ⟨a, b⟩ a.val n := by
  induction n generalizing a with
  | zero =>
    obtain ⟨⟨o, it'⟩, e, e1, -⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_spec ⟨a, b⟩)
    rw [if_neg (by dsimp only; omega)] at e1
    obtain ⟨rfl, -⟩ := e1
    exact .stop e
  | succ n ih =>
    obtain ⟨⟨o, ⟨a', b'⟩⟩, e, e1, e2⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_spec ⟨a, b⟩)
    rw [if_pos (by dsimp only; omega)] at e1
    obtain ⟨rfl, e1⟩ := e1
    obtain rfl : b' = b := e2
    exact .more e (e1 ▸ ih a' (by dsimp only at e1; omega))
abbrev nextTo := core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next core.iter.range.StepUsize
theorem counts_to (it : core.ops.range.RangeInclusive Usize) (hx : it.exhausted = false) {n : ℕ} (h : it.start.val + n = it.end.val) :
    Counts nextTo it it.start.val (n + 1) := by
  induction n generalizing it with
  | zero =>
    obtain ⟨⟨o, it'⟩, e, q⟩ := spec_imp_exists (core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next_Usize_spec it)
    simp only [WP.uncurry'_pair] at q
    rw [if_neg (by simp [hx]; omega), if_neg (by omega)] at q
    obtain ⟨rfl, -, -, w⟩ := q
    obtain ⟨⟨o, it''⟩, e', q⟩ := spec_imp_exists (core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next_Usize_spec it')
    simp only [WP.uncurry'_pair] at q
    rw [if_pos (.inl w)] at q
    obtain ⟨rfl, -⟩ := q
    exact .more e (.stop e')
  | succ n ih =>
    obtain ⟨⟨o, it'⟩, e, q⟩ := spec_imp_exists (core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next_Usize_spec it)
    simp only [WP.uncurry'_pair] at q
    rw [if_neg (by simp [hx]; omega), if_pos (by omega)] at q
    obtain ⟨rfl, u, v, w⟩ := q
    exact .more e (u ▸ ih it' w (by rw [u, v]; omega))
theorem new_to (a b : Usize) (h : a.val ≤ b.val) : core.ops.range.RangeInclusive.new a b ⦃ it => Counts nextTo it a.val (b.val - a.val + 1) ⦄ :=
  (spec_ok _).2 (counts_to ⟨a, b, false⟩ rfl (by dsimp only; omega))

/-- A loop whose turns fold g over the numbers, and whose end computes fin. -/
theorem Counts.runs (body : I × σ → Result (ControlFlow (I × σ) γ)) (g : τ → ℕ → Option τ) (fin : τ → Option δ) (R : ℕ → σ → τ → Prop)
    (post : γ → δ → Prop) {it a n} (hc : Counts next it a n) (s : σ) (t : τ) (h0 : R a s t)
    (hs : ∀ (i : Usize) it it' s t, a ≤ i.val → i.val < a + n → next it = ok (some i, it') → R i.val s t →
      Runs (body (it, s)) (g t i.val) fun r t' => ∃ s', r = cont (it', s') ∧ R (i.val + 1) s' t')
    (hd : ∀ it it' s t, next it = ok (none, it') → R (a + n) s t → Runs (body (it, s)) (fin t) fun r y => ∃ z, r = done z ∧ post z y) :
    Runs (loop body (it, s)) ((List.range' a n).foldlM g t >>= fin) post := by
  induction hc generalizing s t with
  | stop e =>
    rw [Glaze.loop_turn, show ((List.range' _ 0).foldlM g t >>= fin) = fin t >>= some by simp]
    refine Glaze.Runs.bind (hd _ _ s t e h0) ?_
    rintro _ y - ⟨z, rfl, h⟩
    exact Glaze.Runs.ok h
  | @more it it' n i e _ ih =>
    rw [Glaze.loop_turn, List.range'_succ, List.foldlM_cons, bind_assoc]
    refine Glaze.Runs.bind (hs i it it' s t le_rfl (by omega) e h0) ?_
    rintro _ t' - ⟨s', rfl, h⟩
    exact ih s' t' h (fun j a b s t h1 h2 => hs j a b s t (by omega) (by omega)) fun a b s t e h => hd a b s t e (by rwa [add_assoc, add_comm 1] at h)
/-- A loop with no draw, whose end computes o. -/
theorem Counts.plain (body : I × σ → Result (ControlFlow (I × σ) γ)) (o : Option δ) (R : ℕ → σ → Prop) (post : γ → δ → Prop) {it a n}
    (hc : Counts next it a n) (s : σ) (h0 : R a s)
    (hs : ∀ (i : Usize) it it' s, a ≤ i.val → i.val < a + n → next it = ok (some i, it') → R i.val s →
      body (it, s) ⦃ r => ∃ s', r = cont (it', s') ∧ R (i.val + 1) s' ⦄)
    (hd : ∀ it it' s, next it = ok (none, it') → R (a + n) s → Runs (body (it, s)) o fun r y => ∃ z, r = done z ∧ post z y) :
    Runs (loop body (it, s)) o post := by
  have := hc.runs body (fun _ _ => some ()) (fun _ => o) (fun k s _ => R k s) post s () h0 (fun i a b s _ => hs i a b s) fun a b s _ => hd a b s
  have e : ∀ l : List ℕ, l.foldlM (fun _ _ => some ()) () = some () := fun l => by induction l <;> simp [*]
  simpa [e] using this
theorem Counts.spec (body : I × σ → Result (ControlFlow (I × σ) γ)) (R : ℕ → σ → Prop) (post : γ → Prop) {it a n}
    (hc : Counts next it a n) (s : σ) (h0 : R a s)
    (hs : ∀ (i : Usize) it it' s, a ≤ i.val → i.val < a + n → next it = ok (some i, it') → R i.val s →
      body (it, s) ⦃ r => ∃ s', r = cont (it', s') ∧ R (i.val + 1) s' ⦄)
    (hd : ∀ it it' s, next it = ok (none, it') → R (a + n) s → body (it, s) ⦃ r => ∃ z, r = done z ∧ post z ⦄) : loop body (it, s) ⦃ post ⦄ :=
  hc.plain body (some ()) R (fun z _ => post z) s h0 hs hd
/-- n draws, where turn k draws by p k. -/
def each (p : ℕ → Reads α) : ℕ → Reads (List α)
  | 0 => fun i => some ([], i)
  | n + 1 => fun i => do let (xs, j) ← each p n i; let (x, k) ← p n j; pure (xs ++ [x], k)
theorem each_const (p : Reads α) (n : ℕ) : each (fun _ => p) n = many n p := by
  induction n with
  | zero => rfl
  | succ n ih => funext i; rw [each, ih]; rfl
theorem each_mapM (p : ℕ → Reads α) (n : ℕ) : (List.range n).mapM p = each p n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext i
    rw [List.range_succ, List.mapM_append, ih, each]
    simp only [List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind]
    rfl
theorem each_fold (p : ℕ → Reads α) (a n i : ℕ) : each p n i =
    (List.range' a n).foldlM (fun (x : List α × ℕ) k => (p (k - a) x.2).map fun q => (x.1 ++ [q.1], q.2)) ([], i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_concat, List.foldlM_append, ← ih, each]
    beta_reduce
    cases each p n i with
    | none => rfl
    | some x => cases h : p n x.2 <;> simp [h]
theorem each_all {p : ℕ → Reads α} {Q : ℕ → α → Prop} (h : ∀ k j r, p k j = some r → Q k r.1) {n i : ℕ} {x} (e : each p n i = some x) :
    x.1.length = n ∧ ∀ k (hk : k < x.1.length), Q k x.1[k] := by
  induction n generalizing x with
  | zero => cases e; exact ⟨rfl, nofun⟩
  | succ n ih =>
    simp only [each, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨y, e1, z, e2, rfl⟩ := e
    obtain ⟨l, q⟩ := ih e1
    refine ⟨by simp [l], fun k hk => ?_⟩
    by_cases c : k < y.1.length
    · simpa only [List.getElem_append_left c] using q k c
    · obtain rfl : k = y.1.length := by simp at hk; omega
      simpa [l] using h _ _ _ e2
/-- A loop that draws once in each turn. -/
theorem Counts.draws (body : I × σ → Result (ControlFlow (I × σ) γ)) (p : ℕ → Reads α) (fin : List α × ℕ → Option δ)
    (R : List α → ℕ → σ → Prop) (post : γ → δ → Prop) {it a n} (hc : Counts next it a n) (s : σ) (i : ℕ) (h0 : R [] i s)
    (hs : ∀ (k : Usize) it it' s xs j, k.val = a + xs.length → xs.length < n → next it = ok (some k, it') → R xs j s →
      Runs (body (it, s)) (p xs.length j) fun r q => ∃ s', r = cont (it', s') ∧ R (xs ++ [q.1]) q.2 s')
    (hd : ∀ it it' s xs j, next it = ok (none, it') → xs.length = n → R xs j s →
      Runs (body (it, s)) (fin (xs, j)) fun r y => ∃ z, r = done z ∧ post z y) :
    Runs (loop body (it, s)) (each p n i >>= fin) post := by
  rw [each_fold p a]
  refine hc.runs body _ fin (fun k s t => k = a + t.1.length ∧ R t.1 t.2 s) post s ([], i) ⟨rfl, h0⟩ ?_ ?_
  · rintro k it it' s ⟨xs, j⟩ - hk e ⟨h1, h2⟩
    have := hs k it it' s xs j h1 (by dsimp only at h1; omega) e h2
    dsimp only at h1 ⊢
    rw [show k.val - a = xs.length by omega]
    cases d : p xs.length j with
    | none => simpa [d, Runs] using this
    | some q =>
      rw [d] at this
      refine spec_mono this ?_
      rintro _ ⟨s', rfl, h⟩
      exact ⟨s', rfl, by simp; omega, h⟩
  · rintro it it' s ⟨xs, j⟩ e ⟨h1, h2⟩
    exact hd it it' s xs j e (by dsimp only at h1; omega) h2
theorem Counts.many (body : I × σ → Result (ControlFlow (I × σ) γ)) (p : Reads α) (R : List α → ℕ → σ → Prop) (post : γ → List α × ℕ → Prop)
    {it a n} (hc : Counts next it a n) (s : σ) (i : ℕ) (h0 : R [] i s)
    (hs : ∀ (k : Usize) it it' s xs j, k.val = a + xs.length → xs.length < n → next it = ok (some k, it') → R xs j s →
      Runs (body (it, s)) (p j) fun r q => ∃ s', r = cont (it', s') ∧ R (xs ++ [q.1]) q.2 s')
    (hd : ∀ it it' s xs j, next it = ok (none, it') → xs.length = n → R xs j s → body (it, s) ⦃ r => ∃ z, r = done z ∧ post z (xs, j) ⦄) :
    Runs (loop body (it, s)) (many n p i) post := by
  have := hc.draws body (fun _ => p) some R post s i h0 hs hd
  simpa [each_const] using this
theorem many_length {p : Reads α} {n i x} (h : many n p i = some x) : x.1.length = n := Glaze.draws_length h
theorem many_sized {p : Reads F} {m n i x} (h : many m (many n p) i = some x) : Glaze.Argument.Sized x.1 m n :=
  ⟨many_length h, Glaze.Argument.draws_all (Q := fun r => r.length = n) (fun _ _ e => many_length e) h⟩
theorem fp_clone (x : Fp) : glaze_proof.field.Fp.Insts.CoreCloneClone.clone x = ok x := rfl
theorem fps_clone (v : Fps) : alloc.vec.CloneVec.clone glaze_proof.field.Fp.Insts.CoreCloneClone v = ok v := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := glaze_proof.field.Fp.Insts.CoreCloneClone.clone) (s := v.slice) fun _ _ => rfl)
  simp only [alloc.vec.CloneVec.clone, e, ← h, bind_tc_ok]
theorem zero_grid (m n : Usize) (v : Fps) (hv : v.val = .replicate n.val Fp.ZERO) :
    alloc.vec.from_elem (core.clone.CloneallocvecVec glaze_proof.field.Fp.Insts.CoreCloneClone) v m ⦃ r => Grid r.val m.val n.val 0 ⦄ :=
  spec_mono (alloc.vec.from_elem_spec _ v m (fps_clone v)) fun r h => ⟨by simp [h.1], fun i hi => by
    simp only [h.1, List.getElem_replicate, hv]; exact Fn.zero _⟩

end Refine.GlazeJoined
