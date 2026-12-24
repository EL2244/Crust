import Refine.GlazeProof.Proof.HashSponge
/-! # Challenges drawn from a stream -/
noncomputable section
namespace Refine.Glaze.Argument
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_proof Finset Classical
open Common (Bytes)
open Fips204.Keccak (encodeString leftEncode)
open Mldsa (Took Gives cshakeHead)

theorem le_word (a : Std.Array U8 8#usize) (i : U64)
    (h : i.bv = BitVec.cast (by simp) (BitVec.fromLEBytes (List.map U8.bv a.val))) : i.val = number (bytes a.val) := by
  show i.bv.toNat = _
  rw [h, BitVec.toNat_cast, fromLE_toNat]
theorem sample_fp_runs {f j} (s : mldsa.keccak.Stream) (h : Gives s f j) :
    Runs (hash.sample_fp s) (sample f j) fun r q => Canon r.1 ∧ fp r.1 = q.1 ∧ Gives r.2 f q.2 := by
  unfold hash.sample_fp hash.sample_fp_loop sample
  have key := Runs.firstKept (fun s1 => hash.sample_fp_loop.body s1) 6
    (fun x => if number x % 2 ^ 44 < Moulin.P then some ((number x % 2 ^ 44 : ℕ) : F) else none) f (fun s j => Gives s f j)
    (fun y q => Gives y.1 f q.2 ∧ (y.2.val : F) = q.1) s j h ?_
  · rw [← Option.map_id' (x := firstKept _ _ _ _)]
    refine Runs.map key ?_
    rintro ⟨s1, v⟩ q - ⟨h1, h2⟩
    step as ⟨x, c, e⟩
    exact ⟨c, e.trans h2, h1⟩
  · intro s j hs
    unfold hash.sample_fp_loop.body
    step as ⟨s1, back, h1, h2, h3⟩
    step with Mldsa.squeeze_spec s s1 hs as ⟨t, y, e1, e2, e3⟩
    have n : s1.val.length = 6 := h2
    have bits : field.BITS.val = 44 := by simp [field.BITS]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨v, hv⟩
    step as ⟨b, hb⟩
    have vi : i.val = number (Mldsa.read f j 6) := by
      refine (le_word (back y) i hi).trans ?_
      rw [h3, setSlice_zero _ _ (by simp; omega), bytes_append, zeros_drop, number_zeros, e2, n]
    have v2 : i2.val = 2 ^ 44 - 1 := by rw [hi2, hi1, bits]; simp [U64.size, U64.numBits]
    have vv : v.val = number (Mldsa.read f j 6) % 2 ^ 44 := by rw [hv, Scalar.and_low v2, vi]
    rw [n] at e3
    have hP : v < field.P ↔ v.val < Moulin.P := by rw [P_eq, ← P_val]; rfl
    rw [← vv]
    by_cases c : v.val < Moulin.P
    · rw [if_pos (by simp [hb, hP, c]), if_pos c]; exact (spec_ok _).2 ⟨_, rfl, e3, rfl⟩
    · rw [if_neg (by simp [hb, hP, c]), if_neg c]; exact (spec_ok _).2 ⟨_, rfl, e3⟩
theorem sample_fps_runs {f j} (s : mldsa.keccak.Stream) (h : Gives s f j) (n : Usize) :
    Runs (hash.sample_fps s n) (many n.val (sample f) j) fun r q => Holds r.1.val q.1 ∧ Gives r.2 f q.2 := by
  unfold hash.sample_fps hash.sample_fps_loop
  refine Runs.draws_loop _ (sample f) (fun xs j (σ : mldsa.keccak.Stream × Fps) => Holds σ.2.val xs ∧ Gives σ.1 f j) _ n _ j
    ⟨Holds.nil, h⟩ ?_ ?_
  · rintro k it it' ⟨s, v⟩ xs j hk e hx ⟨h1, h2⟩
    simp only [hash.sample_fps_loop.body, e, bind_tc_ok]
    rw [← Option.map_id' (x := sample f j)]
    refine Runs.map (sample_fp_runs s h2) ?_
    rintro ⟨x, s1⟩ q - ⟨c, e1, g⟩
    have := h1.length
    dsimp only at *
    step as ⟨v1, hv1⟩
    exact ⟨_, rfl, hv1 ▸ h1.push c e1, g⟩
  · rintro it it' ⟨s, v⟩ xs j e hx ⟨h1, h2⟩
    simp only [hash.sample_fps_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, h2⟩
theorem Rows.push {v : List Fps} {x} (h : Rows v x) {a : Fps} {b} (h' : Holds a.val b) : Rows (v ++ [a]) (x ++ [b]) :=
  List.rel_append h (.cons h' .nil)
theorem sample_rows_runs {f} (s : mldsa.keccak.Stream) (h : Gives s f 0) (rows n : Usize) :
    Runs (hash.sample_rows s rows n) (matrix f rows.val n.val) fun r x => Rows r.1.val x := by
  unfold hash.sample_rows hash.sample_rows_loop matrix
  have key := Runs.draws_loop (fun x => hash.sample_rows_loop.body n x.1 x.2.1 x.2.2) (many n.val (sample f))
    (fun xs j (σ : mldsa.keccak.Stream × alloc.vec.Vec Fps) => Rows σ.2.val xs ∧ Gives σ.1 f j)
    (fun r q => Rows r.1.val q.1) rows (s, alloc.vec.Vec.with_capacity Fps rows) 0 ⟨.nil, h⟩ ?_ ?_
  · show Runs _ (Option.map _ (draws _ _ _)) _
    cases e : draws (many n.val (sample f)) rows.val 0 <;> rw [e] at key <;> exact key
  · rintro k it it' ⟨s, v⟩ xs j hk e hx ⟨h1, h2⟩
    simp only [hash.sample_rows_loop.body, e, bind_tc_ok]
    rw [← Option.map_id' (x := many n.val (sample f) j)]
    refine Runs.map (sample_fps_runs s h2 n) ?_
    rintro ⟨x, s1⟩ q - ⟨e1, g⟩
    have := h1.length_eq
    dsimp only at *
    step as ⟨v1, hv1⟩
    exact ⟨_, rfl, hv1 ▸ h1.push e1, g⟩
  · rintro it it' ⟨s, v⟩ xs j e hx ⟨h1, h2⟩
    simp only [hash.sample_rows_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1⟩

theorem draws_succ {α : Type} {draw : ℕ → Option (α × ℕ)} {n i : ℕ} {p} : draws draw (n + 1) i = some p ↔
    ∃ q r, draws draw n i = some q ∧ draw q.2 = some r ∧ p = (q.1 ++ [r.1], r.2) := by
  rw [draws]
  cases draws draw n i with
  | none => simp
  | some q =>
    cases e : draw q.2 with
    | none => simp [e]
    | some r =>
      simp only [Option.bind_eq_bind, Option.bind_some, e, Option.pure_def, Option.some.injEq]
      refine ⟨fun h => ⟨q, r, rfl, e, h.symm⟩, ?_⟩
      rintro ⟨_, r', rfl, e', rfl⟩
      rw [Option.some.inj (e.symm.trans e')]
/-- What holds of each draw holds of each value in the list. -/
theorem draws_all {α : Type} {draw : ℕ → Option (α × ℕ)} {Q : α → Prop} (h : ∀ j r, draw j = some r → Q r.1) {n i : ℕ} {p}
    (e : draws draw n i = some p) : ∀ x ∈ p.1, Q x := by
  induction n generalizing p with
  | zero => cases e; nofun
  | succ n ih =>
    obtain ⟨q, r, e1, e2, rfl⟩ := draws_succ.1 e
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact ih e1 x hx
    · rw [List.mem_singleton.1 hx]; exact h _ _ e2
theorem matrix_sized {f rows n x} (h : matrix f rows n = some x) : Sized x rows n := by
  obtain ⟨p, e, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨draws_length e, draws_all (Q := fun r => r.length = n) (fun _ _ e => draws_length e) e⟩
theorem draws_prefix {α : Type} {draw : ℕ → Option (α × ℕ)} {m n i : ℕ} (h : m ≤ n) {p} (e : draws draw n i = some p) :
    ∃ q, draws draw m i = some q := by
  induction h generalizing p with
  | refl => exact ⟨p, e⟩
  | step _ ih => obtain ⟨q, -, e1, -⟩ := draws_succ.1 e; exact ih e1

/-! ## The first distinct values -/
theorem fresh_push {α : Type} (keep : α → Prop) (l : List α) (x : α) :
    fresh keep (l ++ [x]) = if keep x ∧ x ∉ fresh keep l then fresh keep l ++ [x] else fresh keep l := by
  simp only [fresh, List.foldl_append, List.foldl_cons, List.foldl_nil]
  congr
theorem fresh_good {α : Type} (keep : α → Prop) (l : List α) : (fresh keep l).Nodup ∧ ∀ x ∈ fresh keep l, keep x ∧ x ∈ l := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨.nil, nofun⟩
  | append_singleton l x ih =>
    rw [fresh_push]
    split
    · rename_i c
      refine ⟨List.nodup_append.2 ⟨ih.1, List.nodup_singleton x, fun a ha b hb e => c.2 ?_⟩, fun y hy => ?_⟩
      · rw [← List.mem_singleton.1 hb, ← e]; exact ha
      · rcases List.mem_append.1 hy with hy | hy
        · exact ⟨(ih.2 y hy).1, List.mem_append_left _ (ih.2 y hy).2⟩
        · rw [List.mem_singleton.1 hy]; exact ⟨c.1, by simp⟩
    · exact ⟨ih.1, fun y hy => ⟨(ih.2 y hy).1, List.mem_append_left _ (ih.2 y hy).2⟩⟩
theorem distinct_good {α : Type} {draw : Reads α} {keep : α → Prop} {n : ℕ} {v} (h : distinct draw keep n = some v)
    {Q : α → Prop} (hq : ∀ j r, draw j = some r → Q r.1) : v.length = n ∧ v.Nodup ∧ ∀ x ∈ v, keep x ∧ Q x := by
  unfold distinct at h
  split at h
  · rename_i c
    obtain ⟨p, e, l⟩ := Nat.find_spec c
    rw [show many (Nat.find c) draw 0 = some p from e] at h
    cases h
    exact ⟨l, (fresh_good keep p.1).1, fun x hx => ⟨((fresh_good keep p.1).2 x hx).1,
      draws_all hq e x ((fresh_good keep p.1).2 x hx).2⟩⟩
  · cases h
/-- A loop whose body goes on or never returns does not return. -/
theorem loop_div' {σ γ : Type} (body : σ → Result (ControlFlow σ γ)) (I : σ → Prop)
    (h : ∀ x, I x → body x ⦃ r => ∃ x', r = .cont x' ∧ I x' ⦄div) (x : σ) (hx : I x) : loop body x = .div := by
  have : ∀ x, I x → dspec (loop body x) fun _ => False := by
    refine loop.fixpoint_induct body (fun g => ∀ x, I x → dspec (g x) fun _ => False) ?_ ?_
    · refine Lean.Order.admissible_pi_apply (fun x y => I x → dspec y fun _ => False) fun x c hc hy hi => ?_
      exact dspec_admissible _ c hc fun y m => hy y m hi
    · intro g ih x hx
      refine dspec_bind' (h x hx) ?_
      rintro _ ⟨x', rfl, hx'⟩
      exact ih x' hx'
  have d := this x hx
  generalize loop body x = m at d
  cases d with
  | ret a => exact a.elim
  | div => rfl
/-- A loop that draws until it holds n distinct values that are kept. -/
theorem runs_distinct {α σ γ : Type} (body : σ → Result (ControlFlow σ γ)) (draw : Reads α) (keep : α → Prop) (n : ℕ)
    (R : List α → ℕ → σ → Prop) (post : γ → List α → Prop) (s : σ) (h0 : R [] 0 s)
    (hs : ∀ s v j, R v j s → v.length < n → Runs (body s) (draw j) fun r q =>
      ∃ s', r = .cont s' ∧ R (if keep q.1 ∧ q.1 ∉ v then v ++ [q.1] else v) q.2 s')
    (hd : ∀ s v j, R v j s → v.length = n → body s ⦃ r => ∃ y, r = .done y ∧ post y v ⦄) :
    Runs (loop body s) (distinct draw keep n) post := by
  have grow : ∀ (l : List α) x, (fresh keep l).length < n → (fresh keep (l ++ [x])).length ≤ n := fun l x h => by
    rw [fresh_push]; split
    · simp; omega
    · omega
  unfold distinct
  split
  · rename_i c
    obtain ⟨P, eP, lP⟩ := Nat.find_spec c
    have eP : draws draw (Nat.find c) 0 = some P := eP
    rw [show many (Nat.find c) draw 0 = some P from eP]
    have key : ∀ d m p s, m + d = Nat.find c → draws draw m 0 = some p → R (fresh keep p.1) p.2 s → (fresh keep p.1).length ≤ n →
        loop body s ⦃ r => post r (fresh keep P.1) ⦄ := by
      intro d
      induction d with
      | zero =>
        rintro m p s rfl e hR -
        obtain rfl : p = P := Option.some.inj (e.symm.trans eP)
        rw [loop_turn]
        obtain ⟨_, e, y, rfl, hy⟩ := spec_imp_exists (hd s _ _ hR lP)
        simpa [e] using hy
      | succ d ih =>
        intro m p s hm e hR hl
        have lt : (fresh keep p.1).length < n := lt_of_le_of_ne hl fun q => Nat.find_min c (show m < _ by omega) ⟨p, e, q⟩
        obtain ⟨p', e'⟩ := draws_prefix (show m + 1 ≤ Nat.find c by omega) eP
        obtain ⟨q, r, e1, e2, rfl⟩ := draws_succ.1 e'
        obtain rfl : p = q := Option.some.inj (e.symm.trans e1)
        have := hs s _ _ hR lt
        rw [show draw p.2 = some r from e2] at this
        obtain ⟨_, e3, s', rfl, hs'⟩ := spec_imp_exists this
        rw [loop_turn, e3, bind_tc_ok]
        exact ih (m + 1) _ s' (by omega) e' (by rwa [fresh_push]) (grow _ _ lt)
    exact key _ 0 ([], 0) s (Nat.zero_add _) rfl h0 (Nat.zero_le _)
  · rename_i c
    refine loop_div' body (fun s => ∃ m p, draws draw m 0 = some p ∧ R (fresh keep p.1) p.2 s ∧ (fresh keep p.1).length ≤ n) ?_ s
      ⟨0, ([], 0), rfl, h0, Nat.zero_le _⟩
    rintro s ⟨m, p, e, hR, hl⟩
    have lt : (fresh keep p.1).length < n := lt_of_le_of_ne hl fun q => c ⟨m, p, e, q⟩
    refine dspec_mono' (hs s _ _ hR lt).dspec ?_
    rintro _ ⟨r, e2, s', rfl, hs'⟩
    exact ⟨s', rfl, m + 1, _, draws_succ.2 ⟨p, r, e, e2, rfl⟩, by rwa [fresh_push], grow _ _ lt⟩

theorem contains_spec {T : Type} [DecidableEq T] (inst : core.cmp.PartialEq T T) (h : ∀ x y, inst.eq x y = ok (decide (x = y)))
    (s : Slice T) (x : T) : core.slice.Slice.contains inst s x ⦃ b => b = true ↔ x ∈ s.val ⦄ := by
  rw [contains_eq inst h]; simp
theorem mem_holds {l : List field.Fp} {x : List F} (h : Holds l x) {w : field.Fp} (c : Canon w) : w ∈ l ↔ fp w ∈ x := by
  rw [← h.2, List.mem_map]
  exact ⟨fun m => ⟨w, m, rfl⟩, fun ⟨a, m, e⟩ => (fp_inj (h.1 a m) c).1 e ▸ m⟩
theorem draw_points_runs {f} (s : mldsa.keccak.Stream) (h : Gives s f 0) (n : Usize) (hn : n.val ≤ 64) :
    Runs (proof.draw_points s n) (distinct (sample f) (2 ^ 20 ≤ ·.val) n.val) fun r e => Holds r.1.val e := by
  unfold proof.draw_points proof.draw_points_loop
  refine runs_distinct _ _ _ _ (fun v j (σ : mldsa.keccak.Stream × Fps) => Holds σ.2.val v ∧ Gives σ.1 f j) _ _ ⟨Holds.nil, h⟩ ?_ ?_
  · rintro ⟨s, w⟩ v j ⟨h1, h2⟩ lt
    have l := h1.length
    dsimp only at *
    unfold proof.draw_points_loop.body
    rw [if_pos (by scalar_tac), ← Option.map_id' (x := sample f j)]
    refine Runs.map (sample_fp_runs s h2) ?_
    rintro ⟨x, s1⟩ q - ⟨c, e1, g⟩
    dsimp only at *
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    have v2 : i2.val = 2 ^ 20 := by rw [hi2]; simp [U64.size, U64.numBits]
    rw [e1] at hi1
    split
    · rename_i c1
      have c1 : 2 ^ 20 ≤ q.1.val := by rw [← hi1, ← v2]; exact c1
      step with contains_spec field.Fp.Insts.CoreCmpPartialEqFp (fun _ _ => rfl) w.deref x as ⟨b, hb⟩
      rw [deref_val] at hb
      split
      · rename_i c2
        have : q.1 ∈ v := e1 ▸ (mem_holds h1 c).1 (hb.1 c2)
        exact (spec_ok _).2 ⟨_, rfl, by rw [if_neg (fun a => a.2 this)]; exact h1, g⟩
      · rename_i c2
        have : q.1 ∉ v := fun m => c2 (hb.2 ((mem_holds h1 c).2 (e1 ▸ m)))
        step as ⟨v1, hv1⟩
        exact ⟨_, rfl, by rw [if_pos ⟨c1, this⟩, hv1]; exact h1.push c e1, g⟩
    · rename_i c1
      have c1 : ¬ 2 ^ 20 ≤ q.1.val := by rw [← hi1, ← v2]; exact c1
      exact (spec_ok _).2 ⟨_, rfl, by rw [if_neg (fun a => c1 a.1)]; exact h1, g⟩
  · rintro ⟨s, w⟩ v j ⟨h1, h2⟩ e
    have l := h1.length
    dsimp only at *
    unfold proof.draw_points_loop.body
    rw [if_neg (by scalar_tac)]
    exact (spec_ok _).2 ⟨_, rfl, h1⟩
theorem points_of {f L e} (h : distinct (sample f) (2 ^ 20 ≤ ·.val) L.points = some e) : Points L e := by
  obtain ⟨h1, h2, h3⟩ := distinct_good h (Q := fun _ => True) fun _ _ _ => trivial
  exact ⟨h1, h2, fun x hx => (h3 x hx).1⟩

theorem sample_index_spec {f j} (s : mldsa.keccak.Stream) (h : Gives s f j) (n : Usize) (hn : n.val = 2 ^ 13) :
    hash.sample_index s n ⦃ x t => x.val = number (Mldsa.read f j 4) % 2 ^ 13 ∧ Gives t f (j + 4) ⦄ := by
  unfold hash.sample_index
  step as ⟨s1, back, h1, h2⟩
  step with Mldsa.squeeze_spec s s1 h as ⟨t, y, e1, e2, e3⟩
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨v, hv⟩
  have n4 : s1.val.length = 4 := by rw [h1]; simp
  have b : (back y).val = y.val := by
    rw [h2]; simp only [Array.from_slice]
    rw [dif_pos (by rw [e1, n4]; rfl)]; simp
  have vi : i.val = number (Mldsa.read f j 4) := by
    show i.bv.toNat = _
    rw [hi, BitVec.toNat_cast, fromLE_toNat, b, e2, n4]
  have v1 : i1.val = i.val := by rw [hi1]; simp
  exact ⟨by rw [hv, Scalar.and_low (k := 13) (by rw [hi2, hn]), v1, vi], n4 ▸ e3⟩
theorem mem_nats {l : List Usize} {x : Usize} : x ∈ l ↔ x.val ∈ nats l := by
  rw [nats, List.mem_map]
  exact ⟨fun m => ⟨x, m, rfl⟩, fun ⟨a, m, e⟩ => UScalar.eq_of_val_eq e ▸ m⟩
theorem contains_usize' (s : Slice Usize) (x : Usize) :
    core.slice.Slice.contains core.cmp.PartialEqUsize s x ⦃ b => b = true ↔ x.val ∈ nats s.val ⦄ :=
  spec_mono (contains_spec _ (fun x y => by simp [core.cmp.impls.PartialEqUsize.eq]) s x) fun _ h => h.trans mem_nats
theorem sorted_spec (v : alloc.vec.Vec Usize) (n : Usize) (w : alloc.vec.Vec Usize) (hw : w.val = []) :
    proof.draw_positions_loop1 ⟨0#usize, n⟩ v w ⦃ r => nats r.val = (List.range n.val).filter (· ∈ nats v.val) ⦄ := by
  unfold proof.draw_positions_loop1
  refine index_loop _ (fun k (r : alloc.vec.Vec Usize) => nats r.val = (List.range k).filter (· ∈ nats v.val)) _ _ _ _ (by simp)
    (by simp [hw, nats]) ?_ ?_
  · intro i it it' r hi e hr
    have l : r.val.length ≤ i.val := by
      rw [← nats_length, hr]; exact (List.length_filter_le ..).trans (by simp)
    simp only [proof.draw_positions_loop1.body, e, bind_tc_ok]
    step with contains_usize' v.deref i as ⟨b, hb⟩
    rw [deref_val] at hb
    split
    · rename_i c
      step as ⟨r1, h1⟩
      refine ⟨r1, rfl, ?_⟩
      rw [h1, nats_append, hr, List.range_succ, List.filter_append, List.filter_cons_of_pos (by simpa using hb.1 c)]; rfl
    · rename_i c
      refine (spec_ok _).2 ⟨r, rfl, ?_⟩
      rw [hr, List.range_succ, List.filter_append, List.filter_cons_of_neg (by simpa using fun m => c (hb.2 m))]; simp
  · intro it it' r e hr
    simp only [proof.draw_positions_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨r, rfl, hr⟩
theorem draw_positions_runs {f} (s : mldsa.keccak.Stream) (h : Gives s f 0) (q : Usize) (hq : q.val ≤ 64) (k : U32) (hk : k.val = 13) :
    Runs (proof.draw_positions s q k) (distinct (position f) (fun _ => True) q.val) fun r d =>
      nats r.1.val = (List.range (2 ^ 13)).filter (· ∈ d) := by
  unfold proof.draw_positions proof.draw_positions_loop0
  have shift : (1#usize <<< k : Result Usize) ⦃ i => i.val = 2 ^ 13 ⦄ := by
    have := @usize_big
    step as ⟨i, hi⟩
    · rw [hk]; cases System.Platform.numBits_eq <;> simp [*]
    · rw [hi, hk]; cases System.Platform.numBits_eq <;> simp [Usize.size, Usize.numBits, *]
  have key := runs_distinct (fun x => proof.draw_positions_loop0.body q k x.1 x.2) (position f) (fun _ => True) q.val
    (fun v j (σ : mldsa.keccak.Stream × alloc.vec.Vec Usize) => nats σ.2.val = v ∧ Gives σ.1 f j)
    (fun r v => nats r.2.val = v) (s, alloc.vec.Vec.with_capacity Usize q) ⟨rfl, h⟩ ?_ ?_
  · rw [← Option.map_id' (x := distinct _ _ _)]
    refine Runs.map key ?_
    rintro ⟨s1, v⟩ d - rfl
    dsimp only
    step with shift as ⟨i, hi⟩
    step with sorted_spec v i (alloc.vec.Vec.with_capacity Usize q) rfl as ⟨r, hr⟩
    rw [hr, hi]
  · rintro ⟨s, w⟩ v j ⟨rfl, h2⟩ lt
    rw [nats_length] at lt
    dsimp only at *
    unfold proof.draw_positions_loop0.body
    rw [if_pos (by scalar_tac)]
    refine Runs.some ?_
    step with shift as ⟨i, hi⟩
    step with sample_index_spec s h2 i hi as ⟨x, t, hx, ht⟩
    step with contains_usize' w.deref x as ⟨b, hb⟩
    rw [deref_val, hx] at hb
    split
    · rename_i c
      exact (spec_ok _).2 ⟨_, rfl, by rw [if_neg (by simpa using hb.1 c)], ht⟩
    · rename_i c
      step as ⟨v1, hv1⟩
      exact ⟨_, rfl, by rw [if_pos (by simpa using fun m => c (hb.2 m)), hv1, nats_append, ← hx]; rfl, ht⟩
  · rintro ⟨s, w⟩ v j ⟨rfl, h2⟩ e
    rw [nats_length] at e
    dsimp only at *
    unfold proof.draw_positions_loop0.body
    rw [if_neg (by scalar_tac)]
    exact (spec_ok _).2 ⟨_, rfl, rfl⟩
theorem positions_of {f L d} (h : distinct (position f) (fun _ => True) L.queries = some d) :
    Positions L ((List.range (2 ^ 13)).filter (· ∈ d)) := by
  obtain ⟨h1, h2, h3⟩ := distinct_good h (Q := (· < 2 ^ 13)) fun _ _ e => by cases e; exact Nat.mod_lt _ (by norm_num)
  refine ⟨?_, List.pairwise_lt_range.filter _, fun p hp => List.mem_range.1 (List.mem_filter.1 hp).1⟩
  rw [← h1]
  refine List.Perm.length_eq ((List.perm_ext_iff_of_nodup (List.nodup_range.filter _) h2).2 fun a => ?_)
  rw [List.mem_filter, List.mem_range, decide_eq_true_iff]
  exact ⟨fun x => x.2, fun x => ⟨(h3 a x).2, x⟩⟩

end Refine.Glaze.Argument
