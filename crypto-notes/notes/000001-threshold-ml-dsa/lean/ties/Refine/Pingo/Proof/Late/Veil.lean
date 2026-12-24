import Refine.Pingo.Proof.Late.Lanes
import Refine.Pingo.Proof.Steps.Base
import Refine.Pingo.Proof.Squares.Words
/-! # The sum of a signer's veils -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Refine.Glaze (Runs firstKept draws retry)
namespace Late
open Refine.Pingo.Kg (Has k_eq)
open Refine.Pingo.Sto (cell aget sget vget bang_set)
open ControlFlow

theorem step_div {σ β : Type} (body : Sq.Steps × σ → Result (ControlFlow (Sq.Steps × σ) β)) (I : ℕ → σ → Prop) (b w : Usize) (s : σ) (hw : 0 < w.val)
    (h0 : I 0 s) (lt : ∀ k s, I k s → k < b.val)
    (hs : ∀ (i : Usize) it it' s, core.iter.adapters.step_by.IteratorStepBy.next Sq.range it = ok (some i, it') → I i.val s →
      body (it, s) = .div ∨ body (it, s) ⦃ r => ∃ s', r = cont (it', s') ∧ I (min (i.val + w.val) b.val) s' ⦄) : loop body (⟨⟨0#usize, b⟩, w⟩, s) = .div := by
  refine Glaze.loop_div' body (fun s => s.1.iter.end = b ∧ s.1.step_by = w ∧ I s.1.iter.start.val s.2) ?_ _ ⟨rfl, rfl, h0⟩
  rintro ⟨⟨⟨x, y⟩, z⟩, r⟩ ⟨h1, h2, h4⟩
  dsimp only at h1 h2 h4; subst h1 h2
  have c := lt _ _ h4
  obtain ⟨⟨o, ⟨x', y'⟩⟩, e, h1, h2, h5⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_some_spec ⟨x, y⟩ c)
  dsimp only at h1 h2 h5; subst h1 h5
  obtain ⟨t, e', t1, t2⟩ := spec_imp_exists (Sq.skip_spec (z.val - 1) x' y' (by omega))
  refine (hs x _ ⟨t, z⟩ r (by simp only [core.iter.adapters.step_by.IteratorStepBy.next, e, bind_tc_ok, e']) h4).imp_right fun h => spec_mono h ?_
  rintro _ ⟨s', rfl, h6⟩
  exact ⟨_, rfl, t1, rfl, by show I t.start.val s'; rwa [t2, show x'.val + (z.val - 1) = x.val + z.val by omega]⟩
theorem mapM_some {α β : Type} (h : α → Option β) (v : α → β) : ∀ l : List α, (∀ a ∈ l, h a = some (v a)) → l.mapM h = some (l.map v)
  | [], _ => rfl
  | a :: l, e => by simp [e a (by simp), mapM_some h v l fun b hb => e b (by simp [hb])]
theorem mapM_none {α β : Type} (h : α → Option β) : ∀ l : List α, (∃ a ∈ l, h a = none) → l.mapM h = none
  | a :: l, ⟨b, hb, e⟩ => by
    cases x : h a with
    | none => simp [x]
    | some y => simp [x, mapM_none h l ⟨b, (List.mem_cons.1 hb).resolve_left fun q => by simp [← q, e] at x, e⟩]

variable {Γ : Family} {key : key.Key} {K : Signer Γ} (hx : Laws) (hk : IsKey key K)
include hk in
theorem pair_of (p : Place Γ) (x : Usize) (h : x.val = p) : key.pairs.index_usize x ⦃ y => bytes y.val = K.pair p ⦄ ∧
    pingo.key.Key.pair key x ⦃ g => g.val = word {K.S K.j, K.S p} ⦄ := by
  have ps := get_of_map hk.pairs
  have ss := get_of_map hk.set.1
  have lt (p : Place Γ) : K.party p < 25 := (K.S p).2.trans_le (row_facts hk.row.1).2.2.2.2
  have set (p : Place Γ) (x : Usize) (h : x.val = p) : key.set.index_usize x ⦃ y => y.val = K.party p ⦄ := by
    have := ss.1; have := p.2
    step as ⟨y, hy⟩
    rw [hy, ← ss.2 p (by omega)]; simp [h]
  constructor
  · have := ps.1; have := p.2
    step as ⟨y, hy⟩
    rw [hy, ← ps.2 p (by omega)]; simp [h]
  unfold pingo.key.Key.pair
  have := lt K.j; have := lt p
  step with set K.j _ hk.set.2 as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  step with set p _ h as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  have s (k) (hk : k < 25) : 1 <<< k % U64.size = 2 ^ k := by
    rw [Nat.one_shiftLeft]; exact Nat.mod_eq_of_lt ((Nat.pow_lt_pow_right (by norm_num) (show k < 64 by omega)).trans_eq (by simp [U64.size, U64.numBits]))
  rw [UScalar.val_or, h1, h3, hi, h2, s _ ‹_›, s _ ‹_›, word]
  by_cases e : K.S K.j = K.S p
  · simp [Signer.party, e]
  · rw [Finset.sum_pair e]
    have ne : K.party K.j ≠ K.party p := fun h => e (Fin.ext h)
    have o {a b : ℕ} (l : b < a) : 2 ^ a ||| 2 ^ b = 2 ^ a + 2 ^ b := by
      simpa using (Nat.two_pow_add_eq_or_of_lt (Nat.pow_lt_pow_right (by norm_num) l) 1).symm
    rcases ne.lt_or_gt with l | l
    · rw [Nat.or_comm, Nat.add_comm]; exact o l
    · exact o l

variable {lab} (hl : Four.Labels lab "pingo/veil") (x : Slice U8) (lx : x.length ≤ 95)
include hx hk hl lx in
theorem toward_spec (a : Counts4) (p : ℕ → Place Γ) (h : ∀ l < 4, (a.val[l]!).val = p l) :
    nonce.late.toward key lab a x ⦃ r => Ahead r (fun l => K.ofPair "pingo/veil" (bytes x.val) (p l)) 0 ⦄ := by
  unfold nonce.late.toward
  simp only [alloc.vec.Vec.index_slice_index]
  step with aget a 0#usize (by simp) as ⟨i0, e0⟩
  step with (pair_of hk (p 0) i0 (e0 ▸ h 0 (by omega))).1 as ⟨s0, q0⟩
  step with aget a 1#usize (by simp) as ⟨i1, e1⟩
  step with (pair_of hk (p 1) i1 (e1 ▸ h 1 (by omega))).1 as ⟨s1, q1⟩
  step with aget a 2#usize (by simp) as ⟨i2, e2⟩
  step with (pair_of hk (p 2) i2 (e2 ▸ h 2 (by omega))).1 as ⟨s2, q2⟩
  step with aget a 3#usize (by simp) as ⟨i3, e3⟩
  step with (pair_of hk (p 3) i3 (e3 ▸ h 3 (by omega))).1 as ⟨s3, q3⟩
  step with aget a 0#usize (by simp) as ⟨j0, f0⟩
  step with (pair_of hk (p 0) j0 (f0 ▸ h 0 (by omega))).2 as ⟨g0, r0⟩
  step with aget a 1#usize (by simp) as ⟨j1, f1⟩
  step with (pair_of hk (p 1) j1 (f1 ▸ h 1 (by omega))).2 as ⟨g1, r1⟩
  step with aget a 2#usize (by simp) as ⟨j2, f2⟩
  step with (pair_of hk (p 2) j2 (f2 ▸ h 2 (by omega))).2 as ⟨g2, r2⟩
  step with aget a 3#usize (by simp) as ⟨j3, f3⟩
  step with (pair_of hk (p 3) j3 (f3 ▸ h 3 (by omega))).2 as ⟨g3, r3⟩
  refine spec_mono (four_new_spec hx hl (by decide) (by decide) _ _ x lx) fun r hr l h4 => ?_
  have := hr l h4
  interval_cases l <;> simpa [Signer.ofPair, q0, q1, q2, q3, r0, r1, r2, r3] using this

variable (o : alloc.vec.Vec Usize) (L : List (Place Γ)) (ho : nats o.val = L.map (·.val))
/-- The stream toward the signer number i of the list, and its signed values. -/
def flow (K : Signer Γ) (x : Bytes) (L : List (Place Γ)) (i : ℕ) : Flow := K.ofPair "pingo/veil" x (L.getD i K.j)
def term (K : Signer Γ) (x : Bytes) (L : List (Place Γ)) (c i : ℕ) : Fq := sgn (K.j < L.getD i K.j) * (((Run.below (flow K x L i)).getD [])[c]! : ℕ)
include hx hk hl lx ho in
theorem veil_turn (i : Usize) (hi : i.val < L.length) (it it') (e : core.iter.adapters.step_by.IteratorStepBy.next Sq.range it = ok (some i, it'))
    (out : zeroize.Zeroizing (alloc.vec.Vec Mldsa.Poly)) (g) (h : Has out.val.val 6 g) : let n := min (i.val + 4) L.length
    Runs (nonce.late.veil_loop1.body lab x o it key out) (if ∀ l, i.val ≤ l → l < n → (Run.below (flow K (bytes x.val) L l)).isSome then some () else none)
      fun r _ => ∃ out', r = cont (it', key, out') ∧ Has out'.val.val 6 fun c => g c + ∑ l ∈ Finset.Ico i.val n, term K (bytes x.val) L c l := by
  intro n
  have LA : stream.LANES.val = 4 := by simp [stream.LANES]
  have lo : o.val.length = L.length := by simpa [nats] using congrArg List.length ho
  have at' (m : ℕ) (hm : m < L.length) : (o.val[m]!).val = (L.getD m K.j).val := by
    have := List.getElem_of_eq ho (i := m) (by simpa [nats, lo] using hm)
    rw [getElem!_pos _ _ (by omega), List.getD_eq_getElem _ _ hm]; simpa [nats] using this
  simp only [nonce.late.veil_loop1.body, e, bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  refine Runs.step ?_; step as ⟨r, hr⟩
  refine Runs.step ?_; step as ⟨u, hu⟩
  have vu : i.val + u.val = n ∧ 0 < u.val ∧ u.val ≤ 4 := by simp only [n]; scalar_tac
  let p (l : ℕ) := L.getD (i.val + min l (u.val - 1)) K.j
  have fill : nonce.late.veil_loop1_loop0 ⟨0#usize, stream.LANES⟩ key o i u (Array.repeat 4#usize 0#usize) (Array.repeat 4#usize false) ⦃ k a s =>
      k = key ∧ ∀ l < 4, (a.val[l]!).val = p l ∧ s.val[l]! = decide (K.j < p l) ⦄ := by
    unfold nonce.late.veil_loop1_loop0
    refine index_loop _ (fun m (s : Counts4 × Std.Array Bool 4#usize) => ∀ l < m, (s.1.val[l]!).val = p l ∧ s.2.val[l]! = decide (K.j < p l))
      _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro l it it' ⟨a, s⟩ h4 e q
      simp only [nonce.late.veil_loop1_loop0.body, e, bind_tc_ok]
      step as ⟨y1, e1⟩
      step as ⟨y2, e2⟩
      step as ⟨y3, e3⟩
      have v3 : y3.val = i.val + min l.val (u.val - 1) := by scalar_tac
      step with Sto.uget o y3 (by omega) as ⟨y, ey⟩
      have vy : y.val = p l.val := by rw [ey, at' _ (by omega), v3]
      step as ⟨a', ea⟩
      have la : l.val < a.val.length := by simp; omega
      have ls : l.val < s.val.length := by simp; omega
      step with aget a' l (by simp; omega) as ⟨z, ez⟩
      rw [ea, Std.Array.set_val_eq, bang_set _ _ _ _ la, if_pos rfl] at ez
      step as ⟨s', es⟩
      refine ⟨_, rfl, fun m hm => ?_⟩
      simp only [ea, es, Std.Array.set_val_eq, bang_set _ _ _ _ la, bang_set _ _ _ _ ls]
      split
      · subst m; exact ⟨vy, decide_eq_decide.2 (by rw [ez, Fin.lt_def, ← vy, ← hk.set.2]; scalar_tac)⟩
      · exact q m (by omega)
    · rintro it it' ⟨a, s⟩ e q
      simp only [nonce.late.veil_loop1_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, fun l hl => q l (by omega)⟩
  refine Runs.step (spec_mono fill ?_)
  rintro ⟨k, a, s⟩ ⟨ek, q⟩
  obtain rfl : key = k := Eq.symm ek
  have q : ∀ l < 4, (a.val[l]!).val = p l ∧ s.val[l]! = decide (K.j < p l) := q
  simp only [uncurry_apply_pair]
  refine Runs.step ?_; step with toward_spec hx hk hl x lx a p fun l hl => (q l hl).1 as ⟨four, h4⟩
  refine Runs.step ?_; step as ⟨up, u1, u2⟩
  have lu : up.length = u.val := by simpa using u2
  have same (l) (hl : l < up.length) : p l = L.getD (i.val + l) K.j := by simp only [p]; congr 2; omega
  split_ifs with all
  · refine Runs.some ?_
    step with add_spec hx h4 up (by omega) (by omega) out.val.slice h (fun l => (Run.below (flow K (bytes x.val) L (i.val + l))).getD []) fun l hl => by
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (all (i.val + l) (by omega) (by omega))
      rw [hv]; exact (congrArg (fun p => Run.below (K.ofPair "pingo/veil" (bytes x.val) p)) (same l hl)).trans hv as ⟨r, hr⟩
    refine ⟨_, rfl, hr.congr fun c _ => congrArg _ ?_⟩
    rw [Finset.sum_Ico_eq_sum_range, lu, show n - i.val = u.val by omega]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl := Finset.mem_range.1 hl
    rw [term, ← same l (by omega), ← (q l (by omega)).2, u1]
    congr 2
    simp [List.slice, hl]
  · push Not at all
    obtain ⟨l, l1, l2, l3⟩ := all
    show _ = _
    rw [add_div hx h4 up (by omega) (by omega) out.val.slice h (l - i.val) (by omega) (by
      refine (congrArg (fun p => Run.below (K.ofPair "pingo/veil" (bytes x.val) p)) (same _ (by omega))).trans ?_
      rw [show i.val + (l - i.val) = l by omega]; simpa [flow] using l3)]
    simp

include hx hk in
theorem veil_runs (a : Slice Usize) (actives : List (Place Γ)) (x : Slice U8) (ha : nats a.val = actives.map (·.val)) (lx : x.length ≤ 95) :
    Runs (nonce.late.label >>= fun l => nonce.late.veil key l a x) (veilOf K actives (bytes x.val)) fun r y =>
      r.val.length = 6 ∧ Mldsa.AllRed r.val.val 6 ∧ six r.val.val = y := by
  have LA : stream.LANES.val = 4 := by simp [stream.LANES]
  have la : a.val.length = actives.length := by simpa [nats] using congrArg List.length ha
  unfold nonce.late.label nonce.late.veil
  refine Runs.step ?_; step with Four.new_spec (show Named (Rust.toStr "pingo/veil") "pingo/veil" from
    ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩) as ⟨lab, hl⟩
  simp only [k_eq, bind_tc_ok, zeroize.Zeroizing.new]
  refine Runs.step ?_; step with alloc.vec.from_elem_spec _ _ 6#usize (Glaze.Steer.clone_array core.clone.CloneU32 (fun _ => rfl) _) as ⟨z, hz, lz⟩
  have zero : Has z.val 6 fun _ => 0 := ⟨lz, fun c hc => by
    rw [cell, hz, getElem!_pos (List.replicate _ _) _ (by simp; omega), List.getElem_replicate, Std.Array.repeat_val,
      getElem!_pos (List.replicate _ _) _ (by rw [List.length_replicate]; exact Nat.mod_lt _ (by decide)), List.getElem_replicate]; exact ⟨by decide, rfl⟩⟩
  have pick : nonce.late.veil_loop0 ⟨0#usize, a.len⟩ key a (alloc.vec.Vec.with_capacity Usize a.len) ⦃ k o =>
      k = key ∧ nats o.val = (actives.filter (· ≠ K.j)).map (·.val) ⦄ := by
    unfold nonce.late.veil_loop0
    refine index_loop _ (fun m (o : alloc.vec.Vec Usize) => o.val.length ≤ m ∧ nats o.val = ((actives.take m).filter (· ≠ K.j)).map (·.val))
      _ _ _ _ (by simp) (by simp [alloc.vec.Vec.with_capacity, nats]) ?_ ?_
    · rintro i it it' o hi e ⟨q1, q2⟩
      have hi : i.val < actives.length := by simpa [la] using hi
      simp only [nonce.late.veil_loop0.body, e, bind_tc_ok]
      have v : (a.val[i.val]'(by omega)).val = actives[i.val].val := by simpa [nats] using List.getElem_of_eq ha (i := i.val) (by simpa [nats, la] using hi)
      step as ⟨y, ey⟩
      rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.filter_append, List.map_append, ← q2]
      have ne : y ≠ key.place ↔ actives[i.val] ≠ K.j := by rw [ne_eq, ne_eq, UScalar.eq_equiv, ey, v, hk.set.2, Fin.val_inj]
      split
      · step as ⟨y', ey'⟩
        have := a.property
        step as ⟨o', eo⟩
        exact ⟨_, rfl, by simp [eo, q1], by simp [eo, nats, ne.1 (by simpa using ‹(y != _) = true›), ey', v]⟩
      · exact (spec_ok _).2 ⟨_, rfl, by omega, by simp [show actives[i.val] = K.j from not_not.1 (mt ne.2 (by simpa using ‹¬ (y != _) = true›))]⟩
    · rintro it it' o e q
      simp only [nonce.late.veil_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, by rw [q.2, List.take_of_length_le (by simp [la])]⟩
  refine Runs.step (spec_mono pick ?_)
  rintro ⟨k, o⟩ ⟨ek, ho⟩
  obtain rfl : key = k := Eq.symm ek
  have ho : nats o.val = (actives.filter (· ≠ K.j)).map (·.val) := ho
  unfold veilOf
  generalize actives.filter (· ≠ K.j) = L at ho ⊢
  have lo : o.len.val = L.length := by simpa [nats] using congrArg List.length ho
  simp only [uncurry_apply_pair, core.iter.traits.iterator.Iterator.step_by.trait_default, core.iter.traits.iterator.Iterator.step_by.default]
  rw [if_neg (by simp [stream.LANES]), bind_tc_ok]
  unfold nonce.late.veil_loop1
  by_cases all : ∀ l < L.length, (Run.below (flow K (bytes x.val) L l)).isSome
  · rw [mapM_some _ (fun p (c : Fin (6 * 256)) => sgn (K.j < p) * (((Run.below (K.ofPair "pingo/veil" (bytes x.val) p)).getD [])[c.val]! : ℕ)) L fun p hp => by
      obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hp
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (all l hl)
      rw [flow, List.getD_eq_getElem _ _ hl] at hv
      simp [hv, sgn]]
    refine Runs.some (Sq.step_loop _ (fun k (s : pingo.key.Key × zeroize.Zeroizing (alloc.vec.Vec Mldsa.Poly)) => s.1 = key ∧
      Has s.2.val.val 6 fun c => ∑ l ∈ Finset.range k, term K (bytes x.val) L c l) _ 0#usize o.len stream.LANES _ (by omega) (by simp) ⟨rfl, by simpa using zero⟩ ?_ ?_)
    · rintro i it it' ⟨k, out⟩ hi e ⟨ek, q⟩
      obtain rfl : key = k := Eq.symm ek
      have := veil_turn hx hk hl x lx o L ho i (by omega) it it' e out _ q
      dsimp only at this
      rw [if_pos fun l _ h => all l (by omega)] at this
      refine spec_mono this ?_
      rintro _ ⟨out', rfl, q'⟩
      exact ⟨_, rfl, rfl, q'.congr fun c _ => by rw [LA, lo, Finset.sum_range_add_sum_Ico _ (by omega)]⟩
    · rintro it it' ⟨k, out⟩ e ⟨-, q⟩
      simp only [nonce.late.veil_loop1.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, q.1, ⟨q.1.ge, fun j hj => q.red hj⟩, funext fun c => ((q.2 c.val (by omega)).2).trans ?_⟩
      dsimp only
      rw [lo, Finset.sum_range, ← Fin.sum_univ_fun_getElem, Finset.sum_apply]
      exact Finset.sum_congr rfl fun l _ => by rw [term, flow, List.getD_eq_getElem _ _ l.2]
  · push Not at all
    obtain ⟨bad, b1, b2⟩ := all
    rw [mapM_none _ L ⟨L[bad], List.getElem_mem b1, by rw [flow, List.getD_eq_getElem _ _ b1] at b2; simpa using b2⟩]
    refine step_div _ (fun k (s : pingo.key.Key × zeroize.Zeroizing (alloc.vec.Vec Mldsa.Poly)) => s.1 = key ∧ k ≤ bad ∧ ∃ g, Has s.2.val.val 6 g) o.len stream.LANES _ (by omega)
      ⟨rfl, by omega, _, zero⟩ (fun k s h => by omega) ?_
    rintro i it it' ⟨k, out⟩ e ⟨ek, le, g, q⟩
    obtain rfl : key = k := Eq.symm ek
    have := veil_turn hx hk hl x lx o L ho i (by omega) it it' e out _ q
    dsimp only at this
    split_ifs at this with c
    · refine .inr (spec_mono this ?_)
      rintro _ ⟨out', rfl, q'⟩
      exact ⟨_, rfl, rfl, by rw [LA, lo]; exact not_lt.1 fun h => b2 (c bad le h), _, q'⟩
    · exact .inl this

theorem cancels : Cancels := by
  intro Γ K actives x v nd hK hv
  let w (p q : Place Γ) (c : Fin (6 * 256)) : Fq := if q ≠ p then sgn (p < q) * (((Run.below ((K p).ofPair "pingo/veil" x q)).getD [])[c.val]! : ℕ) else 0
  have one (p) (hp : p ∈ actives) : v p = ∑ q ∈ actives.toFinset, w p q := by
    have e := hv p hp
    unfold veilOf at e
    rw [(hK p p).1, mapM_some _ (w p) _ fun q hq => ?_] at e
    · rw [← Option.some.inj e, ← List.sum_toFinset _ (nd.filter _), List.toFinset_filter, Finset.sum_filter]
      exact Finset.sum_congr rfl fun q _ => by split <;> [rfl; exact funext fun c => (if_neg (by simpa using ‹¬ decide (q ≠ p) = true›)).symm]
    · cases b : Run.below ((K p).ofPair "pingo/veil" x q) with
      | none => rw [mapM_none _ _ ⟨q, hq, by rw [b]; rfl⟩] at e; cases e
      | some y => exact congrArg some (funext fun c => by
          simp only [w, b, sgn, if_pos (of_decide_eq_true (List.mem_filter.1 hq).2), decide_eq_true_eq, Option.getD_some]
          split <;> push_cast <;> rfl)
  have anti (p q) : w p q + w q p = 0 := funext fun c => by
    have : (K q).ofPair "pingo/veil" x p = (K p).ofPair "pingo/veil" x q := by
      rw [Signer.ofPair, Signer.ofPair, (hK p q).1, (hK q p).1, (hK p q).2.1, (hK p q).2.2, Finset.pair_comm]
    simp only [w, this, Pi.add_apply, Pi.zero_apply]
    generalize (((Run.below ((K p).ofPair "pingo/veil" x q)).getD [])[c.val]! : ℕ) = n
    rcases lt_trichotomy p q with l | rfl | l
    · simp [sgn, l, l.ne, l.ne', l.not_gt]
    · simp
    · simp [sgn, l, l.ne, l.ne', l.not_gt]
  rw [List.map_congr_left one, ← List.sum_toFinset _ nd, ← Finset.sum_product']
  exact Finset.sum_involution (fun a _ => a.swap) (fun a _ => anti _ _) (fun a _ h e => h (funext fun c => if_neg (not_not.2 (congrArg Prod.fst e))))
    (fun a h => by simpa [and_comm] using h) fun _ _ => rfl

end Late
end Refine.Pingo
