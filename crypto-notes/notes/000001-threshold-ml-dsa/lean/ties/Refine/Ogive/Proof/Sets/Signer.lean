import Refine.Ogive.Proof.Bytes.Frame
import Refine.Ogive.Proof.Sets.Grid
import Refine.Ogive.Proof.Sets.Sets
/-! # Keys and shares of a signer -/
noncomputable section
namespace Refine.Ogive
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed
open Refine.Mldsa (Poly SignedPoly AllRed AllUnder read)
open AllLive.Tie (word fqs)
open Rime.Tie (Sized pair In In1 vz vq pz coef co1 Chal Is65 TrialsAre key dig array_index slice_index vec_index)
open AllLive (shift)
variable [X : ogive.Ext] {φ : Fns}

/-- What shares read of a signer, which Load holds before the key check. -/
structure Holds (x : signer.Signer) (s : Signer) : Prop where
  terms : IsTerms x.g.terms s.g.τ
  party : x.i.val = s.i ∧ s.i ∈ s.g.τ.parties
  held : nats x.held.val = s.g.τ.held s.i
  pieces : List.Forall₂ (IsVec 90) x.pieces.val ((s.g.τ.held s.i).map s.piece)
  second : ∀ U ∈ s.g.τ.held s.i, ∀ p, |(s.piece U).2 p| ≤ 17
theorem IsSigner.holds {x : signer.Signer} {s : Signer} (h : IsSigner x s) : Holds x s :=
  ⟨h.group.terms, h.party, h.held, h.pieces, h.second⟩
omit X in
theorem piece_at {T : Type} (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i ⦃ x => x = v.val[i.val] ⦄ := by
  step as ⟨x, hx⟩
  exact hx
variable {x : signer.Signer} {s : Signer}
@[step] theorem signer_key_spec (h : IsSigner x s) (l : U16) (hl : l.val ∈ s.g.τ.parties) :
    signer.Signer.key x l ⦃ k => bytes k.val = s.key l.val ⦄ := by
  have hl' := Terms.mem_parties.1 hl
  have len : x.keys.val.length = s.g.τ.N := by simpa [Terms.parties] using congrArg List.length h.keys
  unfold signer.Signer.key
  simp only [lift, bind_tc_ok]
  step as ⟨i, hi⟩
  have hi : i.val = l.val - 1 := by simpa using hi
  refine spec_mono (vec_index _ i (by omega)) fun k hk => ?_
  have := congrArg (·[i.val]?) h.keys
  simp only [List.getElem?_map, Terms.parties, List.getElem?_range' (show i.val < s.g.τ.N by omega),
    List.getElem?_eq_getElem (show i.val < x.keys.val.length by omega), Option.map_some, Option.some.injEq] at this
  rw [hk, getElem!_pos x.keys.val i.val (by omega), this]; congr 1; omega
theorem scaled_spec (h : Holds x s) (hf : s.g.τ.form ≠ .three) : signer.Signer.scaled x ⦃ r => IsVec 90 r s.scaled ⦄ := by
  have len := h.terms.fit.held_length h.party.2
  rw [if_neg hf] at len
  obtain ⟨U, hU⟩ := List.length_eq_one_iff.1 len
  have p := h.pieces
  have two := h.second U (by simp [hU])
  rw [hU, List.map_singleton] at p
  obtain ⟨v, hv, -, e⟩ : ∃ v, IsVec 90 v (s.piece U) ∧ True ∧ x.pieces.val = [v] := by
    generalize x.pieces.val = l at p
    cases p with
    | cons a b => cases b; exact ⟨_, a, trivial, rfl⟩
  unfold signer.Signer.scaled Signer.scaled
  refine spec_bind (piece_at _ _ (by simp [e])) fun u hu => ?_
  obtain rfl : u = v := by simp [hu, e]
  refine spec_mono (parts_scaled_spec u hv (by norm_num)) fun r hr => ?_
  rw [hU]
  refine isVec_of hr.1 hr.2.1 (fun p => (hv.coefs.1 p).2) fun p => ?_
  have := abs_le.1 (two p)
  show |4 * (s.piece U).2 p| ≤ _
  rw [abs_le]; push_cast; omega
omit X in
/-- The shares that a sum over the held pieces takes. -/
theorem triple_sum {s : Signer} (fit : s.g.τ.Fit) (hf : s.g.τ.form = .three) {S m : ℕ} (hS : s.g.τ.Serves S) (hi : has S s.i) (hm : has S m)
    (ne : m ≠ s.i) : ((s.g.τ.held s.i).map fun U => (if U = single m then 3 else if U &&& S = 0 then 1 else 0) • s.piece U).sum =
      s.triple S m ∧ ((s.g.τ.held s.i).map fun U => if U = single m then 3 else if U &&& S = 0 then 1 else 0).sum ≤ 5 := by
  have hN := fit.N
  have pm := hS.1.has hm
  have n : s.g.τ.parties.Nodup := List.nodup_range' 1
  have key {M : Type} [AddCommMonoid M] (f : ℕ → M) : (((s.g.τ.parties.filter (· ≠ s.i)).map single).map fun U =>
      (if U = single m then 3 else if U &&& S = 0 then 1 else 0) • f U).sum = 3 • f (single m) + ((s.outside S).map fun u => f (single u)).sum := by
    rw [List.map_map, ← List.sum_toFinset _ (n.filter _), Signer.outside, ← List.sum_toFinset _ (n.filter _), List.toFinset_filter,
      List.toFinset_filter, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_ite_eq_of_mem' s.g.τ.parties.toFinset m (fun _ => 3 • f (single m)) (List.mem_toFinset.2 (Terms.mem_parties.2 pm)),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    have pu := Terms.mem_parties.1 (List.mem_toFinset.1 hu)
    simp only [Function.comp, single_inj pu.1 pm.1, single_and (show 1 ≤ u ∧ u ≤ 16 by omega), decide_eq_true_eq]
    by_cases a : u = m
    · simp [a, ne, hm]
    · by_cases b : has S u
      · simp [a, b]
      · simp [a, b, show u ≠ s.i from fun e => b (e ▸ hi)]
  rw [fit.held_three hf]
  refine ⟨key s.piece, ?_⟩
  have := key (fun _ => (1 : ℕ))
  simp only [smul_eq_mul, mul_one, List.map_const', List.sum_replicate] at this
  rw [this]
  have l := List.length_eq_length_filter_add (l := s.g.τ.parties) (fun u => decide (has S u))
  have e : (s.g.τ.parties.filter (has S ·)).length = 3 := by
    have w := hS.2.1
    rw [Terms.width, if_pos hf] at w
    rw [← w]
    exact (List.perm_ext_iff_of_nodup (n.filter _) (members_nodup S)).2 (fun u => by
      simp only [List.mem_filter, decide_eq_true_eq, mem_members, Terms.mem_parties]
      exact ⟨fun k => k.2, fun k => ⟨hS.1.has k, k⟩⟩) |>.length_eq
  have o : (s.outside S).length = (s.g.τ.parties.filter fun u => !decide (has S u)).length := by simp [Signer.outside]
  have : s.g.τ.parties.length = s.g.τ.N := by simp [Terms.parties]
  have := hN.2.2.1 hf
  omega
theorem triple_spec (h : Holds x s) (hf : s.g.τ.form = .three) (S m : U16) (hS : s.g.τ.Serves S.val) (hi : has S.val s.i)
    (hm : has S.val m.val) (ne : m.val ≠ s.i) : signer.Signer.triple x S m ⦃ r => IsVec 450 r (s.triple S.val m.val) ⦄ := by
  have pm := hS.1.has hm
  have hN := h.terms.fit.N
  obtain ⟨sum, cap⟩ := triple_sum h.terms.fit hf hS hi hm ne
  obtain ⟨L, hL⟩ : ∃ L, L = s.g.τ.held s.i := ⟨_, rfl⟩
  have held := h.held
  have pieces := h.pieces
  rw [← hL] at sum cap held pieces
  have l1 : x.held.val.length = L.length := by rw [← held, nats_length]
  have l2 : x.pieces.val.length = L.length := by simpa using pieces.length_eq
  obtain ⟨wt, hw⟩ : ∃ wt : ℕ → ℕ, wt = fun U => if U = single m.val then 3 else if U &&& S.val = 0 then 1 else 0 := ⟨_, rfl⟩
  have sum : (L.map fun U => wt U • s.piece U).sum = s.triple S.val m.val := by rw [hw]; exact sum
  rw [← hw] at cap
  unfold signer.Signer.triple signer.Signer.triple_loop
  refine spec_bind vector_zero_spec fun z hz => ?_
  refine index_loop _ (fun k v => IsVec (((L.take k).map wt).sum * 90) v ((L.take k).map fun U => wt U • s.piece U).sum) _ _ _ _
    (by simp) (by simpa using hz) ?_ ?_
  · intro a it it' v ha e hv
    have ha : a.val < L.length := by simpa [l1] using ha
    have t (f : ℕ → ℕ) : ((L.take (a.val + 1)).map f).sum = ((L.take a.val).map f).sum + f L[a.val] := by
      rw [List.take_succ_eq_append_getElem ha, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have t' : ((L.take (a.val + 1)).map fun U => wt U • s.piece U).sum =
        ((L.take a.val).map fun U => wt U • s.piece U).sum + wt L[a.val] • s.piece L[a.val] := by
      rw [List.take_succ_eq_append_getElem ha, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have le : ((L.take (a.val + 1)).map wt).sum ≤ 5 :=
      (((List.take_sublist _ _).map wt).sum_le_sum (by simp)).trans cap
    have pv : IsVec 90 (x.pieces.val[a.val]'(by omega)) (s.piece L[a.val]) := by
      simpa using List.Forall₂.get pieces (i := a.val) (by omega) (by simpa using ha)
    have hv' : (x.held.val[a.val]!).val = L[a.val] := by
      simp only [← held, nats, List.getElem_map]; rw [getElem!_pos]
    rw [t, t', Nat.add_mul]
    rw [t] at le
    simp only [signer.Signer.triple_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, lift]
    refine spec_bind (vec_index _ a (by omega)) fun u hu => spec_bind (only_spec m (by omega)) fun o ho => ?_
    rw [← hu] at hv'
    split
    · rename_i c
      have w : wt L[a.val] = 3 := by rw [hw, ← hv', c, ho]; simp
      refine spec_bind (piece_at _ a (by omega)) fun p hp => spec_bind (add_times_spec 3#i32 p v (w := 3) rfl (hp ▸ pv) hv (by omega))
        fun r hr => (spec_ok _).2 ⟨_, rfl, by rwa [w]⟩
    · rename_i c
      have cne : L[a.val] ≠ single m.val := by rw [← hv', ← ho]; exact fun k => c (UScalar.eq_of_val_eq k)
      refine spec_bind (vec_index _ a (by omega)) fun u' hu' => ?_
      obtain rfl : u' = u := hu'.trans hu.symm
      split
      · rename_i d
        have w : wt L[a.val] = 1 := by
          have : L[a.val] &&& S.val = 0 := by rw [← hv', ← and_val, d]; rfl
          rw [hw]; simp [cne, this]
        refine spec_bind (piece_at _ a (by omega)) fun p hp => spec_bind (add_times_spec 1#i32 p v (w := 1) rfl (hp ▸ pv) hv (by omega))
          fun r hr => (spec_ok _).2 ⟨_, rfl, by rwa [w]⟩
      · rename_i d
        have w : wt L[a.val] = 0 := by
          have : L[a.val] &&& S.val ≠ 0 := by rw [← hv', ← and_val]; exact fun k => d (UScalar.eq_of_val_eq k)
          rw [hw]; simp [cne, this]
        exact (spec_ok _).2 ⟨_, rfl, by simpa [w] using hv⟩
  · intro it it' v e hv
    simp only [signer.Signer.triple_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    rw [List.take_of_length_le (by simp [l1]), sum] at hv
    exact (spec_ok _).2 ⟨_, rfl, hv.mono (by omega)⟩
theorem common_spec (hX : Computes φ) (h : IsSigner x s) (hf : s.g.τ.form = .three) (pid : Array U8 64#usize) (S : U16)
    (hi : has S.val s.i) : signer.Signer.common x pid S ⦃ r => bytes r.val = s.common φ (bytes pid.val) S.val ⦄ := by
  have fit := h.group.terms.fit
  have hN := fit.N
  obtain ⟨L, hL⟩ : ∃ L, L = s.g.τ.held s.i := ⟨_, rfl⟩
  have held := h.held
  obtain ⟨seeds, len⟩ := h.seeds
  have out : (L.filter (· &&& S.val = 0)).map s.seed = (s.outside S.val).map fun u => s.seed (single u) := by
    rw [hL, fit.held_three hf, List.filter_map, List.map_map, List.filter_filter, Signer.outside]
    refine congrArg _ (List.filter_congr fun u hu => ?_)
    have pu := Terms.mem_parties.1 hu
    simp only [Function.comp, single_and (show 1 ≤ u ∧ u ≤ 16 by omega)]
    by_cases b : has S.val u
    · simp [b]
    · simp [b, show u ≠ s.i from fun e => b (e ▸ hi)]
  have short : L.length ≤ 16 := by rw [hL, fit.held_length h.party.2, if_pos hf]; omega
  rw [← hL] at held seeds len
  have l1 : x.held.val.length = L.length := by rw [← held, nats_length]
  have cut (k : ℕ) (hk : k < L.length) : 32 * k + 32 ≤ x.seeds.val.length ∧ Fips204.part (bytes x.seeds.val) (32 * k) 32 = s.seed L[k] := by
    rw [← bytes_length, show bytes x.seeds.val = _ from seeds]
    clear * - len hk
    induction L generalizing k with
    | nil => simp at hk
    | cons U L ih =>
      have hU := len U (by simp)
      cases k with
      | zero => simp [Fips204.part, hU]
      | succ k =>
        obtain ⟨a, b⟩ := ih (fun V hV => len V (by simp [hV])) k (by simpa using hk)
        refine ⟨by rw [List.flatMap_cons, List.length_append]; omega, ?_⟩
        rw [List.flatMap_cons, Fips204.part, List.drop_append, List.drop_of_length_le (by omega), List.nil_append, hU,
          show 32 * (k + 1) - 32 = 32 * k by omega]
        exact b
  have := usize_big
  unfold signer.Signer.common signer.Signer.common_loop
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_lit hX _ "common") fun f hf' => spec_bind (part_spec hX hf' _) fun f hf' => ?_
  rw [h.group.terms.form, to_slice_val, List.nil_append] at hf'
  refine spec_bind (index_loop _ (fun k (y : alloc.vec.Vec U8 × frame.Framed) => y.1 = x.seeds ∧
    IsFrame y.2 (s.g.τ.form.head ++ "common") (bytes pid.val :: ((L.take k).filter (· &&& S.val = 0)).map s.seed))
    (fun y => IsFrame y (s.g.τ.form.head ++ "common") (bytes pid.val :: (s.outside S.val).map fun u => s.seed (single u))) _ _ _
    (by simp) ⟨rfl, hf'⟩ ?_ ?_) fun y hy => secret_spec hX hy _
  · rintro a it it' ⟨w, y⟩ ha e ⟨rfl, hy⟩
    have ha : a.val < L.length := by simpa [l1] using ha
    have hv' : (x.held.val[a.val]!).val = L[a.val] := by
      simp only [← held, nats, List.getElem_map]; rw [getElem!_pos]
    obtain ⟨c1, c2⟩ := cut a.val ha
    rw [List.take_succ_eq_append_getElem ha, List.filter_append]
    simp only [signer.Signer.common_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, lift]
    refine spec_bind (vec_index _ a (by omega)) fun u hu => ?_
    rw [← hu] at hv'
    split
    · rename_i d
      have : L[a.val] &&& S.val = 0 := by rw [← hv', ← and_val, d]; rfl
      step as ⟨i2, e2⟩
      step as ⟨i3, e3⟩
      step as ⟨i4, e4⟩
      step as ⟨t, et, _⟩
      refine spec_bind (part_spec hX hy t) fun g hg => (spec_ok _).2 ⟨_, rfl, rfl, ?_⟩
      rw [et, slice_part, bytes_part, e2, e4, e3, show 32 * a.val + 32 - 32 * a.val = 32 by omega, c2] at hg
      simpa [this] using hg
    · rename_i d
      have : L[a.val] &&& S.val ≠ 0 := by rw [← hv', ← and_val]; exact fun k => d (UScalar.eq_of_val_eq k)
      exact (spec_ok _).2 ⟨_, rfl, rfl, by simpa [this] using hy⟩
  · rintro it it' ⟨w, y⟩ e ⟨rfl, hy⟩
    simp only [signer.Signer.common_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    rw [List.take_of_length_le (by simp [l1]), out] at hy
    exact (spec_ok _).2 ⟨_, rfl, hy⟩
end Refine.Ogive
