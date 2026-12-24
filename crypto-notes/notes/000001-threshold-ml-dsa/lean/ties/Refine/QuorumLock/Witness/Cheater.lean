import Refine.QuorumLock.Witness.Run
/-! # The premises on tags and checks can be met beside cheaters and split votes -/
namespace Refine.QuorumLock
open Aeneas Aeneas.Std Aeneas.Std.WP Result Polynomial Finset Rust quorum_lock
open quorum_lock.vote (Vote)
open _root_.QuorumLock.Opening
open scoped Classical
variable {F : Type} [Field F] {U : F} {K T f : ℕ} {p : Params}

/-- Hashes whose tags and checks tell the values of G from all other values, and the string m from all other strings. -/
noncomputable def exact (p : Params) (m : List U8) (G : F → F → F) : Hashes F where
  digest _ m' := .repeat _ (if m' = m then 0#u8 else 1#u8)
  salt _ _ _ _ := .repeat _ 0#u8
  tag _ _ i j y := .replicate p.tag.val (if y = G j i then 0#u8 else 1#u8)
  check d _ i y := .repeat _ (if d.val[0]! = 0#u8 then if y = G 0 i then 0#u8 else 1#u8 else 2#u8)
  pad _ _ _ _ := .replicate p.payload.val 7#u8

theorem flag {c : Prop} [Decidable c] (h : (0#u8 : U8) = if c then 0#u8 else 1#u8) : c := by
  by_contra n
  rw [if_neg n] at h
  exact absurd h (by decide)

theorem exact_check (m m' : List U8) (G : F → F → F) (inst s i y) :
    ((exact p m G).check ((exact p m G).digest inst m') s i y).val[0]! =
      if m' = m then if y = G 0 i then 0#u8 else 1#u8 else 2#u8 := by
  simp only [exact, get_repeat _ (show 0 < (24#usize).val by decide), get_repeat _ (show 0 < (48#usize).val by decide)]
  split <;> simp

/-- The polynomials with the words c. -/
def dealtFrom (U : F) (K T f : ℕ) (c : alloc.vec.Vec Elem) : Coeffs F K T f :=
  fun k l e => elem U c.val[(k.val * T + l.val) * (f + 1) + e.val]!
/-- The multipliers with the words a. -/
def multsFrom (U : F) (K : ℕ) (a : Std.Array Elem 5#usize) : Fin K → F := fun k => elem U a.val[k.val]!

variable (hU : Root U) (hp : Sized p K T f)
include hU hp

/-- With these hashes, the locks of T parties open beside any strings. -/
theorem exact_opens [X : Ext] {Φ : Coeffs F K T f} {α : Fin K → F} {inst : Seed} {m : Slice U8} {x : Fin p.n.val → Slice U8}
    (hX : Plays U X p (exact p m.val (mixed Φ α))) (hα : Mults U X ((exact p m.val (mixed Φ α)).digest inst m.val) α)
    {sent : Slice (alloc.vec.Vec U8)} (hn : sent.val.length = p.n.val) {votes} (hl : Lists p votes sent.val)
    {L : Finset (Fin p.n.val)} (honest : ∀ i ∈ L, SentLock U Φ p inst m (x i) sent.val i) (hL : T ≤ L.card) (ht : 0 < p.tag.val) :
    (∀ i ∈ L, ∀ y, Passes (exact p m.val (mixed Φ α)) p ((exact p m.val (mixed Φ α)).digest inst m.val) votes i y →
      y = mixed Φ α 0 (pt i)) ∧ ∃ o, «open».open p inst m sent = ok (.Ok o) ∧ (∀ y, (poly U o.keys.val).eval y = mixed Φ α 0 y) ∧
      ∀ i ∈ L, (o.payloads.val[i.val]?.bind id).map (·.val) = some (x i).val := by
  obtain ⟨v, -, rfl, rfl⟩ := id hp
  have := v.most; have := v.f_lt
  have casts := fun i hi => (honest i hi).casts hU hX hl hα
  have checks : ∀ i ∈ L, ∀ y, Passes (exact p m.val (mixed Φ α)) p ((exact p m.val (mixed Φ α)).digest inst m.val) votes i y →
      y = mixed Φ α 0 (pt i) := by
    rintro i hi y ⟨w', e', h⟩
    obtain ⟨w, e, -, -, hw⟩ := casts i hi
    obtain rfl : w = w' := Option.some_inj.1 (e.symm.trans e')
    have := congrArg (·.val[0]!) (hw.check.symm.trans h)
    simp only [exact_check, if_true] at this
    exact flag ((if_pos rfl).symm.trans this)
  have rest : voters p votes \ Lᶜ = L := by
    rw [sdiff_compl, inf_eq_right]
    intro i hi
    obtain ⟨w, e, -⟩ := casts i hi
    simp [voters, e]
  have inj : Function.Injective fun i : Fin p.n.val => (pt i.val : F) := fun i j h => Fin.ext (hU.pt_inj (by omega) (by omega) h)
  obtain ⟨_, e, o, rfl, k1, -, k2⟩ := spec_imp_exists (quorum_opens F U _ K _ _ Φ α p inst m sent votes Lᶜ x hU hp hX hn hl hα
    (by simp [card_compl]; omega) (rest.symm ▸ hL) (rest.symm ▸ honest) (fun j hj ⟨z, hz⟩ => by
      let r := rowOf U p votes j - row (slice Φ α) (pt j.val)
      have ne : r ≠ 0 := fun h => hz (by rw [← row_eval, ← sub_eq_zero.1 h])
      have deg : r.natDegree ≤ p.f.val := (natDegree_sub_le _ _).trans (max_le (hl.degree hn j) (row_degree ..))
      refine (Nat.add_le_add_right ((card_le_card_of_injOn (t := r.roots.toFinset) (fun i => pt i.val) (fun i hi => ?_)
        inj.injOn).trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans deg))) _).trans (by omega)
      obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hi)
      obtain ⟨w', e', -, -, hw⟩ := casts i (rest ▸ h1)
      have := not_not.1 fun c => h2 ⟨w', e', (mem_filter.1 hj).2, c⟩
      rw [hw.tags j j.isLt] at this
      have : (rowOf U p votes j).eval (pt i.val) = mixed Φ α (pt j.val) (pt i.val) :=
        flag ((if_pos rfl).symm.trans ((List.replicate_right_inj ht.ne').1 this))
      rw [mem_coe, Multiset.mem_toFinset, mem_roots ne]
      simpa [r, row_eval, sub_eq_zero] using this)
    fun _ _ _ _ _ i hi h => checks i (rest ▸ hi) _ h)
  exact ⟨checks, o, e, k1, rest ▸ k2⟩

variable (c : alloc.vec.Vec Elem) (hc : AllReduced c.val ((K + 1) * T * (f + 1))) (a a' : Std.Array Elem 5#usize)
  (ha : ∀ k : Fin K, Reduced a.val[k.val]!) (ha' : ∀ k : Fin K, Reduced a'.val[k.val]!) (inst : Seed) (m : Slice U8)
  (x : Fin p.n.val → Slice U8) (hx : ∀ i, (x i).val.length = p.payload.val) (ht : 0 < p.tag.val)
include hc ha ha' hx

/-- Outside calls with the multipliers a for the string m and a' for all others, and the locks that they give. -/
theorem exact_calls :
    let H := exact p m.val (mixed (dealtFrom U K T f c) (multsFrom U K a))
    ∃ X : Ext, Plays U X p H ∧ (∀ m', Mults U X (H.digest inst m') (multsFrom U K (if m' = m.val then a else a'))) ∧
      ∀ m' (i : Fin p.n.val), ∃ b, ∀ l : List _, l[i.val]? = some b → SentLock U (dealtFrom U K T f c) p inst m' (x i) l i := by
  intro H
  obtain ⟨X, hX, h1, h2⟩ := exists_calls U hp.1 H (by simp [H, exact]) (by simp [H, exact]) c
    fun d => if d.val[0]! = 0#u8 then a else a'
  have hα : ∀ m', Mults U X (H.digest inst m') (multsFrom U K (if m' = m.val then a else a')) := fun m' => by
    rw [Mults, h2, spec_ok]
    simp only [H, exact, get_repeat _ (show 0 < (48#usize).val by decide)]
    by_cases h : m' = m.val
    · simpa [h, multsFrom] using ha
    · simpa [h, multsFrom] using ha'
  obtain ⟨shares, -, s1, s2⟩ := spec_imp_exists (deal_refines F U K T f p inst inst c hU hp (fun _ _ => h1 ..) hc)
  refine ⟨X, hX, hα, fun m' i => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := s2 _ _ (List.getElem?_eq_getElem (i.isLt.trans_eq s1.symm))
  obtain ⟨b, e⟩ := lock_ok m' (x i) (.repeat _ 1#u8) hU (a1.symm ▸ hX) a4 (a2.symm ▸ hα _) (a1.symm ▸ hx i) ⟨1#u8, by rw [Std.Array.repeat_val]; decide, by decide⟩
  exact ⟨b, fun l hl => ⟨_, _, b, a4, a1, a2, a3, e, hl⟩⟩

include ht
/-- The parties of L send votes for m, those of C among them being corrupt, and all others lock another string. The premise
of safety holds, with fewer than T honest voters for m if L has T parties and meets C, and Open gives a result. -/
theorem short_quorum (m' : Slice U8) (hm : m'.val ≠ m.val) (L C : Finset (Fin p.n.val)) (hL : T ≤ L.card) :
    let Φ := dealtFrom U K T f c
    let α := multsFrom U K a
    ∃ (X : Ext) (H : Hashes F) (sent : Slice (alloc.vec.Vec U8)) (votes : _), Plays U X p H ∧ Lists p votes sent.val ∧
      Mults U X (H.digest inst m.val) α ∧ (∀ i ∈ L, SentLock U Φ p inst m (x i) sent.val i) ∧
      (∀ i ∉ L, SentLock U Φ p inst m' (x i) sent.val i) ∧
      (∀ i ∉ C, ∀ y, Passes H p (H.digest inst m.val) votes i y → i ∈ L \ C ∧ y = mixed Φ α 0 (pt i)) ∧
      ∃ o, «open».open p inst m sent = ok (.Ok o) := by
  intro Φ α
  obtain ⟨X, hX, hα, locks⟩ := exact_calls hU hp c hc a a' ha ha' inst m x hx
  choose b hb using locks
  have := hp.1.most
  let sent : Slice (alloc.vec.Vec U8) := .from (List.ofFn fun i => b (if i ∈ L then m else m') i) (by simp; scalar_tac)
  obtain ⟨votes, hl⟩ := lists_exist p sent.val hp.1
  have honest : ∀ i ∈ L, SentLock U Φ p inst m (x i) sent.val i := fun i hi => hb m i _ (by simp [sent, hi])
  have other : ∀ i ∉ L, SentLock U Φ p inst m' (x i) sent.val i := fun i hi => hb m' i _ (by simp [sent, hi])
  have h0 := hα m.val
  rw [if_pos rfl] at h0
  obtain ⟨checks, o, e, -⟩ := exact_opens hU hp hX h0 (by simp [sent]) hl honest hL ht
  refine ⟨X, _, sent, votes, hX, hl, h0, honest, other, fun i hi y h => ?_, o, e⟩
  have : i ∈ L := by
    by_contra n
    obtain ⟨w, e, -, -, hw⟩ := (other i n).casts hU hX hl (hα _)
    obtain ⟨w', e', h⟩ := h
    obtain rfl : w = w' := Option.some_inj.1 (e.symm.trans e')
    have := congrArg (·.val[0]!) (hw.check.symm.trans h)
    simp only [exact_check, if_true, if_neg hm] at this
    split at this <;> exact absurd this (by decide)
  exact ⟨mem_sdiff.2 ⟨this, hi⟩, checks i this y h⟩

omit ha' in
/-- The lowest party sends a vote with a wrong row, and all others send their locks. The first test fails, and Open still
gives the true payloads. -/
theorem wrong_row (hf : 0 < f) :
    let Φ := dealtFrom U K T f c
    let α := multsFrom U K a
    ∃ (X : Ext) (H : Hashes F) (sent : Slice (alloc.vec.Vec U8)) (votes : _) (j : Fin p.n.val) (o : _), Plays U X p H ∧
      Lists p votes sent.val ∧ (∀ i ≠ j, SentLock U Φ p inst m (x i) sent.val i) ∧ (votes j).isSome ∧
      (∃ y, (rowOf U p votes j).eval y ≠ mixed Φ α (pt j) y) ∧ «open».open p inst m sent = ok (.Ok o) ∧ 2 ≤ o.tests.val ∧
      ∀ i ≠ j, (o.payloads.val[i.val]?.bind id).map (·.val) = some (x i).val := by
  intro Φ α
  obtain ⟨v, -, rfl, rfl⟩ := id hp
  have := v.most; have := v.f_lt; have := v.payload
  have : p.tag.val * p.n.val ≤ 32 * 200 := Nat.mul_le_mul v.tag v.most
  let j : Fin p.n.val := ⟨0, v.pos⟩
  let one : Elem := .from (1#u32 :: List.replicate 8 0#u32) (by simp)
  obtain ⟨u, hu, y, hy⟩ : ∃ u, Reduced u ∧ ∃ y, elem U u ≠ mixed Φ α (pt j.val) y := by
    by_cases h : mixed Φ α (pt j.val) 0 = 0
    · exact ⟨one, fun k hk => by interval_cases k <;> decide, 0, by simp [h, elem, one, sum_range_succ]⟩
    · exact ⟨_, zero_reduced, 0, by rw [elem_zero]; exact Ne.symm h⟩
  let w : Vote := ⟨.repeat _ 0#u8, .repeat _ 0#u8, .from (u :: List.replicate p.f.val field.ZERO) (by simp; scalar_tac),
    .from (List.replicate (p.tag.val * p.n.val) 0#u8) (by simp; scalar_tac), .from (List.replicate p.payload.val 0#u8) (by simp; scalar_tac)⟩
  obtain ⟨b', -, hb'⟩ := spec_imp_exists (vote_encode_spec v w ⟨by simp [w], by simp [w, hu, zero_reduced]⟩ (by simp [w]) (by simp [w]))
  obtain ⟨X, hX, hα, locks⟩ := exact_calls hU hp c hc a a ha ha inst m x hx
  replace hα := hα m.val
  rw [if_pos rfl] at hα
  choose b hb using locks m
  let sent : Slice (alloc.vec.Vec U8) := .from (List.ofFn fun i => if i = j then b' else b i) (by simp; scalar_tac)
  obtain ⟨votes, hl⟩ := lists_exist p sent.val v
  have honest : ∀ i ≠ j, SentLock U Φ p inst m (x i) sent.val i := fun i hi => hb i _ (by simp [sent, hi])
  have e0 : votes j = some w := (hl j b' (by simp [sent]) w).1 hb'
  have casts := fun i hi => (honest i hi).casts hU hX hl hα
  have all : voters p votes = univ := eq_univ_of_forall fun i => by
    by_cases h : i = j
    · simp [voters, h, e0]
    · obtain ⟨w, e, -⟩ := casts i h
      simp [voters, e]
  have flat : ∀ y, (rowOf U p votes j).eval y = elem U u := fun y => by
    simp only [rowOf, e0, Option.elim, eval_poly, w, alloc.vec.Vec.from_val, List.length_cons, sum_range_succ']
    rw [sum_eq_zero fun k hk => by
      have hk : k < p.f.val := by simpa using hk
      simp [List.getElem?_replicate, hk, elem_zero]]
    simp
  have true_row : ∀ i ≠ j, ∀ y, (rowOf U p votes i).eval y = mixed Φ α (pt i.val) y := fun i hi y => by
    obtain ⟨w, e, -, -, hw⟩ := casts i hi
    rw [rowOf, e]; exact hw.row y
  have inj : Function.Injective fun i : Fin p.n.val => (pt i.val : F) := fun i j h => Fin.ext (hU.pt_inj (by omega) (by omega) h)
  obtain ⟨-, o, e, k1, k2⟩ := exact_opens hU hp hX hα (L := univ.erase j) (by simp [sent]) hl
    (fun i hi => honest i (mem_erase.1 hi).1) (by simp; omega) ht
  refine ⟨X, _, sent, votes, j, o, hX, hl, honest, by simp [e0], ⟨y, flat y ▸ hy⟩, e, ?_, fun i hi => k2 i (by simp [hi])⟩
  have := open_refines F U _ p inst m sent votes hU v hX hl
  rw [e, spec_ok] at this
  obtain ⟨-, -, before, J, after, t1, -, -, t2, -, t3, -⟩ := this
  rcases before with _ | _
  swap
  · simp [t2]
  obtain rfl : lowest (p.n.val - p.f.val) (voters p votes) = J := (List.cons.inj t1).1
  exfalso
  generalize hJ : lowest (p.n.val - p.f.val) (voters p votes) = J at t3
  have card : J.card = p.n.val - p.f.val := by rw [← hJ, lowest_card, all]; simp
  have mem : j ∈ J := by
    rw [← hJ, lowest, mem_filter, all, filter_false_of_mem fun i _ (h : i < j) => Nat.not_lt_zero _ h]
    simp; omega
  have A := k1 y
  have B := congrArg (·.eval y) (_root_.QuorumLock.Opening.quorum_opens F _ _ (by omega) J _ (slice Φ α) card inj.injOn)
  simp only [t3, guess, interp, eval_finsetSum, eval_mul, eval_C, row_eval, keys_eval] at A B
  have := sub_eq_zero.2 (A.trans B.symm)
  rw [← sum_sub_distrib, sum_eq_single_of_mem j mem fun i _ hi => by rw [true_row i hi, sub_self], ← mul_sub, flat,
    mul_eq_zero, sub_eq_zero, or_iff_left hy, weight, Lagrange.basis, eval_prod, prod_eq_zero_iff] at this
  obtain ⟨i, hi, h⟩ := this
  have n1 : (pt j.val : F) - pt i.val ≠ 0 := sub_ne_zero.2 fun h => (mem_erase.1 hi).1 (inj h).symm
  have n2 : (pt i.val : F) ≠ 0 := hU.pt_ne (by omega)
  simp [Lagrange.basisDivisor, n1, n2] at h

end Refine.QuorumLock
