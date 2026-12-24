import Refine.QuorumLock.Main
/-! # The premises can be met, and an honest run opens -/
namespace Refine.QuorumLock
open Aeneas Aeneas.Std Aeneas.Std.WP Result Polynomial Finset Rust quorum_lock
open _root_.QuorumLock.Opening
open scoped Classical

/-! ## The field of the design -/

instance : Fact (Irreducible (X ^ 9 - C 10 : (ZMod 8380417)[X])) := ⟨irreducible⟩
abbrev Design := AdjoinRoot (X ^ 9 - C 10 : (ZMod 8380417)[X])
theorem monic : (X ^ 9 - C 10 : (ZMod 8380417)[X]).Monic := monic_X_pow_sub_C _ (by norm_num)

theorem design_root : Root (AdjoinRoot.root _ : Design) :=
  ⟨charP_of_injective_algebraMap (algebraMap (ZMod 8380417) Design).injective _, by
    have := AdjoinRoot.eval₂_root (X ^ 9 - C 10 : (ZMod 8380417)[X])
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at this
    exact this.trans (map_ofNat _ 10)⟩

/-- Each element of the field has its nine words. -/
theorem design_onto (y : Design) : ∃ a, Reduced a ∧ elem (AdjoinRoot.root _) a = y := by
  obtain ⟨g, hg, rfl⟩ := (AdjoinRoot.powerBasis' monic).exists_eq_aeval y
  rw [AdjoinRoot.powerBasis'_dim, natDegree_X_pow_sub_C] at hg
  have hv : ∀ k < 9, (Std.Array.from (n := 9#usize) (List.ofFn fun k : Fin 9 => (⟨BitVec.ofNat 32 (g.coeff k).val⟩ : U32))
      (by simp)).val[k]!.val = (g.coeff k).val := fun k hk => by
    rw [getElem!_pos _ k (by simpa using hk)]
    simp only [Std.Array.from_val, List.getElem_ofFn]
    exact u32_mk_val _ ((ZMod.val_lt _).trans (by norm_num))
  refine ⟨_, fun k hk => hv k hk ▸ ZMod.val_lt _, ?_⟩
  rw [aeval_eq_sum_range' hg, AdjoinRoot.powerBasis'_gen]
  refine sum_congr rfl fun k hk => ?_
  rw [hv k (mem_range.1 hk), Algebra.smul_def, ← map_natCast (algebraMap (ZMod 8380417) Design), ZMod.natCast_zmod_val]

theorem Root.pt_ne {F : Type} [Field F] {U : F} (hU : Root U) {i : ℕ} (hi : i < 200) : (pt i : F) ≠ 0 := fun h =>
  have := hU.char
  absurd ((CharP.cast_eq_zero_iff F 8380417 _).1 h) (by omega)

/-! ## An honest run -/

theorem lock_ok {F : Type} [Field F] {U : F} [X : Ext] {H : Hashes F} {K T f : ℕ} {Φ : Coeffs F K T f} {α : Fin K → F}
    {s : share.Share} (m x : Slice U8) (seed : Seed) (hU : Root U) (hX : Plays U X s.params H) (hs : Holds U s Φ)
    (hα : Mults U X (H.digest s.instance m.val) α) (hx : x.val.length = s.params.payload.val)
    (nz : ∃ y ∈ seed.val, y ≠ 0#u8) : ∃ b, s.lock m x seed = ok (.Ok b) := by
  obtain ⟨r, e, hr⟩ := spec_imp_exists (lock_dealt m x seed hU hX hs hα)
  cases r with
  | Err _ => exact (hr.2.elim (· hx) fun z => let ⟨y, m, ne⟩ := nz; ne (z y m)).elim
  | Ok b => exact ⟨b, e⟩

theorem Lists.degree {F : Type} [Field F] {U : F} {p : Params} {votes sent} (hl : Lists p votes sent) (hn : sent.length = p.n.val)
    (j : Fin p.n.val) : (rowOf U p votes j).natDegree ≤ p.f.val := by
  unfold rowOf
  cases e : votes j with
  | none => simp
  | some w => exact poly_degree ((hl j _ (List.getElem?_eq_getElem (j.isLt.trans_eq hn.symm)) w).2 e).1.1

theorem turns_card {n T ρ : ℕ} {R : Fin n → Fin n → Prop} : ∀ k (W : Finset (Fin n)), ∀ J ∈ turns R T ρ k W, J.card = T := by
  have leaf : ∀ W : Finset (Fin n), ∀ J ∈ finish R T W, J.card = T := fun W J h => by
    unfold finish at h; split at h
    · rw [List.mem_singleton.1 h, lowest_card]; omega
    · simp at h
  intro k
  induction k with
  | zero => exact leaf
  | succ k ih =>
    intro W J h
    unfold turns at h; split at h
    exacts [leaf _ _ h, (List.mem_append.1 h).elim (leaf _ _) (ih _ _)]

/-- The locks of all parties on one message open to their payloads. -/
theorem all_open {F : Type} [Field F] {U : F} [X : Ext] {H : Hashes F} {K T f : ℕ} {p : Params} {inst : Seed} {Φ : Coeffs F K T f}
    {α : Fin K → F} {m : Slice U8} {x : Fin p.n.val → Slice U8} (hU : Root U) (hp : Sized p K T f) (hX : Plays U X p H)
    (hα : Mults U X (H.digest inst m.val) α) {sent : Slice (alloc.vec.Vec U8)} (hn : sent.val.length = p.n.val)
    (honest : ∀ i : Fin p.n.val, SentLock U Φ p inst m (x i) sent.val i) : ∃ o, «open».open p inst m sent = ok (.Ok o) ∧
      ∀ i : Fin p.n.val, (o.payloads.val[i.val]?.bind id).map (·.val) = some (x i).val := by
  obtain ⟨votes, hl⟩ := lists_exist p sent.val hp.1
  choose v e _ _ l4 using fun i => (honest i).casts hU hX hl hα
  have := hp.1.most; have := hp.1.f_lt
  obtain ⟨-, -, hf, -⟩ := hp.bounds
  have all : voters p votes = univ := by simp [voters, e]
  have hT : p.n.val - p.f.val = T := by rw [hp.2.2.1]; exact hp.2.2.2
  have inj : Function.Injective fun i : Fin p.n.val => (pt i.val : F) := fun i j h => Fin.ext (hU.pt_inj (by omega) (by omega) h)
  have ev : ∀ j y, (rowOf U p votes j).eval y = mixed Φ α (pt j.val) y := fun j y => by rw [rowOf, e]; exact (l4 j).row y
  have rows : rowOf U p votes = fun j => row (slice Φ α) (pt j.val) := funext fun j =>
    eq_of_natDegree_lt_card_of_eval_eq _ _ inj (fun _ => by rw [row_eval, ev]) (by
      have := hl.degree (U := U) hn j
      have := row_degree Φ α (pt j.val)
      have := hp.2.2.1
      rw [Fintype.card_fin]; omega)
  obtain ⟨_, e', o, rfl, -, -, h⟩ := spec_imp_exists (quorum_opens F U H K T f Φ α p inst m sent votes ∅ x hU hp hX hn hl hα
    (by simp) (by simp [all]; omega) (fun i _ => honest i) (fun j _ ⟨y, hy⟩ => absurd (ev j y) hy)
    (fun b J a e _ i _ _ => by
      have hJ : J ∈ tested U H p (H.digest inst m.val) votes := by rw [e]; simp
      have : J.card = T := by
        rcases List.mem_cons.1 hJ with rfl | hJ
        · rw [lowest_card, all, hT]; simp; omega
        · exact hT ▸ turns_card _ _ J hJ
      rw [guess, rows, _root_.QuorumLock.Opening.quorum_opens F _ T (by omega) J _ _ this inj.injOn, keys_eval]))
  exact ⟨o, e', fun i => h i (by simp [all])⟩

/-- After the inner deal, all parties lock their payloads on one message under seeds that are not zero, and Open gives every payload. -/
theorem honest_run {F : Type} [Field F] (U : F) [X : Ext] (H : Hashes F) {K T f : ℕ} (p : Params) (inst seed : Seed)
    (c : alloc.vec.Vec Elem) (α : Fin K → F) (m : Slice U8) (x : Fin p.n.val → Slice U8) (seeds : Fin p.n.val → Seed)
    (hU : Root U) (hp : Sized p K T f) (hX : Plays U X p H)
    (hc : ∀ count : Usize, count.val = (K + 1) * T * (f + 1) → X.hash_coefficients seed inst count = ok c)
    (hc' : AllReduced c.val ((K + 1) * T * (f + 1))) (hα : Mults U X (H.digest inst m.val) α)
    (hx : ∀ i, (x i).val.length = p.payload.val) (live : ∀ i, ∃ y ∈ (seeds i).val, y ≠ 0#u8) :
    ∃ shares sent o, share.deal p inst seed = ok shares ∧
      (∀ i : Fin p.n.val, ∃ s b, shares.val[i.val]? = some s ∧ s.lock m (x i) (seeds i) = ok (.Ok b) ∧ sent.val[i.val]? = some b) ∧
      «open».open p inst m sent = ok (.Ok o) ∧
      ∀ i : Fin p.n.val, (o.payloads.val[i.val]?.bind id).map (·.val) = some (x i).val := by
  obtain ⟨shares, e, h1, h2⟩ := spec_imp_exists (deal_refines F U K T f p inst seed c hU hp hc hc')
  have locks : ∀ i : Fin p.n.val, ∃ b s, shares.val[i.val]? = some s ∧ s.lock m (x i) (seeds i) = ok (.Ok b) := fun i => by
    have hi := List.getElem?_eq_getElem (i.isLt.trans_eq h1.symm)
    obtain ⟨a1, a2, a3, a4⟩ := h2 _ _ hi
    obtain ⟨b, e⟩ := lock_ok m (x i) (seeds i) hU (a1.symm ▸ hX) a4 (a2.symm ▸ hα) (a1.symm ▸ hx i) (live i)
    exact ⟨b, _, hi, e⟩
  choose b s l1 l2 using locks
  have := hp.1.most
  let sent : Slice (alloc.vec.Vec U8) := .from (List.ofFn b) (by simp; scalar_tac)
  have hs : ∀ i : Fin p.n.val, sent.val[i.val]? = some (b i) := fun i => by simp [sent]
  obtain ⟨o, e', h⟩ := all_open hU hp hX hα (sent := sent) (by simp [sent]) fun i => by
    obtain ⟨a1, a2, a3, a4⟩ := h2 _ _ (l1 i)
    exact ⟨s i, seeds i, b i, a4, a1, a2, a3, l2 i, hs i⟩
  exact ⟨shares, sent, o, e, fun i => ⟨s i, b i, l1 i, l2 i, hs i⟩, e', h⟩

/-- The premises of the honest run on sizes and hashes hold at 100 parties, with the real hashes that do not sample and samplers that give zero. -/
theorem premises_hold : ∃ (X : Ext) (H : Hashes Design) (p : Params) (c : alloc.vec.Vec Elem), Sized p 5 67 33 ∧
    Plays (AdjoinRoot.root _) X p H ∧ (∀ s i n, X.hash_coefficients s i n = ok c) ∧ AllReduced c.val (6 * 67 * 34) ∧
    ∀ d, Mults (AdjoinRoot.root _ : Design) X d (0 : Fin 5 → Design) := by
  let p : Params := ⟨100#usize, 33#usize, 5#usize, 10#usize, 32#usize⟩
  have v : Valid p := ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  obtain ⟨H, h⟩ := real_plays Design _ p design_root v
  obtain ⟨c, -, hc, -⟩ := spec_imp_exists (alloc.vec.from_elem_spec _ field.ZERO 13668#usize clone_zero)
  refine ⟨{ real with hash_coefficients := fun _ _ _ => ok c, hash_multipliers := fun _ => ok (.repeat _ field.ZERO) }, H, p, c,
    ⟨v, rfl, rfl, rfl⟩, ⟨h.1, h.2, h.3, h.4, h.5⟩,
    fun _ _ _ => rfl, ⟨by rw [hc, List.length_replicate]; rfl, fun a ha => List.eq_of_mem_replicate (hc ▸ ha) ▸ zero_reduced⟩,
    fun d => (spec_ok _).2 fun k => ?_⟩
  rw [get_repeat _ (by simp)]
  exact ⟨zero_reduced, elem_zero⟩

end Refine.QuorumLock
