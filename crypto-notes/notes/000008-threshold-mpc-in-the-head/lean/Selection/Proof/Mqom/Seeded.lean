import Selection.Proof.Ratio.Kinds
import Selection.Proof.Mqom.Bound
import Selection.Spec.Mqom.Seeded
/-! Sessions with roots from one seed. -/
namespace Selection.Mqom
open Faest Faest.Enum
open Faest.Prog hiding pure bind
open Ratio (Meets pr_eq mass_eq)
variable {P : Params}

def seedCall (δ : K) (s : Session P) (ϱ : K) (e : Fin P.tau) : Selection.Call 128 128 :=
  ⟨(nodeKey P s.salt e P.ell).val, ϱ.val, ((roots δ s)[e] + psi ϱ).val⟩

def seedCalls (δ : K) (s : Session P) (ϱ : K) : Log := (List.finRange P.tau).map (seedCall δ s ϱ)

abbrev both (P : Params) : Transcripts (scheme P) 128 128 :=
  { transcripts P with
    Further := Blocks P × K
    further _ := do pure (← vec block P.tau, ← block)
    hidden _ w v β := hid w[0] v β.1 ++ seedCalls w[0] v.1 β.2
    roots pk w v β := (transcripts P).roots pk w v β.1 }

abbrev plain (P : Params) : (both P).Variant where
  Coins := Indices P × K × Blocks P × K
  coins ch := do
    let i ← indices ch
    let salt ← block
    let r ← vec block P.tau
    pure (i, salt, r, ← block)
  real pk w ch r := triple ch (preFrom pk w r.2.1 r.2.2.1)
  hidden _ w v β := hid w[0] v β.1
  roots _ w v β := (v.1.i, v.1.salt, roots w[0] v.1, β.2)

abbrev seeded (P : Params) : (both P).Variant where
  Coins := Indices P × K × K
  coins ch := do
    let i ← indices ch
    let seed ← block
    pure (i, seed, ← block)
  real pk w ch r := triple ch do preFrom pk w r.2.2 (← tabulate P.tau fun e => dm (nodeKey P r.2.2 e P.ell) r.2.1)
  hidden := (both P).hidden
  roots _ _ v β := (v.1.i, β.2, v.1.salt)

theorem expect_further' (v g) : ((both P).further v).expect g = avg (α := Blocks P × K) g := by
  rw [expect_eq_ex]; simp only [ex_bind, ex_vec ex_block, ex_block, ex_pure, avg_prod g]

theorem mass_further' (v β) : mass ((both P).further v) β = 1 / card (Blocks P × K) := by
  rw [mass_eq, expect_further']; exact avg_ind_eq (α := Blocks P × K) β

theorem fit_plain (H : Hashes P) : ((both P).vary (plain P) pre).Fit (cipherIn H) sim := by
  intro E pk w ch _ hm
  let f : Fns P := (cipherIn H).fns E
  have hc (g) : ((plain P).coins ch).expect g = avg fun j => avg fun d : K × Blocks P × K => g (pick ch j, d) := by
    rw [expect_eq_ex]
    simp only [ex_bind, ex_indices, ex_block, ex_vec ex_block, ex_pure, avg_prod (α := K), avg_prod (α := Blocks P)]
  refine ⟨fun g => ?_, idealLaw (keyPair_of_mass hm) ch, fun v β h g => ?_, fun v β v' β' h h' e => ?_,
    fun (v : Seen P) (β : Blocks P × K) _ => ?_⟩
  · show ex f ((scheme P).realTriple pk w ch) g = ex f (coinsOnly ((plain P).coins ch) >>= (plain P).real pk w ch) g
    rw [ex_bind, ex_coins, hc]
    simp only [Scheme.realTriple, pre, triple, ex_bind, ex_block, ex_vec ex_block, avg_const, avg_prod (α := K),
      avg_prod (α := Blocks P)]
  · exact triple_congr (det_preFrom ..) (det_preWith ..) (preFrom_hidden pk (holds_of H h.2.2)) g
  · have e : (plain P).roots pk w v β = (plain P).roots pk w v' β' := e
    simp only [Prod.mk.injEq] at e
    have := seen_unique (holds_of H h.2.2) (holds_of H h'.2.2) e.1 e.2.1 e.2.2.1
    exact Prod.ext this.1 (Prod.ext this.2 e.2.2.2)
  · have h5 : (1 / card (Draw P) : Rat) * (1 / card (Blocks P × K)) * 2 ^ (128 * (P.tau * (P.ell + 4))) =
        1 / card (K × Blocks P × K) := by
      simp only [card_prod, card_vector, card_gf]
      cases P <;> decide +kernel
    show mass ((transcripts P).seen ch) v * mass ((both P).further v) β * 2 ^ (128 * (hid w[0] v β.1).length) ≤
      mass ((plain P).coins ch) (v.1.i, _)
    rw [mass_seen, mass_further', hid, List.length_map, length_slots, mass_coins hc, ← h5]
    grind

theorem roots_of_holds {f : Fns P} {δ s ϱ} (h : Holds f (seedCalls δ s ϱ)) :
    ev f (tabulate P.tau fun e => dm (nodeKey P s.salt e P.ell) ϱ) = roots δ s := by
  ext e he : 1
  have : cipher f (nodeKey P s.salt e P.ell) ϱ = (roots δ s)[e] + psi ϱ :=
    h _ (List.mem_map_of_mem (List.mem_finRange ⟨e, he⟩))
  simp only [ev_tabulate, Vector.getElem_ofFn, ev_dm, this]; grind

theorem fit_seeded (H : Hashes P) : ((both P).vary (seeded P) preSeeded).Fit (cipherIn H) sim := by
  intro E pk w ch _ hm
  let f : Fns P := (cipherIn H).fns E
  have hc (g) : ((seeded P).coins ch).expect g = avg fun j => avg fun d : K × K => g (pick ch j, d) := by
    rw [expect_eq_ex]
    simp only [ex_bind, ex_indices, ex_block, ex_pure, avg_prod (α := K)]
  have split {v β} (h : E.Holds ((both P).hidden pk w v β)) :
      Holds f (hid w[0] v β.1) ∧ Holds f (seedCalls w[0] v.1 β.2) :=
    ⟨holds_of H fun c hc => h c (List.mem_append_left _ hc), holds_of H fun c hc => h c (List.mem_append_right _ hc)⟩
  refine ⟨fun g => ?_, idealLaw (keyPair_of_mass hm) ch, fun v β h g => ?_, fun v β v' β' h h' e => ?_,
    fun (v : Seen P) (β : Blocks P × K) _ => ?_⟩
  · show ex f (triple ch (preSeeded pk w)) g = ex f (coinsOnly ((seeded P).coins ch) >>= (seeded P).real pk w ch) g
    rw [ex_bind (coinsOnly _), ex_coins, hc]
    simp only [preSeeded, triple, ex_bind, ex_block, avg_const, avg_prod (α := K)]
  · refine triple_congr (det_bind (det_tabulate fun _ => det_dm _ _) (det_preFrom _ _ _)) (det_preWith ..) ?_ g
    rw [ev_bind]
    exact (congrArg (fun r => ev f (preFrom pk w v.1.salt r)) (roots_of_holds (split h.2.2).2)).trans
      (preFrom_hidden pk (split h.2.2).1)
  · have e : (seeded P).roots pk w v β = (seeded P).roots pk w v' β' := e
    simp only [Prod.mk.injEq] at e
    have := seen_unique (split h.2.2).1 (split h'.2.2).1 e.1 e.2.2 (by
      rw [← roots_of_holds (split h.2.2).2, ← roots_of_holds (split h'.2.2).2, e.2.1, e.2.2])
    exact Prod.ext this.1 (Prod.ext this.2 e.2.1)
  · have h5 : (1 / card (Draw P) : Rat) * (1 / card (Blocks P × K)) * 2 ^ (128 * (P.tau * (P.ell + 4) + P.tau)) =
        1 / card (K × K) := by
      simp only [card_prod, card_vector, card_gf]
      cases P <;> decide +kernel
    show mass ((transcripts P).seen ch) v * mass ((both P).further v) β *
      2 ^ (128 * (hid w[0] v β.1 ++ seedCalls w[0] v.1 β.2).length) ≤ mass ((seeded P).coins ch) (v.1.i, _)
    rw [mass_seen, mass_further', List.length_append, hid, seedCalls, List.length_map, List.length_map, length_slots,
      List.length_finRange, mass_coins hc, ← h5]
    grind

/-! Keys in role 0 -/

def isSeedKey (k : BitVec 128) : Bool := (k.extractLsb' 112 16).toNat % 4 == 2 && (k.extractLsb' 112 16).toNat < 256

theorem tau_lt : P.tau < 64 := by cases P <;> decide

theorem seedKey_val (salt : K) (e : Fin P.tau) :
    (nodeKey P salt e P.ell).val = BitVec.ofNat 16 (2 + 4 * e) ++ label salt.val := by
  simp only [nodeKey, Nat.sub_self, Nat.mul_zero, Nat.add_zero]; rfl

theorem top_seedKey (salt : K) (e : Fin P.tau) : ((nodeKey P salt e P.ell).val.extractLsb' 112 16).toNat = 2 + 4 * e := by
  have := tau_lt (P := P)
  rw [seedKey_val, BitVec.extractLsb'_append_eq_left (w := 16) (w' := 112), BitVec.toNat_ofNat]; omega

theorem isSeedKey_seed (salt : K) (e : Fin P.tau) : isSeedKey (nodeKey P salt e P.ell).val := by
  have := tau_lt (P := P)
  simp only [isSeedKey, top_seedKey, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; omega

theorem code_not_seed : ∀ a ∈ slots P, ¬(code P a % 4 = 2 ∧ code P a < 256) := by cases P <;> decide +kernel

theorem isSeedKey_slot (salt : K) {e : Fin P.tau} {r} (h : (e, r) ∈ slots P) : ¬isSeedKey (r.key P salt e).val := by
  have := code_lt _ h
  have := code_not_seed _ h
  rw [isSeedKey, key_val, BitVec.extractLsb'_append_eq_left (w := 16) (w' := 112), BitVec.toNat_ofNat]
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; omega

theorem label_seedKey (salt : K) (e : Fin P.tau) : label (nodeKey P salt e P.ell).val = label salt.val := by
  rw [seedKey_val]; apply bv_ext; intro i hi
  rw [label, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; simp [hi]

theorem seedKey_inj {salt salt' : K} {e e' : Fin P.tau}
    (h : (nodeKey P salt e P.ell).val = (nodeKey P salt' e' P.ell).val) : e = e' := by
  have := top_seedKey salt e
  rw [h, top_seedKey] at this; omega

theorem msb_both (pk w v β) : ∀ c ∈ (both P).hidden pk w v β, c.key.msb = false := fun c hc => by
  rcases List.mem_append.1 hc with hc | hc
  · exact msb_hid c hc
  · obtain ⟨e, -, rfl⟩ := List.mem_map.1 hc
    have := tau_lt (P := P)
    rw [seedCall, seedKey_val, BitVec.msb_append, BitVec.msb_eq_getLsbD_last (BitVec.ofNat 16 _), BitVec.getLsbD_ofNat,
      Nat.testBit_lt_two_pow (by omega)]; rfl

theorem not_meets {δ δ'} {v : Seen P} {s : Session P} {β ϱ} : ∀ x ∈ hid δ v β, ∀ y ∈ seedCalls δ' s ϱ, x.key ≠ y.key := by
  intro x hx y hy h
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  obtain ⟨e, -, rfl⟩ := List.mem_map.1 hy
  exact isSeedKey_slot _ ha ((congrArg isSeedKey h).trans (isSeedKey_seed ..))

theorem meets_seed_le (δ : K) (s : Session P) (L : Log) (p : Prop) (e₀ : Fin P.tau) (x y : BitVec 128)
    (h : ∀ e : Fin P.tau, ∀ c ∈ L, (nodeKey P s.salt e P.ell).val = c.key → p ∧ e = e₀ ∧ c.inp = x ∧ c.out = y) :
    avg (fun ϱ => ind (Meets (seedCalls δ s ϱ) L)) ≤ ind p * (2 / 2 ^ 128) := by
  have h1 := avg_ind_shift (fun ϱ : K => ϱ) (fun d a => a + d) add_inj (fun _ _ => rfl) ⟨x⟩
  have h2 := avg_ind_shift (fun ϱ : K => (roots δ s)[e₀] + psi ϱ) (fun d a => a + (psi d + d)) (fun _ => add_inj _)
    (fun d a => by have := psi_psi d; simp only [psi_add]; grind) ⟨y⟩
  refine Rat.le_trans (avg_mono (g := fun ϱ => ind p * (ind (ϱ = ⟨x⟩) + ind ((roots δ s)[e₀] + psi ϱ = ⟨y⟩)))
    fun ϱ => ?_) ?_
  · refine Rat.le_trans (ind_mono (q := p ∧ (_ ∨ _)) ?_) (Rat.le_trans (by rw [ind_and]; exact Rat.le_refl)
      (Rat.mul_le_mul_of_nonneg_left (ind_or_le _ _) (ind_nonneg _)))
    rintro ⟨c, hc, c', hc', hcl⟩
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hc
    obtain ⟨hk, hcl⟩ := clash_iff.1 hcl
    obtain ⟨hp, rfl, rfl, rfl⟩ := h e c' hc' hk
    exact ⟨hp, hcl.imp GF.ext GF.ext⟩
  · rw [avg_mul_left, avg_add, h1, h2]
    exact Rat.mul_le_mul_of_nonneg_left (by decide +kernel) (ind_nonneg _)

theorem meets_comm {A B : Log} : Meets A B ↔ Meets B A := by
  simp only [Meets, clash_iff]; grind

variable (H : Hashes P) (E : Cipher 128 128)

theorem innerProb_both (qp : Nat) :
    Ratio.innerProb (both P) (cipherIn H) E qp ≤ qp ^ 2 * (P.tau * (P.ell + 5)) / 2 ^ 240 := by
  have h := Ratio.innerProb_le (both P) (cipherIn H) E (a := 0) (b := P.tau * (P.ell + 5) * (2 / 2 ^ 240))
    (fun pk w ch _ => ?_) (fun pk w ch ch' _ => ?_) qp
  · have := Rat.mul_le_mul_of_nonneg_right (Ratio.choose_two_le qp)
      (show (0 : Rat) ≤ P.tau * (P.ell + 5) * (2 / 2 ^ 240) by cases P <;> decide +kernel)
    grind
  · simp only [pr_eq, expect_bind, Ratio.hiddenAt, expect_pure]
    refine expect_le _ fun v => expect_le _ fun β => ?_
    rw [ind_false fun h => Ratio.clashes_nil_iff.1 h (List.pairwise_append.2 ⟨pairwise_hid .., ?_,
      fun x hx y hy hc => not_meets x hx y hy (clash_iff.1 hc).1⟩)]
    · exact Rat.le_refl
    · exact List.pairwise_map.2 ((List.nodup_finRange _).imp fun hn hc => hn (seedKey_inj (clash_iff.1 hc).1))
  · simp only [pr_eq, expect_bind, Ratio.hiddenAt, expect_pure]
    refine expect_le _ fun v => expect_le _ fun β => ?_
    refine Rat.le_trans (expect_mono _ fun v' => by rw [expect_further' v']; exact Rat.le_refl) ?_
    refine Rat.le_trans (by rw [expect_seen]; exact Rat.le_refl) (avg_le fun j => ?_)
    generalize pick ch' j = i
    have h1 := related_le w[0] i (v, β.1)
    have h2 : (avg fun d : Draw P => avg fun ϱ => ind (Meets (seedCalls w[0] (seenOf i d).1 ϱ) (seedCalls w[0] v.1 β.2))) ≤
        P.tau * (2 / 2 ^ 240) := by
      refine Rat.le_trans (avg_mono (g := fun d : Draw P => P.tau * (ind (label d.1.val = label v.1.salt.val) *
        (2 / 2 ^ 128))) fun d => ?_) ?_
      · have := avg_ind_exists_le_mul (ε := ind (label d.1.val = label v.1.salt.val) * (2 / 2 ^ 128))
          (List.finRange P.tau)
          (fun e ϱ => Meets (seedCalls w[0] (seenOf i d).1 ϱ) [seedCall w[0] v.1 β.2 e]) fun e _ =>
            meets_seed_le w[0] (seenOf i d).1 [seedCall w[0] v.1 β.2 e] (label d.1.val = label v.1.salt.val) e β.2.val
              ((roots w[0] v.1)[e] + psi β.2).val fun e' c hc hk => by
              cases List.mem_singleton.1 hc
              exact ⟨(label_seedKey d.1 e').symm.trans ((congrArg label hk).trans (label_seedKey v.1.salt e)),
                seedKey_inj (salt := d.1) (salt' := v.1.salt) hk, rfl, rfl⟩
        rw [List.length_finRange] at this
        refine Rat.le_trans (avg_mono fun ϱ => ind_mono fun ⟨x, hx, y, hy, hc⟩ => ?_) this
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
        exact ⟨e, he, x, hx, _, .head _, hc⟩
      · rw [avg_mul_left, avg_mul_right, show (avg fun d : Draw P => ind (label d.1.val = label v.1.salt.val)) = _ from
          (reg_label.comp Reg.fst).ind_eq _, card_bitVec]
        exact Rat.mul_le_mul_of_nonneg_left (by decide +kernel) Rat.natCast_nonneg
    refine Rat.le_trans (avg_mono (g := fun d => (avg fun b => ind (Meets (hid w[0] v β.1) (hid w[0] (seenOf i d) b))) +
      avg fun ϱ => ind (Meets (seedCalls w[0] (seenOf i d).1 ϱ) (seedCalls w[0] v.1 β.2))) fun d => ?_) ?_
    · rw [← Reg.fst (α := Blocks P) (β := K), ← Reg.snd (α := Blocks P) (β := K), ← avg_add]
      refine avg_mono fun b => Rat.le_trans (ind_mono fun ⟨x, hx, y, hy, hc⟩ => ?_) (ind_or_le _ _)
      rcases List.mem_append.1 hx with hx | hx <;> rcases List.mem_append.1 hy with hy | hy
      · exact .inl ⟨x, hx, y, hy, hc⟩
      · exact absurd (clash_iff.1 hc).1 (not_meets x hx y hy)
      · exact absurd (clash_iff.1 hc).1.symm (not_meets y hy x hx)
      · exact .inr (meets_comm.1 ⟨x, hx, y, hy, hc⟩)
    · rw [avg_add]; grind

theorem lg_enc (f : Fns P) (k u : K) : lg f (enc k u) = [⟨k.val, u.val, (cipher f k u).val⟩] := rfl
theorem lg_dm (f : Fns P) (k u : K) : lg f (dm k u) = [⟨k.val, u.val, (cipher f k u).val⟩] := rfl

theorem key_expand (f : Fns P) (key h u) : ∀ x ∈ lg f (expand key h u), ∃ j < h, x.key = (key (j + 1)).val := by
  induction h generalizing u with
  | zero => nofun
  | succ h ih =>
    intro x hx
    simp only [expand, lg_bind, lg_pure, List.nil_append, List.mem_append, lg_dm, List.mem_singleton] at hx
    rcases hx with (hx | hx) | rfl
    · exact (ih _ x hx).imp fun j hj => ⟨by omega, hj.2⟩
    · exact (ih _ x hx).imp fun j hj => ⟨by omega, hj.2⟩
    · exact ⟨h, by omega, rfl⟩

theorem key_expandOpen (f : Fns P) (key i z d) :
    ∀ x ∈ lg f (expandOpen key i z d), ∃ j, j + 1 < d ∧ x.key = (key (j + 1)).val := by
  induction d with
  | zero => nofun
  | succ d ih =>
    intro x hx
    simp only [expandOpen, lg_bind, lg_pure, List.nil_append, List.mem_append] at hx
    rcases hx with hx | hx
    · exact (ih x hx).imp fun j hj => ⟨by omega, hj.2⟩
    · exact (key_expand f _ _ _ x hx).imp fun j hj => ⟨by omega, hj.2⟩

theorem mem_lg_mapM (f : Fns P) {α β : Type} {d : Nat} (g : α → Prog (O P) β) (t : Tree α d) :
    ∀ x ∈ lg f (t.mapM g), ∃ a, x ∈ lg f (g a) := by
  induction t with
  | leaf a => intro x hx; simp only [Tree.mapM, lg_bind, lg_pure, List.nil_append] at hx; exact ⟨a, hx⟩
  | node l r il ir =>
    intro x hx
    simp only [Tree.mapM, lg_bind, lg_pure, List.nil_append, List.mem_append] at hx
    exact hx.elim (ir x) (il x)

theorem not_seed_nodeLog (f : Fns P) (s : Session P) : ∀ x ∈ nodeLog f s, ¬isSeedKey x.key := by
  intro x hx
  simp only [nodeLog, List.mem_flatMap, Vector.toList_ofFn, List.mem_ofFn] at hx
  obtain ⟨_, ⟨e, rfl⟩, hx⟩ := hx
  have hx : x ∈ lg f (leavesWith s.salt e s.i[e].toNat s.z[e] ⟨0, s.c[e], 0, 0⟩) := hx
  suffices ∃ r ∈ roles P, x.key = (r.key P s.salt e).val by
    obtain ⟨r, hr, h⟩ := this; exact h ▸ isSeedKey_slot _ (mem_slots e hr)
  simp only [leavesWith, lg_bind, List.mem_append] at hx
  rcases hx with hx | hx
  · obtain ⟨u, hx⟩ := mem_lg_mapM f _ _ x hx
    cases u with
    | none => cases hx
    | some u =>
      simp only [Option.elim_some, leaf, lg_bind, lg_pure, lg_enc, lg_dm, List.nil_append, List.mem_append,
        List.mem_singleton] at hx
      rcases hx with (((rfl | rfl) | rfl) | rfl) | rfl
      · exact ⟨.v, by simp [roles], rfl⟩
      · exact ⟨.w, by simp [roles], rfl⟩
      · exact ⟨.base, by simp [roles], rfl⟩
      · exact ⟨.com₁, by simp [roles], rfl⟩
      · exact ⟨.com₀, by simp [roles], rfl⟩
  · obtain ⟨j, hj, h⟩ := key_expandOpen f _ _ _ _ x hx
    exact ⟨.node j, node_mem hj, h⟩

theorem seed_listed (f : Fns P) (pk ss ofD) :
    (listed f pk ss ofD).countP (isSeedKey ·.key) ≤ counted ofD + genCalls P := by
  have h1 := counted_lg f (calls_equations pk.seed)
  have h2 : ((ss.flatMap (nodeLog f)).filter (!·.key.msb)).countP (isSeedKey ·.key) = 0 :=
    List.countP_eq_zero.2 fun x hx => by
      obtain ⟨s, -, hx⟩ := List.mem_flatMap.1 (List.mem_filter.1 hx).1
      exact not_seed_nodeLog f s x hx
  have h3 (l : Log) : (l.filter (!·.key.msb)).countP (isSeedKey ·.key) ≤ counted l := List.countP_le_length
  have := h3 ofD
  have := h3 (lg f (equations pk.seed))
  simp only [listed, List.filter_append, List.countP_append]; omega

theorem logProb_both (ν qp q : Nat) {D : (scheme P).Distinguisher} (hD : Budget D qp q) :
    Ratio.logProb (both P) (cipherIn H) E qp D ≤ choose qp (ν + 1) / 2 ^ (112 * ν) +
      ((scheme P).probOthers ((cipherIn H).fns E) (pgowGame (reduction ν qp D)) +
        ν * (q + genCalls P + qp * nodeCalls P + (q + genCalls P) : Nat) / 2 ^ 128) := by
  refine run_le H E ν qp q hD (fun r => pr ((both P).allHidden r.1.1 r.1.2.1 r.1.2.2) (Meets · r.2)) (scaled_nonneg ..)
    (fun _ => expect_le _ fun _ => ind_le_one _)
    fun pk w vs Q ofD hl hq hQ hc hw => Rat.le_trans (meets_cover (both P) pk w vs (msb_both pk w) hQ) ?_
  refine Rat.le_trans (lsum_mono (g := fun x => ν * (1 / 2 ^ 128) + ind (isSeedKey x.key = true) * (ν * (1 / 2 ^ 128)))
    fun x hx => ?_) ?_
  · by_cases hs : isSeedKey x.key
    · refine Rat.le_trans (lsum_mono fun v hv => ?_)
        (Rat.le_trans (lsum_label_le hc x.key (ε := 2 / 2 ^ 128) (by decide +kernel)) (by rw [ind_true hs]; grind))
      rw [pr_eq, expect_further']
      have : ∃ e₀ : Fin P.tau, ∀ e : Fin P.tau, (nodeKey P v.1.salt e P.ell).val = x.key → e = e₀ := by
        by_cases h : ∃ e : Fin P.tau, (nodeKey P v.1.salt e P.ell).val = x.key
        · obtain ⟨e₀, h⟩ := h; exact ⟨e₀, fun e h' => seedKey_inj (h'.trans h.symm)⟩
        · exact ⟨⟨0, Nat.lt_of_lt_of_le (by decide) two_le_tau⟩, fun e h' => absurd ⟨e, h'⟩ h⟩
      obtain ⟨e₀, h₀⟩ := this
      refine Rat.le_trans ?_ (meets_seed_le w[0] v.1 [x] ((label v.1.salt.val == label x.key) = true) e₀ x.inp x.out fun e c hc hk => by
        cases List.mem_singleton.1 hc
        exact ⟨beq_iff_eq.2 ((label_seedKey v.1.salt e).symm.trans (congrArg label hk)), h₀ e hk, rfl, rfl⟩)
      rw [← Reg.snd (α := Blocks P) (β := K)]
      refine avg_mono fun b => ind_mono fun ⟨c, hc, y, hy, hcl⟩ => ⟨c, ?_, y, hy, hcl⟩
      refine (List.mem_append.1 hc).resolve_left fun hc => ?_
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
      cases List.mem_singleton.1 hy
      exact isSeedKey_slot _ ha ((congrArg isSeedKey (clash_iff.1 hcl).1).trans hs)
    · refine Rat.le_trans (lsum_mono fun v hv => ?_)
        (Rat.le_trans (lsum_label_le hc x.key (ε := 1 / 2 ^ 128) (by decide +kernel)) (by rw [ind_false hs]; grind))
      rw [pr_eq, expect_further']
      refine Rat.le_trans ?_ (meets_le w[0] hc (List.mem_map_of_mem hv) fun h => hw (List.mem_flatMap.2 ⟨x, hx, h⟩))
      rw [← Reg.fst (α := Blocks P) (β := K)]
      refine avg_mono fun b => ind_mono fun ⟨c, hc, y, hy, hcl⟩ => ⟨c, ?_, y, hy, hcl⟩
      refine (List.mem_append.1 hc).resolve_right fun hc => ?_
      obtain ⟨e, -, rfl⟩ := List.mem_map.1 hc
      cases List.mem_singleton.1 hy
      exact hs ((congrArg isSeedKey (clash_iff.1 hcl).1).symm.trans (isSeedKey_seed ..))
  · have h2 := length_listed ((cipherIn H).fns E) pk (vs.map (·.1)) ofD
    have h3 := seed_listed ((cipherIn H).fns E) pk (vs.map (·.1)) ofD
    rw [List.length_map, hl] at h2
    rw [lsum_add, lsum_const, lsum_mul_right, lsum_ind_eq_countP]
    have := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.2 (Nat.le_trans (Nat.add_le_add h2 h3)
      (show _ ≤ q + genCalls P + qp * nodeCalls P + (q + genCalls P) by omega))) (Rat.natCast_nonneg (a := ν))
    rw [Rat.natCast_add] at this
    grind

theorem idealBoundKinds : IdealBoundKinds := by
  intro P H ν qp q D hB q' qE adv bound
  have key := fun Vp Vs hp hs => Ratio.hiddenCallsKinds (scheme P) 128 128 (cipherIn H) (both P) sim Bool preOf
    (fun k => cond k Vs Vp) hp hs qp D
  have h := key (plain P) (seeded P) (fun k => by cases k; exact fit_plain H; exact fit_seeded H)
    fun k pk w v β => by cases k; exact List.sublist_append_left ..; exact .refl _
  have : (icm fun E => (both P).clashProb (cipherIn H) E qp ((scheme P).inAdvance D)) ≤ bound := by
    refine Rat.le_trans (expect_mono _ (g := fun E =>
      (scheme P).probOthers ((cipherIn H).fns E) (pgowGame (reduction ν qp ((scheme P).inAdvance D))) +
        (ν * (qE + q') / 2 ^ 128 + choose qp (ν + 1) / 2 ^ (112 * ν) + qp ^ 2 * (P.tau * (P.ell + 5)) / 2 ^ 240))
      fun E => ?_) ?_
    · have h1 := Ratio.clashProb_le (both P) (cipherIn H) E qp ((scheme P).inAdvance D)
      have h2 := innerProb_both H E qp
      have h3 := logProb_both H E ν qp q hB
      rw [Rat.natCast_add] at h3
      exact Rat.le_trans h1 (Rat.le_trans (add_le h2 h3) (reorder ..))
    · rw [expect_add, expect_const, ← Rat.add_assoc, ← Rat.add_assoc]
      exact Rat.le_refl
  exact ⟨Rat.le_trans h.1 this, Rat.le_trans h.2 this⟩

end Selection.Mqom
