import Refine.SeedEngine.Proof.Program.Finish.LinkStages
/-! # The loops of the link that only read -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
variable {c : Program} {n : ℕ}

theorem most_take {α : Type} [Inhabited α] {l : List α} (g : α → ℕ) {i : ℕ} (h : i < l.length) :
    most ((l.take (i + 1)).map g) = max (most ((l.take i).map g)) (g l[i]!) := by
  rw [List.take_succ_eq_append_getElem h, List.map_append, most_append, getElem!_pos l i h]; simp [most]
theorem most_flat {α β : Type} (l : List α) (f : α → List β) (g : β → ℕ) :
    most ((l.flatMap f).map g) = most (l.map fun x => most ((f x).map g)) := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.flatMap_cons, List.map_append, most_append, ih, List.map_cons, most_cons]
theorem most_take_le {α : Type} {l : List α} {g : α → ℕ} {k : ℕ} (h : ∀ x ∈ l, g x ≤ k) (i : ℕ) : most ((l.take i).map g) ≤ k :=
  most_le fun y hy => by obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy; exact h x (List.mem_of_mem_take hx)
/-- A loop that takes the largest of some numbers. -/
theorem max_loop {α : Type} [Inhabited α] (body : Span × Usize → Result (ControlFlow (Span × Usize) Usize)) (l : List α) (g : α → ℕ)
    (b a : Usize) {k : ℕ} (hb : b.val = l.length) (hk : k < 2 ^ 32) (ha : a.val ≤ k) (hg : ∀ x ∈ l, g x ≤ k)
    (hs : ∀ (i : Usize) it it' (x : Usize), i.val < l.length → x.val ≤ k → nextOf it = ok (some i, it') →
      body (it, x) = ok (.cont (it', word (max x.val (g l[i.val]!)))))
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) = ok (.done x)) :
    loop body (⟨0#usize, b⟩, a) = ok (word (max a.val (most (l.map g)))) := by
  refine range_eq _ (fun i => word (max a.val (most ((l.take i).map g)))) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' _ hi e
    have := most_take_le hg i.val
    have v : (word (max a.val (most ((l.take i.val).map g)))).val = max a.val (most ((l.take i.val).map g)) := word_val (by omega)
    rw [hs i it it' _ (by omega) (by omega) e, v, most_take g (by omega), max_assoc]
  · intro it it' e
    rw [hd it it' _ e, hb, List.take_length]

def readyAt (c : Program) (w : Wire) : ℕ := (node c.plan w.val).ready.val
theorem tie_in (h : Sound c n) {t} (ht : t ∈ c.plan.ties.val) {w} (hw : w ∈ t.val) : w.val < c.plan.nodes.val.length := by
  obtain ⟨v, e, hv⟩ := h.ties t ht
  rw [e, List.mem_singleton] at hw
  rwa [hw]
theorem loop00 (h : Sound c n) (i a : Usize) (hi : i.val < c.plan.ties.val.length) (ha : a.val ≤ n + 1) :
    Program.add_link_loop0_loop0 ⟨0#usize, (c.plan.ties.val[i.val]!).len⟩ c.plan.terms.n c.plan.terms.f c.plan.terms.holders
      c.plan.terms.long c.plan.terms.slots c.plan.parties c.plan.nodes c.plan.steps c.plan.publics c.plan.lines c.plan.regions c.plan.ties
      c.plan.numbers c.plan.factors c.plan.factors_ready c.plan.own_wires c.plan.link c.plan.weighed c.plan.folds c.plan.run c.plan.checks c.plan.covered
      c.plan.rounds c.plan.firm c.plan.seals c.slot c.follows c.packs c.name c.growth c.wide c.hides c.refused a i =
      ok (word (max a.val (most ((c.plan.ties.val[i.val]!).val.map (readyAt c))))) := by
  have := h.small
  unfold Program.add_link_loop0_loop0
  refine max_loop _ _ _ _ _ (k := n + 1) (by simp) (by omega) ha
    (fun w hw => (h.wire (tie_in h (mem_at hi) hw)).2.2.1.trans (by omega)) ?_ ?_
  · intro j it it' x hj _ e
    simp only [Program.add_link_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, idx _ _ hi, idx _ _ hj, Program.ready, Plan.ready,
      nodeAt c _ (tie_in h (mem_at hi) (mem_at hj)), larger_eq]
    rfl
  · intro it it' x e
    simp only [Program.add_link_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
theorem loop0 (h : Sound c n) (a : Usize) (ha : a.val ≤ n + 1) :
    Program.add_link_loop0 ⟨0#usize, c.plan.ties.len⟩ c.plan.terms.n c.plan.terms.f c.plan.terms.holders
      c.plan.terms.long c.plan.terms.slots c.plan.parties c.plan.nodes c.plan.steps c.plan.publics c.plan.lines c.plan.regions c.plan.ties
      c.plan.numbers c.plan.factors c.plan.factors_ready c.plan.own_wires c.plan.link c.plan.weighed c.plan.folds c.plan.run c.plan.checks c.plan.covered
      c.plan.rounds c.plan.firm c.plan.seals c.slot c.follows c.packs c.name c.growth c.wide c.hides c.refused a =
      ok (word (max a.val (most ((c.plan.ties.val.flatMap (·.val)).map (readyAt c))))) := by
  have := h.small
  unfold Program.add_link_loop0
  rw [most_flat]
  refine max_loop _ _ _ _ _ (k := n + 1) (by simp) (by omega) ha (fun t ht => most_le fun x hx => ?_) ?_ ?_
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    exact (h.wire (tie_in h ht hw)).2.2.1.trans (by omega)
  · intro j it it' x hj hx e
    simp only [Program.add_link_loop0.body, e, bind_tc_ok, uncurry_apply_pair, idx _ _ hj, loop00 h j x hj hx]
  · intro it it' x e
    simp only [Program.add_link_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
theorem loop10 (h : Sound c n) (i a : Usize) (hi : i.val < c.plan.numbers.val.length) (ha : a.val ≤ n + 1) :
    Program.add_link_loop1_loop0 ⟨0#usize, (c.plan.numbers.val[i.val]!).bits.len⟩ c.plan.terms.n c.plan.terms.f c.plan.terms.holders
      c.plan.terms.long c.plan.terms.slots c.plan.parties c.plan.nodes c.plan.steps c.plan.publics c.plan.lines c.plan.regions c.plan.ties
      c.plan.numbers c.plan.factors c.plan.factors_ready c.plan.own_wires c.plan.link c.plan.weighed c.plan.folds c.plan.run c.plan.checks c.plan.covered
      c.plan.rounds c.plan.firm c.plan.seals c.slot c.follows c.packs c.name c.growth c.wide c.hides c.refused a i =
      ok (word (max a.val (most ((c.plan.numbers.val[i.val]!).bits.val.map fun b => readyAt c b.1)))) := by
  have := h.small
  have hb := (h.numbers _ (mem_at hi)).2.2
  unfold Program.add_link_loop1_loop0
  refine max_loop _ _ _ _ _ (k := n + 1) (by simp) (by omega) ha (fun w hw => (h.wire (hb w hw)).2.2.1.trans (by omega)) ?_ ?_
  · intro j it it' x hj _ e
    simp only [Program.add_link_loop1_loop0.body, e, bind_tc_ok, uncurry_eq, idx _ _ hi, idx _ _ hj, Program.ready, Plan.ready,
      nodeAt c _ (hb _ (mem_at hj)), larger_eq]
    rfl
  · intro it it' x e
    simp only [Program.add_link_loop1_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
/-- The set of the owners of some numbers. -/
def ownerSet (l : List Numbers) : U32 := l.foldl (fun U x => U ||| one x.owner) 0#u32
theorem ownerSet_bit (l : List Numbers) (j : ℕ) : (ownerSet l).val.testBit j ↔ ∃ x ∈ l, x.owner.val % 32 = j := by
  induction l using List.reverseRecOn with
  | nil => simp [ownerSet]
  | append_singleton l x ih =>
    rw [ownerSet, List.foldl_concat, UScalar.val_or, Nat.testBit_or, Bool.or_eq_true, ← ownerSet, ih, one_val, Nat.testBit_two_pow]
    simp [or_and_right, exists_or]
theorem loop1 (h : Sound c n) (a : Usize) (ha : a.val ≤ n + 1) :
    Program.add_link_loop1 ⟨0#usize, c.plan.numbers.len⟩ c.plan.terms.n c.plan.terms.f c.plan.terms.holders
      c.plan.terms.long c.plan.terms.slots c.plan.parties c.plan.nodes c.plan.steps c.plan.publics c.plan.lines c.plan.regions c.plan.ties
      c.plan.numbers c.plan.factors c.plan.factors_ready c.plan.own_wires c.plan.link c.plan.weighed c.plan.folds c.plan.run c.plan.checks c.plan.covered
      c.plan.rounds c.plan.firm c.plan.seals c.slot c.follows c.packs c.name c.growth c.wide c.hides c.refused a 0#u32 =
      ok (word (max a.val (most ((c.plan.numbers.val.flatMap fun x => x.bits.val.map (·.1)).map (readyAt c)))), ownerSet c.plan.numbers.val) := by
  have := h.small
  have hg : ∀ x ∈ c.plan.numbers.val, most (x.bits.val.map fun b => readyAt c b.1) ≤ n + 1 := fun x hx => most_le fun y hy => by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hy
    exact (h.wire ((h.numbers x hx).2.2 w hw)).2.2.1.trans (by omega)
  unfold Program.add_link_loop1
  rw [most_flat]
  simp only [List.map_map]
  refine range_eq _ (fun i => (word (max a.val (most ((c.plan.numbers.val.take i).map fun x => most (x.bits.val.map fun b => readyAt c b.1)))),
    ownerSet (c.plan.numbers.val.take i))) _ _ _ _ (by simp) (by simp [ownerSet]) ?_ ?_
  · intro i it it' _ hi e
    have hi : i.val < c.plan.numbers.val.length := by simpa using hi
    have := most_take_le hg i.val
    have v := word_val (n := max a.val (most ((c.plan.numbers.val.take i.val).map fun x => most (x.bits.val.map fun b => readyAt c b.1)))) (by omega)
    simp only [Program.add_link_loop1.body, e, bind_tc_ok, uncurry_apply_pair, idx _ _ hi, mod32, shl_eq, lift]
    rw [loop10 h i _ hi (by omega), bind_tc_ok, v, most_take _ hi, max_assoc, List.take_succ_eq_append_getElem hi, getElem!_pos c.plan.numbers.val _ hi]
    simp only [ownerSet, List.foldl_concat]
  · intro it it' e
    simp only [Program.add_link_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    simp [Function.comp_def]
theorem owners_eq (c : Program) : program.members (ownerSet c.plan.numbers.val) = ok (vec ((ownersOf c.plan).map word)) := by
  refine eq_ok (spec_mono (members_spec _) fun r hr => vec_eq ?_)
  have : listed (ownerSet c.plan.numbers.val).val = ownersOf c.plan := List.filter_congr fun j _ => by
    rw [Bool.eq_iff_iff, ownerSet_bit]; simp
  rw [← this, ← hr]
  simp [nats, Function.comp_def]

theorem ceil64 (x : Usize) : core.num.Usize.div_ceil x 64#usize = ok (word ((x.val + 63) / 64)) :=
  eq_ok (spec_mono (core.num.Usize.div_ceil_spec x _ (by simp)) fun _ h => word_eq (by simpa using h))
theorem filter_range_succ (p : ℕ → Bool) (k : ℕ) :
    (List.range (k + 1)).filter p = (List.range k).filter p ++ if p k then [k] else [] := by
  rw [List.range_succ, List.filter_append]; by_cases h : p k <;> simp [h]
/-- The numbers of one dealer. -/
theorem loop41 (W : Words64) (v : alloc.vec.Vec Numbers) (few : Few v.val) (owners : alloc.vec.Vec Usize) (i : Usize) {j : ℕ}
    (hi : i.val < owners.val.length) (hj : (owners.val[i.val]!).val = j) :
    Program.add_link_loop4_loop1 ⟨0#usize, v.len⟩ v owners i (vec []) 0#usize (word 704) =
      ok (vec ((ownOf v.val j).map word), word ((ownOf v.val j).map fun l => (v.val[l]!).count.val).sum, word (64 * wordsOf' v.val j)) := by
  have hl := few.length
  unfold Program.add_link_loop4_loop1
  refine range_eq _ (fun k => let t := (List.range k).filter fun l => (v.val[l]!).owner.val = j
    (vec (t.map word), word (t.map fun l => (v.val[l]!).count.val).sum,
      word (64 * (11 + (t.map fun l => ((v.val[l]!).count.val + 63) / 64 * (v.val[l]!).bits.val.length).sum)))) _ _ _ _ (by simp) rfl ?_ ?_
  · intro k it it' _ hk e
    have hk : k.val < v.val.length := by simpa using hk
    simp only [Program.add_link_loop4_loop1.body, e, bind_tc_ok, uncurry_apply_pair, idx _ _ hk, idx _ _ hi, filter_range_succ]
    by_cases o : (v.val[k.val]!).owner.val = j
    · have s1 : ((List.range (k.val + 1)).filter fun l => (v.val[l]!).owner.val = j).Sublist (List.range v.val.length) :=
        List.filter_sublist.trans (List.range_sublist.2 hk)
      have b1 := few.leaves s1
      have b2 := few.counts s1
      have b3 : ((List.range k.val).filter fun l => decide ((v.val[l]!).owner.val = j)).length ≤ k.val :=
        (List.length_filter_le ..).trans (by simp)
      have b4 := few.2 _ (mem_at hk)
      simp only [filter_range_succ, o, decide_true, if_true, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil] at b1 b2 ⊢
      generalize (List.filter (fun l => decide ((v.val[l]!).owner.val = j)) (List.range k.val)) = t at *
      generalize (t.map fun l => (v.val[l]!).count.val).sum = A at *
      generalize (t.map fun l => ((v.val[l]!).count.val + 63) / 64 * (v.val[l]!).bits.val.length).sum = B at *
      have v1 : (vec (t.map word)).val = t.map word := vec_val (by simp; omega)
      have v2 : (word A).val = A := word_wide W (by omega)
      have v3 : (word (((v.val[k.val]!).count.val + 63) / 64)).val = ((v.val[k.val]!).count.val + 63) / 64 := word_val (by omega)
      have v4 : (word (64 * (((v.val[k.val]!).count.val + 63) / 64))).val = 64 * (((v.val[k.val]!).count.val + 63) / 64) := word_val (by omega)
      have v5 : (word (64 * (11 + B))).val = 64 * (11 + B) := word_wide W (by omega)
      have v6 : (64#usize : Usize).val = 64 := rfl
      have v7 : (v.val[k.val]!).bits.len.val = (v.val[k.val]!).bits.val.length := by simp
      rw [if_pos (UScalar.eq_of_val_eq (o.trans hj.symm)), push_eq _ _ (by rw [v1]; simp; omega), bind_tc_ok, add_wide W _ _ (by omega),
        bind_tc_ok, ceil64, bind_tc_ok, mul_wide W _ _ (by rw [v6, v3]; omega), bind_tc_ok, v6, v3, mul_wide W _ _ (by rw [v4, v7, mul_assoc]; omega),
        bind_tc_ok, v4, v7, mul_assoc, add_wide W _ _ (by rw [v5, word_wide W (by omega)]; omega), bind_tc_ok, v5, v2, word_wide W (by omega)]
      simp only [snoc, v1, word_of_val, Nat.add_zero, Nat.mul_add, Nat.add_assoc]
    · rw [if_neg fun e => o (by rw [e, hj])]
      simp [o, -List.getElem!_eq_getElem?_getD]
  · intro it it' e
    simp only [Program.add_link_loop4_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    simp [ownOf, wordsOf', -List.getElem!_eq_getElem?_getD]
/-- The depth of a tree. -/
theorem depth_eq {β : Type} (W : Words64) {x : ℕ} (h1 : 1 < x) (h2 : x ≤ 2 ^ 60) (f : Usize → Result β) :
    (do let a ← core.num.Usize.next_power_of_two (word x); let b ← core.num.Usize.trailing_zeros a
        let d ← lift (UScalar.cast .Usize b); f d) = f (word (Nat.clog 2 x)) := by
  have v : (word x).val = x := word_wide W (by omega)
  have d : Nat.clog 2 x ≤ 60 := (Nat.clog_le_iff_le_pow (by norm_num)).2 h2
  have e : (x - 1).log2 + 1 = Nat.clog 2 x := by
    rw [Nat.log2_eq_log_two]
    refine le_antisymm ?_ ((Nat.clog_le_iff_le_pow (by norm_num)).2 ?_)
    · refine Nat.succ_le_of_lt ((Nat.lt_clog_iff_pow_lt (by norm_num)).2 ?_)
      have := Nat.pow_log_le_self 2 (x := x - 1) (by omega)
      omega
    · have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (x - 1)
      rw [Nat.succ_eq_add_one] at this
      omega
  have p : 2 ^ Nat.clog 2 x ≤ 2 ^ 60 := Nat.pow_le_pow_right (by norm_num) d
  obtain ⟨a, ea, ha⟩ := spec_imp_exists (core.num.Usize.next_power_of_two_spec (word x) (by rw [v, if_neg (by omega), e, umax W]; omega))
  rw [v, if_neg (by omega), e] at ha
  have z : (List.range System.Platform.numBits).findIdx a.val.testBit = Nat.clog 2 x := by
    rw [show System.Platform.numBits = 64 from W, List.findIdx_eq (by simp; omega), ha]
    simp only [List.getElem_range, Nat.testBit_two_pow]
    exact ⟨by simp, fun j hj => by simp; omega⟩
  simp only [ea, bind_tc_ok, core.num.Usize.trailing_zeros, z, lift]
  congr 1
  refine word_eq ?_
  rw [UScalar.cast_val_eq]
  show (set (Nat.clog 2 x)).val % _ = _
  rw [set_val (by omega)]
  exact Nat.mod_eq_of_lt (by scalar_tac)

end Refine.SeedEngine.Batch.Build.Code
