import Refine.RangeKeys.Proof.Signed.Plan
/-! # The oracles of every call in the run that signs -/
noncomputable section
namespace Refine.RangeKeys.Signed.Tables
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Code Bridge Classical
open Refine.Nilas (label first used weights drawnVec)
open Witness (loud Nil nil_nil nil_zeros nil_ofFn nil_flatten then_nil loud_zero first_zero zeros_len calls_run first_row first_is
  listOf_encode Calm markOf)
open Refine.Nilas.Witness (firstRow)
open Honest (Published back giving drawn_giving back_short)
variable {P : Published} {sid : Bytes}

theorem marked_lengths : Lengths marked := by
  refine ⟨fun _ => zeros_len _, fun _ _ y h => ?_, fun _ _ => zeros_len _, fun _ _ k h => ?_, fun _ k h => ?_, fun _ _ _ _ σ h => ?_,
    fun _ _ _ _ σ h => ?_, fun _ _ _ _ h => (of_decide_eq_true h).le⟩ <;> cases h
  · exact ⟨zeros_len _, zeros_len _⟩
  · exact ⟨(zeros_len _).le, by simp⟩
  · exact ⟨zeros_len _, nofun⟩
  · exact (zeros_len _).le
  · exact zeros_len _
theorem quad_ok (h : Wide) : quad.Ok := by
  refine ⟨h, by decide, by decide, .inr rfl, by decide, rfl, first_is.2, fun t ht => ?_, ?_, fun k hk => ?_,
    fun _ _ _ => List.length_replicate, marked_lengths, calls_run⟩
  · obtain ⟨w, e, hw⟩ := spec_imp_exists (Refine.Nilas.params_row_spec t)
    rw [show t.val = 2 from ht] at hw
    rw [e, Option.some.inj (hw.symm.trans first_row)]
  · have : firstRow.cap.val = 4640 := first_is.2.2.2.2.2.2.2.2.1
    exact ⟨le_rfl, by show 1 ≤ firstRow.cap.val; omega, by decide, by decide⟩
  · obtain ⟨i, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hk
    exact List.length_replicate
theorem drawn (i : Fin 4) : k i ∈ quad.keygen.support := (PMF.mem_support_map_iff ..).2 ⟨i, PMF.mem_support_uniformOfFintype i, rfl⟩
theorem listed : quad.listed P.a (fun i => (k i).1) = keyOf := funext fun i => by
  unfold Setting.listed; split
  · rename_i c; rw [Finset.mem_singleton.1 c]
  · rfl
theorem group (h : Wide) : ∃ grp, GroupIs grp (g P) := by
  have ok := quad_ok h
  have runs := ok.runs _ ((plain_based (a := P.a)).lengths ok)
  obtain ⟨r, hr, is⟩ := group_made ok P.a k drawn
  obtain ⟨wf, lo⟩ := listOf_encode (set := 87) (.inr rfl) rfl (t := 2) (n := 4) (last := 0) (by omega) (by norm_num)
    keyOf fun _ => List.length_replicate
  have eL : Refine.Nilas.encodeList quad.no (g P).L = Refine.Nilas.encodeList 87 ⟨2, 4, 0, List.ofFn keyOf⟩ := by
    rw [← listed (P := P)]; rfl
  obtain ⟨v, hv, e⟩ := spec_imp_exists (vec_spec (Refine.Nilas.encodeList quad.no (g P).L) (by
    have w : 2 ^ 62 ≤ Usize.max := h
    have fl := Bridge.flatten_length keyOf (m := 2592) fun _ => List.length_replicate
    rw [eL, Refine.Nilas.encodeList]
    simp only [nilas_le, List.length_append, le_length, fl]; omega))
  obtain ⟨r', hr', hs⟩ := spec_imp_exists ((groups (based quad P.a)).1 (X := quad.X (based quad P.a)) quad.domain v.deref h runs)
  rw [Refine.Nilas.Code.value_ok hv, Option.getD_some, Refine.Nilas.Code.value_ok hr'] at hr
  cases hr
  have nd : (List.ofFn keyOf).Nodup := List.nodup_ofFn.2 fun i j e => by
    have := congrArg Fin.val ((List.replicate_inj.1 e).2.resolve_left (by norm_num))
    have hi := i.isLt; have hj := j.isLt
    simp only [Fin.val_ofNat] at this
    exact Fin.ext (by omega)
  simp only [deref_val, e, eL, lo, wf, nd, not_true_eq_false, if_false] at hs
  obtain ⟨grp, rfl, -⟩ := (if_neg (by norm_num)).mp hs
  exact ⟨grp, is grp rfl⟩

theorem Q_g {l : Bytes} (h1 : l ≠ label "range-keys/commit") (h2 : l ≠ label "range-keys/draw") (h3 : l ≠ label "range-keys/rho")
    (x : Bytes) : (Q P sid).g l x = loud.g l x := by
  simp only [Q, tabled, based, if_neg h1, if_neg h2, if_neg h3]; rfl
theorem Q_zero (s : String) (x : Bytes) (h : (label s ≠ label "range-keys/commit" ∧ label s ≠ label "range-keys/draw" ∧
    label s ≠ label "range-keys/rho") ∧ markOf (label s) = 0 ∧ label s ≠ label "range-keys/header" := by decide) :
    (Q P sid).g (label s) x = fun _ => 0 := by rw [Q_g h.1.1 h.1.2.1 h.1.2.2, loud_zero h.2.1 h.2.2]
theorem Q_values (l x : Bytes) (n : ℕ) : (Q P sid).values l x n = fun _ => 0 := by
  simp only [Q, tabled]
  split
  · cases named (Y := quad) sid x with
    | none => rfl
    | some e =>
      simp only [Option.elim_some]
      split
      · exact funext fun i => (nil_ofFn fun _ => rfl).get rfl i
      · rfl
  · rfl
theorem Q_gq (l x : Bytes) : (Q P sid).gq l x = 0 := by
  simp only [Q, tabled]
  split
  · cases named (Y := quad) sid x <;> rfl
  · rfl
theorem Q_commit (x : Bytes) : first ((Q P sid).g (label "range-keys/commit") x) 64 = zeros 64 := by
  simp only [Q, tabled, if_true]
  cases named (Y := quad) sid x with
  | none =>
    have e : (based quad P.a).g (label "range-keys/commit") x = fun _ => 0 := by
      simp only [based, if_neg (show label "range-keys/commit" ≠ label "range-keys/rho" by decide)]
      exact loud_zero (by decide) (by decide) x
    exact (congrArg (first · 64) e).trans (first_zero 64)
  | some e => exact (first_append _ _ List.length_ofFn).trans (List.ofFn_const 64 0)

/-! ## The guards change nothing -/

theorem guarded_Q {mark : Bytes → Bytes → Option (Bytes × Bytes × Vals)} (h : ∀ l x, ∀ e ∈ mark l x,
    (l = label "range-keys/dealer" ∨ l = label "range-keys/stream") ∧ Nil e.1 ∧ Nil e.2.1 ∧ Nil e.2.2) :
    guarded (Q P sid) mark = Q P sid := by
  have e1 : (guarded (Q P sid) mark).g = (Q P sid).g := funext fun l => funext fun x => by
    simp only [guarded]
    cases e : mark l x with
    | none => rfl
    | some y =>
      obtain ⟨a, b, c, -⟩ := h l x y e
      rw [Option.elim_some, then_nil b c]
      rcases a with rfl | rfl
      exacts [(Q_zero "range-keys/dealer" x).symm, (Q_zero "range-keys/stream" x).symm]
  have e2 : (guarded (Q P sid) mark).gq = (Q P sid).gq := funext fun l => funext fun x => by
    simp only [guarded]
    cases e : mark l x with
    | none => rfl
    | some y =>
      obtain ⟨-, -, c, -⟩ := h l x y e
      rw [Option.elim_some, then_nil nil_nil c, Q_gq]
      refine Prod.ext (funext fun i => ?_) (funext fun i => by simp)
      simpa [fix] using c.get rfl i.val
  have e3 : (guarded (Q P sid) mark).values = (Q P sid).values := funext fun l => funext fun x => funext fun n => by
    simp only [guarded]
    cases e : mark l x with
    | none => rfl
    | some y =>
      obtain ⟨-, -, c, d⟩ := h l x y e
      rw [Option.elim_some, then_nil nil_nil c, Q_values]
      split
      · exact funext fun i => d.get rfl i
      · exact funext fun i => by simp
  have : guarded (Q P sid) mark = { Q P sid with
    g := (guarded (Q P sid) mark).g, gq := (guarded (Q P sid) mark).gq, values := (guarded (Q P sid) mark).values } := rfl
  rw [this, e1, e2, e3]

/-- The first bytes of a table value. -/
theorem first_table {N n : ℕ} (h : n ≤ N) (f : ℕ → Fin 256) : first ((List.ofFn fun p : Fin N => f p.val)[·]!) n = first f n :=
  List.ext_getElem (by simp [first]) fun i hi _ => by
    have hi : i < n := by simpa [first] using hi
    simp [first, show i < N by omega]
theorem short_short (i a : ℕ) : size (short P i a).1 ≤ 4 ∧ size (short P i a).2 ≤ 4 := by
  unfold short; split_ifs
  exacts [P.short, back_short, ⟨size_zero.le.trans (Nat.zero_le _), size_zero.le.trans (Nat.zero_le _)⟩]
/-- The sampler gives the chosen vector. -/
theorem sam_eq (b : Fin quad.G.Λ) {x : Pair} (hx : size x.1 ≤ 4 ∧ size x.2 ≤ 4) :
    (quad.sam b fun p => giving (used (quad.scales b.val).1) (used (quad.scales b.val).2) x p.val) = x := by
  have u : ∀ w, used w ≤ 6 := fun w => (List.takeWhile_sublist _).length_le.trans (by simp)
  have e := first_table (N := 270336) (n := quad.reads b.val) (by
    have := u (quad.scales b.val).1; have := u (quad.scales b.val).2
    rw [Setting.reads]; omega) (giving (used (quad.scales b.val).1) (used (quad.scales b.val).2) x)
  obtain ⟨-, s1, s2, y1, y2, -⟩ := first_is.2
  have fw := @Refine.Nilas.Signs.first_weight
  have w : ((quad.scales b.val).1 0 = 1 ∧ 0 < used (quad.scales b.val).1) ∧ (quad.scales b.val).2 0 = 1 ∧ 0 < used (quad.scales b.val).2 := by
    unfold Setting.scales; split
    exacts [⟨fw s1, fw s2⟩, ⟨fw y1, fw y2⟩]
  simp only [Setting.sam, e]
  exact drawn_giving w.1 w.2 hx
theorem coins_x (i : Fin 4) (b : Fin quad.G.Λ) : (coins (T P) (κ, i, b)).x = short P i.val b.val := sam_eq b (short_short ..)
theorem share_eq (i l : Fin 4) (b : Fin quad.G.Λ) : (coins (T P) (κ, i, b)).share l =
    (0, modq (short P i.val b.val).1 + ((l.val + 1 : ℕ) : Fq) • (-(2 : Fq)⁻¹) • modq (short P i.val b.val).1) := by
  have e : (coins (T P) (κ, i, b)).share l = ((0 : _root_.RangeKeys.Op), modq (coins (T P) (κ, i, b)).x.1) +
      ∑ k : Fin 1, ((l.val + 1 : ℕ) : Fq) ^ (k.val + 1) •
        ((0 : _root_.RangeKeys.Op), (-(2 : Fq)⁻¹) • modq (short P i.val b.val).1) := rfl
  rw [e, coins_x, Fin.sum_univ_one, Fin.val_zero, zero_add, pow_one, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]
theorem holding_nil (i l : Fin 4) (h : i = 0 → l = 1) : Nil (holding (T P) κ i l) := by
  refine (nil_flatten fun b => ((nil_ofFn fun j => ?_).append (nil_ofFn fun j => ?_)).append (nil_ofFn fun j => ?_)).append
    (nil_ofFn fun j => ?_)
  · simp [_root_.RangeKeys.Full.poly, seedOf, T]
  · beta_reduce; rw [share_eq]; rfl
  · beta_reduce; rw [share_eq]
    by_cases z : i = 0
    · have two : (((1 : Fin 4).val + 1 : ℕ) : Fq) * (2 : Fq)⁻¹ = 1 := mul_inv_cancel₀ (a := (2 : Fq)) (by decide)
      rw [h z, smul_smul, mul_neg, two, neg_one_smul, add_neg_cancel]; rfl
    · rw [short, if_neg (show ¬ i.val = 0 from fun e => z (Fin.ext e)), Prod.fst_zero, modq_zero, smul_zero, smul_zero, add_zero]; rfl
  · simp [_root_.RangeKeys.Full.poly, T]
theorem streams_nil (l : Fin 4) (m : ℕ) : Nil (streamsOf (T P) P.a κ l fresh m) := by
  unfold streamsOf; split
  · rename_i lt
    split
    · rename_i c
      refine holding_nil _ _ fun z => Fin.ext ?_
      have c : 1 ≤ (m + 4 - (l.val + 1)) % 4 ∧ (m + 4 - (l.val + 1)) % 4 ≤ (4 - 1) / 3 := c
      have z : l.val = 0 := congrArg Fin.val z
      have : m - 1 < 4 := lt
      show m - 1 = 1; omega
    · exact nil_ofFn fun _ => rfl
  · exact nil_nil
theorem sealed_nil {O : Oracles} (h : O.encaps = loud.encaps) {L parts coins keys} (hc : Nil coins)
    (e : sealAll O (g P) L parts coins = .ok keys) (m : ℕ) : Nil keys[m]!.2 := by
  unfold sealAll at e; split at e <;> cases e
  by_cases c : m < 4
  · rw [parties_get _ (show m < (g P).n from c), sealFor]
    split
    · rw [h]; exact nil_zeros _
    · exact hc.cut _ _
  · rw [getElem!_neg _ m (by rw [List.length_map, Honest.parties_length]; exact c)]; exact nil_nil
theorem for_Q {s : State quad} (h : ∀ j, Calm (s.notes κ j)) (l : Fin 4) (x : Local) (c : Ask) :
    oraclesFor (T P) P.a k s κ l fresh x c = Q P x.sid := by
  unfold oraclesFor; split
  · refine guarded_Q fun l' z e he => ?_
    split at he
    · cases he; exact ⟨.inl (And.left ‹_›), nil_ofFn fun _ => rfl, nil_ofFn fun _ => rfl,
        (nil_flatten fun _ => nil_ofFn fun _ => rfl).append (nil_ofFn fun _ => rfl)⟩
    split at he <;> cases he
    refine ⟨.inr (And.left ‹_›), nil_nil, ?_, streams_nil _ _⟩
    unfold secretsOf; dsimp only
    cases e : (_ >>= _ : Except range_keys.Abort _) with
    | error => exact nil_nil
    | ok keys =>
      obtain ⟨L, -, e⟩ := bind_ok e
      exact sealed_nil (O := based quad P.a) (coins := fresh.coins) rfl (nil_ofFn fun _ => rfl) e _
  · refine guarded_Q fun l' z e he => ?_
    obtain ⟨k, hk, he⟩ := Option.mem_bind_iff.1 he
    split at he <;> cases he
    dsimp only at hk
    split at hk
    · exact ⟨.inr (And.left ‹_›), nil_nil, h _ _ k hk⟩
    · cases hk
  · rfl

end Refine.RangeKeys.Signed.Tables
