import Refine.GraupelKeygen.Proof.WeightsKey
import Refine.GraupelKeygen.Proof.WeightsLimbs
/-! # src/claims.rs: the weights and totals of the claims -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ RQ chainPrimes)
open _root_.Graupel.Keygen.Checks (prime primeQ digit)
open Refine.GraupelFhe (Limbs IsRing)
variable [X : graupel_keygen.Ext] {U : Outside}
set_option maxRecDepth 20000

/-- The tables that the claims read, for the matrix A. -/
def TablesAre (_ : Outside) (t : claims.Tables) (A : Mat) : Prop := ClaimsAre t.all.val ∧
  nats t.starts.val = (List.range 249).filter (fun c => c = 0 ∨ c = 248 ∨ (target c).p ≠ (target (c - 1)).p) ∧
  List.Forall₂ RowIs t.rows.val shapes ∧ GroupsAre t.groups.val ∧ ext.adjoint = ok t.adjoint ∧
  t.columns.val.length = 5 ∧ ∀ (c : Fin 5) (r : Fin 6), Below q (t.columns.val[c.val]!.val[r.val]!).val (A r c)
namespace Weigh
omit X in theorem claims_length {l} (h : ClaimsAre l) : l.length = 248 := by simpa using h.length_eq
omit X in theorem claims_get {l} (h : ClaimsAre l) {c} (hc : c < l.length) : ClaimIs l[c] c := by
  simpa using (List.forall₂_iff_get.1 h).2 c hc (by simpa using claims_length h ▸ hc)
omit X in theorem target_bounds {c} (hc : c < 248) : 2 ^ 22 < (target c).p ∧ (target c).p < 2 ^ 30 := (chain_fine _ (target_fine c hc).1).2
theorem _root_.Refine.GraupelKeygen.tables_spec (h : Lawful U) (ρ) : claims.Tables.new ρ ⦃ t => TablesAre U t (U.matrix (fixed 32 ρ.val)) ⦄ := by
  unfold claims.Tables.new
  step with claims_spec h.2.2.2.2 as ⟨all, hall⟩
  have la := claims_length hall
  refine spec_bind (Pₘ := fun s : alloc.vec.Vec Usize => nats s.val = (List.range 248).filter
    fun c => c = 0 ∨ c = 248 ∨ (target c).p ≠ (target (c - 1)).p) ?_ fun s hs => ?_
  · unfold claims.Tables.new_loop
    refine index_loop _ (fun k (x : alloc.vec.Vec Usize × U64) => nats x.1.val = (List.range k).filter
      (fun c => c = 0 ∨ c = 248 ∨ (target c).p ≠ (target (c - 1)).p) ∧ x.2.val = if k = 0 then 0 else (target (k - 1)).p) _ _ _ _ (by simp)
      ⟨by simp [nats], by simp⟩ ?_ ?_
    · rintro c it it' ⟨s, last⟩ hc0 e ⟨h1, h2⟩
      have hc : c.val < 248 := by simpa [la] using hc0
      dsimp only at h1 h2
      have ls : s.val.length ≤ c.val := by
        rw [← nats_length, h1]; exact (List.length_filter_le _ _).trans (by simp)
      have pos := target_bounds hc
      unfold claims.Tables.new_loop.body
      simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
      step as ⟨x, hx⟩
      have ex : x.prime.val = (target c).p := by rw [hx]; exact (claims_get hall (by omega)).1
      refine spec_bind (Pₘ := fun s' : alloc.vec.Vec Usize => nats s'.val = (List.range (c + 1)).filter
        fun c => c = 0 ∨ c = 248 ∨ (target c).p ≠ (target (c - 1)).p) ?_ fun s' hs' => ?_
      · rw [List.range_succ, List.filter_append, ← h1]
        split
        · step as ⟨o, ho⟩
          have : c.val = 0 ∨ c.val = 248 ∨ (target c).p ≠ (target (c - 1)).p := by
            by_cases c0 : c.val = 0
            · exact .inl c0
            · rw [if_neg c0] at h2; exact .inr (.inr (by scalar_tac))
          rw [ho, nats_append, List.filter_cons_of_pos (by simpa using this)]; rfl
        · have e' : x.prime.val = last.val := by scalar_tac
          have c0 : c.val ≠ 0 := fun c0 => by rw [if_pos c0] at h2; omega
          rw [if_neg c0] at h2
          rw [List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; omega)]
          simp
      · step as ⟨x', hx'⟩
        exact ⟨_, rfl, hs', by rw [if_neg (by omega), hx', ← hx, ex]; rfl⟩
    · rintro it it' ⟨s, last⟩ e ⟨h1, -⟩
      unfold claims.Tables.new_loop.body
      simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [vec_len_val, la] at h1⟩
  have ls : s.val.length ≤ 248 := by
    rw [← nats_length, hs]; exact (List.length_filter_le _ _).trans (List.length_range).le
  step as ⟨s1, hs1⟩
  step with h.2.2.2.2.rows as ⟨rows, hrows⟩
  step with groups_spec h.2.2.2.2 as ⟨groups, hg⟩
  obtain ⟨A, eA, -⟩ := spec_imp_exists h.2.2.2.2.pull
  rw [eA, bind_tc_ok]
  unfold claims.columns
  step with h.2.2.1.matrix ρ as ⟨m, hm⟩
  step as ⟨i, hi⟩
  have := row_val
  step as ⟨n, hn⟩
  step with columns_loop_spec m _ hm n (by rw [hn, hi, row_val]) as ⟨cols, hc⟩
  refine ⟨hall, ?_, hrows, hg, eA, hc.1, fun c r => hc.2 c r c.isLt⟩
  rw [hs1, nats_append, hs, show List.range 249 = List.range 248 ++ [248] from List.range_succ, List.filter_append]
  simp only [List.filter_singleton, true_or, or_true, decide_true, cond_true]
  exact congrArg (_ ++ [·]) ((vec_len_val all).trans la)
variable {t : claims.Tables} {p : claims.Public} {v : Public} {m : projection.Projection}
omit X in theorem on_t_val : claims.ON_T.val = 6 := by unfold claims.ON_T; rfl
theorem _root_.Refine.GraupelKeygen.halves_spec (h : Lawful U) (ht : TablesAre U t (U.matrix v.rho)) (hp : PublicIs p v) (c : Usize) (hc : c.val < 248) :
    claims.Tables.halves t p c ⦃ x => c.val < 182 → x.val.map halvesOf = upTo 72 (v.halves U (target c.val).p) ⦄ := by
  have la := claims_length ht.1
  have := on_t_val
  unfold claims.Tables.halves
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  split
  · step as ⟨x, hx⟩
    have ex : x.prime.val = (target c).p := by rw [hx]; exact (claims_get ht.1 (by omega)).1
    exact spec_mono (limbs_spec h _ _ x.prime (by rw [deref_val]; exact hp.table) hp.limbs (by rw [deref_val]; exact ht.2.2.1)) fun _ h _ => ex ▸ h
  · exact (spec_ok _).2 fun _ => by scalar_tac
theorem _root_.Refine.GraupelKeygen.on_shares_spec (h : Hashes U) (sid) (coin : Slice U64) (x : List Fp) (hc : Holding coin.val x) (hx : x.length = 12) (a k : Usize)
    (ha : a.val = 188) (hk : k.val < 60) : claims.on_shares sid coin a k ⦃ r => r.2.val = k.val / 10 ∧
      nats r.1.val = upTo 15360 fun j => (U.claim (bytes sid.val) x (188 + k.val) (primeQ (.ofNat 6 (k.val / 10))) j).val ⦄ := by
  have e10 : claims.ON_SHARES_EACH.val = 10 := by unfold claims.ON_SHARES_EACH; rfl
  have eo : draws.places.OPENING.val = 15360 := by unfold draws.places.OPENING; rfl
  unfold claims.on_shares
  step as ⟨l, hl⟩
  rw [e10] at hl
  step as ⟨i, hi⟩
  step as ⟨y, hy⟩
  have ey : y.val = primeQ (.ofNat 6 (k.val / 10)) := by
    rw [hy, Refine.Graupel.get_bang, Refine.Graupel.Residues.primes_get _ (by omega), primeQ_eq, hl, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
  step with h.claim sid coin x i _ y hc hx (by omega) eo.le
    (ey ▸ List.mem_cons_of_mem _ (prime_chain ▸ List.mem_ofFn.2 ⟨_, rfl⟩)) as ⟨z, hz⟩
  step as ⟨w, hw⟩
  subst hw
  step with alloc.slice.Slice.to_vec_spec core.clone.CloneU64 z.val.deref (fun _ _ => rfl) as ⟨o, ho⟩
  refine ⟨hl, ?_⟩
  rw [eo, ey, hi, ha] at hz
  rw [← hz, ← deref_val z.val, ho]; rfl

omit X in theorem WordsAre.split {a b : List U64} {n k : ℕ} {f} (h : WordsAre (a ++ b) n f) (ha : a.length = k) :
    WordsAre a k f ∧ WordsAre b (n - k) fun i => f (k + i) := by
  have hl := h.1
  rw [List.length_append] at hl
  refine ⟨⟨ha, fun i hi => ?_⟩, by omega, fun i hi => ?_⟩
  · rw [← h.2 i (by omega), getElem!_pos _ i (by omega), getElem!_pos _ i (by simp; omega), List.getElem_append_left]
  · dsimp only
    rw [← h.2 (k + i) (by omega), getElem!_pos _ i (by omega), getElem!_pos _ (k + i) (by simp; omega), List.getElem_append_right (by omega)]
    simp [ha]
omit X in theorem below_card (l : Fin 34) (b : ℕ) (hb : b ≤ 55) : below (fun b => decide (l ∈ holds (.ofNat 55 b))) b =
    (Finset.univ.filter fun i : Fin 55 => i.val < b ∧ l ∈ holds i).card := by
  refine (Finset.card_bij (fun (i : Fin 55) _ => i.val) (fun i hi => ?_) (fun _ _ _ _ h => Fin.ext h) fun i hi => ?_).symm
  · rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_range.2 hi.2.1, decide_eq_true (by rw [Fin.ofNat_val_eq_self]; exact hi.2.2)⟩
  · rw [Finset.mem_filter, Finset.mem_range] at hi
    have e : (Fin.ofNat 55 i).val = i := Nat.mod_eq_of_lt (by omega)
    exact ⟨.ofNat 55 i, Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega, of_decide_eq_true hi.2⟩, e⟩
omit X in theorem halves_fine (hp : PublicIs p v) (l : Fin 34) (halves : List _) (hh : halves.map halvesOf = upTo 72 (v.halves U (prime l))) :
    List.Forall₂ (fun h s => match halvesOf h with
      | none => prime l ∉ s.primes
      | some x => prime l ∈ s.primes ∧ ∀ y ∈ [x.1, x.2], y.length = s.count ∧ ∀ a ∈ y, a < prime l) halves shapes := by
  have hl : halves.length = 72 := by simpa using congrArg List.length hh
  refine List.forall₂_iff_get.2 ⟨hl.trans shapes_length.symm, fun r h1 h2 => ?_⟩
  have e : halvesOf halves[r] = v.halves U (prime l) r := by simpa [h1, upTo, hl ▸ h1] using congrArg (·[r]?) hh
  simp only [List.get_eq_getElem, ← shape_eq h2, e]
  by_cases c : prime l ∈ (shape r).primes
  · rw [Public.halves, if_pos c]
    refine ⟨c, fun y hy => ?_⟩
    rcases List.mem_pair.1 hy with rfl | rfl
    · have := limb_fine hp.limbs (hl ▸ h1) (List.idxOf_lt_length_of_mem c)
      rwa [List.getElem_idxOf] at this
    · exact half_fine _ _ (NeZero.pos _)
  · rw [Public.halves, if_neg c]; exact c
omit X in theorem total_spec (hp : PublicIs p v) (P' : U64) (n : ℕ) [NeZero n] (hn : P'.val = n) (small : n < 2 ^ 30) (alpha : alloc.vec.Vec U64)
    (beta : Slice U64) (α β : ℕ → ZMod n) (ha : WordsAre alpha.val 55 fun i => (α i).val) (hb : WordsAre beta.val 512 fun i => (β i).val)
    (total : U64) (ht : total.val ≤ n) (e : Usize) (he : e.val = 55) :
    claims.Tables.on_rows_loop ⟨0#usize, e⟩ p.projected P' alpha beta total ⦃ r =>
      (r.val : ZMod n) = total.val + ∑ b : Fin 55, α b * ∑ k : Fin 512, β k * v.shown b k ⦄ := by
  have pv := projection_val
  have h0 := NeZero.pos n
  have lp : p.projected.val.length = 55 * 512 := hp.shown.length
  let σ (b k : ℕ) : ℤ := v.shown (.ofNat 55 b) (.ofNat 512 k)
  unfold claims.Tables.on_rows_loop
  refine index_loop _ (fun b r => (r.val : ZMod n) = total.val + ∑ i ∈ Finset.range b, α i * ∑ k ∈ Finset.range 512, β k * σ i k ∧
    r.val ≤ (b + 1) * 2 ^ 30) _ _ _ _ (by simp) ⟨by simp, by simp; omega⟩ ?_ ?_
  · rintro b it it' r hb0 e' ⟨h1, h2⟩
    rw [he] at hb0
    have := ha.1
    unfold claims.Tables.on_rows_loop.body
    simp only [e', bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    rw [pv] at hi hi2
    step as ⟨s, s1, s2⟩
    have es : ints s.val = upTo 512 (σ b) := by
      refine List.ext_getElem (by rw [ints_length, upTo_length]; scalar_tac) fun k k1 k2 => ?_
      have hk : k < 512 := by simpa using k2
      have := Refine.Graupel.ints_get hp.shown (i.val + k) (by omega) (by omega)
      simp only [ints, s1, List.slice, List.getElem_map, List.getElem_take, List.getElem_drop, upTo_getElem, this, flat, σ]
      congr 1
      · exact Fin.ext (by simp only [Fin.coe_divNat, Fin.val_ofNat]; omega)
      · exact Fin.ext (by simp only [Fin.coe_modNat, Fin.val_ofNat]; omega)
    step with reduced_wide_spec s P' n hn small 512 _ es (fun _ _ => hp.short _ _) as ⟨pr, hpr⟩
    step as ⟨a, ea⟩
    step with dot_spec beta _ P' n hn small 512 β _ hb hpr.deref as ⟨d, hd⟩
    have ea' : a.val = (α b).val := by rw [ea, ha.get]
    have := mul_lt (ZMod.val_lt (α b)) (hd ▸ ZMod.val_lt _ : d.val < n) small
    have : a.val * d.val < 2 ^ 64 := by rw [ea']; omega
    step as ⟨x, hx⟩
    have : x.val < n := by rw [hx, hn]; exact Nat.mod_lt _ h0
    step as ⟨y, hy⟩
    refine ⟨_, rfl, ?_, by omega⟩
    rw [hy, Nat.cast_add, h1, Finset.sum_range_succ, add_assoc, hx, hn, ZMod.natCast_mod, Nat.cast_mul, ea', hd, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val]
  · rintro it it' r e' ⟨h1, -⟩
    unfold claims.Tables.on_rows_loop.body
    simp only [e', bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [h1, he, ← Fin.sum_univ_eq_sum_range (fun i => α i * ∑ k ∈ Finset.range 512, β k * σ i k) 55]
    refine congrArg _ (Finset.sum_congr rfl fun b _ => congrArg _ ?_)
    rw [← Fin.sum_univ_eq_sum_range (fun k => β k * σ b k) 512]
    exact Finset.sum_congr rfl fun k _ => by simp only [σ, Fin.ofNat_val_eq_self]
/-- The weights of a claim on rows, from its parts. -/
def rowWeight {n : ℕ} (α : Fin 55 → ZMod n) (β : Fin 512 → ZMod n) (η : ℕ → ZMod n) (x : Pulled n) (i : ℕ) : ZMod n :=
  if h : i < At.a then x.secrets ⟨i, h⟩ else if i < At.bits then -(α 54 * η (i - At.a) * weight (i - At.a))
  else if i < At.m then 0 else if i < At.m + 55 * 512 then α (.ofNat 55 ((i - At.m) / 512)) * β (.ofNat 512 (i - At.m))
  else if i < At.m2 then α 54 * β (.ofNat 512 (i - At.m)) * 2 ^ 16 else if i < At.gamma then 0
  else x.gamma (.ofNat 128 (i - At.gamma)) + α 54 * η (i - At.gamma) * 2 ^ 24
omit X in theorem weigh_rows (c : ℕ) (l : Fin 34) (Y) (hY : U.pull (prime l) (fun i : Fin 61440 => ∑ r, v.beta U c l r * v.entry U r i)
    (upTo 72 (v.halves U (prime l))) (v.alpha U c l) = Y) :
    (∀ i, (v.weigh U c (.rows l)).1 i = rowWeight (v.alpha U c l) (v.beta U c l) (fun i => ∑ r, v.beta U c l r * v.entry U r i) Y i) ∧
    (v.weigh U c (.rows l)).2 = ∑ b, v.alpha U c l b * ∑ r, v.beta U c l r * v.shown b r - Y.constant := by
  subst hY; exact ⟨fun _ => rfl, rfl⟩
omit X in theorem weights_eq {n : ℕ} (α : Fin 55 → ZMod n) (β : Fin 512 → ZMod n) (η : ℕ → ZMod n) (x : Pulled n) (i : ℕ) :
    (if At.m ≤ i ∧ i < At.m + 55 * 512 then α (.ofNat 55 ((i - At.m) / 512)) * β (.ofNat 512 ((i - At.m) % 512))
      else if At.m + 55 * 512 ≤ i ∧ i < At.m2 then α (.ofNat 55 54) * β (.ofNat 512 ((i - At.m) % 512)) * 2 ^ 16
      else if i < At.a then (if h : i < At.a then x.secrets ⟨i, h⟩ else 0) else if i < At.bits then -(α 54 * η (i - At.a) * weight (i - At.a))
      else if i < At.gamma then 0 else x.gamma (.ofNat 128 (i - At.gamma)) + α 54 * η (i - At.gamma) * 2 ^ 24) = rowWeight α β η x i := by
  have e (k : ℕ) : Fin.ofNat 512 (k % 512) = Fin.ofNat 512 k := Fin.ext (Nat.mod_mod _ _)
  simp only [e, rowWeight, At.a, At.bits, At.m, At.m2, At.gamma]
  split_ifs <;> first | rfl | omega
theorem on_rows_spec (h : Lawful U) (ht : TablesAre U t (U.matrix v.rho)) (hp : PublicIs p v) (hm : MatrixIs m (U.projection v.sid (v.coin 1)))
    (halves : Slice _) (c : Usize) (hc : c.val < 248) (l : Fin 34) (hl : target c.val = .rows l)
    (hh : halves.val.map halvesOf = upTo 72 (v.halves U (prime l))) :
    claims.Tables.on_rows t p m halves c ⦃ r => (WordsAre r.1.val At.long fun i => ((v.weigh U c.val (.rows l)).1 i).val) ∧
      r.2.val = (v.weigh U c.val (.rows l)).2.val ⦄ := by
  have la := claims_length ht.1
  have pv := projection_val
  have small : prime l < 2 ^ 30 := by have := (target_bounds hc).2; rwa [hl] at this
  have fine := halves_fine hp l _ hh
  have lh : halves.val.length = 72 := fine.length_eq.trans shapes_length
  obtain ⟨A, eA, law⟩ := spec_imp_exists h.2.2.2.2.pull
  obtain rfl : t.adjoint = A := by have := ht.2.2.2.2.1.symm.trans eA; simpa using this
  unfold claims.Tables.on_rows
  step as ⟨x, hx⟩
  have ex : x.prime.val = prime l := by rw [hx, (claims_get ht.1 (by omega)).1, hl]
  step with held_spec _ halves x.prime l ex (by rw [deref_val]; exact ht.2.2.2.1) lh (fun r hr => by
    have := (List.forall₂_iff_get.1 fine).2 r hr (fine.length_eq ▸ hr)
    simp only [List.get_eq_getElem, ← shape_eq (fine.length_eq ▸ hr), halvesOf] at this
    cases e : halves.val[r] <;> simp only [e, Option.map_none, Option.map_some] at this <;> simp [this]) as ⟨held, hheld⟩
  step with count_spec _ _ 55 (by omega) (by rw [deref_val]; exact hheld) as ⟨count, hcount⟩
  have := below_le (fun b => decide (l ∈ holds (.ofNat 55 b))) 55
  step with coin_spec p v 2#usize hp.omega (by simpa using hp.three) as ⟨s, hs, ls⟩
  step as ⟨n, hn⟩
  step with h.2.2.1.claim p.sid s _ c n x.prime hs ls hc (by omega)
    (ex ▸ List.mem_cons_of_mem _ (prime_chain ▸ List.mem_ofFn.2 ⟨_, rfl⟩)) as ⟨drawn, hd⟩
  have hd : WordsAre drawn.val.val n.val fun i => (v.drawn U c.val (prime l) i).val := by
    rw [wordsAre_iff, hp.sid, ex] at hd; exact hd
  step as ⟨d1, e1⟩
  subst e1
  step with spaced_spec _ _ _ 55 _ _ (by omega) (by rw [deref_val]; exact hheld) hd.deref (by omega) as ⟨alpha, ha⟩
  have ha : WordsAre alpha.val 55 fun b => (v.alpha U c.val l (.ofNat 55 b)).val := ha.congr fun b hb => by
    rw [Public.alpha, below_card l b hb.le]
    simp only [decide_eq_true_eq, Fin.lt_def, Fin.val_ofNat, Nat.mod_eq_of_lt hb]
    split <;> simp
  step as ⟨d2, e2⟩
  subst e2
  have := hd.1
  step as ⟨beta, b1, b2⟩
  have hb : WordsAre beta.val 512 fun k => (v.beta U c.val l (.ofNat 512 k)).val := ⟨by simp [b1]; omega, fun k hk => by
    dsimp only [Public.beta]
    rw [getElem!_pos _ k (by simp [b1]; omega), Fin.val_ofNat, Nat.mod_eq_of_lt hk]
    simp only [b1, List.getElem_drop]
    rw [hd.get, hcount, below_card l 55 le_rfl]
    simp only [Fin.is_lt, true_and]⟩
  step with transposed_spec hm beta _ main_val.le _ (wordsAre_iff.2 hb) (fun k _ => (ZMod.val_lt _).trans (by omega)) as ⟨tr, htr⟩
  step with reduced_spec _ x.prime (prime l) ex small _ _ (by rw [deref_val]; exact htr) as ⟨eta, he⟩
  let η (i : ℕ) : ZMod (prime l) := ∑ r, v.beta U c.val l r * v.entry U r i
  have he : WordsAre eta.val 61440 fun i => (η i).val := (main_val ▸ he).congr fun i hi => by
    congr 1
    rw [← Fin.sum_univ_eq_sum_range (fun k => entryOf (U.projection v.sid (v.coin 1)) k i * ((v.beta U c.val l (.ofNat 512 k)).val : ℤ)) 512,
      Int.cast_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [entry_eq v k.isLt hi, Fin.ofNat_val_eq_self, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, mul_comm]
  have hα : Below (prime l) alpha.deref.val (v.alpha U c.val l) := by
    have := below_words.2 ha.deref
    simpa only [Fin.ofNat_val_eq_self] using this
  step with law l x.prime _ _ _ _ halves _ _ ex (below_words.2 he.deref) hα (by rw [deref_val]; exact ht.2.2.1)
    (by rw [deref_val]; exact ht.2.2.2.1) fine as ⟨w, w1, w2, w3, w4⟩
  rw [hh] at w2 w3 w4
  generalize hY : U.pull (prime l) (fun i : Fin 61440 => η i) (upTo 72 (v.halves U (prime l))) (v.alpha U c.val l) = Y at w2 w3 w4
  let ξ (i : ℕ) : ZMod (prime l) := if h : i < At.a then Y.secrets ⟨i, h⟩ else 0
  let γ (i : ℕ) : ZMod (prime l) := Y.gamma (.ofNat 128 i)
  have w2 : WordsAre _ At.a fun i => (ξ i).val := (Below.words w2).congr fun i hi => by simp only [ξ, dif_pos hi]
  have w3 : WordsAre w.gamma.val 128 fun i => (γ i).val := below_words.1 (by simpa only [γ, Fin.ofNat_val_eq_self] using w3)
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at w1
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil] at w2
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := w1
  obtain ⟨p1, w2⟩ := w2.split l1
  obtain ⟨p2, w2⟩ := w2.split l2
  obtain ⟨p3, w2⟩ := w2.split l3
  obtain ⟨p4, w2⟩ := w2.split l4
  obtain ⟨p5, p6⟩ := w2.split l5
  step as ⟨g, hg⟩
  have := ha.1
  step as ⟨tie, htie⟩
  step with on_secrets_spec w _ tie x.prime (prime l) ex small ξ γ η (v.alpha U c.val l 54) (by rw [htie, ha.get, hg]; rfl) he.deref
    (p1.congr fun i _ => by rw [Nat.zero_add]) p2 (p3.congr fun i _ => by rw [← Nat.add_assoc])
    (p4.congr fun i _ => by rw [← Nat.add_assoc, ← Nat.add_assoc]) (p5.congr fun i _ => by rw [← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc])
    ⟨l6, fun i hi => (p6.2 i hi).trans (by simp only [← Nat.add_assoc])⟩ w3 as ⟨w0, hw0⟩
  simp only [Std.lift, alloc.vec.Vec.deref_mut, bind_tc_ok, Std.uncurry_apply_pair]
  step with on_masks_spec _ _ beta x.prime (prime l) ex small _ _ _ hw0 ha.deref hb as ⟨w', hw'⟩
  have := ZMod.val_lt Y.constant
  step as ⟨tot, htot⟩
  step as ⟨g', hg'⟩
  step as ⟨e55, h55⟩
  step with total_spec hp x.prime (prime l) ex small alpha beta _ _ ha hb tot (by omega) e55 (by omega) as ⟨tot', htot'⟩
  have := NeZero.pos (prime l)
  step as ⟨z, hz⟩
  refine ⟨hw'.congr fun i _ => congrArg ZMod.val ((weights_eq _ _ η Y i).trans ((weigh_rows c.val l Y hY).1 i).symm), ?_⟩
  · rw [(weigh_rows c.val l Y hY).2, hz, ex]
    refine val_of_cast ?_
    rw [htot', htot, ex, w4, Nat.cast_sub (by omega), ZMod.natCast_self, ZMod.natCast_zmod_val]
    simp only [Fin.ofNat_val_eq_self]
    ring
/-- The kind of a claim as a number. -/
def kindOf : Target → ℕ | .rows _ => 0 | .key => 1 | .shares l => 2 + l
omit X in theorem kind_target : ∀ c < 248, kindOf (target c) = if c < 182 then 0 else if c < 188 then 1 else 2 + (c - 188) / 10 := by
  decide +kernel
theorem _root_.Refine.GraupelKeygen.drawn_spec (h : Lawful U) (ht : TablesAre U t (U.matrix v.rho)) (hp : PublicIs p v) (hm : MatrixIs m (U.projection v.sid (v.coin 1)))
    (halves : Slice _) (c : Usize) (hc : c.val < 248) (hh : c.val < 182 → halves.val.map halvesOf = upTo 72 (v.halves U (target c.val).p)) :
    claims.Tables.drawn t p m halves c ⦃ r => nats r.1.val = upTo At.long (fun i => ((v.weigh U c.val (target c.val)).1 i).val) ∧
      r.2.val = (v.weigh U c.val (target c.val)).2.val ⦄ := by
  have la := claims_length ht.1
  have := on_t_val
  have kind := kind_target c.val hc
  simp only [wordsAre_iff]
  unfold claims.Tables.drawn
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  split
  · have c1 : c.val < 182 := by scalar_tac
    rw [if_pos c1] at kind
    cases e : target c.val with
    | rows l => exact on_rows_spec h ht hp hm halves c hc l e (by have := hh c1; rwa [e] at this)
    | key => simp [e, kindOf] at kind
    | shares l => simp [e, kindOf] at kind
  have c1 : ¬ c.val < 182 := by scalar_tac
  rw [if_neg c1] at kind
  split
  · rw [if_pos (by scalar_tac)] at kind
    cases e : target c.val with
    | rows l => simp [e, kindOf] at kind
    | key => exact on_t_spec h.2.2.1 hp _ (by rw [deref_val]; exact ⟨ht.2.2.2.2.2.1, fun c r _ => ht.2.2.2.2.2.2 c r⟩) c hc
    | shares l => simp only [e, kindOf] at kind; omega
  have c2 : ¬ c.val < 188 := by scalar_tac
  rw [if_neg c2] at kind
  cases e : target c.val with
  | rows l => simp only [e, kindOf] at kind; omega
  | key => simp only [e, kindOf] at kind; omega
  | shares l =>
    simp only [e, kindOf] at kind
    step with zeros_spec as ⟨w0, e0⟩
    step as ⟨k, hk⟩
    step as ⟨r, r1, r2⟩
    step with copy_spec w0 r _ 122880 15360 _ e0 r1 r2 (by simp only [At.long]; omega) as ⟨s, back, ls, hback⟩
    step with coin_spec p v 2#usize hp.omega (by simpa using hp.three) as ⟨s1, hs1, l1⟩
    step with on_shares_spec h.2.2.1 p.sid s1 _ hs1 l1 i2 k (by scalar_tac) (by scalar_tac) as ⟨y, lim, _, hy⟩
    have el : Fin.ofNat 6 (k.val / 10) = l := Fin.ext (by rw [Fin.val_ofNat]; scalar_tac)
    rw [el, wordsAre_iff, hp.sid, show 188 + k.val = c.val by scalar_tac] at hy
    step with core.slice.Slice.copy_from_slice.step_spec _ s _ (ls.trans hy.deref.1.symm) as ⟨s3, es⟩
    have e1 := hback _ _ hy.deref
    refine ⟨es ▸ e1.congr fun i _ => ?_, ZMod.val_zero.symm⟩
    show _ = (if At.ok ≤ i ∧ i < At.g then v.drawn U c.val (primeQ l) (i - At.ok) else 0).val
    simp only [At.ok, At.g]
    split_ifs <;> first | rfl | omega | exact ZMod.val_zero.symm
end Weigh
end Refine.GraupelKeygen
