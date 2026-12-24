import Refine.GraupelKeygen.Proof.Base
import Refine.MoulinUnaided.Proof.Driver
import Refine.MoulinUnaided.Proof.ToolsFields
/-! # The lists of claims and groups, the fields of rounds, and vectors on bytes -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ RQ chainPrimes)
open _root_.Graupel.Keygen.Checks (prime primeQ digit)
open Refine.GraupelFhe (Limbs IsRing)
variable [X : graupel_keygen.Ext] {U : Outside}

omit X in theorem rows_at {v : List graupel_fhe.table.Row} (h : List.Forall₂ RowIs v shapes) {r : ℕ} (hr : r < 72) :
    ∃ h' : r < v.length, RowIs v[r] (shape r) := by
  have l := h.length_eq; rw [shapes_length] at l
  refine ⟨by omega, ?_⟩
  have := (List.forall₂_iff_get.1 h).2 r (by omega) (by rw [shapes_length]; omega)
  rwa [shape, List.getD_eq_getElem _ _ (by rw [shapes_length]; omega)]
omit X in theorem shapes_eq : shapes = upTo 72 shape := by
  refine List.ext_getElem (by simp [shapes_length]) fun i h _ => ?_
  simp [shape, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

omit X in theorem fips_q : graupel.fips.Q ⦃ x => x.val = q ⦄ := by unfold graupel.fips.Q mldsa.ring.Q; simp [q]
omit X in theorem fips_k : graupel.fips.LEN_K ⦃ x => x.val = 1536 ⦄ := by unfold graupel.fips.LEN_K; step*

/-! ## Claims -/
omit X in theorem digits_spec (p : U64) (hp : 0 < p.val ∧ p.val < 2 ^ 30) : claims.digits p ⦃ d => d.val = Nat.clog 3 p.val ⦄ := by
  unfold claims.digits claims.digits_loop
  refine loop.spec_decr_nat (fun x => p.val - x.2.val) (fun x => x.2.val = 3 ^ x.1.val ∧ x.1.val ≤ Nat.clog 3 p.val) _ _ _ ?_ (by simp)
  rintro ⟨d, w⟩ ⟨h1, h2⟩
  dsimp only at h1 h2
  have pos : 0 < w.val := by rw [h1]; positivity
  have := usize_big
  have lt : d.val < 3 ^ d.val := Nat.lt_pow_self (by norm_num)
  simp only [claims.digits_loop.body]
  split
  · have c : w.val < p.val := by scalar_tac
    step as ⟨d', hd⟩; step as ⟨w', hw⟩
    have := (Nat.lt_clog_iff_pow_lt (b := 3) (by norm_num)).2 (h1 ▸ c)
    refine ⟨?_, ?_, ?_⟩ <;> first | omega | (rw [hw, hd, pow_succ]; omega)
  · have c : p.val ≤ w.val := by scalar_tac
    exact (spec_ok _).2 (le_antisymm h2 ((Nat.clog_le_iff_le_pow (by norm_num)).2 (h1 ▸ c)))
def claimOf (c : upload.Claim) : ℕ × ℕ × Bool := (c.prime.val, c.digits.val, c.on_shares)
omit X in theorem add_spec (out : alloc.vec.Vec upload.Claim) (p : U64) (n : Usize) (b : Bool) (hp : 0 < p.val ∧ p.val < 2 ^ 30)
    (ho : out.val.length + n.val ≤ 2 ^ 20) : claims.add out p n b ⦃ v =>
      v.val.map claimOf = out.val.map claimOf ++ List.replicate n.val (p.val, Nat.clog 3 p.val, b) ⦄ := by
  unfold claims.add claims.add_loop
  refine spec_bind (digits_spec p hp) fun d hd => ?_
  refine index_loop _ (fun k (v : alloc.vec.Vec upload.Claim) =>
    v.val.map claimOf = out.val.map claimOf ++ List.replicate k (p.val, Nat.clog 3 p.val, b)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' v hi e hv
    have hl : v.val.length = out.val.length + i.val := by simpa using congrArg List.length hv
    have := usize_big
    simp only [claims.add_loop.body, e, bind_tc_ok]
    step as ⟨w, hw⟩
    exact ⟨_, rfl, by rw [hw, List.map_append, hv, List.replicate_succ', List.append_assoc]; simp [claimOf, hd]⟩
  · rintro it it' v e hv
    simp only [claims.add_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, hv⟩
omit X in theorem primes_spec (rows : Slice graupel_fhe.table.Row) (h : List.Forall₂ RowIs rows.val shapes) :
    claims.primes rows ⦃ v => nats v.val = chainPrimes ⦄ := by
  have kinds : (∀ r < 24, (shape r).kind = .SigningKey ∨ (shape r).kind = .Zero ∨ (shape r).kind = .Lock) ∧
      (shape 24).kind = .Relinearize ∧ (shape 24).primes = chainPrimes := by decide +kernel
  unfold claims.primes claims.primes_loop
  refine spec_bind (Pₘ := fun r : Usize => r.val = 24) ?_ fun r hr => ?_
  · refine loop.spec_decr_nat (fun x : Usize => 24 - x.val) (fun x => x.val ≤ 24) _ _ _ ?_ (by simp)
    intro r hr
    obtain ⟨hl, k, -⟩ := rows_at h (r := r.val) (by omega)
    have := usize_big
    simp only [claims.primes_loop.body]
    step as ⟨x, hx⟩
    rw [← hx] at k
    rcases Nat.lt_or_eq_of_le hr with c | c
    · rcases kinds.1 _ c with e | e | e <;> rw [k, e] <;> step* <;> omega
    · rw [k, c, kinds.2.1]; exact (spec_ok _).2 c
  · obtain ⟨hl, -, -, k, -⟩ := rows_at h (r := r.val) (by omega)
    step as ⟨x, hx⟩
    obtain ⟨s', e, he⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU64.clone) (s := x.primes.slice) fun _ _ => rfl)
    have : alloc.vec.CloneVec.clone core.clone.CloneU64 x.primes = ok x.primes := by simp [alloc.vec.CloneVec.clone, e, ← he]
    rw [this, spec_ok, hx, k, hr, kinds.2.2]
omit X in theorem claimsAre_iff {l : List upload.Claim} :
    ClaimsAre l ↔ l.map claimOf = upTo 248 fun n => ((target n).p, (target n).digits, decide (188 ≤ n)) := by
  rw [ClaimsAre, upTo, ← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  simp only [claimOf, Prod.mk.injEq]; rfl
@[step] theorem claims_spec (h : Forms U) : claims.claims ⦃ v => ClaimsAre v.val ⦄ := by
  let one (b : Bool) (n p : ℕ) := List.replicate n (p, Nat.clog 3 p, b)
  have whole : chainPrimes.flatMap (fun p => one false (if p < 2 ^ 27 then 6 else 5) p) ++ one false 6 q ++
      (List.range 6).flatMap (fun i => one true 10 (GraupelFhe.prime i)) =
      upTo 248 fun n => ((target n).p, (target n).digits, decide (188 ≤ n)) := by decide +kernel
  have := consts
  unfold claims.claims claims.claims_loop0 claims.claims_loop1
  refine spec_bind h.rows fun rows hr => spec_bind (primes_spec _ (by simpa using hr)) fun chain hc => ?_
  have lc : chain.val.length = 34 := by have := congrArg List.length hc; rwa [nats_length] at this
  refine spec_bind (Pₘ := fun v => v.val.map claimOf = chainPrimes.flatMap fun p => one false (if p < 2 ^ 27 then 6 else 5) p) ?_ fun v hv => ?_
  · refine index_loop _ (fun k (v : alloc.vec.Vec upload.Claim) => v.val.length ≤ 6 * k ∧ v.val.map claimOf =
      (nats (chain.val.take k)).flatMap fun p => one false (if p < 2 ^ 27 then 6 else 5) p) _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
    · rintro i it it' v hi e ⟨hl, hv⟩
      have hi' : i.val < chain.val.length := by simpa using hi
      simp only [claims.claims_loop0.body, e, bind_tc_ok]
      step as ⟨p, hp⟩; step as ⟨p', hp'⟩
      have fine := chain_fine p.val (List.mem_cons_of_mem _ (hc ▸ hp ▸ List.mem_map_of_mem (List.getElem_mem hi')))
      refine spec_bind (Pₘ := fun n : Usize => n.val = if p.val < 2 ^ 27 then 6 else 5) ?_ fun n hn => ?_
      · unfold claims.on_rows
        step as ⟨b, hb⟩
        have : b.val = 2 ^ 27 := by rw [hb]; simp [U64.size, U64.numBits, UScalarTy.numBits]
        have e' : p' = p := by rw [hp, hp']
        split <;> rw [spec_ok] <;> split <;> scalar_tac
      · refine spec_bind (add_spec v p n false (by omega) (by split at hn <;> omega)) fun w hw => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
        · have := congrArg List.length hw; simp at this; split at hn <;> omega
        · rw [hw, hv, take_succ_nats _ hi', List.flatMap_append, ← hp, hn]; simp [one]
    · rintro it it' v e ⟨-, hv⟩
      simp only [claims.claims_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨v, rfl, by rw [hv, ← hc]; simp⟩
  · have lv : v.val.length = 182 := by
      have := congrArg List.length hv; rw [List.length_map] at this; rw [this]; decide +kernel
    refine spec_bind fips_q fun p hp => spec_bind (add_spec v p _ false (by rw [hp]; norm_num) (by omega)) fun w hw => ?_
    have lw : w.val.length = 188 := by have := congrArg List.length hw; simp at this; omega
    refine index_loop _ (fun k (x : alloc.vec.Vec upload.Claim) => x.val.length = 188 + 10 * k ∧ x.val.map claimOf =
      w.val.map claimOf ++ (List.range k).flatMap fun i => one true 10 (GraupelFhe.prime i)) _ _ _ _ (by simp) (by simp [lw]) ?_ ?_
    · rintro i it it' x hi e ⟨hl, hx⟩
      have hi' : i.val < 6 := by omega
      obtain ⟨e1, e2, e3⟩ := Refine.Graupel.primes_val i hi'
      rw [getElem!_pos _ _ (by scalar_tac)] at e1
      simp only [claims.claims_loop1.body, e, bind_tc_ok]
      step as ⟨a, ha⟩
      rw [← ha] at e1
      refine spec_bind (add_spec x a _ true (by omega) (by omega)) fun y hy => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
      · have := congrArg List.length hy; simp at this; omega
      · rw [hy, hx, List.range_succ, List.flatMap_append, e1, this.2.2.2.2.2.2.2.2.2.2.1]; simp [one]
    · rintro it it' x e ⟨-, hx⟩
      simp only [claims.claims_loop1.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨x, rfl, claimsAre_iff.2 ?_⟩
      rw [hx, hw, hv, hp, this.2.2.2.2.2.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.2.2.2.2.2.2, ← whole]
omit X in theorem ClaimsAre.at {l : List upload.Claim} (h : ClaimsAre l) {c : ℕ} (hc : c < 248) : ∃ h' : c < l.length, ClaimIs l[c] c := by
  have e := h.length_eq; rw [List.length_range] at e
  exact ⟨by omega, by simpa using (List.forall₂_iff_get.1 h).2 c (by omega) (by simpa using hc)⟩
@[step] theorem digit_counts_spec (h : Forms U) : claims.digit_counts ⦃ v => nats v.val = upTo 248 fun c => (target c).digits ⦄ := by
  unfold claims.digit_counts claims.digit_counts_loop
  refine spec_bind (claims_spec h) fun all ha => ?_
  have la : all.val.length = 248 := by simpa using ha.length_eq
  refine index_loop _ (fun k (v : alloc.vec.Vec Usize) => nats v.val = upTo k fun c => (target c).digits) _ _ _ _ (by simp) rfl ?_ ?_
  · rintro i it it' v hi e hv
    have hi' : i.val < 248 := by simpa [la] using hi
    obtain ⟨hl, -, k, -⟩ := ha.at hi'
    have lv : v.val.length = i.val := by simpa using congrArg List.length hv
    have := usize_big
    simp only [claims.digit_counts_loop.body, e, bind_tc_ok]
    step as ⟨c, hc⟩; step as ⟨w, hw⟩
    exact ⟨_, rfl, by rw [hw, nats_append, hv, upTo_succ, ← k, hc]; rfl⟩
  · rintro it it' v e hv
    simp only [claims.digit_counts_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, by simpa [la] using hv⟩
omit X in theorem digits_of_spec (x : Slice upload.Claim) (a n : ℕ) (h : List.Forall₂ ClaimIs x.val (List.range' a n)) (hn : a + n ≤ 248) :
    claims.digits_of x ⦃ r => firstDigit a + r.val = firstDigit (a + n) ⦄ := by
  have lx : x.val.length = n := by simpa using h.length_eq
  unfold claims.digits_of claims.digits_of_loop
  refine index_loop _ (fun k (s : Usize) => firstDigit a + s.val = firstDigit (a + k) ∧ s.val ≤ 19 * k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' s hi e ⟨hs, hb⟩
    have hi' : i.val < n := by simpa [lx] using hi
    have hx : i.val < x.val.length := by omega
    have k : ClaimIs (x.val[i.val]'hx) (a + i.val) := by simpa using (List.forall₂_iff_get.1 h).2 i hx (by simpa using hi')
    have := (target_fine (a + i.val) (by omega)).2.2.1
    have := usize_big
    have d := k.2.1
    simp only [claims.digits_of_loop.body, e, bind_tc_ok]
    step as ⟨c, hc⟩
    rw [← hc] at d
    step as ⟨w, hw⟩
    exact ⟨_, rfl, by rw [← Nat.add_assoc, firstDigit_succ]; omega, by omega⟩
  · rintro it it' s e ⟨hs, -⟩
    simp only [claims.digits_of_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨s, rfl, by simpa [lx] using hs⟩
omit X in theorem group_spec (seed : Bool) (n f : Usize) (hn : n.val < 20) : claims.group seed n f ⦃ a => nats a.val =
    if seed then [51 + n.val, 0] else [f.val / 61440, f.val % 61440 / 15360] ⦄ := by
  have := consts; have := usize_big
  unfold claims.group
  cases seed <;> simp only [Bool.false_eq_true, if_true, if_false] <;> step* <;> simp [nats, *]
@[step] theorem groups_spec (h : Forms U) : claims.groups ⦃ v => GroupsAre v.val ⦄ := by
  unfold claims.groups claims.groups_loop
  refine spec_bind h.rows fun rows hr => ?_
  have lr : rows.val.length = 72 := by rw [hr.length_eq, shapes_length]
  refine index_loop _ (fun k (x : alloc.vec.Vec (Array Usize 2#usize) × Usize) => x.2.val = filled k ∧ x.2.val ≤ 61440 * k ∧
    x.1.val.map (nats ·.val) = upTo k fun r => [offset r / 61440, offset r % 61440 / 15360]) _ _ _ (_, _) (by simp) ⟨rfl, by simp, rfl⟩ ?_ ?_
  · rintro i it it' ⟨v, f⟩ hi e ⟨hf, hb, hv⟩
    dsimp only at hf hb hv
    have hi' : i.val < 72 := by simpa [lr] using hi
    obtain ⟨hl, k1, k2, -, k4⟩ := rows_at hr hi'
    obtain ⟨-, -, s3, -, s5, -⟩ := shape_fine _ hi'
    have lv : v.val.length = i.val := by simpa using congrArg List.length hv
    have := usize_big
    simp only [claims.groups_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    rw [← hx] at k1 k2 k4
    refine spec_bind (Pₘ := fun b : Bool => b = decide ((shape i.val).kind = .Seed)) (by rw [← k1]; cases x.kind <;> simp) fun b hb' => ?_
    step as ⟨y, hy⟩
    have exy : y = x := by rw [hx, hy]
    subst exy
    refine spec_bind (group_spec b _ f (by omega)) fun a ha => ?_
    step as ⟨w, hw⟩
    refine spec_bind (Pₘ := fun c : Usize => c.val = if (shape i.val).kind = .Seed then 0 else (shape i.val).count) ?_ fun c hc => ?_
    · by_cases d : (shape i.val).kind = .Seed
      · simp [hb', d]
      · simp only [hb', d, decide_false, Bool.false_eq_true, if_false]
        step as ⟨z, hz⟩
        rw [hz, ← hx, k4]
    · have cb : c.val ≤ 61440 := by rw [hc, s5]; split_ifs <;> omega
      step as ⟨g, hg⟩
      refine ⟨_, rfl, by rw [filled, ← hf, ← hc]; exact hg, by dsimp only; omega, ?_⟩
      dsimp only
      rw [hw, List.map_append, hv, upTo_succ, offset_eq, List.map_singleton, ha, hb', k2, hf]
      by_cases d : (shape i.val).kind = .Seed <;> simp [d]
  · rintro it it' ⟨v, f⟩ e ⟨-, -, hv⟩
    simp only [claims.groups_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, by simpa [lr, GroupsAre] using hv⟩

/-! ## Fields -/
omit X in @[step] theorem first_spec (n : Usize) (hn : n.val ≤ 128) : rounds.first n ⦃ p => PartiesAre p (first n.val) ∧ p.kind = .KeyGen ⦄ := by
  unfold rounds.first
  step as ⟨v, hv⟩
  rw [Nat.mod_eq_of_lt (by omega)] at hv
  exact ⟨by simp [partiesOf, first, hv], by simp [Parties.Fine, first, hn]⟩
omit X in theorem below_spec (n : Usize) (m : U64) (hm : 2 ≤ m.val) : rounds.below n m ⦃ v => formOf v = .mod m.val n.val ⦄ := by
  unfold rounds.below
  refine spec_bind (Refine.Graupel.width_spec m (by omega)) fun b hb => (spec_ok _).2 ?_
  simp [formOf, Form.mod, hb, size_clog hm]
theorem list_spec' : rounds.list ⦃ v => formsOf v.val = formsQ 10 ⦄ := by
  have := consts
  unfold rounds.list rounds.list_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec moulin_core.pack.Vector) => formsOf v.val = upTo k fun i => .mod (GraupelFhe.prime i) 10)
    _ _ _ _ (by simp) rfl ?_ ?_
  · rintro i it it' v hi e hv
    have hi' : i.val < 6 := by omega
    obtain ⟨e1, e2, e3⟩ := Refine.Graupel.primes_val i hi'
    rw [getElem!_pos _ _ (by scalar_tac)] at e1
    simp only [rounds.list_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩; step as ⟨b, hb⟩; step as ⟨p, hp⟩
    rw [← hp] at e1
    refine spec_bind (below_spec b p (by omega)) fun f hf => spec_bind (push_form f (by simp [hv]; omega)) fun w hw =>
      (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hw, hv, upTo_succ, hf, e1, show b.val = 10 by scalar_tac]
  · rintro it it' v e hv
    simp only [rounds.list_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨v, rfl, ?_⟩
    rw [hv, this.2.2.2.2.2.2.2.2.2.2.2.1, formsQ]; simp only [primeQ_eq]; rfl
theorem of_all_spec (r : Usize) (ps : Parties) : rounds.of_all r ⦃ v => FieldsAre v.val ps (ofAll r.val) ⦄ := by
  have := consts
  have long : layout.LONG_MASKS.val = 256974 := by simp [global_simps]
  have echoes : rounds.CHECK_ECHOES.val = [.KeyCommit, .KeyOpen] := by simp [global_simps]
  unfold rounds.of_all
  split <;> rename_i e <;> try simp only [plumb]
  · rw [e]; step as ⟨i, hi⟩
    exact spec_bind (values_one (ps := ps) (by omega)) fun f hf => spec.ret (by rw [listed_val, ofAll, ← show i.val = At.long + 12 by simp only [At.long]; omega]; exact hf)
  · rw [e]; exact spec.ret .nil
  · rw [e]; step as ⟨i, hi⟩
    exact spec_bind (values_one (ps := ps) (by omega)) fun f hf => spec.ret (by rw [listed_val, ofAll, ← show i.val = 1024 by omega]; exact hf)
  · rw [e]
    exact spec_bind (values_one (ps := ps) (by omega)) fun f hf => spec_bind (empty_one (ps := ps) (a := "weights") rfl
      (fun _ z => by cases z) .Signers .Signers) fun g hg =>
      spec.ret (by rw [listed_val, ofAll, ← this.2.2.2.2.2.2.2.2.2.1]; exact hf.join hg (by simp))
  · rw [e]
    exact spec_bind (values_one (ps := ps) (by omega)) fun f hf => spec_bind list_spec' fun v hv =>
      spec_bind (new_one (ps := ps) .Listed nofun nofun (entry := formsQ 10) (by simpa using hv) (by simp [formsQ])
        (by unfold Form.Sane; decide +kernel)) fun g hg =>
      spec.ret (by rw [listed_val, ofAll, ← this.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hf.join hg (by simp))
  · rw [e]; step as ⟨x, hx⟩
    rw [show x = .KeyCommit by simp [hx, echoes]]
    simp only [moulin_mpc.rounds.check_commit, tests_val, LawfulMonad.bind_assoc]
    exact spec_bind (form_spec (by simp)) fun v hv => spec_bind (new_one (ps := ps) (.Echo .KeyCommit) nofun nofun (entry := [.bytes 81])
      (by simpa using hv) (by simp) (by simpa using (sane_small (by norm_num)).1)) fun f hf => spec.ret (by rw [listed_val]; exact hf)
  · rw [e]; step as ⟨x, hx⟩
    rw [show x = .KeyOpen by simp [hx, echoes]]
    simp only [moulin_mpc.rounds.check_open, LawfulMonad.bind_assoc]
    exact spec_bind opening_form_spec fun v hv => spec_bind (new_one (ps := ps) (.Echo .KeyOpen) nofun nofun (entry := [.bytes 64])
      (by simpa using hv) (by simp) (by simpa using (sane_small (by norm_num)).1)) fun f hf => spec.ret (by rw [listed_val]; exact hf)
  · rw [e]
    exact bytes_one (ps := ps) .Handed nofun nofun (by rw [tag_val]; norm_num) fun f hf => spec.ret (by rw [listed_val, ofAll, ← tag_val]; exact hf)
  · rw [ofAll]
    · exact spec_bind (values_one (ps := ps) (by omega)) fun f hf =>
        spec.ret (by rw [listed_val, ← this.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hf)
    all_goals assumption
theorem upload_forms_spec (h : Forms U) : rounds.upload ⦃ v => formsOf v.val = ofUploaders 24 ⦄ := by
  unfold rounds.upload rounds.upload_loop0
  refine spec_bind h.rows fun rows hr => ?_
  have lr : rows.val.length = 72 := by rw [hr.length_eq, shapes_length]
  let g (r : ℕ) : List Form := (shape r).primes.map (.mod · (shape r).count)
  refine spec_bind (Pₘ := fun v => formsOf v.val = limbForms) ?_ fun v hv => ?_
  · refine index_loop _ (fun k (v : alloc.vec.Vec moulin_core.pack.Vector) => (formsOf v.val).length ≤ 34 * k ∧
      formsOf v.val = (List.range k).flatMap g) _ _ _ _ (by simp) (by simp [formsOf]) ?_ ?_
    · rintro i it it' v hi e ⟨hl, hv⟩
      have hi' : i.val < 72 := by simpa [lr] using hi
      obtain ⟨hl', -, -, k3, k4⟩ := rows_at hr hi'
      obtain ⟨-, s2, -, s4, -⟩ := shape_fine _ hi'
      simp only [rounds.upload_loop0.body, e, bind_tc_ok]
      step as ⟨x, hx⟩
      rw [← hx] at k3 k4
      have lp : x.primes.val.length = (shape i.val).primes.length := by rw [← k3, nats_length]
      refine spec_bind (Pₘ := fun w => formsOf w.val = formsOf v.val ++ g i.val) ?_ fun w hw => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
      · unfold rounds.upload_loop0_loop0
        refine index_loop _ (fun k (w : alloc.vec.Vec moulin_core.pack.Vector) => k ≤ x.primes.val.length ∧ formsOf w.val =
          formsOf v.val ++ (nats (x.primes.val.take k)).map (.mod · (shape i.val).count)) _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
        · rintro j jt jt' w hj e' ⟨-, hw⟩
          have hj' : j.val < x.primes.val.length := by simpa using hj
          simp only [rounds.upload_loop0_loop0.body, e', bind_tc_ok]
          step as ⟨y, hy⟩; step as ⟨z, hz⟩
          rw [hy, hz, ← hx]
          step as ⟨p, hp⟩
          have fine := chain_fine p.val (List.mem_cons_of_mem _ (s4 _ (k3 ▸ hp ▸ List.mem_map_of_mem (List.getElem_mem hj'))))
          refine spec_bind (below_spec _ p (by omega)) fun f hf => spec_bind (push_form f (by simp [hw]; omega)) fun u hu =>
            (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
          rw [hu, hw, take_succ_nats _ hj', List.map_append, hf, k4, hp, List.append_assoc]; rfl
        · rintro jt jt' w e' ⟨-, hw⟩
          simp only [rounds.upload_loop0_loop0.body, e', bind_tc_ok]
          exact (spec_ok _).2 ⟨w, rfl, by rw [hw]; simp [g, ← k3]⟩
      · rw [hw, List.length_append]; simp only [g, List.length_map]; omega
      · rw [hw, hv, List.range_succ, List.flatMap_append]; simp
    · rintro it it' v e ⟨-, hv⟩
      simp only [rounds.upload_loop0.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨v, rfl, ?_⟩
      rw [hv, limbForms, shapes_eq, upTo, List.flatMap_map]; simp [lr, g]
  · refine spec_bind fips_k fun n hn => spec_bind fips_q fun p hp =>
      spec_bind (below_spec n p (by rw [hp]; norm_num)) fun f hf => spec_mono (push_form f (by rw [hv, limbForms_size.1]; norm_num)) fun w hw => ?_
    rw [hw, hv, hf, hn, hp, ofUploaders]
theorem projections_spec : rounds.projections ⦃ v => formsOf v.val = ofUploaders 26 ⦄ := by
  have := consts
  unfold rounds.projections rounds.projections_loop
  step as ⟨a, ha⟩; step as ⟨n, hn⟩
  refine index_loop _ (fun k (v : alloc.vec.Vec moulin_core.pack.Vector) => formsOf v.val = upTo k fun b => ⟨512, width b, 0⟩)
    _ _ _ _ (by simp) rfl ?_ ?_
  · rintro i it it' v hi e hv
    simp only [rounds.projections_loop.body, e, bind_tc_ok, moulin_core.pack.Vector.integers]
    refine spec_bind (Pₘ := fun w : U32 => w.val = width i.val) ?_ fun w hw => spec_bind (push_form _ (by simp [hv]; omega)) fun u hu =>
      (spec_ok _).2 ⟨_, rfl, by rw [hu, hv, upTo_succ]; simp [formOf, hw, this]⟩
    unfold projection.width width
    split
    · rw [if_pos (by scalar_tac)]; simp
    · rw [if_neg (by scalar_tac)]; step as ⟨g, hg⟩
      split
      · rw [if_pos (by scalar_tac)]; simp
      · rw [if_neg (by scalar_tac)]; simp
  · rintro it it' v e hv
    simp only [rounds.projections_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, by rw [hv, hn, ofUploaders]⟩
@[step] theorem of_uploaders_spec (h : Forms U) (r : Usize) : rounds.of_uploaders r ⦃ o =>
    o.map fieldOf = if r.val = 24 ∨ r.val = 26 then some (plain .summed (ofUploaders r.val) .signers .signers) else none ⦄ := by
  have a : rounds.UPLOAD.val = 24 ∧ rounds.PROJECT.val = 26 := by simp [global_simps]
  have fin {v : alloc.vec.Vec _} {fs} (hv : formsOf v.val = fs) : (do
      let f ← moulin_mpc.wire.Field.new .Summed (alloc.vec.Vec.deref v)
      ok (some f)) ⦃ o => o.map fieldOf = some (plain .summed fs .signers .signers) ⦄ :=
    spec_bind (new_spec _ _) fun f ⟨e1, e2, e3, e4, e5⟩ => (spec_ok _).2 (by simp [fieldOf, plain, sideOf, e1, e2, e3, e4, e5, hv])
  unfold rounds.of_uploaders
  split
  · have e : r.val = 24 := by scalar_tac
    rw [e, if_pos (.inl rfl)]; exact spec_bind (upload_forms_spec h) fun v hv => fin hv
  · split
    · have e : r.val = 26 := by scalar_tac
      rw [e, if_pos (.inr rfl)]; exact spec_bind projections_spec fun v hv => fin hv
    · rw [if_neg (by scalar_tac)]; simp
omit X in theorem streamed_spec (i j t n : Usize) (C : Committee) (ht : t.val = C.T) (hn : n.val = C.N) (hi : i.val < n.val)
    (hj : j.val < n.val) (h : n.val ≤ 128) : rounds.streamed i j t n ⦃ b => b ↔ C.Streamed i.val j.val ⦄ := by
  have := usize_big
  unfold rounds.streamed Committee.Streamed
  split
  · have ne : j.val ≠ i.val := by scalar_tac
    step as ⟨a, ha⟩; step as ⟨b, hb⟩; step as ⟨c, hc⟩
    rw [← ht, ← hn, ← ha, ← hb, ← hc]; simp [ne]
  · have : j.val = i.val := by scalar_tac
    simp [this]
omit X in theorem travels_spec (i j t n : Usize) (C : Committee) (ht : t.val = C.T) (hn : n.val = C.N) (hi : i.val < n.val)
    (hj : j.val < n.val) (h : n.val ≤ 128) : rounds.travels i j t n ⦃ b => b ↔ C.Travels i.val j.val ⦄ := by
  unfold rounds.travels Committee.Travels
  split
  · have ne : j.val ≠ i.val := by scalar_tac
    exact spec_bind (streamed_spec i j t n C ht hn hi hj h) fun b hb => (spec_ok _).2 (by simp [ne, ← hb])
  · have : j.val = i.val := by scalar_tac
    simp [this]
omit X in theorem travels_count (C : Committee) (h : 1 ≤ C.T ∧ C.T ≤ C.N) {i} (hi : i < C.N) :
    ((Finset.range C.N).filter (C.Streamed i)).card = C.T - 1 ∧ ((Finset.range C.N).filter (C.Travels i)).card = C.N - C.T := by
  have m (j) (hj : j < C.N) : (j + C.N - i) % C.N = if i ≤ j then j - i else j + C.N - i := by
    split
    · rw [show j + C.N - i = j - i + C.N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  have a : (Finset.range C.N).filter (C.Streamed i) = Finset.Ico (i + 1) (min C.N (i + C.T)) ∪ Finset.range (i + C.T - C.N) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico, Committee.Streamed]
    refine ⟨fun ⟨x, y, z⟩ => ?_, fun x => ?_⟩
    · rw [m j x] at z; split at z <;> omega
    · have : j < C.N := by omega
      rw [m j this]; split <;> omega
  have b : (Finset.range C.N).filter (C.Travels i) = Finset.Ico (i + C.T) C.N ∪ Finset.Ico (i + C.T - C.N) i := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico, Committee.Travels, Committee.Streamed]
    refine ⟨fun ⟨x, y, z⟩ => ?_, fun x => ?_⟩
    · rw [m j x] at z; split at z <;> omega
    · have : j < C.N := by omega
      rw [m j this]; split <;> omega
  rw [a, b, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
  · simp only [Nat.card_Ico, Finset.card_range]; omega
  all_goals exact Finset.disjoint_left.2 fun j x y => by simp only [Finset.mem_Ico, Finset.mem_range] at x y; omega
omit X in theorem uploads_sane (r : ℕ) : (ofUploaders r).length ≤ 1397 ∧ len (ofUploaders r) < 2 ^ 29 ∧
    ∀ f ∈ ofUploaders r, f.Sane ∧ f.bits ≤ 38 := by
  unfold ofUploaders
  split
  · unfold Form.Sane; decide +kernel
  · unfold Form.Sane; decide +kernel
  · simp
/-! ## write and read -/
omit X in theorem write_cons (f fs v vs) : write (f :: fs) (v :: vs) = Wire.pack f.bits v ++ write fs vs := rfl
omit X in theorem read_cons (f : Form) (fs y) : read (f :: fs) y = f.read (y.take f.len) :: read fs (y.drop f.len) := rfl
omit X in theorem write_length {fs : List Form} {vs} (h : List.Forall₂ (fun (f : Form) (v : List ℕ) => v.length = f.count) fs vs) :
    (write fs vs).length = len fs := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [write_cons, List.length_append, ih, len_cons, length_pack, a]; rfl
omit X in theorem fits_write {fs : List Form} {vs}
    (h : List.Forall₂ (fun (f : Form) (v : List ℕ) => v.length = f.count ∧ ∀ x ∈ v, x < 2 ^ f.bits ∧ (f.modulus = 0 ∨ x < f.modulus)) fs vs) :
    Fits fs (write fs vs) ∧ read fs (write fs vs) = vs := by
  induction h with
  | nil => exact ⟨⟨rfl, .nil⟩, rfl⟩
  | @cons f v fs vs a _ ih =>
    have l : (Wire.pack f.bits v).length = f.len := by rw [length_pack, a.1]; rfl
    have r : f.read (Wire.pack f.bits v) = v := by rw [Form.read, ← a.1]; exact unpack_pack fun x hx => (a.2 x hx).1
    rw [write_cons, fits_cons, read_cons, List.take_left' l, List.drop_left' l, r, ih.2]
    exact ⟨⟨⟨by rw [r], by rw [r]; exact fun x hx => (a.2 x hx).2⟩, ih.1⟩, rfl⟩
omit X in theorem read_fits {fs : List Form} {y} (h : Fits fs y) : write fs (read fs y) = y ∧ List.Forall₂
    (fun (f : Form) (v : List ℕ) => v.length = f.count ∧ ∀ x ∈ v, x < 2 ^ f.bits ∧ (f.modulus = 0 ∨ x < f.modulus)) fs (read fs y) := by
  induction fs generalizing y with
  | nil => exact ⟨(List.length_eq_zero_iff.1 h.1).symm, .nil⟩
  | cons f fs ih =>
    obtain ⟨a, b⟩ := fits_cons.1 h
    rw [read_cons, write_cons, (ih b).1, ← a.1, List.take_append_drop]
    exact ⟨rfl, .cons ⟨by simp [Form.read], fun x hx => ⟨unpack_lt hx, a.2 x hx⟩⟩ (ih b).2⟩
omit X in theorem pack_flat {n : ℕ} (hn : n % 2 = 0) : ∀ (vs : List (List ℕ)), (∀ v ∈ vs, v.length = n ∧ ∀ x ∈ v, x < 2 ^ 28) →
    Refine.Graupel.pack (2 ^ 28) vs.flatten = (vs.map (Wire.pack 28)).flatten
  | [], _ => by simp [Refine.Graupel.pack, Rust.le]
  | v :: vs, h => by
    have a := h v List.mem_cons_self
    rw [List.flatten_cons, Refine.Graupel.pack_append _ _ (by rw [Refine.Graupel.size_pow, a.1]; omega) a.2,
      pack_flat hn vs fun w hw => h w (List.mem_cons_of_mem _ hw), pack_eq (by norm_num), bitsOf, Nat.clog_pow _ _ (by norm_num)]
    rfl
omit X in theorem limbBytes_write (n : ℕ) (hn : n % 2 = 0) (x : ℕ → ZQ) :
    Refine.GraupelReshare.limbBytes n x = write (formsQ n) (limbsQ n x) := by
  have bits : ∀ l : Fin 6, bitsOf (primeQ l) = 28 ∧ 0 < primeQ l ∧ primeQ l < 2 ^ 28 := by decide +kernel
  have e : (List.range 6).flatMap (fun i => (List.range n).map fun k => (x k).val % GraupelFhe.prime i) = (limbsQ n x).flatten := by
    simp only [limbsQ, primeQ_eq]; rfl
  rw [Refine.GraupelReshare.limbBytes, e, pack_flat hn, write, formsQ, limbsQ, List.map_ofFn]
  · exact congrArg _ (List.ext_getElem (by simp) fun i _ _ => by simp [Form.mod, bits])
  · intro v hv
    obtain ⟨l, rfl⟩ := List.mem_ofFn.1 hv
    refine ⟨by simp, fun y hy => ?_⟩
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hy
    exact (Nat.mod_lt _ (bits l).2.1).trans (bits l).2.2
omit X in theorem ofLimbs_val {r : ℕ → ℕ} (h : ∀ l : Fin 6, r l < primeQ l) (l : Fin 6) : (ofLimbs r).val % primeQ l = r l := by
  have key : ∀ l k : Fin 6, primeQ l ∣ Graupel.Q ∧ (Graupel.Q / primeQ k * Graupel.inverseMod (Graupel.Q / primeQ k) (primeQ k)) % primeQ l =
      if k = l then 1 else 0 := fun l k => by
    have : ∀ l k : Fin 6, primeQ l ∣ Graupel.Q ∧ (k ≠ l → primeQ l ∣ Graupel.Q / primeQ k) ∧ Nat.Coprime (Graupel.Q / primeQ l) (primeQ l) ∧
        1 < primeQ l := by decide +kernel
    obtain ⟨a, b, c, d⟩ := this l k
    refine ⟨a, ?_⟩
    split
    · subst k
      rw [← Nat.mod_eq_of_lt d, ← ZMod.natCast_eq_natCast_iff', Graupel.inverseMod, Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_one]
      exact ZMod.coe_mul_inv_eq_one _ c
    · exact Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_right (b ‹_›) _)
  rw [ofLimbs, ← Nat.cast_sum, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (key l l).1, Finset.sum_nat_mod,
    Finset.sum_congr rfl fun k _ => by rw [Nat.mul_mod, (key l k).2], Finset.sum_eq_single l (fun k _ e => by simp [e]) (by simp)]
  simp [Nat.mod_eq_of_lt (h l)]
end Refine.GraupelKeygen
