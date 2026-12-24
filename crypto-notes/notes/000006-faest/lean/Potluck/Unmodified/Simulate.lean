import Potluck.Unmodified.Hybrid
import Potluck.Threshold.Key
/-! The real game against the simulator with a signer on uniform coins. -/
namespace Faest.Unmodified
open Prog hiding pure bind
open Thr (ex val ex_bind ex_pure ex_unif ex_val ex_ask samples_random samples_bits noCoin_digest)
open Thr.KeyCheck (Below Shares check below_check below_const below_avg below_ex)
variable {G : Group} {α β : Type} (H : Query → G.C.Ans) (corrupt : List G.Party) (k : G.C.Key) (pk : PK G.C.P)

theorem ex_mapList {f : α → Prog G.C.O β} (h : ∀ a, NoCoin (f a)) (l g) : ex H (mapList f l) g = g (l.map fun a => val H (f a)) := by
  induction l generalizing g with
  | nil => rfl
  | cons a l ih => simp only [mapList, ex_bind, ex_val H (h a), ih, ex_pure, List.map_cons]

def OneDigest (ms : List Bits) : Prop := ∀ m ∈ ms, val H (G.C.digest pk m) = val H (G.C.digest pk (ms.headD []))

open Classical in
theorem ex_agreed (Q ms f) : ex H (agreed pk Q ms) f =
    f (if Q.toList.Nodup ∧ OneDigest H pk ms then some (val H (G.C.digest pk (ms.headD []))) else none) := by
  simp only [agreed, bind_eq, pure_eq, ex_bind, ex_pure, ex_val H (noCoin_digest _ _ _), ex_mapList H (noCoin_digest _ _),
    List.all_eq_true, decide_eq_true_eq, List.forall_mem_map, OneDigest]
  congr

theorem ex_box (mu x f) : ex H (box pk mu x) f = avg fun ω : G.K =>
    if ω * check x ≠ 0 then avg fun iv => f (.badKey iv (ω * check x))
    else avg fun t => f (.ok (val H (signWith G.C x[0].val pk mu t))) := by
  unfold box check
  simp only [bind_eq, pure_eq, ex_bind, ex_pure, Thr.KeyCheck.ex_ite, (samples_random _).ex, (samples_bits _).ex,
    ex_val H (nc_signWith _ _ _ _)]

theorem R_run (msg l f) : R (α := no_index (Option Bits)) H k pk false (ask (S := SimSig G.C) (.sign true msg)) l f = avg fun t =>
    f ((val H (signWith G.C k pk (val H (G.C.digest pk msg)) t)).2.map Signature.toBits,
      (msg, (val H (signWith G.C k pk (val H (G.C.digest pk msg)) t)).2.map Signature.toBits) :: l) := by
  refine (R_sign H k pk false true msg l f).trans ?_
  rw [W_run, world, ite_eq_right Bool.false_ne_true]
  exact (samples_bits (G.C.P.lam + 128)).ex H _

theorem R_owner (msg l f) : R (α := no_index (Option Bits)) H k pk false (ask (S := SimSig G.C) (.sign false msg)) l f =
    ex H (G.C.signBits false k pk msg) fun σ => f (σ, (msg, σ) :: l) := by
  refine (R_sign H k pk false false msg l f).trans ?_
  rw [prfSign, W_in]

structure Rel (s : State) (l : Log) : Prop where
  digests : ∀ ms ∈ s.runs, OneDigest H pk ms
  count : ∀ m, l.countP (·.1 = m) ≤ s.runs.countP (·.headD [] = m) + s.signed.countP (· = m)

theorem below_le {x : G.K} {l ε} {U V U' V' : Shares G → Rat} (h : Below x l ε U V) (hU : ∀ a, U' a ≤ U a) (hV : ∀ a, V a ≤ V' a) :
    Below x l ε U' V' := fun w h0 hw =>
  Rat.le_trans (expect_mono _ fun a => Rat.mul_le_mul_of_nonneg_left (hU a) (h0 a)) (Rat.le_trans (h w h0 hw)
    (expect_mono _ fun a => Rat.mul_le_mul_of_nonneg_left (Rat.add_le_add_right.2 (hV a)) (h0 a)))

theorem ex_le (p : Prog G.C.O α) {f c} (h : ∀ a, f a ≤ c) : ex H p f ≤ c := expect_le _ h
theorem ex_nonneg (p : Prog G.C.O α) {f} (h : ∀ a, 0 ≤ f a) : 0 ≤ ex H p f := expect_nonneg _ h

theorem stays_stuck {F : α × State → Rat} (hF : ∀ r, r.2.stuck = true → F r ≤ 0) (a) (A : Prog (Api G) α) (s : State) (hs : s.stuck = true) :
    ex H (A.simulate (oracles corrupt k pk a) s) F ≤ 0 := by
  induction A generalizing s with
  | pure x => exact hF _ hs
  | unif n c ih => rw [simulate_unif, ex_unif]; exact avg_le fun i => ih i s hs
  | query q c ih =>
    rw [simulate_query, ex_bind]
    cases q <;> rw [oracles] <;> simp only [bind_eq, pure_eq, ex_bind, ex_pure] <;> refine ex_le H _ fun r => ?_
    · exact ih _ _ hs
    · exact ih _ _ hs
    cases r <;> simp only [ex_bind, ex_pure]
    · exact ih _ _ hs
    · exact ex_le H _ fun r => ih _ _ (by simp [hs])

variable [GF.IsField G.C.P.lam] (hC : G.C.OK) (hk : G.C.validKey pk k = true) (hc : corrupt.length < G.t) (hn : G.n < 2 ^ G.C.P.lam)
include hC hk hc hn

theorem step_run {ε} (Q msgs shares) {s l} (hr : Rel H pk s l) (U : Shares G → Outcome G.C × State → Rat) (V : Shares G → Outcome G.C × Log → Rat)
    (h0 : ∀ a r, 0 ≤ U a r) (h1 : ∀ a r, U a r ≤ 1) (h : ∀ o s l, Rel H pk s l → Below ⟨k⟩ corrupt ε (U · (o, s)) (V · (o, l)))
    (hs : ∀ r r', r.2.stuck = true → Below ⟨k⟩ corrupt ε (U · r) (V · r')) :
    Below ⟨k⟩ corrupt (ε + 3 / 2 ^ G.C.P.lam) (fun a => ex H (oracles corrupt k pk a (.run Q msgs shares) s) (U a))
      fun a => R H k pk false (simulator corrupt pk a (.run Q msgs shares)) l (V a) := by
  simp only [oracles, simulator, bind_eq, pure_eq, ex_bind, R_bind, R_in, ex_agreed]
  generalize said corrupt Q msgs = ms
  by_cases ok : Q.toList.Nodup ∧ OneDigest H pk ms
  rotate_left
  · simp only [ite_eq_right ok, ex_pure, R_pure]
    exact (h _ s l hr).mono (fun _ h => h) (Thr.KeyCheck.le_add_nonneg (Thr.KeyCheck.three_nonneg _))
  have R_ite (c : Prop) [Decidable c] (p q : Prog (SimSig G.C) (Outcome G.C)) (f) :
    R H k pk false (if c then p else q) l f = if c then R H k pk false p l f else R H k pk false q l f := by split <;> rfl
  simp only [ite_eq_left ok, ex_bind, ex_pure, ex_box, R_ite, R_bind, R_in, R_run,
    (samples_random _).ex, (samples_bits _).ex]
  have op := fun t pa σ h => (opened H hC hk (msg := ms.headD []) (t := t) (pa := pa) (σ := σ) h).1
  generalize val H (G.C.digest pk (ms.headD [])) = mu at op ⊢
  have dg : ∀ x ∈ ms :: s.runs, OneDigest H pk x := List.forall_mem_cons.2 ⟨ok.2, hr.digests⟩
  let next (a) (o : Outcome G.C) := U a (o, { s with runs := ms :: s.runs, stuck := s.stuck || o.stuck })
  have := below_check (k := ⟨k⟩) (ε := ε) hn hc (fun a => G.interpolate Q fun p => a Q[p]) (fun a => input corrupt a Q shares)
    (fun x co => Thr.Shamir.interpolate_shareOf hn (Nat.zero_lt_of_lt hc) x co ok.1) (Thr.KeyCheck.local_error corrupt ⟨[], Q, []⟩ shares)
    (fun v a => avg fun iv => next a (.badKey iv v)) (fun v a => avg fun iv => V a (.badKey iv v, l))
    (fun x a => avg fun t => next a (.ok (val H (signWith G.C x.val pk mu t))))
    (fun a => avg fun t => ex H (replay G.C pk mu ((val H (signWith G.C k pk mu t)).2.map Signature.toBits)) fun o =>
      V a (o, (ms.headD [], (val H (signWith G.C k pk mu t)).2.map Signature.toBits) :: l))
    (fun _ _ => avg_nonneg fun _ => h0 _ _) (fun _ _ => avg_le fun _ => h1 _ _)
  simp only [next] at this
  refine this (fun v => below_avg fun iv => h _ _ _ ⟨dg, fun m => ?_⟩) (below_avg fun t => ?_) <;> clear this
  · have := hr.count m; simp only [List.countP_cons]; omega
  specialize op t
  generalize val H (signWith G.C k pk mu t) = o at op ⊢
  obtain ⟨pa, _ | σ⟩ := o
  · simp only [Option.map_none, replay, pure_eq, ex_pure]; exact hs _ _ (Bool.or_true _)
  · simp only [Option.map_some, op pa σ rfl]
    exact h _ _ _ ⟨dg, fun m => by have := hr.count m; simp only [List.countP_cons]; omega⟩

theorem simulate_le {F : α × State → Rat} {F' : α × Log → Rat} (h0 : ∀ r, 0 ≤ F r) (h1 : ∀ r, F r ≤ 1) (h0' : ∀ r, 0 ≤ F' r)
    (hF : ∀ r, r.2.stuck = true → F r ≤ 0) (hR : ∀ x s l, Rel H pk s l → F (x, s) ≤ F' (x, l))
    (A : Prog (Api G) α) (n : Nat) (hA : A.AtMost Call.isRun n) (s l) (hr : Rel H pk s l) :
    Below ⟨k⟩ corrupt (3 * (n : Rat) / 2 ^ G.C.P.lam) (fun a => ex H (A.simulate (oracles corrupt k pk a) s) F)
      fun a => R H k pk false (A.lift (simulator corrupt pk a)) l F' := by
  have const (n : Nat) (c : Rat) : Below (G := G) ⟨k⟩ corrupt (3 * (n : Rat) / 2 ^ G.C.P.lam) (fun _ => c) fun _ => c := by
    refine (below_const hn hc c).mono (fun _ h => h) ?_
    rw [Rat.div_def]
    exact Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) (Rat.le_of_lt (Rat.inv_pos.2 (Rat.pow_pos (by decide))))
  induction A generalizing n s l with
  | pure x => exact below_le (const n (F (x, s))) (fun _ => Rat.le_refl) fun _ => hR x s l hr
  | unif m c ih => simp only [simulate_unif, lift_unif, ex_unif, R_unif]; exact below_avg fun i => ih i n (hA i) s l hr
  | query q c ih =>
    obtain ⟨hq, hA⟩ := atMost_query.1 hA
    simp only [simulate_query, lift_query, ex_bind, R_bind]
    cases q with
    | ro q => exact ih (H q) n (hA _) s l hr
    | sign msg =>
      simp only [oracles.eq_2, simulator.eq_2, R_owner, bind_eq, pure_eq, ex_bind, ex_pure]
      generalize G.C.signBits false k pk msg = p
      have := below_ex (k := ⟨k⟩) (l := corrupt) (ε := 3 * (n : Rat) / 2 ^ G.C.P.lam) (H := H) (p := p)
        (U := fun σ a => ex H (simulate (S := Api G) (oracles corrupt k pk a) (c σ) { s with signed := msg :: s.signed }) F)
        (V := fun σ a => R H k pk false ((c σ).lift (simulator corrupt pk a)) ((msg, σ) :: l) F')
      refine this (all_of_forall (fun σ => ih σ n (hA _) { s with signed := msg :: s.signed } ((msg, σ) :: l) ⟨hr.digests, fun m => ?_⟩) p)
      have := hr.count m; simp only [List.countP_cons]; omega
    | run Q msgs shares =>
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hq rfl; omega⟩
      have := step_run H corrupt k pk hC hk hc hn (ε := 3 * (n : Rat) / 2 ^ G.C.P.lam) Q msgs shares hr
        (fun a r => ex H (simulate (S := Api G) (oracles corrupt k pk a) (c r.1) r.2) F)
        (fun a r => R H k pk false ((c r.1).lift (simulator corrupt pk a)) r.2 F')
      replace := this (fun _ _ => ex_nonneg H _ h0) (fun _ _ => ex_le H _ h1) (fun o s l hr => ih o n (hA _) s l hr)
        fun r r' hs => below_le (const n 0) (fun a => stays_stuck H corrupt k pk hF a _ _ hs) fun a => ex_nonneg H _ h0'
      exact this.mono (fun _ h => h) (Thr.KeyCheck.three_succ n _)

end Faest.Unmodified
