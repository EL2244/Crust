import Potluck.Static.Run
import Potluck.Threshold.Key
/-! Hop 1: shares of zero, and an exact key check. -/
namespace Faest.Static
open Prog hiding pure bind
open Run Thr.KeyCheck
namespace KeyProof
variable {G : Group} (E : Setup G) {α : Type} (H : Query → G.C.Ans) (k : G.C.Key) (pk : PK G.C.P) (lbl : G.C.Mu)

def checked (x : G.Triple) (s : State G) : Prog (PrfSig G) (Option G.K × State G) :=
  GF.random.bind fun ω => .pure (some (ω * (x[2] + x[1] ^ 3 + x[1] * x[0])),
    { s with checks := s.checks ++ [if ω * (x[2] + x[1] ^ 3 + x[1] * x[0]) = 0 then some x[0].val else none] })

theorem X_checked (x s T U) : X (S := PrfSig G) H idealPrf (checked (G := G) x s) T U = avg fun ω : G.K =>
    if ω * check x ≠ 0 then U (some (ω * check x), { s with checks := s.checks ++ [none] }) T
    else U (some 0, { s with checks := s.checks ++ [some x[0].val] }) T := by
  unfold checked check
  generalize x[2] + x[1] ^ 3 + x[1] * x[0] = c
  simp only [X_bind, X_pure, X_samples _ _ (Thr.samples_random _)]
  refine avg_congr fun ω => ?_
  generalize ω * c = v
  by_cases h : v = 0 <;> simp [h]

theorem oracles_check (a first shares s) : oracles E k pk lbl a (.check first shares) s =
    if ¬ first.toList.Nodup then .pure (none, s) else
    checked (G.interpolate first fun p => if first[p] ∈ E.corrupt then shares[p] else a first[p]) s := rfl

theorem others (q : Call G) (hq : q.isCheck = false) (a s) :
    oracles E k pk lbl a q s = oracles E k pk lbl (fun _ => G.zeros) q s ∧
    oracles1 E k pk lbl a q s = oracles E k pk lbl (fun _ => G.zeros) q s := by
  cases q with
  | check => cases hq
  | _ => exact ⟨rfl, rfl⟩

theorem below_X {S : Sig} {σ : Type} (g : Handler S G.C.O σ) (p : Prog S α) (T : σ) (U V : Shares G → α → σ → Rat)
    {x : G.K} {l : List G.Party} {ε : Rat} (h : ∀ r T, Below x l ε (U · r T) (V · r T)) :
    Below x l ε (fun a => X H g p T (U a)) fun a => X H g p T (V a) := by
  unfold X
  generalize p.simulate g T = p
  have all : All (fun r : α × σ => Below x l ε (U · r.1 r.2) (V · r.1 r.2)) p := all_of_forall (fun r : α × σ => h r.1 r.2) p
  exact below_ex (G := G) (k := x) (l := l) (ε := ε) (H := H) (p := p) (U := fun r a => U a r.1 r.2) (V := fun r a => V a r.1 r.2) all

theorem step_other {ε} (q : Call G) (hq : q.isCheck = false) (s T) (U V : Shares G → (Api G).R q × State G → Outputs G → Rat)
    (h : ∀ r T, Below ⟨k⟩ E.corrupt ε (U · r T) (V · r T)) :
    Below ⟨k⟩ E.corrupt ε (fun a => X (S := PrfSig G) H idealPrf (oracles E k pk lbl a q s) T (U a))
      fun a => X (S := PrfSig G) H idealPrf (oracles1 E k pk lbl a q s) T (V a) := by
  have e := fun a => others E k pk lbl q hq a s
  generalize oracles E k pk lbl (fun _ => G.zeros) q s = p at e
  refine Below.congr (G := G) (below_X H (S := PrfSig G) idealPrf p T U V h) (fun a => ?_) fun a => ?_
  · rw [(e a).1]
  · rw [(e a).2]

variable [GF.IsField G.C.P.lam] (hc : E.corrupt.length < G.t) (hn : G.n < 2 ^ G.C.P.lam)
include hc hn

theorem step_check {ε} (q : Call G) (hq : q.isCheck = true) (s T) (U V : Shares G → (Api G).R q × State G → Outputs G → Rat)
    (h0 : ∀ a r T, 0 ≤ U a r T) (h1 : ∀ a r T, U a r T ≤ 1) (h : ∀ r T, Below ⟨k⟩ E.corrupt ε (U · r T) (V · r T)) :
    Below ⟨k⟩ E.corrupt (ε + 3 / 2 ^ G.C.P.lam) (fun a => X (S := PrfSig G) H idealPrf (oracles E k pk lbl a q s) T (U a))
      fun a => X (S := PrfSig G) H idealPrf (oracles1 E k pk lbl a q s) T (V a) := by
  obtain ⟨first, shares, rfl⟩ : ∃ f x, q = .check f x := by
    cases q with
    | check f x => exact ⟨f, x, rfl⟩
    | _ => cases hq
  simp only [oracles_check, oracles1]
  by_cases nd : ¬ first.toList.Nodup
  · simp only [ite_eq_left nd]
    exact (h _ T).mono (fun _ h => h) (le_add_nonneg (three_nonneg _))
  simp only [ite_eq_right nd]
  refine (below_check (k := ⟨k⟩) (ε := ε) hn hc (fun a => G.interpolate first fun p => a first[p])
    (fun a => G.interpolate first fun p => if first[p] ∈ E.corrupt then shares[p] else a first[p])
    (fun x co => Thr.Shamir.interpolate_shareOf hn (Nat.zero_lt_of_lt hc) x co (Classical.not_not.1 nd))
    (local_error E.corrupt ⟨[], first, []⟩ shares)
    (fun v a => U a (some v, { s with checks := s.checks ++ [none] }) T)
    (fun v a => V a (some v, { s with checks := s.checks ++ [none] }) T)
    (fun x a => U a (some 0, { s with checks := s.checks ++ [some x.val] }) T)
    (fun a => V a (some 0, { s with checks := s.checks ++ [some k] }) T)
    (fun _ _ => h0 ..) (fun _ _ => h1 ..) (fun _ => h _ _) (h _ _)).congr (fun a => X_checked H _ s T (U a)) fun a => ?_
  simp only [X_ite, bind_eq, pure_eq, X_bind, X_pure, X_samples _ _ (Thr.samples_random _), sharesOk_iff]

theorem run {F : α × State G → Rat} (h0 : ∀ r, 0 ≤ F r) (h1 : ∀ r, F r ≤ 1) (A : Prog (Api G) α) (n : Nat)
    (hA : A.AtMost Call.isCheck n) (s T) : Below ⟨k⟩ E.corrupt (3 * (n : Rat) / 2 ^ G.C.P.lam)
      (fun a => X (S := PrfSig G) H idealPrf (A.simulate (oracles E k pk lbl a) s) T fun r _ => F r)
      fun a => X (S := PrfSig G) H idealPrf (A.simulate (oracles1 E k pk lbl a) s) T fun r _ => F r := by
  induction A generalizing n s T with
  | pure x =>
    refine (below_const hn hc (F (x, s))).mono (fun _ h => h) ?_
    rw [Rat.div_def]
    exact Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) (Rat.le_of_lt (Rat.inv_pos.2 (Rat.pow_pos (by decide))))
  | unif m c ih => simp only [simulate_unif, X_unif]; exact below_avg fun i => ih i n (hA i) s T
  | query q c ih =>
    obtain ⟨hq, hA⟩ := atMost_query.1 hA
    simp only [simulate_query, X_bind]
    cases e : Call.isCheck q
    · simp only [e, Bool.false_eq_true, ite_false] at hA
      have := step_other E H k pk lbl (ε := 3 * (n : Rat) / 2 ^ G.C.P.lam) q e s T
        (fun a r T => X (S := PrfSig G) H idealPrf (simulate (S := Api G) (S' := PrfSig G) (σ := State G) (oracles E k pk lbl a) (c r.1) r.2) T fun r _ => F r)
        (fun a r T => X (S := PrfSig G) H idealPrf (simulate (S := Api G) (S' := PrfSig G) (σ := State G) (oracles1 E k pk lbl a) (c r.1) r.2) T fun r _ => F r)
      exact this fun r T => ih r.1 n (hA _) r.2 T
    · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hq e; omega⟩
      simp only [e, ite_true, Nat.add_sub_cancel] at hA
      have := step_check E H k pk lbl hc hn (ε := 3 * (n : Rat) / 2 ^ G.C.P.lam) q e s T
        (fun a r T => X (S := PrfSig G) H idealPrf (simulate (S := Api G) (S' := PrfSig G) (σ := State G) (oracles E k pk lbl a) (c r.1) r.2) T fun r _ => F r)
        (fun a r T => X (S := PrfSig G) H idealPrf (simulate (S := Api G) (S' := PrfSig G) (σ := State G) (oracles1 E k pk lbl a) (c r.1) r.2) T fun r _ => F r)
      replace := this (fun _ _ _ => expect_nonneg _ fun _ => h0 _) (fun _ _ _ => expect_le _ fun _ => h1 _) fun r T => ih r.1 n (hA _) r.2 T
      exact this.mono (fun _ h => h) (three_succ n _)

end KeyProof

theorem keyHop {G : Group} (E : Setup G) [GF.IsField G.C.P.lam] (hc : E.corrupt.length < G.t) (hn : G.n < 2 ^ G.C.P.lam) :
    KeyHop E := by
  intro α H k pk lbl A n hA F h0 h1
  have := below_split (g := E.leak) (l := E.corrupt)
    (fun a b h => funext fun i => by unfold Setup.leak; split; rw [h i ‹_›]; rfl)
    (fun l => KeyProof.run E H k pk lbl hc hn h0 h1 (A l) n (hA l) {} ([], [])) (fun _ => 1) (fun _ => by decide) fun _ _ _ => rfl
  simpa only [dealt, Rat.one_mul, expect_add, expect_const, ex_withRandom] using this

end Faest.Static
