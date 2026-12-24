import Gyre.Unfiltered.Proof.Base2
import Gyre.Unfiltered.Proof.EndMass
open Common Common.Coin

noncomputable section
namespace Gyre.Unfiltered.Ending
open Classical Finset
open scoped ENNReal

variable {α : Type}

def Apart (L : Log) : Prop :=
  ∀ a ∈ L, ∀ b ∈ L, 64 ≤ a.1.length → 64 ≤ b.1.length → take 64 a.2 = take 64 b.2 → a.1 = b.1
def Held (T : Table) (L : Log) : Prop := ∀ x o, T x = some o → (x, o) ∈ L
def Points (tr : Bytes) (set : Table) (msgs : List Bytes) (L : Log) : Prop := ∀ x o, set x = some o →
  x.length = 832 ∧ ∃ m ∈ msgs, ∃ o', (tr ++ m, o') ∈ L ∧ x.take 64 = take 64 o'

theorem Held.cons {T : Table} {L : Log} (h : Held T L) (a : Bytes × Out) : Held T (a :: L) :=
  fun x o hx => List.mem_cons_of_mem _ (h x o hx)
theorem Held.update {T : Table} {L : Log} (h : Held T L) (y : Bytes) (o : Out) :
    Held (Function.update T y (some o)) ((y, o) :: L) := by
  intro x o' hx
  rcases eq_or_ne x y with rfl | hne
  · rw [Function.update_self] at hx; cases hx; exact List.mem_cons_self
  · rw [Function.update_of_ne hne] at hx; exact List.mem_cons_of_mem _ (h x o' hx)
theorem Points.cons {tr : Bytes} {set : Table} {msgs : List Bytes} {L : Log} (h : Points tr set msgs L)
    (a : Bytes × Out) : Points tr set msgs (a :: L) := fun x o hx =>
  let ⟨h1, m, hm, o', h2, h3⟩ := h x o hx
  ⟨h1, m, hm, o', List.mem_cons_of_mem _ h2, h3⟩
theorem Apart.again {L : Log} (h : Apart L) {a : Bytes × Out} (ha : a ∈ L) : Apart (a :: L) := by
  have : ∀ b ∈ a :: L, b ∈ L := fun b hb => (List.mem_cons.1 hb).elim (· ▸ ha) id
  exact fun b hb c hc => h b (this b hb) c (this c hc)
theorem Apart.cons {L : Log} (h : Apart L) {a : Bytes × Out}
    (ha : ∀ b ∈ L, 64 ≤ b.1.length → take 64 a.2 ≠ take 64 b.2) : Apart (a :: L) := by
  intro b hb c hc lb lc e
  rcases List.mem_cons.1 hb with hb | hb <;> rcases List.mem_cons.1 hc with hc | hc
  · rw [hb, hc]
  · exact absurd (hb ▸ e) (ha c hc lc)
  · exact absurd (hc ▸ e.symm) (ha b hb lb)
  · exact h b hb c hc lb lc e

theorem prob_ask_some {x : Bytes} {k : Out → Coin.P Bool} {T : Table} {o : Out} (h : T x = some o) :
    prob (.ask x k) T = prob (k o) T := by
  simp only [prob, Coin.law, h]
theorem prob_ask_none {x : Bytes} {k : Out → Coin.P Bool} {T : Table} (h : T x = none) :
    prob (.ask x k) T = ∑' o, PMF.uniformOfFintype Out o * prob (k o) (Function.update T x (some o)) := by
  simp only [prob, Coin.law, h, PMF.bind_apply]
theorem prob_false (T : Table) : prob (.ret false) T = 0 := by simp [prob, Coin.law]
theorem prob_true (T : Table) : prob (.ret true) T = 1 := by simp [prob, Coin.law]
theorem hash_some {s : St} {x : Bytes} {o : Out} (h : s.set x = some o) : s.hash x = .ret o := by
  simp only [St.hash, h, Option.elim]; rfl
theorem hash_none {s : St} {x : Bytes} (h : s.set x = none) : s.hash x = Coin.call x := by
  simp only [St.hash, h, Option.elim]
theorem run_call {x : Bytes} {T : Table} {r : Out × Table} (h : r ∈ (run (Coin.call x) T).support) : r.2 x = some r.1 := by
  cases hT : T x with
  | some o =>
    simp only [Coin.call, run, hT, PMF.support_pure, Set.mem_singleton_iff] at h
    rw [h]; exact hT
  | none =>
    simp only [Coin.call, run, hT, PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at h
    obtain ⟨o, -, h⟩ := h
    rw [h]; exact Function.update_self ..

theorem noAsk_le {p : Coin.P α} (hp : NoAsk p) {f g : α → Coin.P Bool} {T : Table} {ε : ℝ≥0∞}
    (h : ∀ a, Leaf p a → prob (f a) T ≤ prob (g a) T + ε) : prob (p >>= f) T ≤ prob (p >>= g) T + ε := by
  refine prob_bind_le fun r hr => ?_
  have hl := leaf_of_run hr
  rw [hp.run, PMF.support_map] at hr
  obtain ⟨a, -, rfl⟩ := hr
  exact h a hl

theorem hash_le {s : St} {T : Table} {L : Log} (hA : Apart L) (hT : Held T L) (hS : Held s.set L) (y : Bytes)
    {f g : Out → Coin.P Bool} {ε : ℝ≥0∞}
    (h : ∀ o T', Apart ((y, o) :: L) → Held T' ((y, o) :: L) → prob (f o) T' ≤ prob (g o) T' + ε) :
    prob (s.hash y >>= f) T ≤ prob (s.hash y >>= g) T + (ε + L.length * 2⁻¹ ^ 512) := by
  cases hs : s.set y with
  | some o =>
    rw [hash_some hs, ret_bind, ret_bind, ← add_assoc]
    exact le_add_right (h o T (hA.again (hS _ _ hs)) (hT.cons _))
  | none =>
    rw [hash_none hs, call_bind, call_bind]
    cases hy : T y with
    | some o =>
      rw [prob_ask_some hy, prob_ask_some hy, ← add_assoc]
      exact le_add_right (h o T (hA.again (hT _ _ hy)) (hT.cons _))
    | none =>
      rw [prob_ask_none hy, prob_ask_none hy]
      exact mean_fresh L (fun o => prob_le_one _ _) fun o ho => h o _ (hA.cons fun b hb _ => ho b hb) (hT.update y o)

def check (A : Mat) (t : Vec 6 Fq) : Bytes × Vec 6 (ZMod 16) × Vec 5 Fq → Coin.P Bool := fun (mu, w1, z) => do
  let c := sampleInBall (← Coin.call (take 48 (← Coin.call (mu ++ w1Encode w1))))
  pure (decide (mu.length = 64 ∧ infNorm z ≤ 724481 ∧
    infNorm ((fun k => (523776 * (w1 k).val : Fq)) - (A.app z - scale c t)) ≤ 724481))
def answer (A : Mat) (rho : Fin 32 → Fin 256) (t : Vec 6 Fq) (f : Forgery) (s : St) :
    Coin.P (Bytes × Vec 6 (ZMod 16) × Vec 5 Fq) := (fun (mu, w1) => (mu, w1, f.z)) <$> recompute s.hash rho A t f
def hinted (A : Mat) (t : Vec 6 Fq) (f : Forgery) (o : Out) : Vec 6 (ZMod 16) :=
  fun k => useHint (f.h k) ((A.app f.z - scale (sampleInBall o) fun i => (high (t i) * 2 ^ 13 : Fq)) k)

theorem wins_eq (A : Mat) (rho : Fin 32 → Fin 256) (t : Vec 6 Fq) (f : Forgery) (s : St) : wins A rho t f s =
    s.hash (pkEncode rho t) >>= fun tr => s.hash (take 64 tr ++ f.msg) >>= fun mu => s.hash f.ct >>= fun o =>
    s.hash (take 64 mu ++ w1Encode (hinted A t f o)) >>= fun out =>
    .ret (decide (infNorm f.z < 524288 - 196 ∧ f.ct = take 48 out) && decide (f.msg ∉ s.msgs)) := by
  simp only [wins, verify, recompute, bind_assoc, pure_bind]; rfl
theorem answer_eq (A : Mat) (rho : Fin 32 → Fin 256) (t : Vec 6 Fq) (f : Forgery) (s : St) :
    answer A rho t f s >>= check A t =
    s.hash (pkEncode rho t) >>= fun tr => s.hash (take 64 tr ++ f.msg) >>= fun mu => s.hash f.ct >>= fun o =>
    check A t (take 64 mu, hinted A t f o, f.z) := by
  simp only [answer, recompute, map_def, bind_assoc, pure_bind]; rfl

theorem last_call (hsol : Solves) {A : Mat} {t : Vec 6 Fq} {f : Forgery} {s : St} {T : Table} {L : Log}
    {tr tr' : Bytes} {mu o : Out} (htr : tr.length = 64) (htr' : tr'.length = 64) (hA : Apart L)
    (hP : Points tr s.set s.msgs L) (hmu : (tr' ++ f.msg, mu) ∈ L) (ho : s.set f.ct = none → T f.ct = some o) :
    prob (s.hash (take 64 mu ++ w1Encode (hinted A t f o)) >>= fun out =>
      .ret (decide (infNorm f.z < 524288 - 196 ∧ f.ct = take 48 out) && decide (f.msg ∉ s.msgs))) T ≤
    prob (check A t (take 64 mu, hinted A t f o, f.z)) T := by
  have hlen : (take 64 mu).length = 64 := length_take (by norm_num) _
  cases hs : s.set (take 64 mu ++ w1Encode (hinted A t f o)) with
  | some out =>
    obtain ⟨-, m, hm, o', h1, h2⟩ := hP _ _ hs
    rw [List.take_left' hlen] at h2
    have e := hA _ hmu _ h1 (by simp [htr']) (by simp [htr]) h2
    have hmsg : f.msg ∈ s.msgs := (List.append_inj e (htr'.trans htr.symm)).2 ▸ hm
    rw [hash_some hs, ret_bind, decide_eq_false (not_not.2 hmsg), Bool.and_false, prob_false]
    exact zero_le
  | none =>
    rw [hash_none hs, ← add_zero (prob (check ..) T)]
    refine prob_bind_le fun r hr => ?_
    by_cases hw : infNorm f.z < 524288 - 196 ∧ f.ct = take 48 r.1
    swap
    · rw [decide_eq_false hw, Bool.false_and, prob_false]; exact zero_le
    have hct : s.set f.ct = none := by
      cases hc : s.set f.ct with
      | none => rfl
      | some o' =>
        have := (hP _ _ hc).1
        rw [hw.2, length_take (by norm_num)] at this
        omega
    have hT : r.2 (take 48 r.1) = some o := hw.2 ▸ run_keeps hr (ho hct)
    refine (prob_le_one _ _).trans ?_
    rw [add_zero, call_bind, prob_ask_some hT, pure_def,
      decide_eq_true ⟨hlen, by omega, hsol A t f.z f.h o⟩, prob_true]

theorem last_le (hsol : Solves) {A : Mat} {rho : Fin 32 → Fin 256} {t : Vec 6 Fq} {f : Forgery} {s : St} {T : Table}
    {L : Log} {tr : Bytes} (htr : tr.length = 64) (hA : Apart L) (hT : Held T L) (hS : Held s.set L)
    (hP : Points tr s.set s.msgs L) :
    prob (wins A rho t f s) T ≤ prob (answer A rho t f s >>= check A t) T +
      (0 + (L.length + 1 : ℕ) * 2⁻¹ ^ 512 + L.length * 2⁻¹ ^ 512) := by
  rw [wins_eq, answer_eq]
  refine hash_le hA hT hS _ fun tr' T1 hA1 hT1 => ?_
  refine hash_le hA1 hT1 (hS.cons _) _ fun mu T2 hA2 _ => ?_
  refine prob_bind_le fun r hr => ?_
  rw [add_zero]
  refine last_call hsol htr (length_take (by norm_num) tr') hA2 ((hP.cons _).cons _) List.mem_cons_self fun hn => ?_
  rw [hash_none hn] at hr
  exact run_call hr

end Gyre.Unfiltered.Ending
