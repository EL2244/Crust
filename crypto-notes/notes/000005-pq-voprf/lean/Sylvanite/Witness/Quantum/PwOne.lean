import Sylvanite.Witness.Quantum.OmuAll
import Sylvanite.Witness.Quantum.Prf
/-! The search for a password under one key (`qprf` (iii)): its term is zero for an adversary that names a string which no
enrolled law can give, and the bound is then below 1. -/
open ENNReal
namespace Sylvanite.Witness.QOmu
open Final Final.Model Final.Scheme Bridge Quantum Claim QZero QPrfW
open Sylvanite.Comp hiding pure
set_option maxRecDepth 8000

/-- No law gives `x`. -/
def Avoids (x : Bytes) {E : Type} : E ⊕ Pw → Prop
  | .inr (.enrol D) => x ∉ D.support
  | _ => True

theorem plain_false {Q R Leak} {M : Model Q R} {S : Scheme Q R Leak} (X : S.ClientSim) (g) {x}
    {A : M.Adv Pw (Pw.Ans Leak) Bytes} (h : QPrfW.Only (Avoids x) A) (e : Always (· = x) A) : Always (· = false) (pwPlain X g A) := by
  have : ∀ s : X.mute.Victim, s.pw.map Prod.fst ≠ some x →
      Always (fun o => o.1 = x ∧ o.2.pw.map Prod.fst ≠ some x) (wrap (blankVictim X) A s) := fun s hs => by
    induction A generalizing s with
    | pure a => exact ⟨e, hs⟩
    | sample p k ih => exact fun b m => ih b (h b m) (e b m) s hs
    | query q k ih =>
      rcases q with q | q
      · exact fun r => ih r (h.2 r) (e r) s hs
      refine Always.bind (c := blankVictim X q s) (P := fun o => o.2.pw.map Prod.fst ≠ some x) ?_
        fun o ho => ih _ (h.2 _) (e _) _ ho
      cases q with
      | enrol D =>
        simp only [blankVictim, victim]; split; · exact hs
        exact fun y m c => h.1 (Option.some.inj c ▸ m)
      | srv => exact (any _).map fun _ _ => hs
      | cli => exact (any _).map fun _ _ => hs
      | _ =>
        simp only [blankVictim, victim]
        rcases c : s.pw with _ | y
        · exact hs
        · exact (any _).map fun _ _ => by simpa [c] using hs
  exact (this {} nofun).map fun o ⟨a, b⟩ => decide_eq_false fun c => b (a ▸ c.1)

theorem focus_avoids {Q R Leak} {M : Model Q R} (u i) {x} {A : M.Adv Pw (Pw.Ans Leak) Bytes} (h : QPrfW.Only (Avoids x) A)
    (e : Always (· = x) A) : QPrfW.Only (Avoids x) (focus u i A) ∧ Always (· = x) (focus u i A) := by
  refine ⟨QPrfW.Only.bind ?_ fun _ => QPrfW.Only.bind ?_ fun _ => (h.sim (fun q s hq => ?_) _).map _,
    (any _).bind fun _ _ => (any _).bind fun _ _ => (always_sim e _ _).map fun _ e => e⟩
  · induction u with
    | zero => trivial
    | succ u ih => exact ih.bind fun _ => (QPrfW.Only.ask trivial).map _
  · induction butOne u i with
    | nil => trivial
    | cons a l ih => rw [List.mapM_cons]; exact (QPrfW.Only.ask trivial).bind fun _ => ih.bind fun _ => trivial
  have on : ∀ {β} (s : Focus) j (a : M.Adv Pw (Pw.Ans Leak) β) d, QPrfW.Only (Avoids x) a → QPrfW.Only (Avoids x) (s.on j a d) :=
    fun s j a d ha => by unfold Focus.on; split; exacts [ha.map _, trivial]
  rcases q with q | q
  · exact QPrfW.Only.map (QPrfW.Only.ask trivial) _
  cases q with
  | srv q => cases q <;> first | trivial | exact on _ _ _ _ (QPrfW.Only.ask trivial) | exact QPrfW.Only.map (QPrfW.Only.ask trivial) _
  | steal => exact on _ _ _ _ (QPrfW.Only.ask trivial)
  | watch => exact on _ _ _ _ (QPrfW.Only.ask trivial)
  | start => exact QPrfW.Only.map (QPrfW.Only.ask trivial) _
  | _ => exact QPrfW.Only.map (QPrfW.Only.ask hq) _

variable {K₁ K₂ : Type} [LinearOrder K₁] [LinearOrder K₂] (s : SuiteId) (M : Reg Bytes) (pk : s.row.cl.Picks)
  (κ₁ : (Seeding.carve (s.q.thin pk).β (s.q.thin pk).E).dom M ↪ K₁) (κ₂ : M.D ↪ K₂) (π : s.row.Z.pk.Proof)

theorem zero_pw {Leak} (f : ℕ → Leak) (g u T) {x} {A : (Qrom M).Adv Pw (Pw.Ans Leak) Bytes} (h : QPrfW.Only (Avoids x) A)
    (e : Always (· = x) A) : (s.q.thin pk).assumed κ₁ κ₂ T ((s.q.thin pk).seekPw s.q.T π f g u A) = 0 := by
  have h' : QPrfW.Only (Avoids x) (upA s.q.T.β.lower askStr (seeing (Pw.relabel f) A)) := by
    refine QPrfW.Only.subst (p := Avoids x) (fun q hq => ?_) (h.subst fun q hq => ?_)
    · rcases q with (o | b) | q; exacts [QPrfW.Only.ask trivial, QPrfW.Only.ask trivial, QPrfW.Only.ask (by cases q <;> exact hq)]
    · rcases q with q | q; exacts [QPrfW.Only.ask trivial, (QPrfW.Only.ask hq).map _]
  exact assumed_zero _ _ _ _ (seek_false M _ _ _ _ _ fun i _ =>
    have := focus_avoids (u + 1) i h' ((e.subst _).subst _)
    (always_sim (plain_false _ g this.1 this.2) _ _).map fun _ e => e)

set_option exponentiation.threshold 700 in
/-- The bound at one key, no session and `2 ^ 72` queries, with the assumption term at zero. -/
theorem one_le {k : Numbers} (hK : k.K ≤ 16) {p : ℝ≥0∞} (hp : p ≤ 1 / 2 ^ 10) {n : Count} (h1 : n.key = 1) (h0 : n.session = 0)
    (h2 : n.start = 0) (hf : n.few ≤ 2 ^ 72) (hs : n.heard ≤ 2 ^ 72) (hl : n.light 13 ≤ 2 ^ 72) :
    k.qfind 0 p n.key n.few n.heard (2 ^ 72) + (rt (guessed p n.few) + extracting n.heard (2 ^ 72)) ^ 2 +
      (n.key + 1) * (k.qseen n (2 ^ 72) + derived n.key (2 ^ 72)) + derived n.key (2 ^ 72) + k.qvictim n (2 ^ 72) ≤ 1 / 2 ^ 5 := by
  have hf' : (n.few : ℝ≥0∞) ≤ 2 ^ 72 := by exact_mod_cast hf
  have hs' : (n.heard : ℝ≥0∞) ≤ 2 ^ 72 := by exact_mod_cast hs
  have hl' : (n.light 13 : ℝ≥0∞) ≤ 2 ^ 72 := by exact_mod_cast hl
  have hr : ((n.few + 2 ^ 43 * 1 : ℕ) : ℝ≥0∞) ≤ 2 ^ 73 := by exact_mod_cast (by omega : n.few + 2 ^ 43 * 1 ≤ 2 ^ 73)
  have r₀ : rt p ≤ 1 / 2 ^ 5 := rt_le_of_le_sq (hp.trans (num_le (by finiteness) (by finiteness) (by simp; norm_num)))
  have g : guessed p n.few ≤ (33 / 2 ^ 10) ^ 2 := by
    unfold guessed; gcongr ?_ ^ 2
    refine le_trans (b := 1 / 2 ^ 5 + 3 * 2 ^ 72 / 2 ^ 101 + (2 ^ 72) ^ 3 / 2 ^ 315) (by gcongr) (num_le (by finiteness) (by finiteness) ?_)
    simp (disch := finiteness) only [toReal_add, toReal_mul, toReal_div, toReal_pow, toReal_ofNat, toReal_one]; norm_num
  have r₁ := rt_le_of_le_sq g
  have r₂ : rt (k.K * (0 + (guessed p n.few + 1 / 2 ^ 202))) ≤ 133 / 2 ^ 10 := by
    refine rt_le_of_le_sq (le_trans (b := 16 * (0 + ((33 / 2 ^ 10) ^ 2 + 1 / 2 ^ 202))) (by gcongr) ?_)
    rw [zero_add]
    refine num_le (by finiteness) (by finiteness) ?_
    simp (disch := finiteness) only [toReal_add, toReal_mul, toReal_div, toReal_pow, toReal_ofNat, toReal_one]; norm_num
  have r₃ : rt ((2 ^ 72 : ℕ) : ℝ≥0∞) ≤ 2 ^ 36 := rt_le_of_le_sq (by norm_num)
  simp only [Numbers.qfind, Numbers.qseen, Numbers.qmade, Numbers.qvictim, Numbers.qsessions, derived, rekeying, extracting,
    h1, h0, h2, Nat.cast_one, one_mul, mul_one] at *
  simp only [Nat.cast_zero, zero_mul, ENNReal.zero_div, zero_add, add_zero] at *
  set T : ℝ≥0∞ := ((2 ^ 72 : ℕ) : ℝ≥0∞) with hT
  refine le_trans (b := (133 / 2 ^ 10 + (1 / 2 ^ 103 + 2 ^ 73 / 2 ^ 212 + (2 ^ 73) ^ 2 / 2 ^ 318) + 33 / 2 ^ 10 +
    (8 * 2 ^ 72 / 2 ^ 101 + T * 2 ^ 36 / 2 ^ 217)) ^ 2 + (33 / 2 ^ 10 + (8 * 2 ^ 72 / 2 ^ 101 + T * 2 ^ 36 / 2 ^ 217)) ^ 2 +
    (1 + 1) * (T ^ 3 / 2 ^ 432 + 8 * T / 2 ^ 224 + 8 * T / 2 ^ 224) + 8 * T / 2 ^ 224 +
    (35 * (2 ^ 72) ^ 2 / 2 ^ 202 + T ^ 3 / 2 ^ 432)) (by gcongr) ?_
  rw [hT, Nat.cast_pow, Nat.cast_ofNat]
  refine num_le (by finiteness) (by finiteness) ?_
  simp (disch := finiteness) only [toReal_add, toReal_mul, toReal_div, toReal_pow, toReal_ofNat, toReal_one]; norm_num

/-- **On the code**: the bound applies at `T = 2 ^ 72`, and its right side is at most 1/32, for such an adversary with one key,
`2 ^ 22` requests, `2 ^ 71` queries and laws of mass `p ≤ 2 ^ -10`. The first clause reads the right side off
`GuessingOne`, for any games. -/
theorem one_small (twice hO) {g p x A q e v} (h : QPrfW.Only (Avoids x) A) (hx : Always (· = x) A)
    (a : Within A Pw.srvCalls Pw.cliCalls (Counts.few q e v 0)) (l : Calls A (Pw.wLoose g p) 0) (hp : p ≤ 1 / 2 ^ 10)
    (hq : q ≤ 2 ^ 71) (he : e ≤ 2 ^ 22) (hv : v ≤ 1) :
    let n := Counts.few q e v 0; let k := s.row.plain; let U := s.q.thin pk; let red := U.seekPw s.q.T π Impl.Code.noAttempt
    let b := k.qfind (U.assumed κ₁ κ₂ n.hash (red g 0 A)) p n.key n.few n.heard (2 ^ 72) +
      (rt (guessed p n.few) + extracting n.heard (2 ^ 72)) ^ 2 +
      (n.key + 1) * (k.qseen n (2 ^ 72) + derived n.key (2 ^ 72)) + derived n.key (2 ^ 72) + k.qvictim n (2 ^ 72)
    (∀ Γ, U.GuessingOne κ₁ κ₂ Γ k red → Γ.pw g p A ≤ b) ∧ (s.row.qgame twice hO M).pw g p A ≤ b ∧ b ≤ 1 / 2 ^ 5 := by
  have c := fun Γ (w : (s.q.thin pk).GuessingOne κ₁ κ₂ Γ s.row.plain ((s.q.thin pk).seekPw s.q.T π Impl.Code.noAttempt)) =>
    (w g p A _ 0 (2 ^ 72) a rfl (.inl rfl) l (by simp only [Count.work]; omega)).1
  refine ⟨c, c _ (((qprf (K₃ := ℕ) s).choose_spec twice hO M pk π).2 κ₁ κ₂), ?_⟩
  rw [zero_pw s M pk κ₁ κ₂ π _ g 0 _ h hx]
  exact one_le (loss_le s) hp rfl rfl rfl (by simp only [Count.few]; omega)
    (Nat.sqrt_lt'.2 (lt_of_lt_of_le (Nat.mul_lt_mul'' (c := 2 ^ 72) (d := 2 ^ 72) (by simp only [Count.loud]; omega)
      (by simp only [Count.proved, Count.few]; omega)) (by norm_num))) (by simp only [Count.light]; omega)

/-- `thief` is such an adversary if it names a string that its law does not give; `thief_premises` has its counts. -/
theorem thief_avoids {D x} (h : x ∉ D.support) (req ψ I) :
    QPrfW.Only (Avoids x) (thief D req ψ I fun _ => x) ∧ Always (· = x) (thief D req ψ I fun _ => x) :=
  ⟨⟨trivial, fun _ => ⟨h, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩⟩⟩⟩⟩,
    fun _ _ _ _ _ _ => rfl⟩

end Sylvanite.Witness.QOmu
