import GyreHelped.Proof.Online.Swap
/-! # On a uniform sample, false openings of one attempt may be answered uniformly

If attempt `τ` shows a uniform view, its values `(ψ, ψ')` are uniform and read only when it is opened. An answer to a
false opening that, mixed over those values, is uniform then gives the chance of a false opening that a uniform answer
gives (`val_flat`). -/
noncomputable section
namespace GyreHelped.Online
open Classical Finset Function Common
open LowerBounds.Exact (law fixedHash)
open Gyre.Online (View Shown)
open scoped BigOperators ENNReal

/-- Values `z` in place of an attempt's `(ψ, ψ')`. -/
def setZ (z : Vec 5 Fq × Vec 6 Fq) (t : AttemptRec) : AttemptRec := { t with shown := ((t.shown.1.1, z), t.shown.2) }

theorem keeps_setZ (z : Vec 5 Fq × Vec 6 Fq) : Keeps (setZ z) := fun _ => ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

theorem shut_opened {τ : ℕ} {s : State} {n : ℕ} {d : Vec 6 Fq} {t : AttemptRec} {w : Vec 6 (ZMod 16)} (hs : s.Uniq)
    (hn : s.nonces[n]? = some ⟨d, some t⟩) (hi : t.index = τ) : Shut τ (s.opened n d t w) := by
  refine ⟨hi ▸ hs.1 n _ t hn rfl, fun i d' t' hi' ht' => ?_⟩
  rcases get_set hi' with ⟨-, e⟩ | ⟨hne, hi'⟩
  · simp only [NonceRec.mk.injEq, Option.some.injEq] at e; obtain ⟨-, rfl⟩ := e; rfl
  · exact absurd (hs.2 i n _ _ t' t hi' rfl hn rfl (ht'.trans hi.symm)) hne

theorem setZ_afterAttempt {τ : ℕ} {s : State} {n : ℕ} {d : Vec 6 Fq} {msg mu : Bytes} {w1 : Vec 6 (ZMod 16)}
    {z : Vec 5 Fq × Vec 6 Fq} (hs : s.Uniq) (hc : s.count = τ) :
    s.afterAttempt n d msg mu (((w1, z), none), none) =
      (s.afterAttempt n d msg mu (((w1, 0), none), none)).mapAt τ (setZ z) := by
  have e0 := mapAt_of_le (f := setZ z) hs (le_of_eq hc)
  unfold State.mapAt State.afterAttempt
  simp only [List.map_set]
  have e1 : s.nonces.map (mapR τ (setZ z)) = s.nonces := congrArg State.nonces e0
  rw [e1]
  congr 2
  simp only [mapR, Option.map_some, mapT, hc, if_true]
  rfl

section Counts
variable (H : Bytes → Out) (pk : PK) (ans : Ans) (lie : Lie)

theorem host_count_le (x : Empty ⊕ Ask) (s : State) : ∀ r ∈ (host H pk ans lie x s).support, r.2.count ≤ s.count + 1 := by
  intro r hr
  rcases host_cases H pk ans lie x s r hr with e | ⟨d, e⟩ | ⟨n, d, msg, mu, y, hn, e⟩ | ⟨n, d, t0, w1, hn, ho', e⟩ <;>
    rw [e] <;> first | exact Nat.le_succ _ | exact le_rfl

theorem host_count_noattempt (x : Empty ⊕ Ask) (s : State)
    (h : ∀ n msg d, x = .inr (.attempt n msg) → s.nonces[n]? ≠ some ⟨d, none⟩) :
    ∀ r ∈ (host H pk ans lie x s).support, r.2.count = s.count := by
  intro r hr
  rcases x with y | x; · exact y.elim
  cases x with
  | nonce d => rw [host_nonce, PMF.support_pure, Set.mem_singleton_iff] at hr; subst hr; rfl
  | attempt n msg =>
    rw [host_attempt_none H pk ans lie (h n msg · rfl), PMF.support_pure, Set.mem_singleton_iff] at hr; subst hr; rfl
  | reveal n w1 =>
    by_cases hn2 : ∃ d t, s.nonces[n]? = some ⟨d, some t⟩ ∧ t.opened = none
    · obtain ⟨d2, t2, hn2, ho2⟩ := hn2
      by_cases hw : w1 = t2.shown.1.1
      · rw [host_reveal_true H pk ans lie hn2 ho2 hw, PMF.support_pure, Set.mem_singleton_iff] at hr; subst hr; rfl
      · rw [host_reveal_false H pk ans lie hn2 ho2 hw, PMF.mem_support_map_iff] at hr
        obtain ⟨o, -, rfl⟩ := hr; rfl
    · have hn' : ∀ d t, s.nonces[n]? = some ⟨d, some t⟩ → t.opened.isSome := fun d t e => by
        cases ho : t.opened with
        | none => exact absurd ⟨d, t, e, ho⟩ hn2
        | some w => rfl
      rw [host_reveal_none H pk ans lie hn', PMF.support_pure, Set.mem_singleton_iff] at hr; subst hr; rfl
end Counts

section Flat
variable (H : Bytes → Out) (pk : PK) (ans : Ans) (τ : ℕ)

/-- **False openings on a uniform view.** Let attempt `τ` show a uniform view, and let two answers to false openings
differ at attempt `τ` alone, where the first, mixed over the values `(ψ, ψ')`, has the law of the second. Then the two
give one chance of a win with a false opening of attempt `τ`, averaged over the values of attempt `τ`. -/
theorem val_flat {lie1 lie2 : Lie} (hl : ∀ j, j ≠ τ → lie1 j = lie2 j)
    (hlie : ∀ w1 c c' (z' : Vec 5 Fq × Vec 6 Fq),
      (unif (Vec 5 Fq × Vec 6 Fq)).bind (fun z => law (lie1 τ (w1, z) c c')) = law (lie2 τ (w1, z') c c'))
    (hans : ∀ d mu, law (ans τ d mu) = (unif View).map fun v => ((v, none), none)) (p : Run) (s : State) (hs : s.Uniq) :
    mean (unif (Vec 5 Fq × Vec 6 Fq)) (fun z => val H pk ans lie1 (winsLied H pk τ) p (s.mapAt τ (setZ z))) =
      mean (unif (Vec 5 Fq × Vec 6 Fq)) (fun z => val H pk ans lie2 (winsLied H pk τ) p (s.mapAt τ (setZ z))) := by
  induction p generalizing s with
  | ret o => simp only [val_ret, winsLied_mapAt (keeps_setZ _)]
  | draw q k ih =>
    simp only [val_draw]
    rw [mean_comm, mean_comm (unif _) q]
    exact congrArg _ (funext fun b => ih b s hs)
  | ask x k ih =>
    by_cases hc : τ < s.count
    · by_cases hx : ∃ n w1 d t, x = .inr (.reveal n w1) ∧ s.nonces[n]? = some ⟨d, some t⟩ ∧ t.opened = none ∧
          t.index = τ
      · obtain ⟨n, w1, d, t, rfl, hn, ho, hi⟩ := hx
        have u : (s.opened n d t w1).Uniq := uniq_opened hs hn
        have hn' (z : Vec 5 Fq × Vec 6 Fq) : (s.mapAt τ (setZ z)).nonces[n]? = some ⟨d, some (mapT τ (setZ z) t)⟩ := by
          rw [get_mapAt, hn]; rfl
        have ho' (z : Vec 5 Fq × Vec 6 Fq) : (mapT τ (setZ z) t).opened = none := by
          rw [mapT_opened (keeps_setZ z)]; exact ho
        have hw' (z : Vec 5 Fq × Vec 6 Fq) : (mapT τ (setZ z) t).shown.1.1 = t.shown.1.1 := mapT_high (keeps_setZ z) t
        by_cases hw : w1 = t.shown.1.1
        · have tt := told_opened (w1 := w1) hn hi hw
          have zero (lie : Lie) (z : Vec 5 Fq × Vec 6 Fq) :
              val H pk ans lie (winsLied H pk τ) (.ask (.inr (.reveal n w1)) k) (s.mapAt τ (setZ z)) = 0 := by
            rw [val_ask, host_reveal_true H pk ans lie (hn' z) (ho' z) (hw.trans (hw' z).symm), mean_pure,
              opened_mapAt (keeps_setZ z)]
            exact val_told H pk ans lie _ (uniq_mapAt (keeps_setZ z) u) ((told_mapAt (keeps_setZ z) _ τ).2 tt)
          simp only [zero]
        · have sh : Shut τ (s.opened n d t w1) := shut_opened hs hn hi
          let V : Vec 5 Fq × Vec 6 Fq → ℝ≥0∞ := fun o =>
            val H pk ans lie1 (winsLied H pk τ) (k (some (o, none))) (s.opened n d t w1)
          have step (lie : Lie) (hl' : ∀ j, j ≠ τ → lie j = lie1 j) (z : Vec 5 Fq × Vec 6 Fq) :
              val H pk ans lie (winsLied H pk τ) (.ask (.inr (.reveal n w1)) k) (s.mapAt τ (setZ z)) =
                mean (law (lie τ (t.shown.1.1, z) (Wrapped.chal H t.mu t.shown.1.1) (Wrapped.chal H t.mu w1))) V := by
            rw [val_ask, host_reveal_false H pk ans lie (hn' z) (ho' z) (fun e => hw (e.trans (hw' z))), mean_map]
            have hz : mapT τ (setZ z) t = setZ z t := if_pos hi
            have e1 : (mapT τ (setZ z) t).index = τ := by rw [mapT_index (keeps_setZ z)]; exact hi
            have e2 : (mapT τ (setZ z) t).shown.1 = (t.shown.1.1, z) := by rw [hz]; rfl
            rw [e1, e2, mapT_mu (keeps_setZ z)]
            refine mean_congr _ fun o _ => ?_
            rw [opened_mapAt (keeps_setZ z), val_mapAt_shut H pk ans lie (keeps_setZ z)
              (winsLied_mapAt (keeps_setZ z) H pk τ) _ _ sh, val_lie_shut H pk ans lie hl' _ _ _ sh]
          simp only [step lie1 (fun _ _ => rfl), step lie2 (fun j hj => (hl j hj).symm)]
          rw [← mean_bind, hlie _ _ _ 0]
          conv_rhs => enter [2, z]; rw [← hlie _ _ _ z]
          rw [mean_const, hlie _ _ _ 0]
      · have hm (lie : Lie) (z : Vec 5 Fq × Vec 6 Fq) : host H pk ans lie x (s.mapAt τ (setZ z)) =
            (host H pk ans lie x s).map fun r => (r.1, r.2.mapAt τ (setZ z)) :=
          host_mapAt H pk ans lie (keeps_setZ z) x s hc (fun n w1 d t ex hn ho hi => hx ⟨n, w1, d, t, ex, hn, ho, hi⟩)
        have he : host H pk ans lie1 x s = host H pk ans lie2 x s := host_lie_congr H pk ans x s
          fun n w1 d t ex hn ho _ => hl _ fun hi => hx ⟨n, w1, d, t, ex, hn, ho, hi⟩
        simp only [val_ask, hm, mean_map]
        rw [he, mean_comm, mean_comm (unif _) (host H pk ans lie2 x s)]
        exact mean_congr _ fun r hr => ih r.1 r.2 (host_uniq H pk ans lie2 x s hs r hr)
    · have e0 (z : Vec 5 Fq × Vec 6 Fq) : s.mapAt τ (setZ z) = s := mapAt_of_le hs (Nat.le_of_not_lt hc)
      simp only [e0, mean_const]
      by_cases hx : s.count = τ ∧ ∃ n msg d, x = .inr (.attempt n msg) ∧ s.nonces[n]? = some ⟨d, none⟩
      · obtain ⟨hct, n, msg, d, rfl, hn⟩ := hx
        rw [val_ask, val_ask, host_attempt H pk ans lie1 hn, host_attempt H pk ans lie2 hn, mean_map, mean_map, hct,
          hans, mean_map, mean_map, mean_unif_prod, mean_unif_prod]
        refine congrArg _ (funext fun w => ?_)
        have e (z : Vec 5 Fq × Vec 6 Fq) : s.afterAttempt n d msg (Gyre.Online.muOf H pk msg) (((w, z), none), none) =
            (s.afterAttempt n d msg (Gyre.Online.muOf H pk msg) (((w, 0), none), none)).mapAt τ (setZ z) :=
          setZ_afterAttempt hs hct
        refine (mean_congr _ fun z _ => ?_).trans ((ih (some w) _ (uniq_afterAttempt (msg := msg)
          (mu := Gyre.Online.muOf H pk msg) (y := (((w, 0), none), none)) hs hn)).trans (mean_congr _ fun z _ => ?_))
        · dsimp only; rw [e z]
        · dsimp only; rw [e z]
      · have he : host H pk ans lie1 x s = host H pk ans lie2 x s := host_lie_congr H pk ans x s
          fun n w1 d t _ hn _ _ => hl _ (by have := hs.1 n _ t hn rfl; omega)
        rw [val_ask, val_ask, he]
        refine mean_congr _ fun r hr => ?_
        have u := host_uniq H pk ans lie2 x s hs r hr
        have hc' : r.2.count ≤ τ := by
          by_cases hct : s.count = τ
          · rw [host_count_noattempt H pk ans lie2 x s (fun n msg d ex hn => hx ⟨hct, n, msg, d, ex, hn⟩) r hr, hct]
          · have := host_count_le H pk ans lie2 x s r hr; omega
        have := ih r.1 r.2 u
        simp only [mapAt_of_le u hc', mean_const] at this
        exact this
end Flat

end GyreHelped.Online
