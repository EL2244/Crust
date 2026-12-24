import GyreHelped.Proof.Online.Map
import Nunatak.Proof.Runs
/-! # What the chance of a false opening of one attempt reads

The chance of a win with a false opening of attempt `τ` never reads that attempt's mask or signature: an opening at its
own high bits rules the event out. So two answers to attempt `τ` that show the same views give the same chance
(`val_swap`), and a value that only attempt `τ` reads may be drawn there (`val_mix`). -/
noncomputable section
namespace GyreHelped.Online
open Classical Finset Function Common
open LowerBounds.Exact (law fixedHash)
open Gyre.Online (View Shown)
open scoped BigOperators ENNReal

/-- An attempt with its mask and signature forgotten. -/
def eraseT (t : AttemptRec) : AttemptRec := { t with shown := (t.shown.1, none), sig := none }
/-- An answer with its mask and signature forgotten. -/
def eraseY (y : Shown × Option Sig) : Shown × Option Sig := ((y.1.1, none), none)

theorem keeps_erase : Keeps eraseT := fun _ => ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

theorem mapT_erase_view (τ : ℕ) (t : AttemptRec) : (mapT τ eraseT t).shown.1 = t.shown.1 := by
  unfold mapT; split_ifs <;> rfl

theorem mapAt_of_le {τ : ℕ} {f : AttemptRec → AttemptRec} {s : State} (hs : s.Uniq) (hc : s.count ≤ τ) :
    s.mapAt τ f = s := by
  suffices e : s.nonces.map (mapR τ f) = s.nonces by
    unfold State.mapAt; rw [e]
  conv_rhs => rw [← List.map_id s.nonces]
  refine List.map_congr_left fun r hr => ?_
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hr
  obtain ⟨d, a⟩ := r
  cases a with
  | none => rfl
  | some t =>
    have := hs.1 n _ t hn rfl
    simp only [mapR, Option.map_some, id, mapT_of_ne (show t.index ≠ τ by omega)]

theorem uniq_afterAttempt {s : State} {n : ℕ} {d : Vec 6 Fq} {msg mu : Bytes} {y : Shown × Option Sig} (hs : s.Uniq)
    (_hn : s.nonces[n]? = some ⟨d, none⟩) : (s.afterAttempt n d msg mu y).Uniq := by
  obtain ⟨h1, h2⟩ := hs
  simp only [State.Uniq, State.afterAttempt]
  refine ⟨fun i q t hq ht => ?_, fun i i' q q' t t' hq ht hq' ht' he => ?_⟩
  · rcases get_set hq with ⟨-, rfl⟩ | ⟨-, hq⟩
    · cases Option.some.inj ht; exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (h1 i q t hq ht)
  · rcases get_set hq with ⟨hi, rfl⟩ | ⟨hi, hq⟩ <;> rcases get_set hq' with ⟨hi', rfl⟩ | ⟨hi', hq'⟩
    · exact hi.trans hi'.symm
    · cases Option.some.inj ht; have := h1 i' q' t' hq' ht'; dsimp only at he; omega
    · cases Option.some.inj ht'; have := h1 i q t hq ht; dsimp only at he; omega
    · exact h2 i i' q q' t t' hq ht hq' ht' he

theorem uniq_opened {s : State} {n : ℕ} {d : Vec 6 Fq} {t0 : AttemptRec} {w1 : Vec 6 (ZMod 16)} (hs : s.Uniq)
    (hn : s.nonces[n]? = some ⟨d, some t0⟩) : (s.opened n d t0 w1).Uniq := by
  obtain ⟨h1, h2⟩ := hs
  simp only [State.Uniq, State.opened]
  refine ⟨fun i q t hq ht => ?_, fun i i' q q' t t' hq ht hq' ht' he => ?_⟩
  · rcases get_set hq with ⟨-, rfl⟩ | ⟨-, hq⟩
    · cases Option.some.inj ht; exact h1 n _ t0 hn rfl
    · exact h1 i q t hq ht
  · rcases get_set hq with ⟨hi, rfl⟩ | ⟨hi, hq⟩ <;> rcases get_set hq' with ⟨hi', rfl⟩ | ⟨hi', hq'⟩
    · exact hi.trans hi'.symm
    · cases Option.some.inj ht; exact hi.trans (h2 n i' _ q' t0 t' hn rfl hq' ht' he)
    · cases Option.some.inj ht'; exact (h2 i n q _ t t0 hq ht hn rfl he).trans hi'.symm
    · exact h2 i i' q q' t t' hq ht hq' ht' he

theorem told_opened {s : State} {n : ℕ} {d : Vec 6 Fq} {t : AttemptRec} {w1 : Vec 6 (ZMod 16)} {τ : ℕ}
    (h : s.nonces[n]? = some ⟨d, some t⟩) (hi : t.index = τ) (hw : w1 = t.shown.1.1) : (s.opened n d t w1).Told τ := by
  have hl : n < s.nonces.length := by
    by_contra c; rw [List.getElem?_eq_none (Nat.le_of_not_lt c)] at h; exact absurd h (by simp)
  exact ⟨_, List.mem_iff_getElem?.2 ⟨n, List.getElem?_set_self hl⟩, { t with opened := some w1 }, rfl, hi,
    by rw [hw]⟩

theorem erase_afterAttempt {τ : ℕ} {s : State} {n : ℕ} {d : Vec 6 Fq} {msg mu : Bytes} {y : Shown × Option Sig}
    (hs : s.Uniq) (hc : s.count = τ) :
    (s.afterAttempt n d msg mu y).mapAt τ eraseT = s.afterAttempt n d msg mu (eraseY y) := by
  have e0 := mapAt_of_le (f := eraseT) hs (le_of_eq hc)
  unfold State.mapAt State.afterAttempt
  simp only [List.map_set]
  have e1 : s.nonces.map (mapR τ eraseT) = s.nonces := congrArg State.nonces e0
  rw [e1]
  congr 2
  simp only [mapR, Option.map_some, mapT, hc, if_true]
  rfl

section Erase
variable (H : Bytes → Out) (pk : PK) (ans : Ans) (lie : Lie) (τ : ℕ)

/-- The chance of a false opening of attempt `τ` never reads its mask or signature. -/
theorem val_erase (p : Run) (s : State) (hs : s.Uniq) :
    val H pk ans lie (winsLied H pk τ) p (s.mapAt τ eraseT) = val H pk ans lie (winsLied H pk τ) p s := by
  induction p generalizing s with
  | ret o => rw [val_ret, val_ret, winsLied_mapAt keeps_erase]
  | draw q k ih => rw [val_draw, val_draw]; exact congrArg _ (funext fun b => ih b s hs)
  | ask x k ih =>
    by_cases hc : τ < s.count
    swap
    · rw [mapAt_of_le hs (Nat.le_of_not_lt hc)]
    by_cases hx : ∃ n w1 d t, x = .inr (.reveal n w1) ∧ s.nonces[n]? = some ⟨d, some t⟩ ∧ t.opened = none ∧
        t.index = τ
    · obtain ⟨n, w1, d, t, rfl, hn, ho, hi⟩ := hx
      have hn' : (s.mapAt τ eraseT).nonces[n]? = some ⟨d, some (mapT τ eraseT t)⟩ := by rw [get_mapAt, hn]; rfl
      have ho' : (mapT τ eraseT t).opened = none := by rw [mapT_opened keeps_erase]; exact ho
      have hw' : (mapT τ eraseT t).shown.1.1 = t.shown.1.1 := mapT_high keeps_erase t
      have u : (s.opened n d t w1).Uniq := uniq_opened hs hn
      by_cases hw : w1 = t.shown.1.1
      · rw [val_ask, val_ask, host_reveal_true H pk ans lie hn' ho' (hw.trans hw'.symm),
          host_reveal_true H pk ans lie hn ho hw, mean_pure, mean_pure, opened_mapAt keeps_erase]
        have tt := told_opened (w1 := w1) hn hi hw
        rw [val_told H pk ans lie _ u tt, val_told H pk ans lie _ (uniq_mapAt keeps_erase u)
          ((told_mapAt keeps_erase _ τ).2 tt)]
      · rw [val_ask, val_ask, host_reveal_false H pk ans lie hn' ho' (fun e => hw (e.trans hw')),
          host_reveal_false H pk ans lie hn ho hw, mean_map, mean_map, mapT_index keeps_erase, mapT_erase_view,
          mapT_mu keeps_erase]
        refine mean_congr _ fun o _ => ?_
        rw [opened_mapAt keeps_erase]
        exact ih _ _ u
    · rw [val_ask, val_ask, host_mapAt H pk ans lie keeps_erase x s hc
        (fun n w1 d t ex hn ho hi => hx ⟨n, w1, d, t, ex, hn, ho, hi⟩), mean_map]
      exact mean_congr _ fun r hr => ih r.1 r.2 (host_uniq H pk ans lie x s hs r hr)
end Erase

/-- The parties read the answers to attempts only when an attempt is made. -/
theorem host_ans_noattempt (H : Bytes → Out) (pk : PK) {ans ans' : Ans} (lie : Lie) (x : Empty ⊕ Ask) (s : State)
    (h : ∀ n msg d, x = .inr (.attempt n msg) → s.nonces[n]? ≠ some ⟨d, none⟩) :
    host H pk ans lie x s = host H pk ans' lie x s := by
  rcases x with y | x; · exact y.elim
  cases x with
  | nonce d => rw [host_nonce, host_nonce]
  | attempt n msg =>
    rw [host_attempt_none H pk ans lie (h n msg · rfl), host_attempt_none H pk ans' lie (h n msg · rfl)]
  | reveal n w1 =>
    by_cases hn : ∃ d t, s.nonces[n]? = some ⟨d, some t⟩ ∧ t.opened = none
    · obtain ⟨d, t, hn, ho⟩ := hn
      by_cases hw : w1 = t.shown.1.1
      · rw [host_reveal_true H pk ans lie hn ho hw, host_reveal_true H pk ans' lie hn ho hw]
      · rw [host_reveal_false H pk ans lie hn ho hw, host_reveal_false H pk ans' lie hn ho hw]
    · have hn' : ∀ d t, s.nonces[n]? = some ⟨d, some t⟩ → t.opened.isSome := fun d t e => by
        cases ho : t.opened with
        | none => exact absurd ⟨d, t, e, ho⟩ hn
        | some w => rfl
      rw [host_reveal_none H pk ans lie hn', host_reveal_none H pk ans' lie hn']

section Swap
variable (H : Bytes → Out) (pk : PK) (lie : Lie) (τ : ℕ)

/-- **Two answers that show the same views.** Answers that differ at attempt `τ` alone, and there only in the mask and
signature, give one chance of a win with a false opening of attempt `τ`. -/
theorem val_swap {ans ans' : Ans} (hF : ∀ j, j ≠ τ → ans j = ans' j)
    (hτ : ∀ d mu, (law (ans τ d mu)).map eraseY = (law (ans' τ d mu)).map eraseY) (p : Run) (s : State) (hs : s.Uniq) :
    val H pk ans lie (winsLied H pk τ) p s = val H pk ans' lie (winsLied H pk τ) p s := by
  induction p generalizing s with
  | ret o => rw [val_ret, val_ret]
  | draw q k ih => rw [val_draw, val_draw]; exact congrArg _ (funext fun b => ih b s hs)
  | ask x k ih =>
    by_cases hc : s.count = τ
    swap
    · rw [val_ask, val_ask, host_ans_congr H pk ans lie x s (hF _ hc)]
      exact mean_congr _ fun r hr => ih r.1 r.2 (host_uniq H pk ans' lie x s hs r hr)
    by_cases hx : ∃ n msg d, x = .inr (.attempt n msg) ∧ s.nonces[n]? = some ⟨d, none⟩
    · obtain ⟨n, msg, d, rfl, hn⟩ := hx
      rw [val_ask, val_ask, host_attempt H pk ans lie hn, host_attempt H pk ans' lie hn, mean_map, mean_map, hc]
      have cont (F : Ans) (hF' : ∀ j, j ≠ τ → F j = ans' j) (y : Shown × Option Sig) :
          val H pk F lie (winsLied H pk τ) (k (some y.1.1.1)) (s.afterAttempt n d msg (Gyre.Online.muOf H pk msg) y) =
            val H pk ans' lie (winsLied H pk τ) (k (some (eraseY y).1.1.1))
              (s.afterAttempt n d msg (Gyre.Online.muOf H pk msg) (eraseY y)) := by
        have u : (s.afterAttempt n d msg (Gyre.Online.muOf H pk msg) y).Uniq := uniq_afterAttempt hs hn
        rw [val_later H pk F lie _ _ _ (fun j hj => hF' j (by simp only [State.afterAttempt] at hj; omega)),
          ← val_erase H pk ans' lie τ _ _ u, erase_afterAttempt hs hc]
        rfl
      set G := fun y : Shown × Option Sig => val H pk ans' lie (winsLied H pk τ) (k (some y.1.1.1))
        (s.afterAttempt n d msg (Gyre.Online.muOf H pk msg) y)
      calc _ = mean (law (ans τ d (Gyre.Online.muOf H pk msg))) fun y => G (eraseY y) :=
            mean_congr _ fun y _ => cont ans hF y
        _ = mean ((law (ans τ d (Gyre.Online.muOf H pk msg))).map eraseY) G := (mean_map _ _ _).symm
        _ = mean ((law (ans' τ d (Gyre.Online.muOf H pk msg))).map eraseY) G := by rw [hτ]
        _ = mean (law (ans' τ d (Gyre.Online.muOf H pk msg))) fun y => G (eraseY y) := mean_map _ _ _
        _ = _ := (mean_congr _ fun y _ => cont ans' (fun _ _ => rfl) y).symm
    · rw [val_ask, val_ask, host_ans_noattempt H pk lie x s (ans' := ans')
        (fun n msg d ex hn => hx ⟨n, msg, d, ex, hn⟩)]
      exact mean_congr _ fun r hr => ih r.1 r.2 (host_uniq H pk ans' lie x s hs r hr)

/-- **A value that only attempt `τ` reads** may be drawn at that attempt. -/
theorem val_mix {β : Type} (ν : PMF β) (G : β → Ans) (Fm : Ans) (hj : ∀ b j, j ≠ τ → G b j = Fm j)
    (hτ : ∀ d mu, law (Fm τ d mu) = ν.bind fun b => law (G b τ d mu)) (last : Bytes × Sig → State → ℝ≥0∞) (p : Run)
    (s : State) : mean ν (fun b => val H pk (G b) lie last p s) = val H pk Fm lie last p s := by
  unfold val
  rw [← mean_bind]
  refine congrArg (mean · _) (Nunatak.lawWith_mix ν (Used := fun t => τ < t.count)
    (fun x t b ht => host_ans_congr H pk _ lie x t (hj b _ (Nat.ne_of_gt ht)))
    (fun x t ht r hr => lt_of_lt_of_le ht (host_count H pk _ lie x t r hr)) (fun x t ht => ?_) p s)
  by_cases ht' : t.count = τ
  swap
  · exact Or.inl fun b => host_ans_congr H pk _ lie x t (hj b _ ht')
  by_cases hx : ∃ n msg d, x = .inr (.attempt n msg) ∧ t.nonces[n]? = some ⟨d, none⟩
  · obtain ⟨n, msg, d, rfl, hn⟩ := hx
    refine Or.inr ⟨?_, fun b r' hr' => ?_⟩
    · simp only [host_attempt H pk _ lie hn]
      rw [ht', hτ, PMF.map_bind]
    · rw [host_attempt H pk _ lie hn, PMF.mem_support_map_iff] at hr'
      obtain ⟨y, -, rfl⟩ := hr'
      simp only [State.afterAttempt, ht']
      omega
  · exact Or.inl fun b => host_ans_noattempt H pk lie x t (fun n msg d ex hn => hx ⟨n, msg, d, ex, hn⟩)
end Swap

end GyreHelped.Online
