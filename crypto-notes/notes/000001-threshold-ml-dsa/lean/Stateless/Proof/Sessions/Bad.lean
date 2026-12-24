import Stateless.Proof.Sessions.Values
import Stateless.Proof.Sessions.Tags
import Common.Tools.Coupled
/-! # The game's check against the simulator's, until a false claim passes a tag

An honest verifier in the game takes a claim of the corrupt party `J` if its tag passes under keys `χ` that `J` lacks
(`realValues`). The simulator takes it only if it is true (`simValues`). The two answer each request alike unless the
request carries a false claim whose tag passes (`respond_agree`). The simulator's run reads no `χ`, so each of its at most
`m` records of a false claim, one for each request that checks tags, passes with chance at most `q^-9` over a uniform `χ` (`bad_bound`).

The tags that honest provers send are the only tags that the honest parties read (`respond_tag`). -/
noncomputable section
namespace Stateless.Sessions
open Classical Finset Function Common Common.Regularity
open Nunatak (G NoncePiece View cOf ctOf dither signature)
open scoped BigOperators ENNReal

/-! ## Only the tags of honest provers are read -/
section Tags
variable (H : Bytes → Out) (A : Mat) (pk : PK) (t : Vec 6 Fq) (J : Party)

theorem send6_tag (V : Values) (T : Party → Party → Item → Finset Poly → Tag) (hT : ∀ P, P ≠ J → T P = V.tag P)
    (S : Session) (h : S.E₂ ≠ J) : send6 { V with tag := T } S = send6 V S := by
  funext i; simp only [send6, claimOf, hT _ h]

theorem send7_tag (V : Values) (T : Party → Party → Item → Finset Poly → Tag) (hT : ∀ P, P ≠ J → T P = V.tag P)
    (S : Session) (m6 : Claims) (h : S.E₁ ≠ J) : send7 H pk t { V with tag := T } S m6 = send7 H pk t V S m6 := by
  funext i; simp only [send7, claimOf, hT _ h]; rfl

theorem send8_tag (V : Values) (T : Party → Party → Item → Finset Poly → Tag) (hT : ∀ P, P ≠ J → T P = V.tag P)
    (S : Session) (m7 : Claims) (h : S.E₂ ≠ J) : send8 { V with tag := T } S m7 = send8 V S m7 := by
  funext i; simp only [send8, claimOf, hT _ h]; rfl

/-- **Only the tags of honest provers are read.** -/
theorem respond_tag (V : Bytes → Values) (T : Bytes → Party → Party → Item → Finset Poly → Tag)
    (hT : ∀ mu P, P ≠ J → T mu P = (V mu).tag P) (held : Bytes → Party → Item → Poly → Tag) (x : Ask) (b : Book) :
    respond H A pk t J (fun mu => { V mu with tag := T mu }) held x b = respond H A pk t J V held x b := by
  cases x with
  | nonces S => rfl
  | attempts S => rfl
  | step6 S =>
    simp only [respond]
    by_cases h : S.E₂ = J
    · simp [h]
    · rw [send6_tag J _ _ (hT _) S h]
  | step7 S m6 =>
    simp only [respond]
    have e6 : (if S.E₂ = J then m6 else send6 { V (muOf H pk S.msg) with tag := T (muOf H pk S.msg) } S) =
        (if S.E₂ = J then m6 else send6 (V (muOf H pk S.msg)) S) := by
      by_cases h : S.E₂ = J
      · simp [h]
      · simp only [h, if_false]; exact send6_tag J _ _ (hT _) S h
    rw [e6]
    by_cases h1 : S.E₁ = J
    · simp [h1]
    · rw [send7_tag H pk t J _ _ (hT _) S _ h1]; rfl
  | step8 S m7 =>
    simp only [respond]
    by_cases h2 : S.E₂ = J
    · simp [h2]
    have e7 : (if S.E₁ = J then m7 else send7 H pk t { V (muOf H pk S.msg) with tag := T (muOf H pk S.msg) } S
          (send6 { V (muOf H pk S.msg) with tag := T (muOf H pk S.msg) } S)) =
        (if S.E₁ = J then m7 else send7 H pk t (V (muOf H pk S.msg)) S (send6 (V (muOf H pk S.msg)) S)) := by
      by_cases h1 : S.E₁ = J
      · simp [h1]
      · simp only [h1, if_false]; rw [send6_tag J _ _ (hT _) S h2, send7_tag H pk t J _ _ (hT _) S _ h1]
    rw [e7, send8_tag J _ _ (hT _) S _ h2]; rfl
  | check S W l => rfl
  | step9 S m6 m8 =>
    simp only [respond]
    by_cases h1 : S.E₁ = J
    · simp [h1]
    by_cases h2 : S.E₂ = J
    · simp only [h2, if_true]; rfl
    · simp only [h2, if_false]
      rw [send6_tag J _ _ (hT _) S h2, send7_tag H pk t J _ _ (hT _) S _ h1, send8_tag J _ _ (hT _) S _ h2]; rfl
end Tags

/-! ## The two checks agree unless a false claim passes -/
section Agree
variable (H : Bytes → Out) (A : Mat) (pk : PK) (t : Vec 6 Fq) (s : Pair) (J : Party) (key : Party → KeyPiece)
  (F : Pieces) (n : Named) (U : Party → Poly → Fin 256 → Tag) (Hd : Dig → Party → Item → Poly → Tag) (χ : Chi)

theorem ok_other (mu : Bytes) {P : Party} (h : P ≠ J) :
    (realValues H A s J key F n U Hd χ mu).ok P = (simValues H A s J key F n U Hd mu).ok P := by
  funext W i cl; simp only [realValues, simValues, h, if_false]

theorem real_ok_iff (mu : Bytes) (W : Party) (i : Item) (cl : Claim) :
    (realValues H A s J key F n U Hd χ mu).ok J W i cl ↔ (recOfClaim H A s J key F n U Hd mu W i cl).Passes χ := by
  simp only [realValues, recOfClaim, Rec.Passes, if_true, Pi.sub_apply]
  rw [eq_sub_iff_add_eq, eq_comm, add_comm]; rfl

theorem sim_ok_of_false {mu : Bytes} {W : Party} {i : Item} {cl : Claim}
    (hf : FalseClaim H A s J key F n U Hd mu W i cl) : ¬ (simValues H A s J key F n U Hd mu).ok J W i cl := by
  obtain ⟨p, hp, hne⟩ := hf
  simp only [simValues, if_true]; exact fun h => hne (h.1 p hp)

theorem ok_iff_of_true {mu : Bytes} {W : Party} {i : Item} {cl : Claim}
    (ht : ¬ FalseClaim H A s J key F n U Hd mu W i cl) :
    (realValues H A s J key F n U Hd χ mu).ok J W i cl ↔ (simValues H A s J key F n U Hd mu).ok J W i cl := by
  have hv : ∀ p ∈ cl.ps, cl.val p = (trueValues H A s key F n.tagKey mu).part W i p := by
    intro p hp; by_contra hne; exact ht ⟨p, hp, hne⟩
  have h0 : ∑ p ∈ cl.ps, chiApply (χ W) p (cl.val p - (trueValues H A s key F n.tagKey mu).part W i p) = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [hv p hp, sub_self]; funext r; simp [chiApply]
  simp only [realValues, simValues, if_true]
  rw [h0, add_zero]; exact ⟨fun h => ⟨hv, h⟩, fun h => h.2⟩

theorem recOf_some {x : Ask} (hf : ∃ W i cl, Checked H A pk t s J key F n U Hd x W i cl ∧
      FalseClaim H A s J key F n U Hd (muOf H pk x.msg) W i cl) :
    ∃ W i cl, Checked H A pk t s J key F n U Hd x W i cl ∧ FalseClaim H A s J key F n U Hd (muOf H pk x.msg) W i cl ∧
      recOf H A pk t s J key F n U Hd x = some (recOfClaim H A s J key F n U Hd (muOf H pk x.msg) W i cl) := by
  refine ⟨_, _, _, (choose_spec (choose_spec (choose_spec hf))).1, (choose_spec (choose_spec (choose_spec hf))).2, ?_⟩
  simp only [recOf, dif_pos hf]

theorem takes6_false (V : Values) (S : Session) (m6 : Claims) {i : Item} {cl : Claim} (hi : S.Lists i)
    (hm : m6 i = some cl) (hr : ¬ V.ok S.E₂ S.E₁ i cl) : ¬ Takes6 V S m6 := by
  intro h; obtain ⟨cl', hm', -, hok⟩ := h i hi
  rw [Option.mem_def, hm, Option.some_inj] at hm'; subst hm'; exact hr hok

theorem takes7_false (V : Values) (S : Session) (m7 : Claims) {i : Item} {cl : Claim} (hi : UpTo S (Opens m7) i)
    (hm : m7 i = some cl) (hr : ¬ V.ok S.E₁ S.E₂ i cl) : ¬ Takes7 H pk t V S m7 := by
  intro h; obtain ⟨cl', hm', hok, -⟩ := h i hi
  rw [Option.mem_def, hm, Option.some_inj] at hm'; subst hm'; exact hr hok

/-- A claim that the simulator's check takes is true. -/
theorem not_false_of_sim_ok {mu : Bytes} {W : Party} {i : Item} {cl : Claim}
    (h : (simValues H A s J key F n U Hd mu).ok J W i cl) : ¬ FalseClaim H A s J key F n U Hd mu W i cl :=
  fun hf => sim_ok_of_false H A s J key F n U Hd hf h

/-- Two tests give one prefix of a list if they agree on each entry whose prefix passes the second test. -/
theorem takeWhile_congr_first {α : Type} (p q : α → Bool) (l : List α)
    (h : ∀ pre a post, l = pre ++ a :: post → (∀ x ∈ pre, q x = true) → p a = q a) :
    l.takeWhile p = l.takeWhile q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha : p a = q a := h [] a l rfl (by simp)
    cases hq : q a
    · rw [List.takeWhile_cons_of_neg (by rw [ha, hq]; simp), List.takeWhile_cons_of_neg (by rw [hq]; simp)]
    · rw [List.takeWhile_cons_of_pos (by rw [ha, hq]), List.takeWhile_cons_of_pos hq]
      refine congrArg (a :: ·) (ih fun pre b post e hpre => h (a :: pre) b post (by rw [e]; rfl) ?_)
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hq
      · exact hpre x hx

/-- The count of a list whose entries before one entry pass and which fails at that entry. -/
theorem okCount_split (V : Values) (S : Session) (W : Party) (pre post : List (Item × Claim)) (a : Item × Claim)
    (h1 : ∀ x ∈ pre, S.Lists x.1 ∧ V.ok (S.other W) W x.1 x.2) (h2 : ¬ (S.Lists a.1 ∧ V.ok (S.other W) W a.1 a.2)) :
    okCount V S W (pre ++ a :: post) = pre.length := by
  unfold okCount
  rw [List.takeWhile_append_of_pos (fun x hx => by simpa using h1 x hx),
    List.takeWhile_cons_of_neg (by simpa using h2), List.append_nil]

theorem takes8_false (V : Values) (S : Session) (m6 : Claims) (m8 : Finals) {i : Item}
    {e : Claim × Option (Vec 5 (ZMod 8) × Vec 5 ℤ)} (hi : UpTo S (Pass7 H pk t V S m6) i) (hp : Pass7 H pk t V S m6 i)
    (hm : m8 i = some e) (hr : ¬ V.ok S.E₂ S.E₁ i e.1) : ¬ Takes8 H pk t V S m6 m8 := by
  intro h; exact hr ((h i hi hp).1 e hm).1
end Agree

section AgreeMain
variable (H : Bytes → Out) (A : Mat) (pk : PK) (t : Vec 6 Fq) (s : Pair) (J : Party) (key : Party → KeyPiece)
  (F : Pieces) (n : Named) (U : Party → Poly → Fin 256 → Tag) (Hd : Dig → Party → Item → Poly → Tag) (χ : Chi)

/-- **The two checks agree unless a false claim passes.** If the record of the step, if any, fails its check under `χ`,
the honest parties answer alike under the game's check and under the simulator's. -/
theorem respond_agree (held : Bytes → Party → Item → Poly → Tag) (x : Ask) (b : Book)
    (h : ∀ r, recOf H A pk t s J key F n U Hd x = some r → ¬ r.Passes χ) :
    respond H A pk t J (realValues H A s J key F n U Hd χ) held x b =
      respond H A pk t J (simValues H A s J key F n U Hd) held x b := by
  by_cases hf : ∃ W i cl, Checked H A pk t s J key F n U Hd x W i cl ∧
      FalseClaim H A s J key F n U Hd (muOf H pk x.msg) W i cl
  · -- a false claim is checked: the chosen one fails both checks, and both answers are a stop
    obtain ⟨W, i, cl, hC, hF, hr⟩ := recOf_some H A pk t s J key F n U Hd hf
    have nr : ¬ (realValues H A s J key F n U Hd χ (muOf H pk x.msg)).ok J W i cl :=
      fun e => h _ hr ((real_ok_iff H A s J key F n U Hd χ _ W i cl).1 e)
    have ns : ¬ (simValues H A s J key F n U Hd (muOf H pk x.msg)).ok J W i cl := sim_ok_of_false H A s J key F n U Hd hF
    cases x with
    | nonces S => exact hC.elim
    | attempts S => exact hC.elim
    | step6 S => exact hC.elim
    | step7 S m6 =>
      obtain ⟨hJ, rfl, hi, hm⟩ := hC
      simp only [Ask.msg] at nr ns
      simp only [respond, if_pos hJ]
      rw [if_neg (fun c => takes6_false _ S m6 hi hm (by rw [hJ]; exact nr) c.2.2),
        if_neg (fun c => takes6_false _ S m6 hi hm (by rw [hJ]; exact ns) c.2.2)]
    | step8 S m7 =>
      obtain ⟨hJ, rfl, hi, hm⟩ := hC
      simp only [Ask.msg] at nr ns
      simp only [respond, if_pos hJ]
      rw [if_neg (fun c => takes7_false H pk t _ S m7 hi hm (by rw [hJ]; exact nr) c.2.2),
        if_neg (fun c => takes7_false H pk t _ S m7 hi hm (by rw [hJ]; exact ns) c.2.2)]
    | step9 S m6 m8 =>
      obtain ⟨hJ, rfl, hc⟩ := hC
      simp only [Ask.msg] at nr ns
      simp only [respond, if_pos hJ]
      rcases hc with ⟨hi, hm⟩ | ⟨hi, hp, e, hm, he⟩
      · rw [if_neg (fun c => takes6_false _ S m6 hi hm (by rw [hJ]; exact nr) c.2.2.1),
          if_neg (fun c => takes6_false _ S m6 hi hm (by rw [hJ]; exact ns) c.2.2.1)]
      · subst he
        rw [if_neg (fun c => takes8_false H pk t (realValues H A s J key F n U Hd χ (muOf H pk S.msg)) S m6 m8 hi hp hm
            (by rw [hJ]; exact nr) c.2.2.2.1),
          if_neg (fun c => takes8_false H pk t (simValues H A s J key F n U Hd (muOf H pk S.msg)) S m6 m8 hi hp hm
            (by rw [hJ]; exact ns) c.2.2.2.1)]
    | check S Wv l =>
      obtain ⟨hJ, rfl, pre, post, rfl, hi, hpre⟩ := hC
      simp only [Ask.msg] at nr ns hpre
      have hreal : ∀ x ∈ pre, S.Lists x.1 ∧ (realValues H A s J key F n U Hd χ (muOf H pk S.msg)).ok (S.other W) W x.1 x.2 :=
        fun x hx => ⟨(hpre x hx).1, by
          rw [hJ]; exact (ok_iff_of_true H A s J key F n U Hd χ (not_false_of_sim_ok H A s J key F n U Hd
            (hpre x hx).2)).2 (hpre x hx).2⟩
      have hsim : ∀ x ∈ pre, S.Lists x.1 ∧ (simValues H A s J key F n U Hd (muOf H pk S.msg)).ok (S.other W) W x.1 x.2 :=
        fun x hx => ⟨(hpre x hx).1, by rw [hJ]; exact (hpre x hx).2⟩
      simp only [respond]
      rw [okCount_split _ S W pre post (i, cl) hreal (fun h => nr (by have h2 := h.2; rw [hJ] at h2; exact h2)),
        okCount_split _ S W pre post (i, cl) hsim (fun h => ns (by have h2 := h.2; rw [hJ] at h2; exact h2))]
  · -- every checked claim is true: the two checks agree on each
    have ht : ∀ W i cl, Checked H A pk t s J key F n U Hd x W i cl →
        ((realValues H A s J key F n U Hd χ (muOf H pk x.msg)).ok J W i cl ↔
          (simValues H A s J key F n U Hd (muOf H pk x.msg)).ok J W i cl) :=
      fun W i cl hC => ok_iff_of_true H A s J key F n U Hd χ fun hF => hf ⟨W, i, cl, hC, hF⟩
    cases x with
    | nonces S => rfl
    | attempts S => rfl
    | step6 S => rfl
    | step7 S m6 =>
      simp only [Ask.msg] at ht
      simp only [respond]
      by_cases hJ : S.E₂ = J
      · simp only [if_pos hJ]
        have e : Takes6 (realValues H A s J key F n U Hd χ (muOf H pk S.msg)) S m6 ↔
            Takes6 (simValues H A s J key F n U Hd (muOf H pk S.msg)) S m6 := by
          unfold Takes6
          refine forall_congr' fun i => imp_congr_right fun hi => exists_congr fun cl => ?_
          refine ⟨fun ⟨hm, hps, hok⟩ => ⟨hm, hps, ?_⟩, fun ⟨hm, hps, hok⟩ => ⟨hm, hps, ?_⟩⟩
          · rw [hJ] at hok ⊢; exact (ht _ i cl ⟨hJ, rfl, hi, hm⟩).1 hok
          · rw [hJ] at hok ⊢; exact (ht _ i cl ⟨hJ, rfl, hi, hm⟩).2 hok
        simp only [e]; rfl
      · simp only [if_neg hJ, Takes6, ok_other H A s J key F n U Hd χ _ hJ]; rfl
    | step8 S m7 =>
      simp only [Ask.msg] at ht
      simp only [respond]
      by_cases hJ : S.E₁ = J
      · simp only [if_pos hJ]
        have e : Takes7 H pk t (realValues H A s J key F n U Hd χ (muOf H pk S.msg)) S m7 ↔
            Takes7 H pk t (simValues H A s J key F n U Hd (muOf H pk S.msg)) S m7 := by
          unfold Takes7
          refine forall_congr' fun i => imp_congr_right fun hi => exists_congr fun cl => ?_
          refine ⟨fun ⟨hm, hok, hc⟩ => ⟨hm, ?_, hc⟩, fun ⟨hm, hok, hc⟩ => ⟨hm, ?_, hc⟩⟩
          · rw [hJ] at hok ⊢; exact (ht _ i cl ⟨hJ, rfl, hi, hm⟩).1 hok
          · rw [hJ] at hok ⊢; exact (ht _ i cl ⟨hJ, rfl, hi, hm⟩).2 hok
        simp only [e]; rfl
      · simp only [if_neg hJ, Takes7, ok_other H A s J key F n U Hd χ _ hJ]; rfl
    | step9 S m6 m8 =>
      simp only [Ask.msg] at ht
      simp only [respond]
      by_cases hJ : S.E₂ = J
      · simp only [if_pos hJ]
        have e6 : Takes6 (realValues H A s J key F n U Hd χ (muOf H pk S.msg)) S m6 ↔
            Takes6 (simValues H A s J key F n U Hd (muOf H pk S.msg)) S m6 := by
          unfold Takes6
          refine forall_congr' fun i => imp_congr_right fun hi => exists_congr fun cl => ?_
          refine ⟨fun ⟨hm, hps, hok⟩ => ⟨hm, hps, ?_⟩, fun ⟨hm, hps, hok⟩ => ⟨hm, hps, ?_⟩⟩
          · rw [hJ] at hok ⊢; exact (ht _ i cl ⟨hJ, rfl, Or.inl ⟨hi, hm⟩⟩).1 hok
          · rw [hJ] at hok ⊢; exact (ht _ i cl ⟨hJ, rfl, Or.inl ⟨hi, hm⟩⟩).2 hok
        have e8 : Takes8 H pk t (realValues H A s J key F n U Hd χ (muOf H pk S.msg)) S m6 m8 ↔
            Takes8 H pk t (simValues H A s J key F n U Hd (muOf H pk S.msg)) S m6 m8 := by
          unfold Takes8
          refine forall_congr' fun i => imp_congr_right fun hi => imp_congr_right fun hp => and_congr ?_ Iff.rfl
          refine forall_congr' fun e => imp_congr_right fun hm => ?_
          rw [hJ]; exact and_congr (ht _ i e.1 ⟨hJ, rfl, Or.inr ⟨hi, hp, e, hm, rfl⟩⟩) Iff.rfl
        have e9 : Sound9 H A pk t (realValues H A s J key F n U Hd χ (muOf H pk S.msg)) S m6 m8 ↔
            Sound9 H A pk t (simValues H A s J key F n U Hd (muOf H pk S.msg)) S m6 m8 := by
          unfold Sound9
          refine forall_congr' fun i => forall_congr' fun cl => forall_congr' fun u => forall_congr' fun mm =>
            imp_congr_right fun hm => imp_congr_right fun hi => imp_congr_right fun hp => ?_
          rw [hJ]
          exact imp_congr (ht _ i cl ⟨hJ, rfl, Or.inr ⟨hi, hp, _, hm, rfl⟩⟩) Iff.rfl
        simp only [e6, e8, e9]; rfl
      · simp only [if_neg hJ, Takes6, Takes8, Sound9, ok_other H A s J key F n U Hd χ _ hJ]; rfl
    | check S Wv l =>
      simp only [Ask.msg] at ht
      simp only [respond]
      have e : okCount (realValues H A s J key F n U Hd χ (muOf H pk S.msg)) S Wv l =
          okCount (simValues H A s J key F n U Hd (muOf H pk S.msg)) S Wv l := by
        by_cases hJ : S.other Wv = J
        · unfold okCount
          refine congrArg List.length (takeWhile_congr_first _ _ l fun pre a post e hpre => ?_)
          by_cases hl : S.Lists a.1
          · have hC : Checked H A pk t s J key F n U Hd (.check S Wv l) Wv a.1 a.2 :=
              ⟨hJ, rfl, pre, post, e, hl, fun x hx => by
                have := hpre x hx; simp only [decide_eq_true_eq] at this; rw [hJ] at this; exact this⟩
            have := ht _ _ _ hC
            rw [hJ]
            simp only [hl, true_and, this]
          · simp only [hl, false_and]
        · simp only [okCount, ok_other H A s J key F n U Hd χ _ hJ]
      rw [e]
end AgreeMain

/-! ## The bound -/

/-- A uniform table of keys, read at one party, is a uniform key. -/
theorem mean_unif_eval {X : Type} [Fintype X] [Nonempty X] (W : Party) (g : X → ℝ≥0∞) :
    mean (unif (Party → X)) (fun χ => g (χ W)) = mean (unif X) g := by
  have e := mean_unif_congr (Equiv.piSplitAt W fun _ => X) fun u => g u.1
  simp only [Equiv.piSplitAt_apply] at e
  rw [e, mean_unif_prod]; simp only [mean_const]

/-- A false claim passes its check under a uniform `χ` with chance at most `q^-9`. -/
theorem rec_passes_rarely (r : Rec) (hr : ∃ p ∈ r.ps, r.err p ≠ 0) :
    mean (unif Chi) (fun χ => ind (r.Passes χ)) ≤ ((q : ℝ≥0∞) ^ 9)⁻¹ := by
  have e := mean_unif_eval r.W fun c : Poly → Fin 9 → Fin 256 → Fq =>
    ind ((∑ p ∈ r.ps, fun k : Fin 9 => ∑ j, c p k j * r.err p j) = r.gap)
  have : (fun χ : Chi => ind (r.Passes χ)) =
      fun χ => ind ((∑ p ∈ r.ps, fun k : Fin 9 => ∑ j, χ r.W p k j * r.err p j) = r.gap) := rfl
  rw [this, e]; exact false_passes_rarely r.ps r.err hr r.gap

/-- A list of events holds somewhere with chance at most the sum of their chances. -/
theorem ind_exists_list_le {β : Type} (l : List β) (E : β → Prop) :
    ind (∃ r ∈ l, E r) ≤ (l.map fun r => ind (E r)).sum := by
  induction l with
  | nil => simp [ind]
  | cons a l ih =>
    simp only [List.mem_cons, exists_eq_or_imp, List.map_cons, List.sum_cons]
    exact (ind_or_le _ _).trans (add_le_add le_rfl ih)

theorem mean_list_sum {γ β : Type} (p : PMF γ) (l : List β) (g : β → γ → ℝ≥0∞) :
    mean p (fun c => (l.map fun r => g r c).sum) = (l.map fun r => mean p (g r)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, mean_add, ih]

section Bound
variable (H : Bytes → Out) (A : Mat) (pk : PK) (t : Vec 6 Fq) (s : Pair) (J : Party) (key : Party → KeyPiece)
  (F : Pieces) (n : Named) (U : Party → Poly → Fin 256 → Tag) (Hd : Dig → Party → Item → Poly → Tag)
  (held : Bytes → Party → Item → Poly → Tag)

/-- The honest parties, on the values `V`, with a record of each false claim that a step checks. -/
def hostRec (V : Bytes → Values) (x : Ask) (u : Book × List Rec) : PMF (x.Reply × Book × List Rec) :=
  PMF.pure ((respond H A pk t J V held x u.1).1, (respond H A pk t J V held x u.1).2,
    (recOf H A pk t s J key F n U Hd x).toList ++ u.2)

/-- Some record passes its check under `χ`. -/
def BadRec (χ : Chi) (u : Book × List Rec) : Prop := ∃ r ∈ u.2, r.Passes χ

theorem recOf_false {x : Ask} {r : Rec} (h : recOf H A pk t s J key F n U Hd x = some r) : ∃ p ∈ r.ps, r.err p ≠ 0 := by
  unfold recOf at h
  dsimp only at h
  split_ifs at h with hf
  · rw [Option.some_inj] at h; subst h
    obtain ⟨p, hp, hne⟩ := (choose_spec (choose_spec (choose_spec hf))).2
    exact ⟨p, hp, by simp only [recOfClaim, Pi.sub_apply]; exact sub_ne_zero.2 hne⟩

theorem recOf_length (x : Ask) : (recOf H A pk t s J key F n U Hd x).toList.length ≤ (Ask.checks x).toNat := by
  cases x with
  | step7 S m6 => simp only [Ask.checks, Bool.toNat_true]; cases recOf H A pk t s J key F n U Hd _ <;> simp
  | step8 S m7 => simp only [Ask.checks, Bool.toNat_true]; cases recOf H A pk t s J key F n U Hd _ <;> simp
  | step9 S m6 m8 => simp only [Ask.checks, Bool.toNat_true]; cases recOf H A pk t s J key F n U Hd _ <;> simp
  | check S W l => simp only [Ask.checks, Bool.toNat_true]; cases recOf H A pk t s J key F n U Hd _ <;> simp
  | nonces S => simp [recOf, Checked]
  | attempts S => simp [recOf, Checked]
  | step6 S => simp [recOf, Checked]

theorem hostRec_forget (V : Bytes → Values) {α : Type} (p : Prog Ask Ask.Reply α) (b₀ : Book) (R₀ : List Rec)
    (Fn : α × Book → ℝ≥0∞) :
    mean (lawWith (hostRec H A pk t s J key F n U Hd held V) p (b₀, R₀)) (fun r => Fn (r.1, r.2.1)) =
      mean (lawWith (fun y b => PMF.pure (respond H A pk t J V held y b)) p b₀) Fn := by
  have e := lawWith_abs (h := hostRec H A pk t s J key F n U Hd held V) Prod.fst
    (h' := fun y b => PMF.pure (respond H A pk t J V held y b)) (fun x u => by rw [hostRec, PMF.pure_map]) p (b₀, R₀)
  rw [← e, mean_map]

/-- **The game's check against the simulator's.** Over a uniform `χ`, a test of a run whose honest parties check claims
of `J` under `χ` lies within `q^-9` for each request that checks tags of the same test under the simulator's check. -/
theorem bad_bound {α : Type} (p : Prog Ask Ask.Reply α) {m : ℕ} (hp : p.Calls Ask.checks m) (b₀ : Book)
    (Fn : α × Book → ℝ≥0∞) (h1 : ∀ r, Fn r ≤ 1) :
    mean (unif Chi) (fun χ => mean (lawWith (fun y b =>
      PMF.pure (respond H A pk t J (realValues H A s J key F n U Hd χ) held y b)) p b₀) Fn) ≤
    mean (lawWith (fun y b => PMF.pure (respond H A pk t J (simValues H A s J key F n U Hd) held y b)) p b₀) Fn +
      m * ((q : ℝ≥0∞) ^ 9)⁻¹ := by
  set hS := hostRec H A pk t s J key F n U Hd held (simValues H A s J key F n U Hd) with hS_def
  -- for each χ, identical until a record passes
  have step : ∀ χ : Chi, mean (lawWith (fun y b =>
      PMF.pure (respond H A pk t J (realValues H A s J key F n U Hd χ) held y b)) p b₀) Fn ≤
      mean (lawWith (fun y b => PMF.pure (respond H A pk t J (simValues H A s J key F n U Hd) held y b)) p b₀) Fn +
        mean (lawWith hS p (b₀, [])) (fun r => ind (BadRec χ r.2)) := by
    intro χ
    rw [← hostRec_forget H A pk t s J key F n U Hd held _ p b₀ [] Fn,
      ← hostRec_forget H A pk t s J key F n U Hd held _ p b₀ [] Fn]
    refine mean_lawWith_until_bad (Bad := BadRec χ) ?_ ?_ p (b₀, []) fun r => h1 _
    · intro x u hu r hr
      by_cases hb : ∃ r0, recOf H A pk t s J key F n U Hd x = some r0 ∧ r0.Passes χ
      · obtain ⟨r0, e0, hp0⟩ := hb
        have bad_pt : ∀ V : Bytes → Values, BadRec χ ((respond H A pk t J V held x u.1).2,
            (recOf H A pk t s J key F n U Hd x).toList ++ u.2) :=
          fun V => ⟨r0, by rw [e0]; simp, hp0⟩
        simp only [hostRec, PMF.pure_apply]
        rw [if_neg, if_neg]
        · intro e; apply hr; rw [e]; exact bad_pt _
        · intro e; apply hr; rw [e]; exact bad_pt _
      · have hag : ∀ r0, recOf H A pk t s J key F n U Hd x = some r0 → ¬ r0.Passes χ :=
          fun r0 e0 hp0 => hb ⟨r0, e0, hp0⟩
        simp only [hostRec, respond_agree H A pk t s J key F n U Hd χ held x u.1 hag]
    · intro x u hu r hr
      simp only [hostRec, PMF.support_pure, Set.mem_singleton_iff] at hr
      subst hr
      obtain ⟨r0, h0, hp0⟩ := hu
      exact ⟨r0, List.mem_append_right _ h0, hp0⟩
  -- records of the simulator's run are false claims, at most m of them
  have inv : ∀ r ∈ (lawWith hS p (b₀, [])).support, ∀ r0 ∈ r.2.2, ∃ q ∈ r0.ps, r0.err q ≠ 0 := by
    refine lawWith_inv (Inv := fun u : Book × List Rec => ∀ r0 ∈ u.2, ∃ q ∈ r0.ps, r0.err q ≠ 0) ?_ p (by simp)
    intro x u hu r hr
    simp only [hS_def, hostRec, PMF.support_pure, Set.mem_singleton_iff] at hr
    subst hr
    intro r0 h0
    rcases List.mem_append.1 h0 with h0 | h0
    · exact recOf_false H A pk t s J key F n U Hd (Option.mem_toList.1 h0)
    · exact hu r0 h0
  have cnt : ∀ r ∈ (lawWith hS p (b₀, [])).support, r.2.2.length ≤ m := by
    intro r hr
    have := lawWith_grows (h := hS) (o := Ask.checks) (μ := fun u => (u.2.length : ℕ∞)) (k := 1)
      (fun x u r hr => by
        simp only [hS_def, hostRec, PMF.support_pure, Set.mem_singleton_iff] at hr
        subst hr
        simp only [List.length_append, one_mul, Nat.cast_add]
        rw [add_comm]; gcongr; exact_mod_cast recOf_length H A pk t s J key F n U Hd x) hp.law (b₀, []) r hr
    simpa using this
  calc mean (unif Chi) (fun χ => mean (lawWith (fun y b =>
        PMF.pure (respond H A pk t J (realValues H A s J key F n U Hd χ) held y b)) p b₀) Fn)
      ≤ mean (unif Chi) (fun χ =>
          mean (lawWith (fun y b => PMF.pure (respond H A pk t J (simValues H A s J key F n U Hd) held y b)) p b₀) Fn +
          mean (lawWith hS p (b₀, [])) (fun r => ind (BadRec χ r.2))) := mean_mono _ fun χ _ => step χ
    _ = mean (lawWith (fun y b => PMF.pure (respond H A pk t J (simValues H A s J key F n U Hd) held y b)) p b₀) Fn +
          mean (lawWith hS p (b₀, [])) (fun r => mean (unif Chi) fun χ => ind (BadRec χ r.2)) := by
        rw [mean_add, mean_const, mean_comm]
    _ ≤ _ := by
        gcongr
        refine mean_le _ fun r hr => ?_
        calc mean (unif Chi) (fun χ => ind (BadRec χ r.2))
            ≤ mean (unif Chi) (fun χ => (r.2.2.map fun r0 => ind (r0.Passes χ)).sum) :=
              mean_mono _ fun χ _ => ind_exists_list_le _ _
          _ = (r.2.2.map fun r0 => mean (unif Chi) fun χ => ind (r0.Passes χ)).sum := mean_list_sum _ _ _
          _ ≤ (r.2.2.map fun _ => ((q : ℝ≥0∞) ^ 9)⁻¹).sum := by
              refine List.sum_le_sum fun r0 h0 => ?_
              exact rec_passes_rarely r0 (inv r hr r0 h0)
          _ ≤ m * ((q : ℝ≥0∞) ^ 9)⁻¹ := by
              simp only [List.map_const', List.sum_replicate, nsmul_eq_mul]
              gcongr; exact_mod_cast cnt r hr
end Bound
end Stateless.Sessions
