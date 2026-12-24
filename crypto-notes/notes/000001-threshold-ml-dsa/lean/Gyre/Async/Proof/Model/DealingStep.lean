import Gyre.Async.Proof.Model.DealingActs
import Gyre.Async.Proof.Model.DealingRepair
import Gyre.Async.Proof.Model.OutputActs
import Gyre.Async.Statement.Model.Taken

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Gyre.Async

namespace Dealing

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {c : Ctx K A P} {σ : State P A} {pid : ℕ} {x : Proc P A} {r : Res P A}

theorem plain_of_arith {y : Fact P A} (h : y.Arith) : Plain y := by
  cases y with
  | made s l pay => cases pay <;> simp_all [Fact.Arith, Pay.Arith, Plain, PlainPay]
  | got s l pay => cases pay <;> simp_all [Fact.Arith, Pay.Arith, Plain]
  | _ => simp_all [Fact.Arith, Plain]

theorem act_ok (hG : c.Good) (hσ : c.Reachable Faults.none σ) (h : Inv c σ) (hx : σ.running pid = some x)
    {b : Local P A} (ha : c.act Faults.none (c.auth σ) x b = some r) : ActOk c σ pid x r := by
  cases b with
  | deal a =>
    cases a with
    | deal s b keys N => exact actOk_deal h hx ha
    | good s i H => exact actOk_good h hx ha
    | state s b left undone => exact actOk_state h hx ha
    | ask s b i => exact actOk_ask h hx ha
    | answer s b l => exact actOk_answer h hx ha
    | forward s b i l => exact actOk_forward h hx ha
    | rebuild s b i hs => exact actOk_rebuild hσ h hx ha
    | confirm s b i l => exact actOk_confirm hσ h hx ha
    | help s b i => exact actOk_help h hx ha
    | relay s b i l hs => exact actOk_relay h hx ha
    | helped s b i hs => exact actOk_helped hσ h hx ha
  | arith a =>
    obtain ⟨y, -, hA⟩ := Calc.adds (au := c.auth σ) ha
    exact actOk_plain h hx (fun z hz => plain_of_arith (hA.arith z hz)) (by simp [hA.posts]) (by simp [hA.sigs])
  | attempts a =>
    cases a with
    | result s k =>
      simp only [Ctx.act, Ctx.actAttempt, Ctx.actResult, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ha
      obtain ⟨_, _, _, _, _, _, rfl⟩ := ha
      exact actOk_plain h hx (by simp [Plain]) (by simp) (by simp)
  | out a =>
    obtain ⟨h1, h2, h3⟩ := Output.actOut_adds ha
    refine actOk_plain h hx (fun z hz => ?_) (fun m hm fr e => absurd e (h2 m hm fr)) h3
    have := h1 z hz
    cases z <;> trivial
  | join s => exact actOk_join h hx ha
  | echo s k => exact actOk_echo h hx ha
  | hold s k => exact actOk_hold h hx ha
  | send s l pay => exact actOk_send h hx ha

theorem takeFrame_mem {au : P → Signed P A → Bool} {q : P} {fr : Frame P A} {z : Fact P A}
    (hz : z ∈ c.takeFrame Faults.none au x q fr) : z = .got fr.sid fr.src fr.pay ∨ ∃ H y, z = .first fr.sid fr.src H ∧
      fr.pay.dealerHd = some H ∧ x.firstHd fr.sid H.b fr.src = none ∧ fr.sid.party fr.src = some q ∧
      c.live x fr.sid = some y ∧ fr.src ≠ y.1 := by
  unfold Ctx.takeFrame at hz
  split at hz
  · rename_i hc
    simp only [Bool.and_eq_true, Faults.none, Bool.false_or, decide_eq_true_eq, Option.any_eq_true] at hc
    obtain ⟨⟨⟨y, hy, -, hy2⟩, hq⟩, -⟩ := hc
    split at hz
    · split at hz
      · exact Or.inl (List.mem_singleton.1 hz)
      · simp at hz
    · split at hz
      · split at hz
        · rename_i H hH
          split at hz
          · rename_i hn
            rcases List.mem_cons.1 hz with rfl | hz
            · exact Or.inr ⟨H, y, rfl, hH, Option.isNone_iff_eq_none.1 hn, hq, hy, hy2⟩
            · exact Or.inl (List.mem_singleton.1 hz)
          · split at hz
            · exact Or.inl (List.mem_singleton.1 hz)
            · simp at hz
        · exact Or.inl (List.mem_singleton.1 hz)
      · simp at hz
  · simp at hz

theorem takeFrame_guard {au : P → Signed P A → Bool} {q : P} {fr : Frame P A} {z : Fact P A}
    (hz : z ∈ c.takeFrame Faults.none au x q fr) :
    ∃ y, c.live x fr.sid = some y ∧ y.1 = fr.dst ∧ fr.sid.party fr.src = some q ∧ fr.src ∈ fr.sid.members := by
  unfold Ctx.takeFrame at hz
  split at hz
  · rename_i hc
    simp only [Bool.and_eq_true, Faults.none, Bool.false_or, decide_eq_true_eq, Option.any_eq_true] at hc
    obtain ⟨⟨⟨y, hy, hy1, -⟩, hq⟩, hl, -⟩ := hc
    exact ⟨y, hy, hy1, hq, member_of_life hq hl⟩
  · simp at hz

theorem net_relay (h : Inv c σ) {y : Ev P (P × Msg P A)} (hy : y ∈ σ.net) {fr : Frame P A} {i b : ℕ} {xs : List A}
    (e : y.x.2 = .frame fr) (hp : fr.pay = .relay i b xs) :
    (OneHeld c → c.honest fr.sid i = false) ∧ ∃ z ∈ σ.procs, ∃ sts H, Fact.held (.deal fr.sid b sts) ∈ z.mem ∧
      Ctx.countedAt Faults.none fr.sid b sts i = some H ∧ RelayOf c fr.sid i H fr.src fr.dst xs := by
  rcases (h.net y hy fr e).2 with k | ⟨z, hz, sh, h1, h2⟩
  · rw [hp] at k
    cases k
  · rw [hp] at h2
    obtain ⟨h0, j, sh', sts, H, hj, hk⟩ := h.facts z hz _ h2
    obtain ⟨rfl, -⟩ := (h.once z hz).2 _ _ _ _ _ h1 hj
    exact ⟨h0, z, hz, sts, H, hk⟩

theorem take_ok (h : Inv c σ) (hx : σ.running pid = some x) {q : P} {m : Msg P A}
    (hsrc : ∀ fr H, m = .frame fr → fr.pay.dealerHd = some H → fr.sid.party fr.src = some q →
      Dealt σ fr.sid fr.src H ∨ c.honest fr.sid fr.src = false)
    (hrel : ∀ fr i b xs, m = .frame fr → fr.pay = .relay i b xs → fr.sid.party fr.src = some q →
      c.honest fr.sid fr.src = true → (OneHeld c → c.honest fr.sid i = false) ∧ ∃ z ∈ σ.procs, ∃ sts H,
        Fact.held (.deal fr.sid b sts) ∈ z.mem ∧ Ctx.countedAt Faults.none fr.sid b sts i = some H ∧ RelayOf c fr.sid i H fr.src fr.dst xs) :
    ActOk c σ pid x { facts := c.take Faults.none (c.auth σ) x q m } := by
  cases m with
  | frame fr =>
    have hf : ∀ z ∈ c.take Faults.none (c.auth σ) x q (.frame fr), FactOk c σ x z := fun z hz => by
      obtain ⟨y0, hy0, hd0, hq0, hm0⟩ := takeFrame_guard hz
      rcases takeFrame_mem hz with rfl | ⟨H, y, rfl, hH, -, hq, hy, hne⟩
      · cases hp : fr.pay with
        | relay i b xs => exact ⟨fr.dst, y0.2, hd0 ▸ live_joined hy0, hrel fr i b xs rfl hp hq0⟩
        | ask H hs => exact hm0
        | _ => trivial
      · refine ⟨⟨y.1, y.2, live_joined hy, fun e => absurd e hne⟩, fun hon => ?_⟩
        rcases hsrc fr H rfl hH hq with k | k
        · exact k
        · rw [k] at hon
          cases hon
    refine ⟨fun z hz => factOk_mono (ext_add hx).1 (grows_add x _) (hf z hz), ?_, by simp, by simp⟩
    cases hd : fr.pay.dealerHd with
    | none =>
      refine onceOk_append (h.once x (running_mem hx)) fun z hz => ?_
      rcases takeFrame_mem hz with rfl | ⟨H, y, -, hH, -⟩
      · exact fun k => k
      · rw [hd] at hH
        cases hH
    | some H =>
      by_cases hn : x.firstHd fr.sid H.b fr.src = none
      · refine onceOk_add_first (s := fr.sid) (i := fr.src) (H := H) (h.once x (running_mem hx)) (fun z hz => ?_)
          fun H' hb => firstHd_none hn H' hb
        rcases takeFrame_mem hz with rfl | ⟨H', y, rfl, hH, -⟩
        · exact Or.inr fun k => k
        · rw [hd] at hH
          cases hH
          exact Or.inl rfl
      · refine onceOk_append (h.once x (running_mem hx)) fun z hz => ?_
        rcases takeFrame_mem hz with rfl | ⟨H', y, -, hH, hn', -⟩
        · exact fun k => k
        · rw [hd] at hH
          cases hH
          exact absurd hn' hn
  | give s j v =>
    refine actOk_plain h hx (fun z hz => ?_) (by simp) (by simp)
    rw [(Output.takeGive_mem hz).1]
    trivial
  | obj q' b => exact actOk_plain h hx (by simp [Ctx.take]) (by simp) (by simp)

theorem valid_logOk {w : ℕ} {lg : Log P A} {e : Entry P A} (hv : c.valid Faults.none (c.auth σ) w lg e = true) :
    LogOk c σ e := by
  cases e with
  | opn s =>
    simp only [Ctx.valid, Ctx.openOk, Faults.none, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hv
    exact hv.2.1.2
  | deal s b sts =>
    simp only [Ctx.valid, Faults.none, Bool.false_or, Bool.false_eq_true, if_false, Bool.and_eq_true,
      List.all_eq_true, decide_eq_true_eq] at hv
    exact ⟨hv.1.1.2, hv.1.2, hv.2.trans (List.length_filterMap_le _ _)⟩
  | _ => trivial

theorem inv_step (hG : c.Good) (hσ : c.Reachable Faults.none σ) (h : Inv c σ) {a : Act P A} {σ' : State P A}
    (hs : c.step Faults.none a σ = some σ') : Inv c σ' := by
  cases a with
  | start p life =>
    simp only [Ctx.step] at hs
    split at hs
    · cases hs
    · rename_i hp
      cases hs
      have he : ∀ l, Ext σ { σ with procs := σ.procs ++ l } := fun l =>
        ⟨fun z hz => ⟨z, List.mem_append_left _ hz, Grows.refl z⟩, fun _ hy => hy⟩
      refine ⟨fun z hz => ?_, fun z hz y hy => ?_, fun z hz => ?_, fun y hy => netOk_mono (he _) (h.net y hy),
        fun y hy => sigOk_mono (he _) (h.sigs y hy), fun z hz w e hm => ?_⟩
      all_goals rcases List.mem_append.1 hz with hz | hz
      · exact h.honest z hz
      · rw [List.mem_singleton.1 hz]
        simpa using hp
      · exact factOk_mono (he _) (Grows.refl z) (h.facts z hz y hy)
      · rw [List.mem_singleton.1 hz] at hy
        simp at hy
      · exact h.once z hz
      · rw [List.mem_singleton.1 hz]
        exact ⟨fun _ _ _ _ h1 => by simp at h1, fun _ _ _ _ _ h1 => by simp at h1⟩
      · exact logOk_mono (he _) (h.logs z hz w e hm)
      · rw [List.mem_singleton.1 hz] at hm
        simp at hm
  | stop pid =>
    simp only [Ctx.step, Option.map_eq_some_iff] at hs
    obtain ⟨x, hx, rfl⟩ := hs
    exact inv_set (x' := { x with up := false }) (newNet := []) (newSigs := []) h (running_spec hx)
      ⟨rfl, rfl, fun _ h => h, fun _ _ h => h⟩ rfl rfl (List.append_nil _).symm (fun y hy => Or.inl hy)
      (h.once x (running_mem hx)) (by simp) (by simp) (fun w e he => Or.inl he)
  | approve pid y =>
    simp only [Ctx.step, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at hs
    obtain ⟨x, hx, hy, rfl⟩ := hs
    refine inv_add h hx (actOk_facts h hx fun z hz => ?_)
    rw [List.mem_singleton.1 hz]
    refine ⟨fun rr e => ?_, fun k => k⟩
    subst e
    simpa [Ctx.mayApprove, Faults.none] using hy
  | loc pid b =>
    simp only [Ctx.step, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs
    obtain ⟨x, hx, r, hr, rfl⟩ := hs
    exact inv_add h hx (act_ok hG hσ h hx hr)
  | arrive pid idx =>
    simp only [Ctx.step, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at hs
    obtain ⟨x, hx, y, hy, -, rfl⟩ := hs
    exact inv_add h hx (take_ok h hx (fun fr H e hH _ => Or.inl (net_dealt h (List.mem_of_getElem? hy) e hH))
      fun fr i b xs e hp _ _ => net_relay h (List.mem_of_getElem? hy) e hp)
  | inject pid q m =>
    simp only [Ctx.step, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Faults.none,
      Bool.false_or] at hs
    obtain ⟨x, hx, hq, rfl⟩ := hs
    exact inv_add h hx (take_ok h hx (fun fr H _ _ hp => Or.inr (not_honest hp hq))
      fun fr i b xs _ _ hp hon => by rw [not_honest hp hq] at hon; cases hon)
  | read pid w e =>
    simp only [Ctx.step, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Faults.none,
      Bool.false_or] at hs
    obtain ⟨x, hx, hv, rfl⟩ := hs
    have hlog : ∀ w' e', e' ∈ (if w' = w then x.logs w ++ [e] else x.logs w') ↔ e' ∈ x.logs w' ∨ (w' = w ∧ e' = e) := by
      intro w' e'
      split
      · rename_i hw
        simp [hw]
      · rename_i hw
        simp [hw]
    refine inv_set (x' := { x with logs := fun w' => if w' = w then x.logs w ++ [e] else x.logs w' }) (newNet := [])
      (newSigs := []) h (running_spec hx) ⟨rfl, rfl, fun _ h => h, fun w' e' he' => (hlog w' e').2 (Or.inl he')⟩ rfl rfl
      (List.append_nil _).symm (fun y hy => Or.inl hy) (h.once x (running_mem hx)) (by simp) (by simp)
      fun w' e' he' => ((hlog w' e').1 he').imp_right fun k : w' = w ∧ e' = e => k.2 ▸ valid_logOk hv

theorem inv_reach (hG : c.Good) {σ : State P A} (hr : c.Reachable Faults.none σ) : Inv c σ := by
  induction hr with
  | refl => exact inv_init
  | tail hp hst ih =>
    obtain ⟨a, ha⟩ := hst
    exact inv_step hG hp ih ha

end Dealing

end Gyre.Async
