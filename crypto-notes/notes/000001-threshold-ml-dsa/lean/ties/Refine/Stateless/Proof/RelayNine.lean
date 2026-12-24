import Refine.Stateless.Proof.RelayStep9
/-! # The move of step 9 -/
noncomputable section
namespace Refine.Stateless.Code
open Aeneas Aeneas.Std Common Rust _root_.Stateless _root_.Stateless.Sessions Classical Function Finset
open _root_.Nunatak (NoncePiece cOf ctOf dither signature)
open Refine.Nunatak (H sigBytes bitsAt Accepts)
open nunatak_stateless (Abort)

variable {C : Ctx} {N : Notes} {b : Book}

theorem claims_resp {e : Entry} (h : RespTest e) (t : Vec 6 Fq) (c : Fin 256 → ℤ) (w1 : Vec 6 (ZMod 16)) {v w : Polys}
    (hv : ∀ r, v (.inl r) = w (.inl r)) : e.claims t c w1 v = e.claims t c w1 w := by
  have hw : ∀ r, (∃ p ∈ ({.inl r} : Finset Sessions.Poly), ∃ k, ¬ InResponseWindow (v p k)) =
      ∃ p ∈ ({.inl r} : Finset Sessions.Poly), ∃ k, ¬ InResponseWindow (w p k) := fun r => by
    simp only [Finset.mem_singleton, exists_eq_left, hv]
  unfold Entry.claims
  rcases h with ⟨h, r, hr⟩ | h | ⟨u, m, h⟩ <;> rw [h] <;> dsimp only
  · rw [hr]; congr 1; exact hw r
  · rw [resp_congr hv]
theorem claims_of_tests {L : Setting} {e : Entry} (h : L.tests e = none) :
    e.claims L.t (L.c e.i) (L.w1 e.i) (L.seen e.i e.claim) = none := (Option.or_eq_none_iff.mp h).1
theorem signs_of_tests {L : Setting} {e : Entry} (h : L.tests e = none) u w (ht : e.test = .final u w) : Signs L e u w := by
  rw [tests_final _ ht] at h
  exact must_none.mp (Option.or_eq_none_iff.mp h).2
theorem carries_read (G : C.Good N b) {passes last free} {es : List Entry}
    (h : Read8 passes last (C.items.map (·.1)).dedup free es) (hh : ∀ e ∈ es, C.L₁.Holds e) : Carries C (finalsOf es) es := by
  have at_entry : ∀ e ∈ es, finalsOf es e.i = some (e.claim, release e.test) := fun e he => by
    rw [finalsOf, find_unique he (by simp) fun y hy hq =>
      h.same (lays_of_valid G.valid.1).noncesSorted hy he (by rw [of_decide_eq_true hq]), Option.map_some]
    cases e.test <;> rfl
  have within : ∀ i, (finalsOf es i).isSome → ∃ e ∈ es, e.i = i := fun i hi => by
    simpa [finalsOf] using hi
  refine ⟨fun e he => ⟨_, at_entry e he⟩, within, fun i x hx => ?_⟩
  obtain ⟨e, he, rfl⟩ := within i (Option.isSome_of_mem hx)
  rw [Option.mem_def, at_entry e he] at hx
  have := (holds_iff _ e).mp (hh e he)
  rwa [other_E₁, show e.claim = x.1 from congrArg Prod.fst (Option.some.inj hx)] at this

/-- The message of step 8 that the model reads. -/
def eightOf (C : Ctx) (m6 : Bytes) (l : List Entry) : Finals :=
  if C.S.E₂ = C.J then finalsOf l else send8 C.V C.S (C.seven m6)
/-- The ask of step 9 on the entries l. -/
def nineAsk (C : Ctx) (m6 : Bytes) (l : List Entry) : Run (Item → Option Sig) :=
  need (some .Verify) (ask (.step9 C.S (claimsOf (C.read6 m6).1) (finalsOf l)))
theorem ask9_yes (G : C.Good N b) (h : C.S.E₁ ≠ C.J) {m6 : Bytes} {l : List Entry} (h6 : Takes6 C.V C.S (C.six m6))
    (h8 : Takes8 H C.pk C.t C.V C.S (C.six m6) (eightOf C m6 l)) (h9 : Sound9 H C.a.2 C.pk C.t C.V C.S (C.six m6) (eightOf C m6 l)) :
    sem C.host (nineAsk C m6 l) N b = pure ((.ok (send9 H C.a.2 C.pk C.t C.V C.S (C.six m6) (eightOf C m6 l)), N),
      b.give C.S.E₁ (label C.mu) (facts9 H C.pk C.t C.V C.S (C.six m6) (eightOf C m6 l))) :=
  sem_need_of (y := some _) _ (by
    rw [sem_bookHost_ask, respond_step9]; dsimp only; rw [if_pos ⟨G.passed, h, h6, h8, h9⟩]; rfl)
theorem ask9_no {m6 : Bytes} {l : List Entry} (h9 : ¬ Sound9 H C.a.2 C.pk C.t C.V C.S (C.six m6) (eightOf C m6 l)) :
    sem C.host (nineAsk C m6 l) N b = pure ((.error (some .Verify), N), b) :=
  sem_need_of (y := none) _ (by
    rw [sem_bookHost_ask, respond_step9]; dsimp only; rw [if_neg fun x => h9 x.2.2.2.2])
/-- x is a message of step 8 that the honest E₁ can hear. -/
def Heard8 (C : Ctx) (m6 x : Bytes) : Prop :=
  C.S.E₂ ≠ C.J → x = bytes8 C.a C.t C.J C.n C.p (send8 C.V C.S (C.seven m6))
/-- The move of step 9 after the message x of step 8 has come. -/
def nineOn (C : Ctx) (Z : Seals) (m6 x : Bytes) : Run (List Bytes × Option Bytes) := do
  let r := read9 C.items (C.items.filter fun i => ∃ cl ∈ C.seven m6 i, cl.ps = univ) x
  judge C.a C.t C.J C.n C.p C.S.E₁ r (C.seven m6) fun l => do let _ ← nineAsk C m6 l
  let σ ← nineAsk C m6 r.1
  pure (← reports C.a C.t Z C.p.s C.S.E₁ ((r.1.filter fun e => e.test matches .resp).map fun e => .high e.i.1),
    (C.items.findSome? σ).map sigBytes)

section Nine
variable (T : C.Named) (G : C.Good N b) (h : C.S.E₁ ≠ C.J) {m6 x : Bytes} (h6 : Takes6 C.V C.S (C.six m6)) (hx : Heard8 C m6 x)
  {passes : Index → Option Index}
  (hp : ∀ ν a, passes ν = some a ↔
    UpTo C.S (Pass7 H C.pk C.t C.V C.S (C.six m6)) (ν, a) ∧ Pass7 H C.pk C.t C.V C.S (C.six m6) (ν, a))
  {r : Reading} (hr : r = read8 passes (fun ν => (ν, 1023) ∈ C.items) (C.items.map (·.1)).dedup true x)
include T G hx hp hr
theorem honest_read (hJ : C.S.E₂ ≠ C.J) : r.2 = none ∧ Carries C (send8 C.V C.S (C.seven m6)) r.1 ∧
    ∀ e ∈ r.1, e.claims C.L₁.t (C.L₁.c e.i) (C.L₁.w1 e.i) (C.L₁.seen e.i e.claim) = none := by
  have hp' : ∀ ν a, passes ν = some a ↔ UpTo C.S (Opens (C.seven m6)) (ν, a) ∧ Opens (C.seven m6) (ν, a) :=
    fun ν a => (hp ν a).trans upTo_send7.symm
  rw [hr, hx hJ, bytes8_eq, 
    read8_honest T G hJ hp' (C.items.map (·.1)).dedup [] true rfl (by simp)]
  refine ⟨rfl, carries_honest G hp', fun e he => ?_⟩
  obtain ⟨ν, -, he⟩ := List.mem_flatMap.mp he
  exact claims_honest T G hp' resp8_send7 e he
/-- The model's tests on a whole reading es whose entries hold, or on the honest E₂'s message. -/
theorem nine_whole {es : List Entry} (hR : Read8 passes (fun ν => (ν, 1023) ∈ C.items) (C.items.map (·.1)).dedup true es)
    (hs : ∀ e ∈ es, e ∈ r.1) (hf : ∀ e ∈ es, Final e → ∀ y ∈ r.1, C.S.E₂ ≠ C.J → Final y → y ∈ es) (hne : ∃ e ∈ es, Final e)
    (hh : ∀ e ∈ es, C.L₁.Holds e ∧ e.claims C.L₁.t (C.L₁.c e.i) (C.L₁.w1 e.i) (C.L₁.seen e.i e.claim) = none) :
    Takes8 H C.pk C.t C.V C.S (C.six m6) (eightOf C m6 es) ∧ (Sound9 H C.a.2 C.pk C.t C.V C.S (C.six m6) (eightOf C m6 es) ↔
      ∀ e ∈ es, ∀ u w, e.test = .final u w → Signs C.L₁ e u w) := by
  unfold eightOf
  split_ifs with hJ
  · have hm := carries_read G hR fun e he => (hh e he).1
    exact ⟨takes8 T G hp hR (fun e he => (hh e he).2) hm, sound9_iff T G hp hR (fun e he => (hh e he).2) hm⟩
  · obtain ⟨h2, hm, hc⟩ := honest_read T G hx hp hr hJ
    have hR' := (hr ▸ read8_entries passes _ _ true x).2.1 h2
    obtain ⟨e₀, he₀, hf₀⟩ := hne
    refine ⟨takes8 T G hp hR' hc hm, (sound9_iff T G hp hR' hc hm).trans ?_⟩
    exact ⟨fun y e he => y e (hs e he), fun y e he u w ht => y e (hf e₀ he₀ hf₀ e he hJ ⟨u, w, ht⟩) u w ht⟩
include h h6
theorem judge8 : ∃ b', Grows b b' ∧ sem C.host (judge C.a C.t C.J C.n C.p C.S.E₁ r (C.seven m6)
    fun l => do let _ ← nineAsk C m6 l) N b = pure ((outcome (C.L₁.refusal r), N), b') := by
  have Y := lays_of_valid G.valid.1
  obtain ⟨r1, r2, r3⟩ : Reads8 passes _ _ true r := hr ▸ read8_entries passes _ _ true x
  have hl : ∀ e ∈ r.1, e.i ∈ C.items := fun e he => (Y.lists _).mp ((hp _ _).mp (r1 e he).1).1.1
  refine judge_last G h (.inl rfl) r _ _ hl (fun e he => ?_) fun pre e post b' he hpre hh hc hf g => ?_
  · rw [other_E₁]
    split_ifs with hJ
    · rw [chalAt, G.w1 _ (hl e he)]
      refine claims_resp (r1 e he).2 _ _ _ fun r => found_eq T G (hl e he) ?_
      rw [Ctx.seven, send7_open ((hp _ _).mp (r1 e he).1), Option.elim_some, hJ]
      exact if_pos (Finset.mem_univ _)
    · exact ((honest_read T G hx hp hr hJ).2.2 e he).symm
  · have hm : e ∈ pre ++ [e] := by simp
    obtain ⟨h8, h9⟩ := nine_whole T G hx hp hr (r3 pre e post he hf) (fun y hy => by rw [he]; simp at hy ⊢; tauto)
      (fun y hy fy z hz hJ fz => by
        have hR := r2 (honest_read T G hx hp hr hJ).1
        rw [hR.oneFinal Y.noncesSorted hz (show y ∈ r.1 by rw [he]; simp at hy ⊢; tauto) fz fy]; exact hy)
      ⟨e, hm, hf⟩ fun y hy => (List.mem_append.mp hy).elim (fun z => ⟨(hpre y z).1, claims_of_tests (hpre y z).2⟩)
        fun z => by rw [List.mem_singleton.mp z]; exact ⟨hh, hc⟩
    obtain ⟨u, w, ht⟩ := hf
    rw [tests_final _ ht, hc, Option.none_or]
    by_cases hs : Signs C.L₁ e u w
    · refine ⟨_, g.trans (grows_give ..), (sem_bind_ok _ _ _ (ask9_yes (good_grows G g) h h6 h8 (h9.mpr fun y hy u' w' ht' => ?_))).trans
        (by rw [if_pos hs]; rfl)⟩
      rcases List.mem_append.mp hy with z | z
      · exact signs_of_tests (hpre y z).2 _ _ ht'
      · rw [List.mem_singleton.mp z, ht] at ht'
        cases ht'
        rw [List.mem_singleton.mp z]; exact hs
    · exact ⟨b', g, (sem_bind_error _ _ _ (ask9_no fun y => hs (h9.mp y e hm u w ht))).trans (by rw [if_neg hs]; rfl)⟩
omit h h6 in
theorem nine_taken (hn : C.L₁.refusal r = none) : Takes8 H C.pk C.t C.V C.S (C.six m6) (eightOf C m6 r.1) ∧
    Sound9 H C.a.2 C.pk C.t C.V C.S (C.six m6) (eightOf C m6 r.1) ∧
    ((C.items.findSome? (send9 H C.a.2 C.pk C.t C.V C.S (C.six m6) (eightOf C m6 r.1))).map sigBytes =
      r.1.findSome? fun e => match e.test with | .final u w => some (sigBytes (C.L₁.sigAt e.i e.claim u w)) | _ => none) ∧
    ∀ e ∈ r.1, e.test = .resp → (Told.high e.i.1).fact ∈ facts9 H C.pk C.t C.V C.S (C.six m6) (eightOf C m6 r.1) := by
  obtain ⟨h2, hh⟩ := refusal_none hn
  have hR := (hr ▸ read8_entries passes _ _ true x).2.1 h2
  have hc := fun e he => claims_of_tests (hh e he).2
  have hs := fun e he => signs_of_tests (hh e he).2
  have hm : Carries C (eightOf C m6 r.1) r.1 := by
    unfold eightOf
    split_ifs with hJ
    · exact carries_read G hR fun e he => (hh e he).1
    · exact (honest_read T G hx hp hr hJ).2.1
  exact ⟨takes8 T G hp hR hc hm, (sound9_iff T G hp hR hc hm).mpr hs, send9_eq T G hp hR hc hm hs,
    fun e he ht => facts9_resp T G hp hR hc hm he ht⟩
end Nine

/-- The move of step 9 after the message of step 8, against step 9 on bytes. -/
theorem sem_nineOn (T : C.Named) (G : C.Good N b) (h : C.S.E₁ ≠ C.J) (Z : Seals) {m6 x : Bytes}
    (h6 : Takes6 C.V C.S (C.six m6)) (hx : Heard8 C m6 x) {opened : List Item}
    (ho : ∀ i, i ∈ opened ↔ UpTo C.S (Pass7 H C.pk C.t C.V C.S (C.six m6)) i ∧ Pass7 H C.pk C.t C.V C.S (C.six m6) i) :
    ∃ b', Grows b b' ∧ sem C.host (nineOn C Z m6 x) N b = pure (match C.L₁.step9 opened x with
      | .error e => ((.error (some e), N), b')
      | .ok y => ((.ok (y.1.map (Z.report C.mu C.S.E₁), y.2), N.told C.mu C.S.E₁ y.1), b')) ∧
      ∀ y, C.L₁.step9 opened x = .ok y → ∀ f ∈ y.1, (C.S.E₁, label C.mu, f.fact) ∈ b'.cookies := by
  have hp := passes_iff ho
  have hr : read9 C.items (C.items.filter fun i => ∃ cl ∈ C.seven m6 i, cl.ps = univ) x = read9 C.items opened x := by
    have := passes_iff (S := C.S) (O := Pass7 H C.pk C.t C.V C.S (C.six m6))
      (o := C.items.filter fun i => ∃ cl ∈ C.seven m6 i, cl.ps = univ) fun i => by
        rw [List.mem_filter, decide_eq_true_eq]
        exact ⟨fun y => opens_send7.mp y.2, fun y => ⟨(lists_iff G.valid.1).1 y.1.1, opens_send7.mpr y⟩⟩
    unfold read9
    rw [show (fun ν => ((C.items.filter fun i => ∃ cl ∈ C.seven m6 i, cl.ps = univ).find? (·.1 = ν)).map (·.2)) =
      fun ν => (opened.find? (·.1 = ν)).map (·.2) from funext fun ν => Option.ext fun a => (this ν a).trans (hp ν a).symm]
  obtain ⟨b₁, g₁, h₁⟩ := judge8 (r := read9 C.items opened x) T G h h6 hx hp rfl
  unfold nineOn Setting.step9
  dsimp only
  rw [hr, items_eq]
  cases hn : C.L₁.refusal (read9 C.items opened x) with
  | some e =>
    rw [hn] at h₁
    exact ⟨b₁, g₁, sem_bind_error _ _ _ h₁, fun _ y => by cases y⟩
  | none =>
    rw [hn] at h₁
    obtain ⟨h8, h9, hσ, hf⟩ := nine_taken (r := read9 C.items opened x) T G hx hp rfl hn
    refine ⟨b₁.give C.S.E₁ (label C.mu) (facts9 H C.pk C.t C.V C.S (C.six m6) (eightOf C m6 (read9 C.items opened x).1)),
      g₁.trans (grows_give ..), (sem_bind_ok _ _ _ h₁).trans
      ((sem_bind_ok _ _ _ (ask9_yes (good_grows G g₁) h h6 h8 h9)).trans ?_), fun y hy f hm => ?_⟩
    · rw [hσ]; rfl
    · rw [← Except.ok.inj hy] at hm
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
      obtain ⟨he, ht⟩ := List.mem_filter.mp he
      refine mem_give _ _ _ (hf e he ?_)
      cases ht' : e.test <;> rw [ht'] at ht <;> cases ht

/-- The message of step 8 that the honest E₁ hears, or none if the honest E₂ gets none or stops. -/
def heard8 (C : Ctx) (m8 : Bytes) : Option Bytes := if C.S.E₂ = C.J then some m8 else
  (heard7 C.a C.s C.J C.key C.F C.κ C.p []).bind fun x => (C.L₂.step8 x).toOption.map (·.1)
/-- The move of step 9 after its step 7 gave the entries and the reply y. -/
def afterSeven (C : Ctx) (Z : Seals) (m8 : Bytes) (y : List Entry × Claims) : Run (List Bytes × Option Bytes) := do
  let x ← if C.S.E₂ = C.J then pure m8 else
    tryCatch ((bytes8 C.a C.t C.J C.n C.p ·.2) <$> eight C.a C.t C.J C.n C.p []) fun _ => throw none
  let r := read9 C.items (C.items.filter fun i => ∃ cl ∈ y.2 i, cl.ps = univ) x
  let nine (l : List Entry) := need (some .Verify) (ask (.step9 C.S (claimsOf y.1) (finalsOf l)))
  judge C.a C.t C.J C.n C.p C.S.E₁ r y.2 fun l => do let _ ← nine l
  let σ ← nine r.1
  pure (← reports C.a C.t Z C.p.s C.S.E₁ ((r.1.filter fun e => e.test matches .resp).map fun e => .high e.i.1),
    (C.items.findSome? σ).map sigBytes)
theorem sem_heard8 (T : C.Named) (G : C.Good N b) (h : C.S.E₁ ≠ C.J) (Z : Seals) (m6 m8 : Bytes) :
    ∃ b', Grows b b' ∧ match heard8 C m8 with
      | none => sem C.host (afterSeven C Z m8 ((C.read6 m6).1, C.seven m6)) N b = pure ((.error none, N), b')
      | some x => Heard8 C m6 x ∧
        sem C.host (afterSeven C Z m8 ((C.read6 m6).1, C.seven m6)) N b = sem C.host (nineOn C Z m6 x) N b' := by
  unfold heard8 afterSeven
  by_cases hJ : C.S.E₂ = C.J
  · rw [if_pos hJ]
    exact ⟨b, .refl b, fun x => absurd hJ x, by dsimp only; rw [if_pos hJ]; rfl⟩
  rw [if_neg hJ]
  obtain ⟨b₁, g₁, h₁⟩ := sem_eight T G hJ []
  cases hx : heard7 C.a C.s C.J C.key C.F C.κ C.p [] with
  | none =>
    rw [hx] at h₁
    refine ⟨b₁, g₁, ?_⟩
    dsimp only [Option.bind_none]
    rw [if_neg hJ]
    exact sem_bind_error _ _ _ (by rw [sem_tryCatch, sem_map, sem_bind_error _ _ _ h₁]; rfl)
  | some x =>
    rw [hx] at h₁
    rw [Option.bind_some]
    have G₁ := good_grows G g₁
    cases hr : C.L₂.refusal (read7 C.items [] x) with
    | some e =>
      rw [step8_refused hr]
      refine ⟨b₁, g₁, ?_⟩
      dsimp only [Except.toOption, Option.map_none]
      rw [if_neg hJ]
      exact sem_bind_error _ _ _ (by
        rw [sem_tryCatch, sem_map, sem_bind_error _ _ _ (h₁.2.trans (eightOn_refused T G₁ hJ h₁.1 hr))]; rfl)
    | none =>
      rw [step8_taken T G hJ h₁.1 hr]
      refine ⟨_, g₁.trans (grows_give b₁ C.S.E₂ (label C.mu) (Sessions.facts8 C.V C.S (sevenOf C (read7 C.items [] x).1))),
        fun _ => ?_, ?_⟩
      · rw [Ctx.seven, Ctx.six, sixOf, if_neg hJ, sevenOf, if_neg h]
      · dsimp only
        rw [if_neg hJ]
        exact sem_bind_ok _ _ _ (by
          rw [sem_tryCatch, sem_map, sem_bind_ok _ _ _ (h₁.2.trans (eightOn_taken T G₁ hJ h₁.1 hr))]; rfl)

end Refine.Stateless.Code
