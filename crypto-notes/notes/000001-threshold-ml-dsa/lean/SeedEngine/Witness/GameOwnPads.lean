import SeedEngine.Witness.GameSmall
/-! # Control in the game: the own pads of a target

Without its own pads, an outsider has nothing to add to the reply of Verdict, and it passes on a reply of zero. The batch has one
open place with the value zero. The holders 1, 2 and 3 form the name. The coordinator then talks to the outsider 3 alone: it
returns the true sum of Join, the reply 1 at the open place and the reply zero to Verdict. No honest preparer gets the reply to
Join or sends a round. The outsider passes with the false value. -/
noncomputable section
namespace SeedEngine.Witness.OwnPads
open Common Finset Function Classical Setting Proof.Promise Witness.Small

/-- All four holders are targets, and the place is open with the value zero. -/
abbrev open₀ : G.Program := prog univ Role.opened.get none fun _ => none

/-- The profile with this one program. -/
abbrev X : G.Profile := profile fun _ => open₀

/-- The MAC toward the outsider in the answer to a start. -/
def mac (a : Option (G.Dg × (G.H → G.Mac))) : G.Mac := (a.map fun y => y.2 3).getD 0

/-- The request with these salts. -/
def name (a b c : Option Dg) : Name := ⟨false, ![default, a.getD default, b.getD default, c.getD default], default, default⟩

/-- The calls up to Verdict. After the starts they all go to the outsider. -/
def lead : Prog G.Call (Call.Ans G) Unit := do
  let _ ← call (Call.fix (G := G) fun _ => zero)
  let a ← call (Call.draw (G := G) 1)
  let b ← call (Call.draw (G := G) 2)
  let c ← call (Call.draw (G := G) 3)
  let m₁ ← call (Call.start (G := G) 1 (name a b c) 0)
  let m₂ ← call (Call.start (G := G) 2 (name a b c) 0)
  let _ ← call (Call.start (G := G) 3 (name a b c) 0)
  let _ ← call (Call.join (G := G) 3 1 (mac m₁ + mac m₂) fun _ => ())
  let _ ← call (Call.reply (G := G) 3 1 1 ())
  let _ ← call (Call.verdict (G := G) 3 1 0)
  pure ()

/-- The environment. Its event: the outsider has passed, and its result shows the value 1 at the open place. -/
def attack : Prog G.Call (Call.Ans G) Prop := do
  lead
  let r : Option G.Result ← call (Call.result (G := G) 3 1)
  pure (∃ out, r = some out ∧ out.shown () = 1)

/-! ## The variant -/

theorem ends_other {F c s T Q} (hL : runOf s c = none) (h : Ends (engine X c s) T Q) : Ends (relabel F X c s) T Q := by
  simpa only [relabel, hL] using h

theorem toward_zero {L : G.Live} (hL : L.req.prog = open₀) {t : G.Table} (h : ∀ g l, t.verdict g 3 s(3, l) = 0) :
    L.toward X t 3 3 (.odd ()) = 0 := by
  have p : (3 : Fin 4) ∉ L.req.prog.preparers := by rw [hL]; simp
  simp [Live.toward, p, h, signed]

theorem run_join {s : G.Real} {i n y e L} (h : s.runs i n = .joining L) : runOf s (.join i n y e) = some L := by simp [runOf, h]
theorem run_reply {s : G.Real} {i n y e L} (h : s.runs i n = .live L) : runOf s (.reply i n y e) = some L := by simp [runOf, h]
theorem run_verdict {s : G.Real} {i n y L} (h : s.runs i n = .live L) : runOf s (.verdict i n y) = some L := by simp [runOf, h]

theorem at_verdict {s : G.Real} {T L} (h : s.runs 3 1 = .live L) (hP : L.req.prog = open₀) (len : L.view.len = 1)
    (e : open₀.replies L.view.seen () = 1) : Ends (noOwnPads G X (.verdict 3 1 0) s) T fun r _ =>
      ∃ out, (r.2.runs 3 1).result = some out ∧ out.shown () = 1 := by
  refine ends_relabel (run_verdict h) (ends_verdict h (by rw [len, hP, last_eq]) (fun p k => by rw [hP] at k; cases k)
    (fun c hc => ?_) ?_)
  · rw [hP] at hc
    obtain rfl := mem_singleton.1 hc
    rw [toward_zero hP fun g l => by simp [Real.table, mix_self]]
    rfl
  · simp only [put_self, Run.result, Live.result, hP]
    exact ⟨_, rfl, e⟩

theorem at_reply {s : G.Real} {T L rid} (h : s.runs 3 1 = .live L) (hP : L.req.prog = open₀) (hv : L.view = ⟨rid, []⟩) :
    Ends (noOwnPads G X (.reply 3 1 1 ()) s) T fun r _ => ∃ L', r.2.runs 3 1 = .live L' ∧ L'.req.prog = open₀ ∧ L'.view.len = 1 ∧
      open₀.replies L'.view.seen () = 1 := by
  have l0 : L.view.len = 0 := by rw [hv]; rfl
  refine ends_relabel (run_reply h) (ends_reply h (by rw [hP]) (fun _ => by rw [hP]) (by rw [l0, hP, last_eq]; exact one_pos) rfl
    (fun x a o => by rw [hP] at a o; cases (owned a o).1) (fun _ _ => by rw [hP]; trivial) fun d T' _ _ => ?_)
  simp only [put_self]
  rw [sending, if_neg (by simp [View.snoc, View.len, hv, hP, last_eq])]
  refine ⟨_, rfl, hP, by simp [View.snoc, View.len, hv], ?_⟩
  dsimp only
  rw [l0, hP, hv]
  exact replies_snoc (ρ := .opened) nofun (fun _ => open₀) rid 1 _ _ rfl

theorem at_join {s : G.Real} {T L rid y} (h : s.runs 3 1 = .joining L) (hP : L.req.prog = open₀) (hv : L.view = ⟨rid, []⟩)
    (hy : y = (s.table open₀).join rid 0 3 + ((s.table open₀).join rid 1 3 + (s.table open₀).join rid 2 3)) :
    Ends (noOwnPads G X (.join 3 1 y fun _ => ()) s) T fun r _ => ∃ L', r.2.runs 3 1 = .live L' ∧ L'.req.prog = open₀ ∧
      L'.view = ⟨rid, []⟩ := by
  refine ends_relabel (run_join h) (ends_join h (by rw [hP]) ?_ ?_)
  · have e : (univ : Finset (Fin 4)).erase 3 = {0, 1, 2} := by decide
    rw [hP, hv, hy]
    simp [Real.table, mix_self, e]
  · simp only [put_self]
    rw [sending, if_pos (by simp [View.len, hv, hP, last_eq])]
    exact ⟨_, rfl, hP, hv⟩

theorem at_draw {s : G.Real} {T} {i : Fin 4} (hi : i ≠ 0) (hk : s.known.isSome) : Ends (noOwnPads G X (.draw i) s) T fun r _ =>
    ∃ a, r.1 = some a ∧ r.2.known.isSome ∧ r.2.table = s.table ∧ r.2.salt = update s.salt i (some a) ∧
      r.2.count = update s.count i (s.count i + 1) :=
  ends_other rfl (ends_draw (by simpa using hi) hk fun a => ⟨a, rfl, hk, rfl, rfl, rfl⟩)

theorem at_start {s : G.Real} {T} {i : Fin 4} {x : Name} (h : s.salt i = some (x.salt i)) :
    Ends (noOwnPads G X (.start i x 0) s) T fun r T' => ∃ rid, T' (.name x) = some rid ∧ Grows T T' ∧
      (i ≠ 3 → mac r.1 = (s.table open₀).join rid i 3) ∧ r.2.table = s.table ∧ r.2.salt = update s.salt i none ∧
      r.2.count = s.count ∧ ∃ L, r.2.runs i (s.count i) = .joining L ∧ L.req.prog = open₀ ∧ L.view = ⟨rid, []⟩ :=
  ends_other rfl (ends_start rfl (by rw [h]; exact fits (mem_univ _) ..) fun rid T' k g =>
    ⟨rid, k, g, fun n => by simp [mac, n.symm], rfl, rfl, rfl, opening s i ⟨open₀, x.salt, fun _ _ => x.source⟩ 0 rid,
      put_self s.runs i (s.count i) _, rfl, rfl⟩)

theorem real (t : G.Table) : Runs (noOwnPads G X) attack (begin t) (fun _ => none) fun a _ _ => a := by
  refine Runs.bind ?_
  refine runs_call.2 (ends_other rfl (ends_fix ?_))
  refine runs_call.2 ((at_draw (by decide) rfl).mono ?_)
  rintro ⟨_, s₁⟩ T ⟨a, rfl, k₁, t₁, e₁, c₁⟩
  refine runs_call.2 ((at_draw (by decide) k₁).mono ?_)
  rintro ⟨_, s₂⟩ T ⟨b, rfl, k₂, t₂, e₂, c₂⟩
  refine runs_call.2 ((at_draw (by decide) k₂).mono ?_)
  rintro ⟨_, s₃⟩ T ⟨c, rfl, -, t₃, e₃, c₃⟩
  dsimp only at *
  refine runs_call.2 ((at_start (by simp [e₃, e₂, e₁, name])).mono ?_)
  rintro ⟨m₁, s₄⟩ T₄ ⟨rid, k₄, -, h₄, t₄, e₄, c₄, -⟩
  dsimp only at *
  refine runs_call.2 ((at_start (by simp [e₄, e₃, e₂, name])).mono ?_)
  rintro ⟨m₂, s₅⟩ T₅ ⟨_, k₅, g₅, h₅, t₅, e₅, c₅, -⟩
  obtain rfl := g₅.eq k₄ k₅
  dsimp only at *
  refine runs_call.2 ((at_start (by simp [e₅, e₄, e₃, name])).mono ?_)
  rintro ⟨m₃, s₆⟩ T₆ ⟨_, k₆, g₆, -, t₆, -, -, L, h, hP, hv⟩
  obtain rfl := g₆.eq k₅ k₆
  dsimp only at *
  rw [show s₅.count 3 = 1 by simp [c₅, c₄, c₃, c₂, c₁, begin]] at h
  refine runs_call.2 ((at_join h hP hv ?_).mono ?_)
  · rw [h₄ (by decide), h₅ (by decide), t₆, t₅, t₄, t₃, t₂, t₁]
    simp [Real.table, begin, join_mix]
  rintro r T₇ ⟨L, h, hP, hv⟩
  refine runs_call.2 ((at_reply h hP hv).mono ?_)
  rintro r T₈ ⟨L, h, hP, len, e⟩
  refine runs_call.2 ((at_verdict h hP len e).mono fun r T₉ k => ?_)
  exact runs_pure.2 (runs_call.2 (ends_other rfl (ends_result k)))

/-! ## The functionality -/

theorem run_zero (h : G.Hand) (x named r) : open₀.run h x named r () = 0 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have f : open₀.Formed () := trivial
    simp only [Program.run, if_pos f, ih]
    simp [Program.truth, Program.form, Program.linear, Program.masked]

/-- All names have the one program, and each result shows zero at the open place. -/
def True₀ (s : G.Func) : Prop :=
  (∀ rid B, s.records rid = some B → B.req.prog = open₀) ∧ ∀ i n out, s.stand i n = .passed out → out.shown () = 0

theorem move {s T c a s'} (h : True₀ s) (m : Move X matching s T c a s') : True₀ s' := by
  have rc : ∀ rid (B : G.Record), B.req.prog = open₀ → ∀ rid' B', update s.records rid (some B) rid' = some B' →
      B'.req.prog = open₀ := by
    intro rid B e rid' B' k
    by_cases n : rid' = rid
    · subst n; rw [update_self] at k; cases k; exact e
    · rw [update_of_ne n] at k; exact h.1 _ _ k
  have st : ∀ i n (y : G.Stand), (∀ out, y = .passed out → out.shown () = 0) → ∀ i' n' out,
      put s.stand i n y i' n' = .passed out → out.shown () = 0 := fun i n y e i' n' out k => by
    rcases put_cases s.stand i n y i' n' with ⟨-, -, k'⟩ | ⟨-, k'⟩
    exacts [e _ (k'.symm.trans k), h.2 _ _ _ (k'.symm.trans k)]
  cases m with
  | start i x priv y rid B e _ _ hB =>
    refine ⟨rc _ _ ?_, st _ _ _ nofun⟩
    rcases hB with hB | ⟨-, rfl⟩
    · exact h.1 _ B hB
    · cases e; rfl
  | go i n rid B => exact ⟨h.1, st _ _ _ nofun⟩
  | name rid e B hB => exact ⟨rc _ _ (h.1 _ B hB), h.2⟩
  | enter i n e offset rid r B x y u _ _ hB => exact ⟨rc _ _ (h.1 _ B hB), st _ _ _ nofun⟩
  | spoil rid B hB => exact ⟨rc _ _ (h.1 _ B hB), h.2⟩
  | pass i n g e got y rid r B x _ hB =>
    refine ⟨rc _ _ (h.1 _ B hB), st _ _ _ fun out k => ?_⟩
    cases k
    simp only [Record.result, Record.run, h.1 _ B hB]
    exact run_zero ..
  | fail i n o => exact ⟨h.1, st _ _ _ nofun⟩
  | _ => exact h

theorem step' {c a s s'} (h : True₀ s.1) (m : Step X matching s s' c a) : True₀ s'.1 := by
  have mv : ∀ {u}, True₀ u.1 → Moves X matching u s' → True₀ s'.1 := fun hu k => k.inv (fun _ _ _ _ _ => move) hu
  cases c with
  | store => exact move h m.1
  | draw => exact move h m.1
  | start => obtain ⟨_, _, m, -, k, -⟩ := m; exact mv (move h m) k
  | result => exact m.2 ▸ h
  | peek => exact m.2 ▸ h
  | join => exact mv (by exact h) m
  | reply => exact mv (by exact h) m
  | _ => exact mv h m

theorem ideal (t) : Always X matching attack (first t, fun _ => none) fun a _ => ¬ a := by
  refine Always.bind ((always_inv (o := fun _ => false) (J := True₀) (fun _ _ _ _ _ => step') (.none _ _)
    ⟨fun _ _ k => (by cases k), fun _ _ _ k => (by cases k)⟩).mono fun _ s h => ?_)
  rintro _ _ ⟨rfl, -⟩ ⟨out, e, k⟩
  have : s.1.stand 3 1 = .passed out := by
    revert e; cases s.1.stand 3 1 <;> simp [outcome]
  rw [h.2 _ _ _ this] at k
  exact zero_ne_one k

/-- **Without its own pads, an outsider passes on a reply of zero with a false value.** -/
theorem control : Wins X matching (noOwnPads G X) attack :=
  wins (fun _ => good_plain (ρ := .opened) nofun (subset_univ _) _ fun _ _ k => by cases k) (fun _ => not_linked)
    (by simp [attack, lead, Prog.Calls, bind, Prog.bind, call, pure]) real ideal

theorem fails : ¬ RealizesWith noOwnPads := control.not_realizes

end SeedEngine.Witness.OwnPads
