import SeedEngine.Witness.GameSmall
/-! # Control in the game: the digest in the pads of Verdict

If the pads of Verdict read the name in place of the last digest, a coordinator splits the reply of the last round. Two honest
parties pass on one name and hold unlike public values, which no use of the functionality allows. -/
noncomputable section
namespace SeedEngine.Witness.Digest
open Common Finset Function Classical Setting Proof.Promise Witness.Small

/-- One sum place, three preparers and no output. -/
abbrev P : G.Program := prog {0, 1, 2} Role.sum.get none fun _ => none

/-- The profile with this one program. -/
abbrev X : G.Profile := profile fun _ => P

/-- The MAC toward `j` in the answer to a start. -/
def mac (m : Option (G.Dg × (G.H → G.Mac))) (j : G.H) : G.Mac := (m.map (·.2 j)).getD 0

/-- The value of Verdict toward `w` in what a party sent. -/
def told : G.Sent → G.H → G.Ver
  | .verdict m, w => m w
  | _, _ => 0

/-- The coordinator follows the protocol, but returns 0 to holder 1 and 1 to holder 2 at the sum place. The event: both formed
one name, both passed, and their results show unlike values at the place. -/
def attack : Prog G.Call (Call.Ans G) Prop := do
  let _ ← call (Call.fix fun _ => zero)
  let a : Option G.Dg ← call (Call.draw (G := G) 1)
  let b : Option G.Dg ← call (Call.draw (G := G) 2)
  let x : Name := ⟨false, ![default, a.getD default, b.getD default, default], default, default⟩
  let m₁ : Option (G.Dg × (G.H → G.Mac)) ← call (Call.start (G := G) 1 x 0)
  let m₂ : Option (G.Dg × (G.H → G.Mac)) ← call (Call.start (G := G) 2 x 0)
  let _ ← call (Call.join (G := G) 1 1 (mac m₂ 1) fun _ => ())
  let _ ← call (Call.join (G := G) 2 1 (mac m₁ 2) fun _ => ())
  let v₁ : G.Sent ← call (Call.reply (G := G) 1 1 0 ())
  let v₂ : G.Sent ← call (Call.reply (G := G) 2 1 1 ())
  let _ ← call (Call.verdict (G := G) 1 1 (told v₂ 1))
  let _ ← call (Call.verdict (G := G) 2 1 (told v₁ 2))
  let r₁ : Option G.Result ← call (Call.result (G := G) 1 1)
  let r₂ : Option G.Result ← call (Call.result (G := G) 2 1)
  pure (∃ rid o₁ o₂, m₁.map Prod.fst = some rid ∧ m₂.map Prod.fst = some rid ∧ r₁ = some o₁ ∧ r₂ = some o₂ ∧
    o₁.shown () ≠ o₂.shown ())

/-! ## The variant -/

/-- The streams that a run on this name reads. -/
abbrev flat (rid : G.Dg) (t : G.Table) : G.Table := { t with verdict := fun _ => t.verdict rid }

variable {s : G.Real} {T : Tb G} {i : Fin 4} {L : G.Live}

theorem other {c Q} (h : runOf s c = none) (k : Ends (engine X c s) T Q) : Ends (noDigest G X c s) T Q := by
  simp only [noDigest, relabel, h]
  exact k

theorem table_eq (t : G.Table) {Q : G.Program} : ({ s with hid := t, known := some fun _ => t } : G.Real).table Q = t := mix_self t

theorem join_step {y f Q} (hL : s.runs i 1 = .joining L) (hP : L.req.prog = P) (hv : L.view.len = 0)
    (hy : y = ∑ j ∈ L.req.prog.targets.erase i, (s.table L.req.prog).join L.view.rid j i)
    (h : ∀ o m J, Q (o, { s with runs := put s.runs i 1 (.live { L with sent := m }), joined := J }) T) :
    Ends (noDigest G X (.join i 1 y f) s) T Q := by
  refine ends_relabel (L := L) (by simp only [runOf, hL]) (ends_join (L := L) hL (by rw [hP]) (by rw [table_eq]; exact hy) ?_)
  simp only [sending, if_pos (show L.view.len < L.req.prog.last by rw [hv, hP, last_eq]; exact Nat.one_pos)]
  exact h _ _ _

theorem sending_last {t j y} (h : L.req.prog.last ≤ L.view.len) : sending X L t j y =
    (.verdict fun w => if j ∈ L.req.prog.preparers ∧ w ∈ L.req.prog.targets ∧ w ≠ j then L.toward X t w j else 0, L) :=
  if_neg (not_lt.2 h)

theorem reply_step {rid e Q} (hL : s.runs i 1 = .live L) (hP : L.req.prog = P) (hv : L.view = ⟨rid, []⟩)
    (h : ∀ v T', v.rid = rid → v.len = 1 → P.replies v.seen () = e →
      Q (.verdict fun w => if i ∈ P.preparers ∧ w ∈ P.targets ∧ w ≠ i then
          Live.toward X { L with view := v } (flat rid (s.table L.req.prog)) w i else 0,
        { s with runs := put s.runs i 1 (.live { L with view := v }) }) T') :
    Ends (noDigest G X (.reply i 1 e ()) s) T Q := by
  obtain ⟨⟨_, salt, source⟩, priv, vals, car, las, _, sent, got⟩ := L
  dsimp only at hP hv
  subst hP hv
  have last : P.last = 1 := last_eq
  refine ends_relabel (by simp only [runOf, hL]; rfl) (ends_reply hL rfl (fun _ => rfl) (Nat.one_pos.trans_eq last.symm) rfl
    (fun x a b => by cases (owned (ρ := .sum) (r := 0) a b).1) (fun _ _ => trivial) fun d T' _ _ => ?_)
  rw [table_eq]
  rw [sending_last (last.le.trans_eq rfl)]
  exact h _ T' rfl rfl (replies_snoc (ρ := .sum) nofun (fun _ => P) rid e _ _ rfl)

theorem verdict_step {y Q} (hL : s.runs i 1 = .live L) (hP : L.req.prog = P) (len : L.view.len = 1)
    (hy : y (.odd ()) + L.toward X (flat L.view.rid (s.table L.req.prog)) i i (.odd ()) = 0)
    (h : ∀ out mem, out.shown () = P.replies L.view.seen () →
      Q ((), { s with runs := put s.runs i 1 (.passed L.view.rid out), memory := mem }) T) :
    Ends (noDigest G X (.verdict i 1 y) s) T Q := by
  refine ends_relabel (L := L) (by simp only [runOf, hL]) (ends_verdict (L := L) hL (by rw [len, hP, last_eq])
    (fun p k => by rw [hP] at k; cases k)
    (fun c hc => by rw [rings_eq (ρ := .sum) hP, mem_singleton] at hc; rw [hc, table_eq]; exact hy) (h _ _ ?_))
  simp only [Live.result, hP]
  rfl

/-- The values of Verdict are pads that read the name only. -/
theorem toward_flat {t : G.Table} {w : Fin 4} (hP : L.req.prog = P) (hw : w ≠ 3) :
    L.toward X (flat L.view.rid (t.mix zero)) w 1 (.odd ()) = t.verdict L.view.rid w s(1, 2) (.odd ()) ∧
    L.toward X (flat L.view.rid (t.mix zero)) w 2 (.odd ()) = -t.verdict L.view.rid w s(1, 2) (.odd ()) := by
  have := toward_eq (P := fun _ => P) (t := flat L.view.rid (t.mix zero)) hP hw fun l => by
    show (t.mix zero).verdict _ _ _ = 0
    rw [verdict_mix, if_neg fun k => k.2 rfl]
  rw [hP, blinded_zero (ρ := .sum) nofun, blinded_zero (ρ := .sum) nofun, zero_add, zero_sub] at this
  have e : (flat L.view.rid (t.mix zero)).verdict L.view.now w s(1, 2) = t.verdict L.view.rid w s(1, 2) := by
    show (t.mix zero).verdict _ _ _ = _
    rw [verdict_mix, if_pos (by decide)]
  rwa [e] at this

theorem macs (t : G.Table) (rid : G.Dg) :
    (t.mix zero).join rid 2 1 = ∑ j ∈ P.targets.erase 1, (t.mix zero).join rid j 1 ∧
    (t.mix zero).join rid 1 2 = ∑ j ∈ P.targets.erase 2, (t.mix zero).join rid j 2 := by
  rw [show P.targets.erase 1 = {0, 2} by decide, show P.targets.erase 2 = {0, 1} by decide, sum_pair (by decide),
    sum_pair (by decide), join_mix t rid 0, join_mix t rid 0]
  simp

theorem real (t : G.Table) : Runs (noDigest G X) attack (begin t) (fun _ => none) fun a _ _ => a := by
  refine runs_call.2 (other rfl (ends_fix ?_))
  refine runs_call.2 (other rfl (ends_draw (by decide) rfl fun a => ?_))
  refine runs_call.2 (other rfl (ends_draw (by decide) rfl fun b => ?_))
  refine runs_call.2 (other rfl (ends_start rfl (fits (by decide) _ _ _) fun rid T₁ h₁ _ => ?_))
  refine runs_call.2 (other rfl (ends_start rfl (fits (by decide) _ _ _) fun rid' T₂ h₂ g₂ => ?_))
  obtain rfl := g₂.eq h₁ h₂
  refine runs_call.2 (join_step rfl rfl rfl (macs t rid').1 fun _ _ _ => ?_)
  refine runs_call.2 (join_step rfl rfl rfl (macs t rid').2 fun _ _ _ => ?_)
  refine runs_call.2 (reply_step rfl rfl rfl fun v₁ _ n₁ l₁ e₁ => ?_)
  refine runs_call.2 (reply_step rfl rfl rfl fun v₂ _ n₂ l₂ e₂ => ?_)
  subst n₁
  refine runs_call.2 (verdict_step rfl rfl l₁ ?_ fun o₁ _ k₁ => ?_)
  · refine (congrArg₂ (· + ·) ?_ (toward_flat (t := t) (w := 1) rfl (by decide)).1).trans (neg_add_cancel _)
    simp only [told]
    rw [if_pos (by simp)]
    rw [← n₂]
    exact (toward_flat (t := t) (w := 1) rfl (by decide)).2
  refine runs_call.2 (verdict_step rfl rfl l₂ ?_ fun o₂ _ k₂ => ?_)
  · refine (congrArg₂ (· + ·) ?_ (toward_flat (t := t) (w := 2) rfl (by decide)).2).trans (add_neg_cancel _)
    simp only [told]
    rw [if_pos (by simp)]
    rw [n₂]
    exact (toward_flat (t := t) (w := 2) rfl (by decide)).1
  refine runs_call.2 (other rfl (ends_result ?_))
  refine runs_call.2 (other rfl (ends_result ?_))
  refine ⟨_, o₁, o₂, rfl, rfl, rfl, rfl, ?_⟩
  rw [k₁, k₂]
  exact fun k => zero_ne_one (e₁.symm.trans (k.trans e₂))

/-! ## The functionality -/

/-- All runs lie on the name `rid`, and each result shows the value that was named for the one round. -/
structure OnName (rid : G.Dg) (s : G.Func) : Prop where
  live : ∀ i n r, (s.stand i n = .joined r ∨ ∃ k, s.stand i n = .going r k) → r = rid
  passed : ∀ i n out, s.stand i n = .passed out → ∃ B, s.records rid = some B ∧ 1 ≤ B.stage ∧ out.shown () = B.named ()
  prog : ∀ r B, s.records r = some B → B.req.prog = P

variable {rid : G.Dg} {u : G.Func}

theorem OnName.note (h : OnName rid u) {r} {B' : G.Record} (hP : B'.req.prog = P)
    (k : ∀ B, u.records r = some B → 1 ≤ B.stage → 1 ≤ B'.stage ∧ B'.named = B.named) :
    OnName rid { u with records := update u.records r (some B') } := by
  refine ⟨h.live, fun i n out e => ?_, fun r' B e => ?_⟩
  · obtain ⟨B, a, b, c⟩ := h.passed i n out e
    by_cases z : rid = r
    · subst z
      exact ⟨B', by simp, (k B a b).1, by rw [c, (k B a b).2]⟩
    · exact ⟨B, by simpa [z] using a, b, c⟩
  · by_cases z : r' = r
    · subst z
      obtain rfl : B' = B := by simpa using e
      exact hP
    · exact h.prog r' B (by simpa [z] using e)

theorem OnName.move (h : OnName rid u) {i n} {y : G.Stand} (a : ∀ r, (y = .joined r ∨ ∃ k, y = .going r k) → r = rid)
    (b : ∀ out, y = .passed out → ∃ B, u.records rid = some B ∧ 1 ≤ B.stage ∧ out.shown () = B.named ()) :
    OnName rid { u with stand := put u.stand i n y } := by
  refine ⟨fun j m r e => ?_, fun j m out e => ?_, h.prog⟩ <;> rcases put_cases u.stand i n y j m with ⟨-, -, k⟩ | ⟨-, k⟩ <;>
    simp only [k] at e
  exacts [a r e, h.live j m r e, b out e, h.passed j m out e]

theorem OnName.same (h : OnName rid u) {u' : G.Func} (a : u'.stand = u.stand) (b : u'.records = u.records) : OnName rid u' :=
  ⟨a ▸ h.live, a ▸ b ▸ h.passed, b ▸ h.prog⟩

theorem run_sum (h : G.Hand) (x named r) : P.run h x named (r + 1) () = named () := by
  induction r with
  | zero =>
    have f : ¬ P.Formed () := id
    simp only [Program.run, if_neg f, if_true]
  | succ r ih =>
    have ne : ¬ P.round () = r + 1 + 1 := show 1 ≠ r + 1 + 1 by omega
    rw [← ih, Program.run.eq_2 _ _ _ _ (r + 1)]
    exact if_neg ne

theorem onName_adv (u T c a u') (h : OnName rid u) (m : Move X matching u T (.inr c) a u') : OnName rid u' := by
  cases m with
  | still => exact h
  | noSpoil => exact h
  | fix => exact h.same rfl rfl
  | go i n r B e _ _ =>
    obtain rfl := h.live i n r (.inl e)
    exact (h.move (i := i) (n := n) (y := .going r 1) (by rintro _ (k | ⟨_, k⟩) <;> cases k; rfl) nofun).same rfl rfl
  | name r e B e₁ _ lt =>
    refine h.note (h.prog _ B e₁) fun B' k le => ?_
    obtain rfl := Option.some.inj (k.symm.trans e₁)
    rw [h.prog _ _ e₁] at lt
    exact absurd lt (not_lt.2 le)
  | enter i n e offset r k B x y v e₁ _ e₂ =>
    obtain rfl := h.live i n r (.inr ⟨_, e₁⟩)
    exact ((h.note (B' := (B.enter (u.streams B.req.prog r) x i k (B.extend i k e) y offset v).2) (h.prog _ B e₂) fun B' k le => by
      obtain rfl := Option.some.inj (k.symm.trans e₂); exact ⟨le, rfl⟩).move (i := i) (n := n) (y := .going r (k + 1))
      (by rintro _ (k | ⟨_, k⟩) <;> cases k; rfl) nofun).same rfl rfl
  | spoil r B e₁ =>
    exact h.note (h.prog _ B e₁) fun B' k le => by obtain rfl := Option.some.inj (k.symm.trans e₁); exact ⟨le, rfl⟩
  | pass i n g e got y r k B x e₁ e₂ _ al =>
    obtain rfl := h.live i n r (.inr ⟨_, e₁⟩)
    have hP := h.prog _ _ e₂
    have le : 1 ≤ B.stage := by have := al.2.1; rwa [hP] at this
    have sh : ∀ z, (B.result (u.streams B.req.prog r) x r i g got z).shown () = B.named () := fun z => by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' le
      simp only [Record.result, Record.run, hP, hd]
      exact run_sum ..
    have n₁ := h.note (r := r) (B' := { B with first := some (g, (B.first.map (·.2)).getD y) }) hP fun B' k le => by
      obtain rfl := Option.some.inj (k.symm.trans e₂); exact ⟨le, rfl⟩
    exact (n₁.move (i := i) (n := n) (y := .passed (B.result (u.streams B.req.prog r) x r i g got ((B.first.map (·.2)).getD y)))
      (by rintro _ (k | ⟨_, k⟩) <;> cases k) fun out k =>
        ⟨_, update_self r _ u.records, le, Stand.passed.inj k ▸ sh _⟩).same rfl rfl
  | fail i n => exact h.move (by rintro _ (k | ⟨_, k⟩) <;> cases k) nofun

theorem onName_start {i x priv a s s'} (h : OnName rid s.1) (st : Step X matching s s' (.start i x priv) a)
    (e : a.map Prod.fst = some rid) : OnName rid s'.1 := by
  obtain ⟨b, v, m, -, mv, eb⟩ := st
  refine mv.inv onName_adv ?_
  obtain ⟨v, Tv⟩ := v
  rw [e] at eb
  cases m with
  | refuse => cases eb
  | again => cases eb
  | start _ _ _ y r B px _ _ hB =>
    cases eb
    cases px
    exact ((h.note (B' := { B with priv := update B.priv i (some priv) })
      (by rcases hB with k | ⟨-, rfl⟩; exacts [h.prog _ B k, rfl]) fun B' k le => by
        rcases hB with k' | ⟨k', -⟩
        · obtain rfl := Option.some.inj (k.symm.trans k'); exact ⟨le, rfl⟩
        · cases k'.symm.trans k).move (i := i) (n := s.1.count i) (y := .joined _)
      (by rintro _ (k | ⟨_, k⟩) <;> cases k; rfl) nofun).same rfl rfl

theorem onName_draw {i a s s'} (h : OnName rid s.1) (st : Step X matching s s' (.draw i) a) : OnName rid s'.1 := by
  obtain ⟨v, Tv⟩ := s'
  obtain ⟨m, -⟩ := st
  cases m with
  | draw => exact h.same rfl rfl
  | noDraw => exact h

theorem ideal (t) : Always X matching attack (first t, fun _ => none) fun a _ => ¬ a := by
  intro _ s₁ h₁ a s₂ h₂ b s₃ h₃ m₁ s₄ h₄ m₂ s₅ h₅ _ s₆ h₆ _ s₇ h₇ v₁ s₈ h₈ v₂ s₉ h₉ _ s₁₀ h₁₀ _ s₁₁ h₁₁ r₁ s₁₂ h₁₂ r₂ s₁₃ h₁₃
  rintro ⟨rid, o₁, o₂, n₁, n₂, rfl, rfl, ne⟩
  have i₀ : OnName rid (first t) := ⟨(by rintro _ _ _ (k | ⟨_, k⟩) <;> cases k), fun _ _ _ k => (by cases k), fun _ _ k => by cases k⟩
  have i₅ := onName_start (onName_start (onName_draw (onName_draw (Moves.inv onName_adv h₁ i₀) h₂) h₃) h₄ n₁) h₅ n₂
  have i₇ := Moves.inv onName_adv h₇ ((Moves.inv onName_adv h₆ (i₅.same rfl rfl)).same rfl rfl)
  have i₉ := Moves.inv onName_adv h₉ ((Moves.inv onName_adv h₈ (i₇.same rfl rfl)).same rfl rfl)
  have i₁₁ := Moves.inv onName_adv h₁₁ (Moves.inv onName_adv h₁₀ i₉)
  obtain ⟨k₁, rfl⟩ := h₁₂
  obtain ⟨k₂, -⟩ := h₁₃
  have out : ∀ {y : G.Stand} {o}, some o = outcome y → y = .passed o := fun {y o} k => by cases y <;> cases k; rfl
  obtain ⟨B₁, a₁, -, c₁⟩ := i₁₁.passed _ _ _ (out k₁)
  obtain ⟨B₂, a₂, -, c₂⟩ := i₁₁.passed _ _ _ (out k₂)
  obtain rfl := Option.some.inj (a₁.symm.trans a₂)
  exact ne (c₁.trans c₂.symm)

/-- **The digest in the pads of Verdict is needed.** -/
theorem control : Wins X matching (noDigest G X) attack :=
  wins (fun _ => good_plain (ρ := .sum) nofun (Subset.refl _) _ fun _ _ k => by cases k) (fun _ => not_linked)
    (by simp [attack, Prog.Calls, bind, Prog.bind, call, pure]) real ideal

/-- The theorem fails for this variant. -/
theorem fails : ¬ RealizesWith noDigest := control.not_realizes

end SeedEngine.Witness.Digest
