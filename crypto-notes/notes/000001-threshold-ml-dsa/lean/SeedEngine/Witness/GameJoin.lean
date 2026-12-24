import SeedEngine.Witness.GameSmall
/-! # Control in the game: the test of Join

A request names the honest outsider 3 with a salt that it never drew. Without the test of Join, holders 1 and 2 go on after a
reply of zero, and holder 1 passes, though holder 3 has never joined. In the functionality nothing goes on until all honest
targets have joined. -/
noncomputable section
namespace SeedEngine.Witness.Join
open Common Finset Function Classical Setting Proof.Promise Witness.Small

/-- The program has no place, and all holders are targets. -/
@[reducible] def P (_ : Name) : G.Program := prog univ Role.idle.get none fun _ => none

/-- The messages of Verdict in an answer. -/
def told : G.Sent → G.H → G.Ver
  | .verdict m => m
  | _ => 0

/-- The name with the salts of holders 1 and 2. -/
def name (a b : Option Dg) : Name := ⟨false, ![default, a.getD default, b.getD default, default], default, default⟩

/-- Holders 1 and 2 run the batch, and holder 3 gets no call. The event: holder 1 passes. -/
def attack : Prog G.Call (Call.Ans G) Prop := do
  let _ ← call (Call.fix fun _ => zero)
  let a : Option Dg ← call (Call.draw (G := G) 1)
  let b : Option Dg ← call (Call.draw (G := G) 2)
  let _ ← call (Call.start (G := G) 1 (name a b) 0)
  let _ ← call (Call.start (G := G) 2 (name a b) 0)
  let _ ← call (Call.join (G := G) 1 1 0 id)
  let _ ← call (Call.join (G := G) 2 1 0 id)
  let _ ← call (Call.reply (G := G) 1 1 0 ())
  let m : G.Sent ← call (Call.reply (G := G) 2 1 0 ())
  let _ ← call (Call.verdict (G := G) 1 1 (told m 1))
  let r : Option G.Result ← call (Call.result (G := G) 1 1)
  pure r.isSome

section Steps
variable {s : G.Real} {T : Tb G} {i : Fin 4} {L : G.Live} {x : Name}

theorem other {c Q} (h : ∀ i n y e, c ≠ .join i n y e) (k : Ends (engine (profile P) c s) T Q) :
    Ends (noJoin G (profile P) c s) T Q := by
  cases c <;> first | exact k | exact absurd rfl (h _ _ _ _)

theorem join_step {y f Q} (hL : s.runs i 1 = .joining L) (hP : L.req.prog = P x) (hv : L.view.len = 0)
    (h : ∀ o m J, Q (o, { s with runs := put s.runs i 1 (.live { L with sent := m }), joined := J }) T) :
    Ends (noJoin G (profile P) (.join i 1 y f) s) T Q := by
  simp only [noJoin, hL]
  refine ends_join hL (by rw [hP]) rfl ?_
  simp only [sending, if_pos (show L.view.len < L.req.prog.last by rw [hv, hP, last_eq]; exact Nat.one_pos)]
  exact h _ _ _

theorem reply_step {rid e Q} (hL : s.runs i 1 = .live L) (hP : L.req.prog = P x) (hv : L.view = ⟨rid, []⟩)
    (h : ∀ v d T', T' (.chain 1 rid e) = some d → Grows T T' → v.len = 1 → v.now = d.1 →
      Q (.verdict fun w => if i ∈ L.req.prog.preparers ∧ w ∈ L.req.prog.targets ∧ w ≠ i then
          Live.toward (profile P) { L with view := v } (s.table L.req.prog) w i else 0,
        { s with runs := put s.runs i 1 (.live { L with view := v }) }) T') :
    Ends (engine (profile P) (.reply i 1 e ()) s) T Q := by
  refine ends_reply hL (by rw [hP]) (by rw [hP]; exact fun _ => rfl) (by rw [hP, hv, last_eq]; exact one_pos) rfl
    (fun x k o => by rw [hP] at k o; cases (owned k o).1) (by rw [hP]; exact fun _ _ => trivial) fun d T' k g => ?_
  rw [sending, if_neg (by dsimp only; rw [hP, hv, last_eq]; exact lt_irrefl 1)]
  exact h _ d T' (by rw [hv] at k; exact k) g (by rw [hv]; rfl) (by rw [hv]; rfl)

theorem verdict_step {y Q} (hL : s.runs i 1 = .live L) (hP : L.req.prog = P x) (len : L.view.len = 1)
    (hy : y (.odd ()) + L.toward (profile P) (s.table L.req.prog) i i (.odd ()) = 0)
    (h : ∀ out mem, Q ((), { s with runs := put s.runs i 1 (.passed L.view.rid out), memory := mem }) T) :
    Ends (engine (profile P) (.verdict i 1 y) s) T Q :=
  ends_verdict hL (by rw [len, hP, last_eq]) (fun p k => by rw [hP] at k; cases k)
    (fun c hc => by rw [rings_eq (ρ := .idle) hP, mem_singleton] at hc; rw [hc]; exact hy) (h _ _)

/-- The values of Verdict are pads. -/
theorem pads {t : G.Table} (hP : L.req.prog = P x) :
    L.toward (profile P) (t.mix zero) 1 1 (.odd ()) = (t.mix zero).verdict L.view.now 1 s(1, 2) (.odd ()) ∧
    L.toward (profile P) (t.mix zero) 1 2 (.odd ()) = -(t.mix zero).verdict L.view.now 1 s(1, 2) (.odd ()) := by
  have := toward_eq (P := P) (t := t.mix zero) (w := 1) hP (by decide) fun l => by rw [verdict_mix, if_neg fun k => k.2 rfl]
  rwa [hP, blinded_zero (ρ := .idle) nofun, blinded_zero (ρ := .idle) nofun, zero_add, zero_sub] at this
end Steps

theorem real (t : G.Table) : Runs (noJoin G (profile P)) attack (begin t) (fun _ => none) fun a _ _ => a := by
  have x : Name := name none none
  refine runs_call.2 (other (fun _ _ _ _ k => by cases k) (ends_fix ?_))
  dsimp only
  refine runs_call.2 (other (fun _ _ _ _ k => by cases k) (ends_draw (by decide) rfl fun a => ?_))
  dsimp only
  refine runs_call.2 (other (fun _ _ _ _ k => by cases k) (ends_draw (by decide) rfl fun b => ?_))
  dsimp only
  refine runs_call.2 (other (fun _ _ _ _ k => by cases k) (ends_start rfl (fits (mem_univ _) _ _ _) fun rid T₁ h₁ _ => ?_))
  dsimp only
  refine runs_call.2 (other (fun _ _ _ _ k => by cases k) (ends_start rfl (fits (mem_univ _) _ _ _) fun rid' T₂ h₂ g₂ => ?_))
  obtain rfl := g₂.eq h₁ h₂
  dsimp only
  refine runs_call.2 (join_step (x := x) rfl rfl rfl fun _ _ _ => ?_)
  dsimp only
  refine runs_call.2 (join_step (x := x) rfl rfl rfl fun _ _ _ => ?_)
  dsimp only
  refine runs_call.2 (other (fun _ _ _ _ k => by cases k)
    (reply_step (x := x) (rid := rid') (e := 0) rfl rfl rfl fun v₁ d T₃ h₃ _ l₁ n₁ => ?_))
  dsimp only
  refine runs_call.2 (other (fun _ _ _ _ k => by cases k)
    (reply_step (x := x) (rid := rid') (e := 0) rfl rfl rfl fun v₂ d' T₄ h₄ g₄ l₂ n₂ => ?_))
  have same : v₁.now = v₂.now := n₁.trans ((congrArg Prod.fst (g₄.eq h₃ h₄ : d' = d)).symm.trans n₂.symm)
  dsimp only
  refine runs_call.2 (other (fun _ _ _ _ k => by cases k) (verdict_step (x := x) rfl rfl l₁ ?_ fun _ _ => ?_))
  · refine (congrArg₂ (· + ·) ?_ (pads (t := t) (x := x) rfl).1).trans (neg_add_cancel _)
    simp only [told]
    rw [if_pos (by simp [opening]), same]
    exact (pads (t := t) (x := x) rfl).2
  · exact runs_call.2 (other (fun _ _ _ _ k => by cases k) (ends_result rfl))

/-- Holder 3 has joined no name, and no party has gone on. -/
def Waiting (s : G.Func) : Prop :=
  (∀ rid B, s.records rid = some B → ¬ B.Joined ∧ B.priv 3 = none ∧ 3 ∈ B.req.prog.targets) ∧
  ∀ i n, (∀ rid r, s.stand i n ≠ .going rid r) ∧ ∀ o, s.stand i n ≠ .passed o

theorem waiting_move {s T c a s'} (hc : ∀ x y, c ≠ .inl (.start 3 x y)) (h : Waiting s) (m : Move (profile P) matching s T c a s') :
    Waiting s' := by
  have stand : ∀ i n b, (∀ rid r, b ≠ .going rid r) → (∀ o, b ≠ .passed o) → ∀ j k,
      (∀ rid r, put s.stand i n b j k ≠ .going rid r) ∧ ∀ o, put s.stand i n b j k ≠ .passed o := fun i n b e e' j k => by
    rcases put_cases s.stand i n b j k with ⟨-, -, z⟩ | ⟨-, z⟩ <;> rw [z]
    exacts [⟨e, e'⟩, h.2 j k]
  cases m with
  | start i x priv y rid B e _ _ hB =>
    have ne : i ≠ 3 := fun k => hc x priv (by rw [k])
    have b : B.priv 3 = none ∧ 3 ∈ B.req.prog.targets := by
      rcases hB with k | ⟨-, rfl⟩
      · exact (h.1 _ _ k).2
      · obtain rfl := Option.some.inj e; exact ⟨rfl, mem_univ _⟩
    refine ⟨fun g C k => ?_, stand _ _ _ nofun nofun⟩
    by_cases z : g = rid
    · subst z
      simp only [update_self, Option.some.injEq] at k
      subst k
      have : update B.priv i (some priv) 3 = none := (update_of_ne ne.symm ..).trans b.1
      exact ⟨fun J => by simpa [this] using J 3 b.2 (by decide), this, b.2⟩
    · exact h.1 g C ((update_of_ne z ..).symm.trans k)
  | go i n rid B _ e J => exact absurd J (h.1 _ _ e).1
  | name rid e B k J => exact absurd J (h.1 _ _ k).1
  | spoil rid B k _ J => exact absurd J (h.1 _ _ k).1
  | enter i n e offset rid r B x y u k => exact absurd k ((h.2 i n).1 _ _)
  | pass i n g e got y rid r B x k => exact absurd k ((h.2 i n).1 _ _)
  | fail i n o => exact ⟨h.1, stand _ _ _ nofun nofun⟩
  | _ => exact h

theorem waiting_step (c : G.Call) (a s s') (hc : ∀ x y, c ≠ .start 3 x y) (h : Waiting s.1)
    (st : Step (profile P) matching s s' c a) : Waiting s'.1 := by
  have mv : ∀ {u u'}, Moves (profile P) matching u u' → Waiting u.1 → Waiting u'.1 :=
    Moves.inv fun _ _ _ _ _ k m => waiting_move (fun _ _ e => by cases e) k m
  cases c with
  | start i x priv =>
    obtain ⟨b, u, m, -, k, -⟩ := st
    exact mv k (waiting_move (fun x' y' e => hc x' y' (by cases e; rfl)) h m)
  | store k l => exact l.elim
  | draw i => exact waiting_move (fun _ _ e => by cases e) h st.1
  | result i n => exact st.2 ▸ h
  | peek i n late => exact st.2 ▸ h
  | _ => exact mv st h

theorem ideal (t) : Always (profile P) matching attack (first t, fun _ => none) fun a _ => ¬ a := by
  have h : Waiting (first t) := ⟨nofun, fun _ _ => ⟨nofun, nofun⟩⟩
  intro _ _ k
  iterate 9 (replace h := waiting_step _ _ _ _ (by simp) h k; clear k; intro _ _ k)
  replace h := waiting_step _ _ _ _ (by simp) h k
  rintro r s ⟨rfl, rfl⟩
  have := (h.2 1 1).2
  show ¬ (outcome (s.1.stand 1 1)).isSome
  cases e : s.1.stand 1 1 <;> simp [outcome]
  exact this _ e

/-- **Control.** Without the test of Join a party passes while an honest target has never joined. -/
theorem control : Wins (profile P) matching (noJoin G (profile P)) attack :=
  wins (fun _ => good_plain (ρ := .idle) nofun (subset_univ _) P fun _ _ k => by cases k) (fun _ => not_linked)
    (by simp [attack, Prog.Calls, bind, Prog.bind, call, pure]) real ideal

theorem fails : ¬ RealizesWith noJoin := control.not_realizes

end SeedEngine.Witness.Join
