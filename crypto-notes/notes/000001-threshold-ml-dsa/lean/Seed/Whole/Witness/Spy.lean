import Seed.Witness.SessionSigned
/-! # An honest session whose log keeps the dealings, and what the state then holds -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Witness.Whole
open Classical Finset Common Seed.Uq Seed.Session Seed.Session.Frame Seed.Witness.Session

section Rounds
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {τ : Types} {q : Plan p τ} {e : Env p τ}
  {m m' : Member p τ} {x : Inbox p τ} {y : Post p τ}
/-- The member has posted its part of the coin. -/
def Late (m : Member p τ) : Prop :=
  m.last = some .coin ∨ m.last = some .spread ∨ m.last = some .gather ∨ m.last = some .show
theorem settle_passed (h : settle q e m = some (m', y)) : m'.passed = m.passed := by
  simp only [settle, plain] at h
  split_ifs at h <;> cases h <;> rfl
theorem round_late (h : Session.round q e m x = some (m', y)) (hm : m.passed → Late m) : (m'.passed → Late m') ∧
    (Late m → Late m' ∧ m'.joins = m.joins ∧ m'.counted = m.counted ∧ m'.files = m.files) := by
  have early : ¬ Late m → m'.passed = m.passed → (m'.passed → Late m') ∧
      (Late m → Late m' ∧ m'.joins = m.joins ∧ m'.counted = m.counted ∧ m'.files = m.files) :=
    fun a b => ⟨fun c => absurd (hm (b ▸ c)) a, fun c => absurd c a⟩
  unfold Session.round at h
  split at h <;> rename_i hl
  · cases h; exact early (by simp [Late, hl]) rfl
  · simp only [deal] at h
    split_ifs at h <;> cases h <;> exact early (by simp [Late, hl]) rfl
  · cases h; exact early (by simp [Late, hl]) rfl
  · simp only [answer] at h
    split_ifs at h
    · have a := settle_passed h
      exact early (by simp [Late, hl]) a
    · cases h; exact early (by simp [Late, hl]) rfl
  · unfold file at h
    have a := settle_passed h
    exact early (by simp [Late, hl]) a
  · simp only [echo] at h
    split_ifs at h
    cases h; exact early (by simp [Late, hl]) rfl
  · simp only [coin] at h
    split_ifs at h <;> cases h <;> exact ⟨fun _ => .inl rfl, fun a => absurd a (by simp [Late, hl])⟩
  · obtain ⟨W, -, h⟩ := Option.map_eq_some_iff.1 h
    cases h; exact ⟨fun _ => .inr (.inl rfl), fun _ => ⟨.inr (.inl rfl), rfl, rfl, rfl⟩⟩
  · obtain ⟨W, -, h⟩ := Option.bind_eq_some_iff.1 h
    cases h; exact ⟨fun _ => .inr (.inr (.inl rfl)), fun _ => ⟨.inr (.inr (.inl rfl)), rfl, rfl, rfl⟩⟩
  · obtain ⟨W, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨g, -, h⟩ := Option.bind_eq_some_iff.1 h
    cases h; exact ⟨fun _ => .inr (.inr (.inr rfl)), fun _ => ⟨.inr (.inr (.inr rfl)), rfl, rfl, rfl⟩⟩
  · cases h
theorem round_state (h : m.last = some .deal) : Session.round q e m x =
    some ({ m with last := some .state, held := fun i => (receive q e m x i).map (·.1) }, .run (runOf q e m),
      .state fun i => (receive q e m x i).bind fun r => r.2.map (·, q.id (runOf q e m) i r.1.1),
      fun _ => none, fun _ => none) := by
  rw [Session.round, h]; rfl
theorem answer_quiet {tl : F → ℕ × Finset F} (h1 : ∀ i, m.held i = none → (0, ∅) = tl i) (h2 : ∀ i d, m.held i = some d →
    (#(said q e m x i d.1 true), (said q e m x i d.1 false).erase i) = tl i) (h3 : ∀ i, (tl i).2 = ∅) :
    answer q e m x = settle q e { m with tally := tl } := by
  unfold answer
  extract_lets m₁
  have : m₁ = { m with tally := tl } := by
    simp only [m₁]
    congr 1
    funext i
    split <;> rename_i a
    · exact h2 _ _ a
    · exact h1 _ a
  exact (if_pos (show ∀ i, (m₁.tally i).2 = ∅ by rw [this]; exact h3)).trans (congrArg _ this)
end Rounds

section Programs
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr : Type} {τ : Types} {X : Type 1}
  (rd : Pr → Inbox p τ → (Option (Post p τ) → X) → X) (proc : F → Pr) (M : Finset F) (j : F)
/-- The parties in M join and deal. k gets the joins and the dealings with their parts. -/
def opening (k : Inbox p τ → (F → Option (Post p τ)) → X) : X :=
  Dig.stage rd proc M (fun aJ => Dig.stage rd proc M (k (Dig.deliver aJ M j)) aJ) fun _ => none
/-- The rest of a session in which nobody is missing. -/
def rest (k : X) : (F → Option (Post p τ)) → X :=
  Dig.stage rd proc M (Dig.stage rd proc M (Dig.closing rd proc M j fun _ _ _ => k))
end Programs

section Runs
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col : Type} {A : Kinds} {k : ℕ} {Y α : Type}
  {w : Frame p Pr A K G Col k} [Fintype Pr] [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P]
  [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype Y] [Nonempty Y] {N B : ℕ} {ε η : ℝ} {Dg : Type}
  {Q St : Type} {R : Q → Type} {host : (x : Q) → St → R x × St} {view : St → Real.State w Dg} {rule : w.Rule}
  {real : Bool} {z' : Real.Draws w Dg Y} {proc : F → Pr} {s : S} {M : Finset F} {j : F}
  {rd : Pr → Inbox p (Real.τ w Dg) → (Option (Post p (Real.τ w Dg)) → Prog Q R α) → Prog Q R α}
/-- The honest dealings of the run r. -/
abbrev deals (z : w.Draws Y) (r : w.τ.Run) (M : Finset F) : F → Option (Post p w.τ) :=
  each M fun j => (.run r, .deal (hdealing z r j), hparts z r j, fun _ => none)
theorem opening_runs (hw : w.Ok N B ε η) (hs : ∀ π x, Dig.Serves host view rule real z' (.round π x) (rd π x))
    (h : Team w proc M s) (c : Real.Code w Dg) {t0 : St} (h0 : view t0 = {}) :
    ∃ t xJ, Dig.Net c z' proc s M (view t) (deals (Dig.pull c z') (runOf' w proc M s) M)
        (fun _ => { last := some .deal, joins := joinsOf w proc M }) ∧
      Real.joinsIn (τ := Real.τ w Dg) s xJ = joinsOf w proc M ∧
      ∀ k o, Runs host (k xJ (Dig.image c z' s (deals (Dig.pull c z') (runOf' w proc M s) M))) t o →
        Runs host (opening rd proc M j k) t0 o := by
  set r := runOf' w proc M s
  set z := Dig.pull c z'
  have k0 : ∀ l J, Dig.Kept z r { last := l, joins := J } := fun _ _ => ⟨nofun, nofun, nofun, fun _ => rfl⟩
  obtain ⟨σ1, n1, -, -, r1⟩ := Dig.all_runs (α := α) (c := c) (t := t0) hw hs h (a := fun _ => none) (m := fun _ => {})
    ⟨by rw [h0], by rw [h0], fun _ _ => by rw [h0]; rfl, nofun⟩ (m' := fun _ => { last := some .join })
    (y := fun j => (.sid s, .join (w.keys (proc j)).1 (w.keys (proc j)).2, fun _ => none, fun _ => none))
    (fun _ _ => rfl) (fun j hj => by rw [← (h.proc j hj).1]; rfl) nofun
    (fun _ _ => ⟨k0 _ _, fun a => absurd a (by simp [Member.rank])⟩) nofun
  obtain ⟨σ2, n2, -, -, r2⟩ := Dig.all_runs (α := α) hw hs h n1
    (m' := fun _ => { last := some .deal, joins := joinsOf w proc M })
    (y := fun j => (.run r, .deal (hdealing z r j), hparts z r j, fun _ => none)) (each_off _)
    (fun j hj => by
      have := deal_step (z := z) (π := proc j) (m := { last := some .join }) (J := joinsOf w proc M) rfl
        (fun i => (body_each (Subset.refl M) (fun j => ((.sid s, .join (w.keys (proc j)).1 (w.keys (proc j)).2,
          fun _ => none, fun _ => none) : Post p w.τ)) j i).trans (by simp only [joinsOf]; split_ifs <;> rfl))
        (fun i hi => by rw [(h.proc j hj).1]; exact h.sub (by by_contra b; simp [joinsOf, b] at hi))
        (by rw [(h.proc j hj).2]; exact if_pos hj) (by rw [(h.proc j hj).1, h.members]; exact h.many)
      rwa [(h.proc j hj).1, (h.proc j hj).2] at this)
    (fun j hj i _ b e => ⟨by rw [each_on e, ← (h.proc j hj).1]; rfl, .inl rfl⟩)
    (fun _ _ => ⟨k0 _ _, fun a => absurd a (by simp [Member.rank, Step.rank])⟩) fun i b e => by rw [each_on e]; trivial
  refine ⟨σ2, _, n2, ?_, fun k o e => r1 _ o (r2 _ o e)⟩
  funext i
  rw [Real.joinsIn, Dig.body_image, joinsOf]
  by_cases hi : i ∈ M
  · rw [if_pos hi, if_pos hi]; exact if_pos (h.sub hi)
  · rw [if_neg hi, if_neg hi]
theorem rest_runs (hw : w.Ok N B ε η) (hf : AllFind w)
    (hs : ∀ π x, Dig.Serves host view rule real z' (.round π x) (rd π x)) (h : Team w proc M s)
    (hmiss : p.committee s \ M = ∅) {c : Real.Code w Dg} {t0 : St}
    (n2 : Dig.Net c z' proc s M (view t0) (deals (Dig.pull c z') (runOf' w proc M s) M)
      fun _ => { last := some .deal, joins := joinsOf w proc M }) :
    ∃ t, (view t).book = {} ∧ (view t).fixed = [] ∧ (view t).record (runOf' w proc M s) ≠ none ∧
      (∀ j ∈ M, ∃ m, (view t).mem (proc j) = Real.dgM c z'.hash s m ∧
        Has (Dig.pull c z') (proc j) m (runOf' w proc M s) M M) ∧
      ∀ k o, Runs host k t o →
        Runs host (rest rd proc M j k (Dig.image c z' s (deals (Dig.pull c z') (runOf' w proc M s) M))) t0 o := by
  set r := runOf' w proc M s
  set z := Dig.pull c z'
  have hM : M ⊆ w.membersOf r := h.members.ge
  have pt := fun j hj => (h.proc j hj).2
  have k0 : ∀ l J, Dig.Kept z r { last := l, joins := J } := fun _ _ => ⟨nofun, nofun, nofun, fun _ => rfl⟩
  obtain ⟨σ3, n3, -, -, r3⟩ := Dig.all_runs (α := α) hw hs h n2
    (m' := stated proc z M s fun _ => M) (y := statements proc z M s fun _ => M) (each_off _)
    (fun j hj => by
      have := state_step (z := z) hw (h.in hj (m := { last := some .deal, joins := joinsOf w proc M }) rfl) rfl
        (As := M) hM (x := Session.deliver (each M fun j =>
          ((.run r, .deal (hdealing z r j), hparts z r j, fun _ => none) : Post p w.τ)) M j)
        fun i => by rw [deliver_each (Subset.refl M), (h.proc j hj).2]
      rwa [(h.proc j hj).2] at this)
    (fun j hj i _ b e => ⟨by
      rw [each_on e]
      exact congrArg Ctx.run (h.in hj (m := { last := some .deal, joins := joinsOf w proc M }) rfl).run.symm, .inr rfl⟩)
    (fun _ _ => ⟨k0 _ _, fun _ => rfl⟩) fun i b e => by rw [each_on e]; exact ⟨rfl, rfl⟩
  have st := fun j hj => answer_step (z := z) hw (h.in hj (m := stated proc z M s (fun _ => M) j) rfl) rfl (As := M)
    (D := M) (by rw [pt j hj]; rfl) rfl hM hM (a := fun _ => M)
    (x := Session.deliver (each M (statements proc z M s fun _ => M)) M j) (body_each (Subset.refl M) _ j)
    (fun i => ⟨fun hi => ⟨hi, by simpa [hi] using h.many⟩, (·.1)⟩) h.many
  have tl : ∀ i, (Witness.Session.tallyOf M M (fun _ => M) i).2 = ∅ := fun i => by unfold Witness.Session.tallyOf; split_ifs <;> rfl
  let m1 (j : F) : Member p w.τ := { stated proc z M s (fun _ => M) j with
    tally := Witness.Session.tallyOf M M fun _ => M, counted := countedOf z r M, last := some .echo, files := fun _ => none }
  obtain ⟨σ4, n4, -, -, r4⟩ := Dig.all_runs (α := α) hw hs h n3 (m' := m1)
    (y := fun _ => (.echoed (echoedAt z r M fun _ => none), .echo, fun _ => none, fun _ => none)) (each_off _)
    (fun j hj => (st j hj).2.trans (if_pos hmiss))
    (fun j hj i _ b e => ⟨by
      rw [each_on e]
      exact congrArg Ctx.run (h.in hj (m := stated proc z M s (fun _ => M) j) rfl).run.symm, .inr rfl⟩)
    (fun j _ => ⟨⟨fun i d o e => by
      simp only [stated, heldOf] at e
      split_ifs at e with hi
      cases e
      exact ⟨h.sub hi, rfl⟩, nofun, nofun, fun _ => rfl⟩, fun _ => rfl⟩) fun i b e => by
      rw [each_on e]
      intro l b id e
      simp only [goodsOf] at e
      split_ifs at e
      cases e
      rfl
  obtain ⟨σ5, t, m, x1, x2, x3, n5, -, -, e4, e3, r5⟩ := Dig.closing_runs (α := α) (j := j) hw hf hs h n4 nofun
    fun j hj => ⟨by
      obtain ⟨⟨a0, a1, a2, a3⟩, a4, a5, a6, a7, a8⟩ := (st j hj).1
      exact ⟨⟨a0, a1, a2, a3⟩, a4, a5, a6, a7, a8⟩, rfl, rfl, rfl, tl⟩
  exact ⟨σ5, n5.book, n5.fixed, e3, fun j hj => ⟨_, n5.mem j hj, (e4 j hj).1⟩, fun k o e => r3 _ o (r4 _ o (r5 _ o e))⟩

/-- Each record is that of a process which passed the echo. -/
def Traced (σ : Real.State w Dg) : Prop := (∀ π, (σ.mem π).passed → Late (σ.mem π)) ∧ ∀ r D, σ.record r = some D →
  ∃ π, Late (σ.mem π) ∧ (w.attempt π, (σ.mem π).joins) = r ∧ D = ((σ.mem π).counted, (σ.mem π).files)
/-- After such a session the one record gives the values that the dealers' own pads fix. -/
theorem value_after (hw : w.Ok N B ε η) (h : Team w proc M s) (all : ∀ π, ∃ j ∈ M, π = proc j) {c : Real.Code w Dg}
    {σ : Real.State w Dg} (ht : Traced σ) (hm : ∀ j ∈ M, ∃ m, σ.mem (proc j) = Real.dgM c z'.hash s m ∧
      Has (Dig.pull c z') (proc j) m (runOf' w proc M s) M M) {r D} (hD : σ.record r = some D) :
    r = runOf' w proc M s ∧ ∀ v x, Real.value σ r D v x =
      (through (w.base.low (p.T s) M) (fun i => truePairs (Dig.pull c z') r i 0 v) x).1 := by
  obtain ⟨π, -, e1, e2⟩ := ht.2 r D hD
  obtain ⟨j, hj, rfl⟩ := all π
  obtain ⟨m, e3, hm0⟩ := hm j hj
  obtain rfl : r = runOf' w proc M s := e1.symm.trans (by rw [e3]; exact hm0.run)
  refine ⟨rfl, fun v x => ?_⟩
  set r := runOf' w proc M s
  set z := Dig.pull c z'
  have eD : D.1 = fun i => if i ∈ M then some (Real.dgD c z'.hash s (hdealing z r i)) else none := by
    funext i
    rw [e2, e3]
    change (m.counted i).map _ = _
    rw [hm0.counted, countedOf]
    split_ifs <;> rfl
  have hd : dom (p := p) r.1 D.1 = M := by
    ext j
    rw [mem_dom, eD]
    exact ⟨fun a => by by_contra b; simp [b] at a, fun a => ⟨h.sub a, by simp [a]⟩⟩
  have held : ∀ i ∈ M, ∀ l, Real.heldAt σ r i (Real.dgD c z'.hash s (hdealing z r i)) l =
      if l ∈ M then some (hshare z r i l).1 else none := fun i hi l => by
    unfold Real.heldAt
    change ((joinsOf w proc M l).bind _).bind _ = _
    unfold joinsOf
    split_ifs with hl
    · obtain ⟨m, e, a⟩ := hm l hl
      change (if _ then ((σ.mem (proc l)).held i).bind _ else none) = _
      rw [if_pos ⟨by rw [e]; exact a.run, (h.proc l hl).2⟩, e]
      change ((m.held i).map _).bind _ = _
      rw [a.held, heldOf, if_pos hi, (h.proc l hl).2]
      exact if_pos rfl
    · rfl
  have tr : ∀ i ∈ M, Real.truth σ r D i 0 = (hshare z r i 0).1 := fun i hi => by
    have hp := poly_row (z := z) hw h.members.ge h.many hi
    have hf : p.f r.1 + 1 ≤ #M := (hw.lt s).trans_le h.many
    simp only [Real.truth, eD, if_pos hi, Option.map_some, Option.getD_some]
    rw [← through_poly hp hf 0, ← through_poly (g := at' (p.f r.1) _) ⟨_, fun _ => rfl⟩ hf 0]
    refine through_congr (fun l hl => fitted_spec ?_ (h.sub hl) ((held i hi l).trans (if_pos hl))) 0
    obtain ⟨cf, hc⟩ := hp
    refine ⟨cf, fun l u e => ?_⟩
    rw [held i hi] at e
    split_ifs at e
    exact (Option.some.inj e).symm.trans (hc l)
  rw [Real.value, Real.column, hd, through_congr (y' := fun i => truePairs z r i 0) fun i hi => by
    rw [tr i ((hw.low _ _ h.many).1 hi), hshare_zero]]
  simp only [through, Finset.sum_apply, Pi.smul_apply]
  rfl
end Runs

section Signed
open Seed.Session.Real
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col Sd Cn EK DK Ct VK : Type} {k : ℕ} {Y : Type}
  [Fintype VK] [Fintype EK] [Fintype Ct] {w : Frame p Pr (kinds VK Sd Cn EK Ct) K G Col k} {Dg Ss SK O Rn Sg : Type}
  [Fintype Pr] [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype G]
  [Nonempty G] [Fintype Y] [Nonempty Y] [Fintype Col] [Fintype Dg] [Nonempty Dg] [Fintype Sd] [Nonempty Sd]
  [Fintype Cn] [Nonempty Cn] [Fintype Ss] [Nonempty Ss]
  (sig : Option (Pr ⊕ P) → Sig Ss VK SK (Msg w Dg O) Rn Sg) (sd : Pr ⊕ P → Ss)
  (w' : Frame p Pr (kinds VK Sd Cn EK Ct) K G Col k) (real : Bool) (z : Draws w Dg Y)
theorem traced (xs : List (SCall w Dg O Rn Sg)) : Traced (sAfter sig sd w' z xs) := by
  induction xs with
  | nil => exact ⟨nofun, nofun⟩
  | cons x xs ih =>
    change Traced (sStep sig (keysOf sig sd) w' z (sAfter sig sd w' z xs) x)
    generalize sAfter sig sd w' z xs = σ at ih
    rcases x with (u | _ | _ | _ | _) | ⟨π, x, sg, c⟩ | ⟨t, sg⟩ | _ | _ | _ | _
    case kem.game =>
      simp only [sStep]
      split_ifs with b
      · exact ih
      · cases u with
        | round => exact absurd trivial b
        | fix => exact absurd trivial b
        | hash a => cases a <;> exact ih
        | _ => exact ih
    case round =>
      rcases e : sOut sig (keysOf sig sd) w' z σ π x sg with _ | ⟨m, y⟩
      · simp only [sStep, e]; exact ih
      simp only [sStep, e]
      simp only [sOut] at e
      split_ifs at e
      all_goals
        obtain ⟨a1, a2⟩ := round_late e (ih.1 π)
        refine ⟨fun ρ => ?_, fun r D hD => ?_⟩
        · by_cases c : ρ = π
          · subst c; simpa using a1
          · simpa [c] using ih.1 ρ
        · dsimp only at hD ⊢
          split_ifs at hD with c
          · cases hD
            exact ⟨π, by simpa using a1 c.1, by simpa using c.2.1.symm, by simp⟩
          · obtain ⟨ρ, b1, b2, b3⟩ := ih.2 r D hD
            by_cases c : ρ = π
            · subst c
              obtain ⟨d1, d2, d3, d4⟩ := a2 b1
              exact ⟨ρ, by simpa using d1, by simpa [d2] using b2, by simpa [d3, d4] using b3⟩
            · exact ⟨ρ, by simpa [c] using b1, by simpa [c] using b2, by simpa [c] using b3⟩
    case fix =>
      simp only [sStep]
      split_ifs <;> exact ih
    all_goals exact ih

variable {sig} (proc : F → Pr) (s₀ : Sg) (c₀ : Rn)
/-- The process π takes a round on x. -/
abbrev takes {β : Type} (π : Pr) (x : Inbox p (τ w Dg)) (k : Option (Post p (τ w Dg)) → Prog (KCall w Dg) (KCall.Reply Y) β) :
    Prog (KCall w Dg) (KCall.Reply Y) β := .ask (.game (.round π x)) k
/-- A program that takes rounds behind the log, and then goes on as k. -/
def behind {β α : Type} (A : Prog (KCall w Dg) (KCall.Reply Y) β) (k : β → SAdversary w Dg Y Ss O Rn Sg α) :
    SAdversary w Dg Y Ss O Rn Sg α := (A.serve (relay Y Ss O proc s₀ c₀) []).bind fun r => k r.1
theorem behind_runs (ok : ∀ b s m c, (sig b).verify ((sig b).keygen s).1 m ((sig b).sign ((sig b).keygen s).2 m c))
    (one : ∀ π, proc (w.point π) = π) (ha : w'.attempt = w.attempt) (hp : w'.point = w.point) (β : Type) :
    ∃ (St : Type) (H : (x : KCall w Dg) → St → x.Reply Y × St) (out : St → List (SCall w Dg O Rn Sg)) (t0 : St),
      out t0 = [] ∧ (∀ π x, Dig.Serves (α := β) H (fun t => sAfter sig sd w' z (out t)) Safe real (z.to w')
        (.round π x) (takes (w := w) (Y := Y) π x)) ∧
      ∀ {α : Type} A b t (k : β → SAdversary w Dg Y Ss O Rn Sg α) o, Runs H A t0 (b, t) →
        Runs (sHost sig sd w' real z) (k b) (out t) o → Runs (sHost sig sd w' real z) (behind proc s₀ c₀ A k) [] o := by
  let I (a : Notes w Dg Sg × List (SCall w Dg O Rn Sg)) : Prop :=
    Noted proc c₀ sig sd w' z (sAfter sig sd w' z a.2) a.1
  have st := fun x (a : Subtype I) => relay_step (real := real) (s₀ := s₀) ok one (w' := w') ha hp a.2 x
  let H (x : KCall w Dg) (a : Subtype I) : x.Reply Y × Subtype I :=
    let o := ends (sHost sig sd w' real z) (relay Y Ss O proc s₀ c₀ x a.1.1) a.1.2
    (o.1.1, ⟨(o.1.2, o.2), (st x a).1⟩)
  let t0 : Subtype I := ⟨([], []), rfl, rfl, rfl, nofun, nofun, fun _ => by rw [ctxAt, ← ha]; rfl, nofun⟩
  refine ⟨Subtype I, H, (·.1.2), t0, rfl, fun π x a => ?_, fun A b t k o e1 e2 => ?_⟩
  · obtain ⟨e1, e2⟩ := (st (.game (.round π x)) a).2 _ rfl trivial
    refine ⟨(H (.game (.round π x)) a).2, e1, fun _ _ e => Runs.ask ?_⟩
    have e3 : (H (.game (.round π x)) a).1 = _ := eq_of_heq e2
    rw [e3]
    exact e
  · have e3 := law_served (sHost sig sd w' real z) (relay Y Ss O proc s₀ c₀) I relay_runs (fun x a => (st x a).1) A t0
    rw [show lawWith _ A _ = _ from e1, PMF.pure_map] at e3
    change lawWith (fun x t => .pure (sHost sig sd w' real z x t)) _ _ = _
    rw [behind, Tree.lawWith_bind, e3, PMF.pure_bind]
    exact e2
/-- The log hands on all posts of M. k gets the joins and the dealings. -/
def honest {α : Type} (M : Finset F) (j : F)
    (k : Inbox p (τ w Dg) × (F → Option (Post p (τ w Dg))) → SAdversary w Dg Y Ss O Rn Sg α) :
    SAdversary w Dg Y Ss O Rn Sg α :=
  behind proc s₀ c₀ (opening takes proc M j fun xJ aD => rest takes proc M j (.ret (xJ, aD)) aD) k
variable {w' proc} in
theorem honest_runs {N B ε η s} (j : F) (hw : w'.Ok N B ε η) (hf : AllFind w') (h : Team w' proc (p.committee s) s)
    (c : Code w' Dg) (ok : ∀ b s m c, (sig b).verify ((sig b).keygen s).1 m ((sig b).sign ((sig b).keygen s).2 m c))
    (one : ∀ π, proc (w.point π) = π) (all : ∀ π, w.attempt π = s) (ha : w'.attempt = w.attempt)
    (hp : w'.point = w.point) :
    let M := p.committee s; let r := runOf' w' proc M s; let z₀ := Dig.pull c (z.to w')
    ∃ xs xJ, joinsIn (τ := τ w Dg) s xJ = r.2 ∧ (sAfter sig sd w' z xs).book = {} ∧ (sAfter sig sd w' z xs).fixed = [] ∧
      (sAfter sig sd w' z xs).record r ≠ none ∧ (∀ r' D, (sAfter sig sd w' z xs).record r' = some D → r' = r ∧
        ∀ v x, Real.value (sAfter sig sd w' z xs) r' D v x =
          (through (w'.base.low (p.T s) M) (fun i => truePairs z₀ r' i 0 v) x).1) ∧
      ∀ {α : Type} (k : _ → SAdversary w Dg Y Ss O Rn Sg α) o, Runs (sHost sig sd w' real z)
        (k (xJ, Dig.image c (z.to w') s (deals z₀ r M))) xs o →
          Runs (sHost sig sd w' real z) (honest proc s₀ c₀ M j k) [] o := by
  intro M r z₀
  obtain ⟨St, H, out, t0, e0, sv, lift⟩ := behind_runs (real := real) sd w' z proc s₀ c₀ ok one ha hp
    (Inbox p (τ w Dg) × (F → Option (Post p (τ w Dg))))
  obtain ⟨t1, xJ, n1, eJ, r1⟩ := opening_runs (j := j) hw sv h c (t0 := t0) (by rw [e0]; rfl)
  obtain ⟨t2, b2, f2, d2, m2, r2⟩ := rest_runs (j := j) hw hf sv h (Finset.sdiff_self M) n1
  exact ⟨out t2, xJ, eJ, b2, f2, d2, fun _ _ hD => value_after hw h (fun π => ⟨w.point π, by
    have := hw.point π
    rwa [ha, hp, all] at this, (one π).symm⟩) (traced sig sd w' z (out t2)) m2 hD,
    fun k o e => lift _ _ t2 _ _ (r1 _ _ (r2 _ _ (Runs.ret ..))) e⟩
end Signed
end Seed.Witness.Whole
