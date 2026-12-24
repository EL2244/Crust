import Ml87.Nilas.Proof.UHandsOffGrow
import Ml87.Nilas.Proof.UStartsFrame
import Ml87.Nilas.Proof.UHandsOnMoves
-- A copy of `Nilas.Proof.UHandsOffInv` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Step D: what the left game keeps — the commitments of the box against the runs

A move other than an Offer or a Commit makes no commitment: the box only loses commitments that it shows, and each run keeps its
count of commitments. An Offer or a Commit makes one, under the run's own label. -/
noncomputable section
namespace Nilas.U.Hands
open Common Common.Hop ShortLived Classical Function Nilas.Plan Nilas.Steps
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ}

theorem leftAt_leaves (g : Table P I) (J : Set (Handle P U)) {α : Type} {X : α → Prop} {p : Steps.Boxed P I U α}
    (h : Leaves X p) (b : Box P U) : ∀ y ∈ (leftAt g J p b).support, X y.1 :=
  leaves_fixed g (leaves_out h _ _)
theorem leftAt_call_bind (g : Table P I) (J : Set (Handle P U)) {α : Type} (c : BoxCall P U)
    (k : Two (BoxReply P U) Point.Ans (.inl c) → Steps.Boxed P I U α) (b : Box P U) :
    leftAt g J (.ask (.inl c) k) b = (fixed (fun z => g (.inr z)) (Veiled.lateHost J c b)).bind fun r => leftAt g J (k r.1) r.2 := by
  show fixed _ (Hop.second (Veiled.lateHost J c b) >>= fun r => (k r.1).serve (Hop.under Point.Ans (Veiled.lateHost J)) r.2) = _
  rw [fixed_bind, fixed_second]
  rfl
/-- Each written cell is a known pad. -/
def Written (b : Box P U) : Prop := ∀ x n dg pd, b.cells (x, n) = some (dg, pd) → (⟨x, dg, pd⟩ : (x : Label) × Dig × x.Pd P.b) ∈ b.known
/-- The box code makes no commitment: the box only loses commitments and adds to what it knows and noted. -/
theorem noCommit_leftAt (g : Table P I) (J : Set (Handle P U)) {α : Type} (p : Steps.Boxed P I U α)
    (hp : CommitsIn ∅ p) (b : Box P U) : ∀ y ∈ (leftAt g J p b).support, y.2.used = b.used ∧
      (∀ h e, y.2.made h = some e → b.made h = some e) ∧ (∀ e ∈ b.known, e ∈ y.2.known) ∧ (∀ e ∈ b.noted, e ∈ y.2.noted) ∧
      (Written b → Written y.2) := by
  induction p generalizing b with
  | ret a =>
    intro y hy
    rw [show leftAt g J (.ret a) b = PMF.pure (a, b) from rfl, PMF.mem_support_pure_iff] at hy
    subst hy; exact ⟨rfl, fun _ _ h => h, fun _ h => h, fun _ h => h, id⟩
  | draw q k ih =>
    intro y hy
    obtain ⟨x, -, hx⟩ := (PMF.mem_support_bind_iff ..).1 (show y ∈ (q.bind fun x => leftAt g J (k x) b).support from hy)
    exact ih x (hp x) b y hx
  | ask z k ih =>
    intro y hy
    rcases z with c | x
    · rw [leftAt_call_bind] at hy
      obtain ⟨r, hr, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
      obtain ⟨u1, m1, k1, n1, w1⟩ := ih r.1 (hp.2 r.1) r.2 y hy
      have one : r.2.used = b.used ∧ (∀ h e, r.2.made h = some e → b.made h = some e) ∧ (∀ e ∈ b.known, e ∈ r.2.known) ∧
          (∀ e ∈ b.noted, e ∈ r.2.noted) ∧ (Written b → Written r.2) := by
        cases c with
        | ask x n =>
          rw [Veiled.lateHost, fixed_map] at hr
          obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
          exact ⟨rfl, fun _ _ h => h, fun _ h => h, fun _ h => h, id⟩
        | look x n =>
          rw [Veiled.lateHost, fixed_map] at hr
          obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
          exact ⟨rfl, fun _ _ h => h, fun _ h => h, fun _ h => h, id⟩
        | note x d =>
          rw [Veiled.lateHost] at hr
          have e : r = ((), { b with noted := (x, d) :: b.noted }) := (PMF.mem_support_pure_iff ..).1 hr
          subst e
          exact ⟨rfl, fun _ _ h => h, fun _ h => h, fun _ h => List.mem_cons_of_mem _ h, id⟩
        | commit h x p f => exact (hp.1 h x p f rfl).elim
        | «show» h =>
          simp only [Veiled.lateHost] at hr
          split at hr
          · rename_i x d body p f e
            simp only [fixed_bind, fixed_pure] at hr
            obtain ⟨w, -, hw⟩ := (PMF.mem_support_bind_iff ..).1 hr
            obtain ⟨n, -, hn⟩ := (PMF.mem_support_bind_iff ..).1 hw
            rw [PMF.mem_support_pure_iff] at hn
            subst hn
            refine ⟨rfl, fun k e m => ?_, fun _ m => List.mem_cons_of_mem _ m, fun _ h => h, fun wr x' n' dg' pd' c => ?_⟩
            · by_cases ck : k = h
              · subst ck; simp only [Function.update, dif_pos] at m; cases m
              · simp only [Function.update, ck, dif_neg, not_false_eq_true] at m; exact m
            · dsimp only at c ⊢
              by_cases cc : (x', n') = (x, n)
              · obtain ⟨rfl, rfl⟩ := Prod.mk.inj cc
                simp only [Function.update, dif_pos] at c
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj c).symm
                exact List.mem_cons_self
              · simp only [Function.update, cc, dif_neg, not_false_eq_true] at c
                exact List.mem_cons_of_mem _ (wr x' n' dg' pd' c)
          · have e : r = (none, b) := (PMF.mem_support_pure_iff ..).1 hr
            subst e; exact ⟨rfl, fun _ _ h => h, fun _ h => h, fun _ h => h, id⟩
      exact ⟨u1.trans one.1, fun h e m => one.2.1 h e (m1 h e m), fun e m => k1 e (one.2.2.1 e m),
        fun e m => n1 e (one.2.2.2.1 e m), fun w => w1 (one.2.2.2.2 w)⟩
    · exact ih _ (hp _) b y hy

/-! ## The runs' counts of commitments -/
section Made
variable {a : Rho × Mat}
theorem made_open (S ds salt sum terms) (r : Run I.PK P.b) : Leaves (fun x => x.2.made = r.made) («open» P S ds salt sum terms r) := by
  unfold «open»
  exact leaves_ite (fun _ => rfl) fun _ => leaves_ite (fun _ => rfl) fun _ => leaves_ite (fun _ => rfl) fun _ =>
    leaves_ite (fun _ => rfl) fun _ => leaves_seq _ fun _ => leaves_seq _ fun _ => rfl
theorem made_finish (ops) (r : Run I.PK P.b) : Leaves (fun x => x.2.made = r.made) (finish P a ops r) := by
  unfold finish; split
  · split_ifs
    · rfl
    · exact leaves_seq _ fun _ => by split_ifs <;> rfl
  · rfl
theorem made_answer (n ops) (r : Run I.PK P.b) : Leaves (fun x => x.2.made = r.made) (answer P a n ops r) := by
  unfold answer; split
  · exact leaves_ite (fun _ => rfl) fun _ => leaves_ite (fun _ => rfl) fun _ => leaves_seq _ fun _ =>
      leaves_ite (fun _ => rfl) fun _ => leaves_seq _ fun _ => leaves_ite (fun _ => rfl) fun _ => rfl
  · rfl
theorem made_reveal (n salt ds sum ctx M) (r : Run I.PK P.b) :
    Leaves (fun x => x.2.made = r.made) (reveal P a n salt ds sum ctx M r) := by
  unfold reveal; split
  · exact leaves_ite (fun _ => rfl) fun _ => leaves_ite (fun _ => rfl) fun _ => leaves_ite (fun _ => rfl) fun _ =>
      leaves_ite (fun _ => rfl) fun _ => leaves_seq _ fun _ => leaves_seq _ fun _ => rfl
  · rfl
end Made
/-- Each run keeps its count of commitments, and no run is made. -/
def MadeKept (g g' : State P I) : Prop := ∀ ℓ, (g'.runs ℓ).map Run.made = (g.runs ℓ).map Run.made
theorem MadeKept.refl (g : State P I) : MadeKept g g := fun _ => rfl
theorem MadeKept.trans {g g' g'' : State P I} (h : MadeKept g g') (h' : MadeKept g' g'') : MadeKept g g'' :=
  fun ℓ => (h' ℓ).trans (h ℓ)
theorem MadeKept.put {g : State P I} {ℓ r r'} (e : g.runs ℓ = some r) (m : r'.made = r.made) (log) :
    MadeKept g { g with runs := update g.runs ℓ (some r'), log := log } := fun k => by
  by_cases c : k = ℓ
  · subst c; simp only [update_self, e, Option.map_some, m]
  · simp only [update_of_ne c]
theorem madeKept_onRun {α : Type} (ℓ : ℕ) (g : State P I) {f : Run I.PK P.b → Code I.PK P.b (Result I.PK P.b α)}
    (h : ∀ r, Leaves (fun x => x.2.made = r.made) (f r)) : Leaves (fun y => MadeKept g y.2) (onRun P I ℓ g f) :=
  (leaves_onRun ℓ g h).mono fun y hy => by
    rcases hy with rfl | ⟨r, r', e, -, k, e'⟩
    · exact .refl g
    · rw [e']; exact MadeKept.put e k _
theorem MadeKept.held {t : Held P I} {ℓ r} (e : t.2.runs ℓ = some r) (r' : Run I.PK P.b) (m : r'.made = r.made) :
    MadeKept t.2 (t.put ℓ r').2 := MadeKept.put e m _
/-- The moves that make no commitment. -/
def NoCommit : Move P I → Prop | .offer .. => False | .commit _ => False | _ => True
theorem madeKept_boxHost (x : Move P I) (hx : NoCommit x) (s : Held P I) :
    Leaves (fun y => MadeKept s.2 y.2.2) (boxHost P I U x s) := by
  have plainK (x : Move P I) (h : ∀ a g, Leaves (fun y => MadeKept g y.2) (Nilas.host P I a x g)) (t : Held P I) :
      Leaves (fun y => MadeKept t.2 y.2.2) (Steps.plain P I U x t) := by
    unfold Steps.plain Plan.step
    exact leaves_via (Leaves.map (P := fun y : x.Reply × Held P I => MadeKept t.2 y.2.2) (fun r : x.Reply × State P I => (r.1, t.1, r.2))
      (leaves_via (h t.1.1 t.2) _)) _
  have putK {t : Held P I} {ℓ r} (e : t.2.runs ℓ = some r) (r' : Run I.PK P.b) (m : r'.made = r.made) :
      MadeKept t.2 (t.put ℓ r').2 := MadeKept.put e m _
  cases x with
  | point x => exact Leaves.map _ (Leaves.of_forall (fun _ => .refl _) _)
  | offer p L i => exact hx.elim
  | commit ℓ => exact hx.elim
  | «open» ℓ S ds salt sum terms =>
    simp only [boxHost]
    split
    · rename_i r e
      split_ifs
      · exact .refl _
      · refine Leaves.bind (leaves_via (made_open S ds salt sum terms r) _) fun y hy => ?_
        split
        · exact leaves_seq _ fun _ => Leaves.map _ (leaves_seq _ fun _ => putK e _ hy)
        · exact putK e _ hy
    · exact .refl _
  | reveal ℓ n salt ds sum ctx M =>
    simp only [boxHost]
    split
    · rename_i r e
      split_ifs
      · exact .refl _
      · refine Leaves.bind (leaves_via (made_reveal (a := s.1.1) n salt ds sum ctx M r) _) fun y hy => ?_
        split
        · exact leaves_seq _ fun _ => Leaves.map _ (leaves_seq _ fun _ => putK (t := (s.1, { s.2 with log := _ })) e _ hy)
        · exact putK e _ hy
    · exact .refl _
  | finish ℓ ops =>
    refine plainK (.finish ℓ ops) (fun a g => ?_) s
    refine Leaves.bind (madeKept_onRun ℓ g (made_finish (a := a) ops)) fun y hy => ?_
    split
    · exact leaves_seq _ fun _ => hy
    · exact hy
  | answer ℓ n ops => exact plainK (.answer ℓ n ops) (fun a g => madeKept_onRun ℓ g (made_answer (a := a) n ops)) s
  | other p ctx M =>
    refine plainK (.other p ctx M) (fun a g => ?_) s
    simp only [Nilas.host]
    split
    · exact leaves_ite (fun _ => Leaves.map _ (Leaves.of_forall (fun _ => .refl g) _)) fun _ => .refl g
    · exact .refl g
  | corrupt p =>
    simp only [boxHost]
    have fold : ∀ (l : List ℕ) (t : Held P I), MadeKept s.2 t.2 →
        Leaves (fun y => MadeKept s.2 y.2) (l.foldlM (showRunBox P I U) t) := by
      intro l
      induction l with
      | nil => exact fun t h => h
      | cons m l ih =>
        intro t h
        simp only [List.foldlM_cons]
        refine Leaves.bind (P := fun y : Held P I => MadeKept s.2 y.2) ?_ fun y hy => ih y hy
        unfold showRunBox
        split
        · exact h
        · rename_i r e
          split
          · exact Leaves.map _ (leaves_seq _ fun _ => h.trans (MadeKept.held e _ rfl))
          · suffices k' : ∀ (l' : List ℕ) (t' : Held P I), MadeKept s.2 t'.2 → Leaves (fun y => MadeKept s.2 y.2)
                (l'.foldlM (fun d j => match d.2.runs m with
                  | some r => match r.nonces j with
                    | some e => if e.bound.isSome then Pure.pure d else (·.2) <$> showNonceBox P I U m r j e d
                    | none => Pure.pure d
                  | none => Pure.pure d) t') from k' _ t h
            intro l'
            induction l' with
            | nil => exact fun _ h' => h'
            | cons j l' ih' =>
              intro t' h'
              simp only [List.foldlM_cons]
              refine Leaves.bind (P := fun y : Held P I => MadeKept s.2 y.2) ?_ fun y hy => ih' y hy
              split
              · rename_i q eq
                split
                · split_ifs
                  · exact h'
                  · exact Leaves.map _ (leaves_seq _ fun _ => h'.trans (MadeKept.held eq _ rfl))
                · exact h'
              · exact h'
    refine Leaves.bind (fold _ s (.refl _)) fun t ht => ?_
    refine (plainK (.corrupt p) (fun a g => ?_) t).mono fun y hy => ht.trans hy
    simp only [Nilas.host]
    split
    · exact fun _ => rfl
    · exact .refl g

/-! ## The left game's invariants of the box against the runs -/
/-- The commitments of the box: deferred ones belong to runs of the group under their own labels, the others hold their
secrets and their pads are known. -/
def MadeB (grp : Option (ℕ × ℕ)) (s : Held P I) (b : Box P U) : Prop := ∀ h x dg body p f, b.made h = some ⟨x, dg, body, p, f⟩ →
  (∃ r, s.2.runs h.1.val = some r ∧ grp = some (r.p, rank r.L r.i) ∧ (x = .share r.h r.i ∨ ∃ o, r.opened = some o ∧ x = .nonce o.kid r.i)) ∨
    ∃ w, p = PMF.pure w ∧ ⟨x, dg, body - f w⟩ ∈ b.known
/-- Each used handle belongs to a run, at a number up to its count of commitments. -/
def UsedB (s : Held P I) (b : Box P U) : Prop := ∀ h ∈ b.used, ∃ r, s.2.runs h.1.val = some r ∧ h.2.val ≤ r.made
/-- What the box and the runs keep. -/
structure InvC (grp : Option (ℕ × ℕ)) (s : Held P I) (b : Box P U) : Prop where
  made : MadeB grp s b
  used : UsedB s b
  written : Written b
  good : s.2.Good
theorem made_of_desk (d : Desk P I U) : MadeB d.grp d.s d.b ↔ Made d := by
  unfold MadeB Made Desk.InGroup
  constructor
  · intro h k x dg body p f e
    rcases h k x dg body p f e with ⟨r, hr, g, l⟩ | w
    · exact .inl ⟨r, hr, ⟨r, hr, g⟩, l⟩
    · exact .inr w
  · intro h k x dg body p f e
    rcases h k x dg body p f e with ⟨r, hr, ⟨r', hr', g⟩, l⟩ | w
    · cases hr.symm.trans hr'; exact .inl ⟨r, hr, g, l⟩
    · exact .inr w
theorem commits_none (x : Move P I) (hx : NoCommit x) (s : Held P I) : CommitsIn ∅ (boxHost P I U x s) := by
  cases x with
  | point x =>
    refine CommitsIn.map _ ?_
    cases x with
    | share h i op => exact ⟨(by intro _ _ _ _ e; cases e), fun _ => trivial⟩
    | nonce h i op => exact ⟨(by intro _ _ _ _ e; cases e), fun _ => trivial⟩
    | _ => exact fun _ => trivial
  | offer p L i => exact hx.elim
  | commit ℓ => exact hx.elim
  | «open» ℓ S ds salt sum terms =>
    simp only [boxHost]
    split
    · split_ifs
      · trivial
      · refine (CommitsIn.via _).bind fun y => ?_
        split
        · exact (CommitsIn.notes _ _ _).bind fun _ => CommitsIn.map _ ((CommitsIn.showAt _ _).bind fun _ => trivial)
        · trivial
    · trivial
  | reveal ℓ n salt ds sum ctx M =>
    simp only [boxHost]
    split
    · split_ifs
      · trivial
      · refine (CommitsIn.via _).bind fun y => ?_
        split
        · exact (CommitsIn.notes _ _ _).bind fun _ => CommitsIn.map _ ((CommitsIn.showAt _ _).bind fun _ => trivial)
        · trivial
    · trivial
  | corrupt p =>
    simp only [boxHost]
    refine CommitsIn.bind ?_ fun t => CommitsIn.via _
    suffices h : ∀ (l : List ℕ) (t : Held P I), CommitsIn ∅ (l.foldlM (showRunBox P I U) t) from h _ s
    intro l
    induction l with
    | nil => exact fun _ => trivial
    | cons k l ih => exact fun t => (CommitsIn.showRunBox t k).bind fun y => ih y
  | finish ℓ ops => exact CommitsIn.via _
  | answer ℓ n ops => exact CommitsIn.via _
  | other p ctx M => exact CommitsIn.via _
/-- **A move of the box's code with no commitment keeps the invariants.** -/
theorem invC_noCommit (g : Table P I) (J : Set (Handle P U)) (x : Move P I) (hx : NoCommit x) {grp : Option (ℕ × ℕ)}
    {s : Held P I} {b : Box P U} (hi : InvC grp s b) :
    ∀ z ∈ (leftAt g J (boxHost P I U x s) b).support, InvC grp z.1.2 z.2 := by
  intro z hz
  have cn : CommitsIn ∅ (boxHost P I U x s) := commits_none x hx s
  obtain ⟨eu, em, ek, -, ew⟩ := noCommit_leftAt g J _ cn b z hz
  obtain ⟨-, mv⟩ := leftAt_leaves g J (moved_boxHost (U := U) x s fun ℓ r e => (hi.good ℓ r e).1) b z hz
  have mk := leftAt_leaves g J (madeKept_boxHost (U := U) x hx s) b z hz
  have run_of : ∀ ℓ r, s.2.runs ℓ = some r → ∃ r', z.1.2.2.runs ℓ = some r' ∧ r.Later r' ∧ r'.made = r.made := by
    intro ℓ r e
    obtain ⟨r', e', l, -⟩ := mv.old ℓ r e
    have := mk ℓ
    rw [e, e'] at this
    exact ⟨r', e', l, Option.some.inj this⟩
  refine ⟨fun h x' dg body p f e => ?_, fun h m => ?_, ew hi.written, fun ℓ r' e' => ?_⟩
  · rcases hi.made h x' dg body p f (em h _ e) with ⟨r, hr, gr, lab⟩ | ⟨w, ep, kw⟩
    · obtain ⟨r', e', l, -⟩ := run_of _ r hr
      refine .inl ⟨r', e', by rw [l.p, l.L, l.i]; exact gr, ?_⟩
      rcases lab with lab | ⟨o, ho, lab⟩
      · exact .inl (by rw [l.h, l.i]; exact lab)
      · exact .inr ⟨o, l.opened o ho, by rw [l.i]; exact lab⟩
    · exact .inr ⟨w, ep, ek _ kw⟩
  · rw [eu] at m
    obtain ⟨r, hr, le⟩ := hi.used h m
    obtain ⟨r', e', -, md⟩ := run_of _ r hr
    exact ⟨r', e', by rw [md]; exact le⟩
  · have := mk ℓ
    rw [e'] at this
    rcases ho : s.2.runs ℓ with _ | r
    · rw [ho] at this; cases this
    · obtain ⟨q, eq, -, gd, -⟩ := mv.old ℓ r ho
      cases e'.symm.trans eq
      exact ⟨lt_of_lt_of_le (hi.good ℓ r ho).1 mv.next, gd (hi.good ℓ r ho).2⟩

/-- A handle of run `ℓ` past its count of commitments is free. -/
theorem free_of_used {s : Held P I} {b : Box P U} (hu : UsedB s b) {ℓ k : ℕ} {h : Handle P U}
    (e : handle P U ℓ k = some h) (hk : ∀ r, s.2.runs ℓ = some r → r.made < k) : h ∉ b.used := fun m => by
  obtain ⟨r, hr, le⟩ := hu h m
  rw [(handle_eq.1 e).1] at hr
  have := hk r hr
  rw [(handle_eq.1 e).2] at le
  omega
/-- **An Offer keeps the invariants**, if a deferred commitment belongs to the group `grp'` and the group only gets set. -/
theorem invC_offer (g : Table P I) (J : Set (Handle P U)) (p : ℕ) (L : Committee I.PK) (i : ℕ) {grp grp' : Option (ℕ × ℕ)}
    {s : Held P I} {b : Box P U} (hi : InvC grp s b) (hgrp : ∀ gg, grp = some gg → grp' = some gg)
    (hJ : ∀ h, handle P U s.2.next 0 = some h → h ∈ J → grp' = some (p, rank L i)) :
    ∀ z ∈ (leftAt g J (boxHost P I U (.offer p L i) s) b).support, InvC (if z.1.1.isOk then grp' else grp) z.1.2 z.2 := by
  have nextUp : InvC grp (s.1, { s.2 with next := s.2.next + 1 }) b :=
    ⟨hi.made, hi.used, hi.written, fun ℓ r e => ⟨Nat.lt_succ_of_lt (hi.good ℓ r e).1, (hi.good ℓ r e).2⟩⟩
  have keepMade : ∀ (s' : Held P I) (b' : Box P U), (∀ ℓ r, s.2.runs ℓ = some r → s'.2.runs ℓ = some r) →
      (∀ h e, b.made h = some e → b'.made h = some e) → (∀ e ∈ b.known, e ∈ b'.known) →
      ∀ h x dg body q f, b.made h = some ⟨x, dg, body, q, f⟩ →
      (∃ r, s'.2.runs h.1.val = some r ∧ grp' = some (r.p, rank r.L r.i) ∧ (x = .share r.h r.i ∨ ∃ o, r.opened = some o ∧ x = .nonce o.kid r.i)) ∨
        ∃ w, q = PMF.pure w ∧ ⟨x, dg, body - f w⟩ ∈ b'.known := by
    intro s' b' hs hb hk h x dg body q f e
    rcases hi.made h x dg body q f e with ⟨r, hr, gr, lab⟩ | ⟨w, ep, kw⟩
    · exact .inl ⟨r, hs _ r hr, hgrp _ gr, lab⟩
    · exact .inr ⟨w, ep, hk _ kw⟩
  intro z hz
  simp only [boxHost] at hz
  split at hz
  next k hk =>
    split_ifs at hz with c
    · rw [leftAt_bind] at hz
      obtain ⟨y1, hy1, hz⟩ := (PMF.mem_support_bind_iff ..).1 hz
      rw [show leftAt g J (routeOwn P I U (.list L)) b = .pure (g (.inl (.list L)), b) from rfl, PMF.mem_support_pure_iff] at hy1
      subst hy1
      dsimp only at hz
      rw [leftAt_bind] at hz
      obtain ⟨y2, hy2, hz⟩ := (PMF.mem_support_bind_iff ..).1 hz
      cases eh : handle P U s.2.next 0 with
      | none =>
        rw [commitAt, eh] at hy2
        rw [show leftAt g J (pure none : Steps.Boxed P I U _) b = .pure (none, b) from rfl, PMF.mem_support_pure_iff] at hy2
        subst hy2
        rw [show leftAt g J (pure _ : Steps.Boxed P I U _) b = .pure (_, b) from rfl, PMF.mem_support_pure_iff] at hz
        subst hz
        exact nextUp
      | some h0 =>
        have free : h0 ∉ b.used := free_of_used hi.used eh fun r e => by
          have := (hi.good _ r e).1; omega
        rw [commitAt, eh] at hy2
        dsimp only at hy2
        rw [leftAt_call] at hy2
        have hnext : s.2.runs s.2.next = none := by
          cases e : s.2.runs s.2.next with
          | none => rfl
          | some r => have := (hi.good _ r e).1; omega
        have ne_next : ∀ ℓ r, s.2.runs ℓ = some r → ℓ ≠ s.2.next := fun ℓ r e c => by rw [c, hnext] at e; cases e
        have hn0 : h0.1.val = s.2.next := (handle_eq.1 eh).1
        have h00 : h0.2.val = 0 := (handle_eq.1 eh).2
        -- the new state, for any digest of the commitment
        have fin : ∀ (v : Dig × Vec 8 Fq) (b' : Box P U) (z : ((Move.offer p L i : Move P I).Reply × Held P I) × Box P U),
            z ∈ (leftAt g J (pure ((Except.ok v : (Move.offer p L i : Move P I).Reply), s.1, { s.2 with runs := update s.2.runs s.2.next (some
              ⟨p, L, g (.inl (.list L)), i, 0, 0, v.1, none, none, fun _ => none, 0, 0, 0, fun _ => 0, []⟩), next := s.2.next + 1 }) :
                Steps.Boxed P I U ((Move.offer p L i : Move P I).Reply × Held P I)) b').support →
            (∀ h e, b.made h = some e → h ≠ h0 → b'.made h = some e) →
            (∀ e ∈ b.known, e ∈ b'.known) → b'.cells = b.cells → b'.used = h0 :: b.used →
            (∀ x dg body q f, b'.made h0 = some ⟨x, dg, body, q, f⟩ →
              (x = .share (g (.inl (.list L))) i ∧ dg = v.1 ∧ grp' = some (p, rank L i)) ∨ ∃ w, q = PMF.pure w ∧ ⟨x, dg, body - f w⟩ ∈ b'.known) →
            (∀ h e, b'.made h = some e → h = h0 ∨ b.made h = some e) → InvC (if z.1.1.isOk then grp' else grp) z.1.2 z.2 := by
          intro v b' z hz' keep kk cells used new only
          rw [show leftAt g J (pure _ : Steps.Boxed P I U _) b' = .pure (_, b') from rfl, PMF.mem_support_pure_iff] at hz'
          subst hz'
          dsimp only
          show InvC grp' _ _
          have old : ∀ ℓ r, s.2.runs ℓ = some r → update s.2.runs s.2.next (some
              ⟨p, L, g (.inl (.list L)), i, 0, 0, v.1, none, none, fun _ => none, 0, 0, 0, fun _ => 0, []⟩) ℓ = some r :=
            fun ℓ r e => (update_of_ne (ne_next ℓ r e) ..).trans e
          refine ⟨fun h x dg body q f e => ?_, fun h m => ?_, fun x n dg pd c => kk _ (hi.written x n dg pd (cells ▸ c)),
            fun ℓ r e => ?_⟩
          · rcases only h _ e with rfl | e'
            · rcases new x dg body q f e with ⟨rfl, rfl, gg⟩ | w
              · exact .inl ⟨_, by rw [hn0]; exact update_self .., gg, .inl rfl⟩
              · exact .inr w
            · rcases hi.made h x dg body q f e' with ⟨r, hr, gr, lab⟩ | ⟨w, ep, kw⟩
              · exact .inl ⟨r, old _ r hr, hgrp _ gr, lab⟩
              · exact .inr ⟨w, ep, kk _ kw⟩
          · rw [used] at m
            rcases List.mem_cons.1 m with rfl | m
            · exact ⟨_, by rw [hn0]; exact update_self .., by rw [h00]⟩
            · obtain ⟨r, hr, le⟩ := hi.used h m
              exact ⟨r, old _ r hr, le⟩
          · by_cases c' : ℓ = s.2.next
            · subst c'; dsimp only at e; rw [update_self] at e; cases e
              exact ⟨Nat.lt_succ_self _, c.2.1, c.2.2.1, fun o ho => nomatch ho⟩
            · dsimp only at e; rw [update_of_ne c'] at e
              obtain ⟨lt, gd⟩ := hi.good ℓ r e
              exact ⟨Nat.lt_succ_of_lt lt, gd⟩
        simp only [Veiled.lateHost, if_neg free] at hy2
        by_cases cJ : h0 ∈ J
        · rw [if_pos cJ] at hy2
          simp only [fixed_bind, fixed_pure] at hy2
          obtain ⟨v, -, hv⟩ := (PMF.mem_support_bind_iff ..).1 hy2
          rw [PMF.mem_support_pure_iff] at hv
          subst hv
          refine fin v _ z hz (fun h e m ne => ?_) (fun _ m => m) rfl rfl (fun x dg body q f e => ?_) (fun h e m => ?_)
          · dsimp only
            simp only [Function.update, ne, dif_neg, not_false_eq_true]; exact m
          · simp only [Function.update, dif_pos] at e
            cases e
            exact .inl ⟨rfl, rfl, hJ h0 eh cJ⟩
          · by_cases ck : h = h0
            · exact .inl ck
            · simp only [Function.update, ck, dif_neg, not_false_eq_true] at m; exact .inr m
        · rw [if_neg cJ] at hy2
          simp only [fixed_bind, fixed_pure] at hy2
          obtain ⟨w, -, hw⟩ := (PMF.mem_support_bind_iff ..).1 hy2
          obtain ⟨v, -, hv⟩ := (PMF.mem_support_bind_iff ..).1 hw
          rw [PMF.mem_support_pure_iff] at hv
          subst hv
          refine fin (v.1, image s.1.1.2 w + v.2) _ z hz (fun h e m ne => ?_) (fun _ m => List.mem_cons_of_mem _ m) rfl rfl
            (fun x dg body q f e => ?_) (fun h e m => ?_)
          · dsimp only
            simp only [Function.update, ne, dif_neg, not_false_eq_true]; exact m
          · simp only [Function.update, dif_pos] at e
            cases e
            exact .inr ⟨w, rfl, by rw [add_sub_cancel_left]; exact List.mem_cons_self⟩
          · by_cases ck : h = h0
            · exact .inl ck
            · simp only [Function.update, ck, dif_neg, not_false_eq_true] at m; exact .inr m
    · rw [show leftAt g J (pure _ : Steps.Boxed P I U _) b = .pure (_, b) from rfl, PMF.mem_support_pure_iff] at hz
      subst hz
      exact hi
  next =>
    rw [show leftAt g J (pure _ : Steps.Boxed P I U _) b = .pure (_, b) from rfl, PMF.mem_support_pure_iff] at hz
    subst hz
    exact hi

/-- **A Commit keeps the invariants**, if a deferred commitment belongs to a run of the group. -/
theorem invC_commit (g : Table P I) (J : Set (Handle P U)) (ℓ : ℕ) {grp : Option (ℕ × ℕ)} {s : Held P I} {b : Box P U}
    (hi : InvC grp s b) (hJ : ∀ r h, s.2.runs ℓ = some r → handle P U ℓ (r.made + 1) = some h → h ∈ J →
      grp = some (r.p, rank r.L r.i)) :
    ∀ z ∈ (leftAt g J (boxHost P I U (.commit ℓ) s) b).support, InvC grp z.1.2 z.2 := by
  intro z hz
  have same : ∀ (e : (Move.commit ℓ : Move P I).Reply) z,
      z ∈ (leftAt g J (pure (e, s) : Steps.Boxed P I U ((Move.commit ℓ : Move P I).Reply × Held P I)) b).support →
      InvC grp z.1.2 z.2 := fun e z hz => by
    rw [show leftAt g J (pure _ : Steps.Boxed P I U _) b = .pure (_, b) from rfl, PMF.mem_support_pure_iff] at hz
    subst hz; exact hi
  simp only [boxHost] at hz
  split at hz
  next r er =>
    by_cases hc : r.p ∈ s.2.corrupt
    · rw [if_pos hc] at hz; exact same _ z hz
    rw [if_neg hc] at hz
    split at hz
    next o ho =>
      by_cases hm : r.made < P.cap
      · rw [if_pos hm, leftAt_bind] at hz
        obtain ⟨y2, hy2, hz⟩ := (PMF.mem_support_bind_iff ..).1 hz
        cases eh : handle P U ℓ (r.made + 1) with
        | none =>
          rw [commitAt, eh] at hy2
          rw [show leftAt g J (pure none : Steps.Boxed P I U _) b = .pure (none, b) from rfl, PMF.mem_support_pure_iff] at hy2
          subst hy2
          exact same _ z hz
        | some h0 =>
          have free : h0 ∉ b.used := free_of_used hi.used eh fun r' e => by
            rw [er] at e; cases e; omega
          have hn0 : h0.1.val = ℓ := (handle_eq.1 eh).1
          have h00 : h0.2.val = r.made + 1 := (handle_eq.1 eh).2
          rw [commitAt, eh] at hy2
          dsimp only at hy2
          rw [leftAt_call] at hy2
          have fin : ∀ (v : Dig × Pad P.b) (b' : Box P U) (z : ((Move.commit ℓ : Move P I).Reply × Held P I) × Box P U),
              z ∈ (leftAt g J (pure ((Except.ok v : (Move.commit ℓ : Move P I).Reply), s.put ℓ
                { r with nonces := update r.nonces r.made (some ⟨0, 0, v.1, none⟩), made := r.made + 1 }) :
                  Steps.Boxed P I U ((Move.commit ℓ : Move P I).Reply × Held P I)) b').support →
              (∀ h e, b.made h = some e → h ≠ h0 → b'.made h = some e) →
              (∀ e ∈ b.known, e ∈ b'.known) → b'.cells = b.cells → b'.used = h0 :: b.used →
              (∀ x dg body q f, b'.made h0 = some ⟨x, dg, body, q, f⟩ →
                (x = .nonce o.kid r.i ∧ grp = some (r.p, rank r.L r.i)) ∨ ∃ w, q = PMF.pure w ∧ ⟨x, dg, body - f w⟩ ∈ b'.known) →
              (∀ h e, b'.made h = some e → h = h0 ∨ b.made h = some e) → InvC grp z.1.2 z.2 := by
            intro v b' z hz' keep kk cells used new only
            rw [show leftAt g J (pure _ : Steps.Boxed P I U _) b' = .pure (_, b') from rfl, PMF.mem_support_pure_iff] at hz'
            subst hz'
            dsimp only
            have runs' : ∀ m q, s.2.runs m = some q → ∃ q', (s.put ℓ { r with nonces := update r.nonces r.made (some ⟨0, 0, v.1, none⟩), made := r.made + 1 }).2.runs m = some q' ∧
                q'.p = q.p ∧ q'.L = q.L ∧ q'.h = q.h ∧ q'.i = q.i ∧ q'.opened = q.opened ∧ q.made ≤ q'.made ∧ (q.Good P → q'.Good P) := by
              intro m q e
              by_cases c : m = ℓ
              · subst c; rw [er] at e; cases e
                exact ⟨_, update_self .., rfl, rfl, rfl, rfl, rfl, Nat.le_succ _, fun G => G⟩
              · exact ⟨q, (update_of_ne c ..).trans e, rfl, rfl, rfl, rfl, rfl, le_rfl, id⟩
            refine ⟨fun h x dg body q f e => ?_, fun h m => ?_, fun x n dg pd c => kk _ (hi.written x n dg pd (cells ▸ c)),
              fun m q e => ?_⟩
            · rcases only h _ e with rfl | e'
              · rcases new x dg body q f e with ⟨rfl, gg⟩ | w
                · exact .inl ⟨{ r with nonces := update r.nonces r.made (some ⟨0, 0, v.1, none⟩), made := r.made + 1 },
                    by rw [hn0]; exact update_self (β := fun _ => Option (Run I.PK P.b)) .., gg, .inr ⟨o, ho, rfl⟩⟩
                · exact .inr w
              · rcases hi.made h x dg body q f e' with ⟨q', hq, gr, lab⟩ | ⟨w, ep, kw⟩
                · obtain ⟨q'', hq'', ep', eL, eh', ei, eo, -, -⟩ := runs' _ q' hq
                  refine .inl ⟨q'', hq'', by rw [ep', eL, ei]; exact gr, ?_⟩
                  rcases lab with lab | ⟨o', ho', lab⟩
                  · exact .inl (by rw [eh', ei]; exact lab)
                  · exact .inr ⟨o', by rw [eo]; exact ho', by rw [ei]; exact lab⟩
                · exact .inr ⟨w, ep, kk _ kw⟩
            · rw [used] at m
              rcases List.mem_cons.1 m with rfl | m
              · exact ⟨{ r with nonces := update r.nonces r.made (some ⟨0, 0, v.1, none⟩), made := r.made + 1 },
                  by rw [hn0]; exact update_self (β := fun _ => Option (Run I.PK P.b)) .., by rw [h00]⟩
              · obtain ⟨q, hq, le⟩ := hi.used h m
                obtain ⟨q', hq', -, -, -, -, -, mle, -⟩ := runs' _ q hq
                exact ⟨q', hq', le.trans mle⟩
            · by_cases c : m = ℓ
              · subst c
                dsimp only [Held.put] at e
                rw [update_self] at e; cases e
                obtain ⟨lt, gd⟩ := hi.good m r er
                exact ⟨lt, gd⟩
              · dsimp only [Held.put] at e
                rw [update_of_ne c] at e
                exact hi.good m q e
          simp only [Veiled.lateHost, if_neg free] at hy2
          by_cases cJ : h0 ∈ J
          · rw [if_pos cJ] at hy2
            simp only [fixed_bind, fixed_pure] at hy2
            obtain ⟨v, -, hv⟩ := (PMF.mem_support_bind_iff ..).1 hy2
            rw [PMF.mem_support_pure_iff] at hv
            subst hv
            refine fin v _ z hz (fun h e m ne => ?_) (fun _ m => m) rfl rfl (fun x dg body q f e => ?_) (fun h e m => ?_)
            · dsimp only
              simp only [Function.update, ne, dif_neg, not_false_eq_true]; exact m
            · simp only [Function.update, dif_pos] at e
              cases e
              exact .inl ⟨rfl, hJ r h0 er eh cJ⟩
            · by_cases ck : h = h0
              · exact .inl ck
              · simp only [Function.update, ck, dif_neg, not_false_eq_true] at m; exact .inr m
          · rw [if_neg cJ] at hy2
            simp only [fixed_bind, fixed_pure] at hy2
            obtain ⟨w, -, hw⟩ := (PMF.mem_support_bind_iff ..).1 hy2
            obtain ⟨v, -, hv⟩ := (PMF.mem_support_bind_iff ..).1 hw
            rw [PMF.mem_support_pure_iff] at hv
            subst hv
            refine fin (v.1, enc P.b (image s.1.1.2 w) + v.2) _ z hz (fun h e m ne => ?_) (fun _ m => List.mem_cons_of_mem _ m)
              rfl rfl (fun x dg body q f e => ?_) (fun h e m => ?_)
            · dsimp only
              simp only [Function.update, ne, dif_neg, not_false_eq_true]; exact m
            · simp only [Function.update, dif_pos] at e
              cases e
              exact .inr ⟨w, rfl, by rw [add_sub_cancel_left]; exact List.mem_cons_self⟩
            · by_cases ck : h = h0
              · exact .inl ck
              · simp only [Function.update, ck, dif_neg, not_false_eq_true] at m; exact .inr m
      · rw [if_neg hm] at hz; exact same _ z hz
    · exact same _ z hz
  · exact same _ z hz
end Nilas.U.Hands
