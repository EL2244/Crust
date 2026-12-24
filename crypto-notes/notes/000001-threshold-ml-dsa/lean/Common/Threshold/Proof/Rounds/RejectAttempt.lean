import Common.Threshold.Proof.Rounds.RejectBase
/-! # Signers with rejection: what an attempt shows beside any cheaters -/
noncomputable section
namespace Common.Threshold.Rounds.Reject
open Classical Finset Function Common Common.Threshold.Witness Frost
open scoped ENNReal
variable {F G : Type} [Field F] [Fintype F] [AddCommGroup G] [Module F G] {N : ℕ}
variable {Φ : Setting F G N} {bad : Finset F} {ex : Bool} {g : Hash F G N → F} {K : ℕ} {name} {s : ℕ}
  {M : Model (scheme Φ bad ex)} {l : List (Record (scheme Φ bad ex))} {pub : G × (Fin N → G)}

/-- Each machine holds the key and the share of its public share. -/
def Keys (pub : G × (Fin N → G)) (c : Config (scheme Φ bad ex)) : Prop :=
  c.log.pub = pub ∧ ∀ i, (c.state i).key = pub.1 ∧ (c.state i).share • Φ.b = pub.2 i
theorem Keys.steps {c c' : Config (scheme Φ bad ex)} (h : Keys pub c) {i run x y} (st : Steps g c i run x y c') : Keys pub c' := by
  obtain ⟨n, -, -, a, b⟩ := Steps.act st
  refine ⟨st.pub.trans h.1, fun j => ?_⟩
  by_cases e : j = i
  · subst e; rw [a, (act_keeps ..).1, (act_keeps ..).2.1]; exact h.2 j
  · rw [b j e]; exact h.2 j
theorem Keys.moves {L : Coordinator (scheme Φ bad ex)} {a b} (h : Keys pub a.2) (m : Moves g L s M a b) : Keys pub b.2 := by
  cases m with
  | foreign _ _ st | carry _ _ _ st | replay _ _ _ st => exact h.steps st
  | corrupt | ideal | refused => exact h
variable (K name s l) in
/-- Between rounds: keys are in place, mail and frames are in step with the log, and no run from number `k` on is used. -/
structure Inv (pub : G × (Fin N → G)) (k : ℕ) (z : Place (scheme Φ bad ex)) : Prop where
  keys : Keys pub z.2.2
  settled : Settled (coordinator Φ bad ex K name) s (z.2.1.flatten ++ l.flatMap (·.frames)) z.1 z.2.2
  fresh : ∀ f ∈ z.2.1.flatten ++ l.flatMap (·.frames), f.input.1.unpair.1 = s → f.input.1.unpair.2 < k
/-- The party is not corrupt, and no false reply was heard in its name. -/
def Good (c : Fin N) (z : Place (scheme Φ bad ex)) : Prop :=
  ¬ z.2.2.log.Corrupt c ∧ ∀ f ∈ z.2.1.flatten, f.card = c → f.Kept ∨ f.heard = none
/-- The party missed a round. -/
def Missed (c : Fin N) (z : Place (scheme Φ bad ex)) : Prop := ∃ f ∈ z.2.1.flatten, f.card = c ∧ ¬ f.Kept
local notation "𝕂" => coordinator Φ bad ex K name
variable {t : Task (types F G N)} {z : Place (scheme Φ bad ex)} {ask u' c' said}
theorem Good.before (p : Plays g 𝕂 s M (opened 𝕂 s t l ask z.2.1 z.1, z.2.2) (u', c')) {c}
    (h : Good c (after 𝕂 s t l ask z.2.1 u' said c')) : Good c z :=
  ⟨fun q => h.1 (p.suffix.subset q), fun f hf => h.2 f (by
    simp only [after, List.flatten_cons]; exact List.mem_append_right _ hf)⟩
theorem Missed.after {c} (h : Missed c z) : Missed c (after 𝕂 s t l ask z.2.1 u' said c') := by
  obtain ⟨f, hf, e⟩ := h
  exact ⟨f, by simp only [Rounds.after, List.flatten_cons]; exact List.mem_append_right _ hf, e⟩
/-- A round whose requests all go to the run number `k` keeps the invariant, with `k` used. -/
theorem Inv.round {k k'} (h : Inv K name s l pub k' z) (hk : k' ≤ k + 1) (ha : ∀ c x, ask c = some x → x.1 = Nat.pair s k)
    (p : Plays g 𝕂 s M (opened 𝕂 s t l ask z.2.1 z.1, z.2.2) (u', c')) :
    Inv K name s l pub (k + 1) (after 𝕂 s t l ask z.2.1 u' said c') := by
  refine ⟨Plays.keeps (I := fun a => Keys pub a.2) (fun _ _ a m => a.moves m) p h.keys, h.settled.round p, fun f hf hs => ?_⟩
  simp only [after, List.flatten_cons, List.append_assoc] at hf
  rcases List.mem_append.1 hf with hf | hf
  · have e := due_sub (mem_framesOf.1 hf).2.1
    have : ∃ y, opened 𝕂 s t l ask z.2.1 z.1 f.card = some (f.input, y) := by
      rcases p.mail f.card with q | ⟨x, y, q, q'⟩
      · exact ⟨_, q.symm.trans e⟩
      · exact ⟨_, by rw [← show x = f.input from congrArg Prod.fst (Option.some.inj (q'.symm.trans e))]; exact q⟩
    obtain ⟨y, q⟩ := this
    cases w : sent 𝕂 s t l ask z.2.1 f.card with
    | some x =>
      rw [opened_sent w] at q; cases q
      rw [ha _ _ (sent_some.1 w).1, Nat.unpair_pair]; exact Nat.lt_succ_self k
    | none =>
      rw [opened_none w] at q
      obtain ⟨f', a, -, b⟩ := h.settled.2 _ _ q
      have b : f'.input = f.input := b
      exact lt_of_lt_of_le (by rw [← b]; exact h.fresh f' a (by rw [b]; exact hs)) hk
  · exact lt_of_lt_of_le (h.fresh f hf hs) hk
/-- After a round, a good party that was asked missed it, or the game's answer was heard. -/
theorem heard_good (p : Plays g 𝕂 s M (opened 𝕂 s t l ask z.2.1 z.1, z.2.2) (u', c')) {c x}
    (hs : sent 𝕂 s t l ask z.2.1 c = some x) (h : Good c (after 𝕂 s t l ask z.2.1 u' said c')) :
    (heard 𝕂 s t l ask z.2.1 u' said c = none ∧ Missed c (after 𝕂 s t l ask z.2.1 u' said c')) ∨
      ∃ y, u' c = some (x, some y) ∧ heard 𝕂 s t l ask z.2.1 u' said c = y.map (·.1) := by
  obtain ⟨y, a, b, m⟩ := frame_of_sent (said := said) hs p
  have m' : (⟨c, x, y, said c⟩ : Frame _) ∈ (after 𝕂 s t l ask z.2.1 u' said c').2.1.flatten := by
    simp only [after, List.flatten_cons]; exact List.mem_append_left _ m
  by_cases q : (⟨c, x, y, said c⟩ : Frame _).Kept
  · obtain ⟨y', rfl, e⟩ := Option.map_eq_some_iff.1 q
    exact .inr ⟨y', a, b.trans e.symm⟩
  · exact .inl ⟨b.trans ((h.2 _ m' rfl).resolve_left q), _, m', rfl, q⟩
/-- While the request `x` to party `c` is open, only the step that carries it touches the slot of its run, and the game
refuses it only if the party is corrupt. -/
theorem plays_slot (free : ∀ w i run x, run.unpair.1 = s → M.allows w i run x) {a b} (p : Plays g 𝕂 s M a b) (keys : Keys pub a.2)
    {past} (tidy : Tidy 𝕂 s past a.1 a.2) {c : Fin N} {x : Input (scheme Φ bad ex)} (fits : (𝕂).Fits s t past c x)
    {P : Store F G N → Prop} {Q : Reply F G → Store F G N → Prop}
    (hP : ∀ d d' : Store F G N, P d → d'.slot x.1 = d.slot x.1 → P d') (hQ : ∀ y (d d' : Store F G N), Q y d → d'.slot x.1 = d.slot x.1 → Q y d')
    (step : ∀ d n, P d → d.key = pub.1 → d.share • Φ.b = pub.2 c → Q (act Φ bad ex g c x.1 x.2 n d).1.1 (act Φ bad ex g c x.1 x.2 n d).2)
    (h : a.1 c = some (x, none) ∧ P (a.2.state c)) (hc : ¬ b.2.log.Corrupt c) :
    ∀ y, b.1 c = some (x, some y) → ∃ o, y.map (·.1) = some o ∧ Q o (b.2.state c) := by
  have hl : x.1.unpair.1 = s := fits.2.1
  have := Plays.keeps (I := fun a => Keys pub a.2 ∧ Tidy 𝕂 s past a.1 a.2 ∧ (¬ a.2.log.Corrupt c →
      (a.1 c = some (x, none) ∧ P (a.2.state c)) ∨ ∃ y, a.1 c = some (x, some (some y)) ∧ Q y.1 (a.2.state c)))
    (fun a b i m => ⟨i.1.moves m, i.2.1.moves m, fun hb => ?_⟩) p ⟨keys, tidy, fun _ => .inl h⟩
  · intro y e
    rcases this.2.2 hc with q | ⟨y', q, q'⟩
    · rw [e] at q; cases q.1
    · rw [e] at q; cases q; exact ⟨_, rfl, q'⟩
  · have old := i.2.2 fun q => hb (m.suffix.subset q)
    have same : b.1 c = a.1 c → (b.2.state c).slot x.1 = (a.2.state c).slot x.1 →
        (b.1 c = some (x, none) ∧ P (b.2.state c)) ∨ ∃ y, b.1 c = some (x, some (some y)) ∧ Q y.1 (b.2.state c) := fun e e' =>
      old.imp (fun q => ⟨e.trans q.1, hP _ _ q.2 e'⟩) fun ⟨y, q, q'⟩ => ⟨y, e.trans q, hQ _ _ _ q' e'⟩
    have open' : ∀ {run x'}, a.1 c = some ((run, x'), none) → (run, x') = x ∧ P (a.2.state c) := fun hu => by
      rcases old with r | ⟨y', r, -⟩
      · exact ⟨by have := hu.symm.trans r.1; cases this; rfl, r.2⟩
      · exact absurd (hu.symm.trans r) (by simp)
    cases m with
    | @foreign u e j run x' y e' hn _ st =>
      obtain ⟨n, -, -, a₁, a₂⟩ := Steps.act st
      refine same rfl ?_
      by_cases q : c = j
      · subst q; exact a₁ ▸ (act_keeps ..).2.2.1 _ fun q => hn (q ▸ hl)
      · exact congrArg (·.slot x.1) (a₂ c q)
    | @carry u e j run x' y e' _ hu _ st =>
      obtain ⟨n, -, a₀, a₁, a₂⟩ := Steps.act st
      by_cases q : c = j
      · subst q
        obtain ⟨rfl, r⟩ := open' hu
        refine .inr ⟨y, up_self _ _ _, ?_⟩
        dsimp only; rw [a₁, a₀]
        exact step _ n r (i.1.2 c).1 (i.1.2 c).2
      · exact same (up_ne _ _ q) (congrArg (·.slot x.1) (a₂ c q))
    | @refused u e j run x' hl' hu no =>
      by_cases q : c = j
      · subst q
        obtain ⟨rfl, -⟩ := open' hu
        refine absurd ⟨hb, free _ _ _ _ hl', fun w y hs => ?_⟩ no
        obtain ⟨y', rfl⟩ := Sum.isLeft_iff.1 w
        rcases i.2.1.started c run y hl' hs with ⟨f, hf, e₁, e₂⟩ | ⟨_, e₁⟩
        · have := (fits.2.2 y' rfl).2 f hf e₁ (by rw [e₂])
          rw [e₂] at this; cases this
        · exact absurd (hu.symm.trans e₁) (by simp)
      · exact same (up_ne _ _ q) rfl
    | replay no => exact absurd trivial no
    | corrupt => exact same rfl rfl
    | ideal => exact same rfl rfl

theorem act_second {i : Fin N} {run} {y : (Fin N → G × G) × (Fin N → F)} {n} {st : Store F G N} {r d u}
    (q : st.slot run = some (r, d, u)) (tok : y.1 i = Φ.token d) : (act Φ bad ex g i run (.inr y) n st).1.1 =
      if (if ex then u + y.2 i else n.2) ∈ bad then .reject (if ex then some u else none) else
        .share (d.1 + (chal g { r with aux := y.1 }).1 i * d.2 +
          Φ.weight { r with aux := y.1 } i * (chal g { r with aux := y.1 }).2.2 * st.share) := by
  simp only [act, q]
  rw [if_neg (not_not.2 tok)]
  split_ifs <;> rfl
/-- A verdict whose findings each name one signer, who is not good or missed a round, and which holds a valid signature
if it has no finding. -/
def Fine (g : Hash F G N → F) (pub : G × (Fin N → G)) (r : Request (types F G N)) (v : Verdict (types F G N))
    (z : Place (scheme Φ bad ex)) : Prop := v.key = none ∧
  (∀ f ∈ v.found, ∃ c ∈ r.signers, f.who = {c} ∧ (Good c z → f.silence ∧ Missed c z)) ∧
  (v.found = [] → ∃ σ ∈ v.sig, σ.2 • Φ.b = σ.1 + g (.inr (σ.1, pub.1, r.msg)) • pub.1)
omit [Field F] [Fintype F] [AddCommGroup G] [Module F G] in
theorem mem_silent {P : Finset (Fin N)} {f} : f ∈ (silent P : List (Finding (types F G N))) ↔ ∃ c ∈ P, f = ⟨{c}, true⟩ := by
  simp [silent, eq_comm]
omit [Field F] [Fintype F] [AddCommGroup G] [Module F G] in
theorem mem_guilty {P : Finset (Fin N)} {f} : f ∈ (guilty P : List (Finding (types F G N))) ↔ ∃ c ∈ P, f = ⟨{c}, false⟩ := by
  simp [guilty, eq_comm]
omit [Field F] [Fintype F] [AddCommGroup G] [Module F G] in
theorem silent_nil {P : Finset (Fin N)} : (silent P : List (Finding (types F G N))) = [] ↔ P = ∅ := by simp [silent]
omit [Field F] [Fintype F] [AddCommGroup G] [Module F G] in
theorem guilty_nil {P : Finset (Fin N)} : (guilty P : List (Finding (types F G N))) = [] ↔ P = ∅ := by simp [guilty]
variable {P : Finset (Fin N)} {r : Request (types F G N)} {k : ℕ}
theorem sent_second {y} {c} (hc : c ∈ r.signers) (hP : r.signers ⊆ P) {rs} :
    sent 𝕂 s (.sign r.share P r.msg) l (fun c : Fin N => if c ∈ r.signers then some (Nat.pair s k, .inr y) else none) rs c =
      some (Nat.pair s k, .inr y) :=
  sent_some.2 ⟨if_pos hc, by simpa [Task.parties, Task.old, Task.new] using hP hc, by simp, nofun⟩
theorem sent_first (hr : r.share = Φ.holding pub.1) (h : Inv K name s l pub k z) {c} (hc : c ∈ r.signers) (hP : r.signers ⊆ P) :
    sent 𝕂 s (.sign r.share P r.msg) l (fun c : Fin N => if c ∈ r.signers then some (Nat.pair s k, .inl (.sign r)) else none) z.2.1 c =
      some (Nat.pair s k, .inl (.sign r)) := by
  refine sent_some.2 ⟨if_pos hc, by simpa [Task.parties, Task.old, Task.new] using hP hc, by simp, fun y e => ?_⟩
  cases e
  refine ⟨⟨rfl, rfl, hr ▸ subset_univ _⟩, fun f hf _ q => absurd (h.fresh f hf (by simp [q])) (by simp [q])⟩
/-- **One attempt.** -/
theorem attempt_leads (free : ∀ w i run x, run.unpair.1 = s → M.allows w i run x) (hp : Dealt Φ pub) (hr : r.share = Φ.holding pub.1) (hP : r.signers ⊆ P) (hT : Φ.T ≤ #r.signers)
    (h : Inv K name s l pub k z) : Leads g 𝕂 s M (.sign r.share P r.msg) l (attempt Φ bad ex pub r (Nat.pair s k)) z fun x z =>
      Inv K name s l pub (k + 1) z ∧ match x with
        | .inl v => Fine g pub r v z
        | .inr out => out ≠ ∅ ∧ out ⊆ r.signers := by
  unfold attempt round
  intro u₁ c₁ said₁ p₁
  have I₁ := h.round (said := said₁) (Nat.le_succ k) (by intro c x e; split_ifs at e; cases e; rfl) p₁
  generalize hz₁ : after _ s _ l _ z.2.1 u₁ said₁ c₁ = z₁ at I₁ ⊢
  generalize ho : heard _ s _ l _ z.2.1 u₁ said₁ = o
  have first : ∀ c ∈ r.signers, Good c z₁ → (o c = none ∧ Missed c z₁) ∨
      ∃ d u, o c = some (.token (Φ.token d) (u • Φ.b)) ∧ (z₁.2.2.state c).slot (Nat.pair s k) = some (r, d, u) := by
    intro c hc gd
    subst hz₁ ho
    refine (heard_good p₁ (sent_first hr h hc hP) gd).imp_right fun ⟨y, a, b⟩ => ?_
    obtain ⟨_, w, d, u, e, e'⟩ := plays_slot free (P := fun _ => True) (Q := fun y st => ∃ d u, y = .token (Φ.token d) (u • Φ.b) ∧
      st.slot (Nat.pair s k) = some (r, d, u)) p₁ h.keys h.settled.opened (sent_some.1 (sent_first hr h hc hP)).2 (fun _ _ _ _ => trivial)
      (fun y d d' ⟨a, b, e, e'⟩ q => ⟨a, b, e, q.trans e'⟩) (fun d n _ e _ => ⟨n.1, n.2, by simp [act, e, hr, hc]⟩)
      ⟨opened_sent (sent_first hr h hc hP), trivial⟩ gd.1 y a
    exact ⟨d, u, e ▸ b.trans w, e'⟩
  dsimp only [Pg.ret_bind]
  show Leads g _ s M _ l (if _ then _ else _) z₁ _
  split_ifs with miss
  · refine ⟨I₁, rfl, fun f hf => ?_, fun e => ?_⟩
    · obtain ⟨c, hc, rfl⟩ := mem_silent.1 hf
      obtain ⟨a, b⟩ := mem_filter.1 hc
      refine ⟨c, a, rfl, fun gd => ⟨rfl, ((first c a gd).resolve_right fun ⟨d, u, e, _⟩ => ?_).2⟩⟩
      rw [e] at b; cases b
    · obtain ⟨c, a, b⟩ := miss
      have : (⟨{c}, true⟩ : Finding (types F G N)) ∈ silent {c ∈ r.signers | tokenOf (o c) = none} :=
        mem_silent.2 ⟨c, mem_filter.2 ⟨a, b⟩, rfl⟩
      rw [show silent _ = [] from e] at this; cases this
  intro v _ u₂ c₂ said₂ p₂
  have I₂ := I₁.round (said := said₂) le_rfl (by intro c x e; split_ifs at e; cases e; rfl) p₂
  set D : Fin N → (G × G) × G := fun c => (tokenOf (o c)).getD 0 with hD
  set r' : Request (types F G N) := { r with aux := fun c => (D c).1 } with hr'
  have second : ∀ c ∈ r.signers, ∀ z₂ o', z₂ = after 𝕂 s (.sign r.share P r.msg) l (fun c : Fin N => if c ∈ r.signers then
      some (Nat.pair s k, .inr (r'.aux, v)) else none) z₁.2.1 u₂ said₂ c₂ → o' = heard 𝕂 s (.sign r.share P r.msg) l
      (fun c : Fin N => if c ∈ r.signers then some (Nat.pair s k, .inr (r'.aux, v)) else none) z₁.2.1 u₂ said₂ → Good c z₂ →
      (o' c = none ∧ Missed c z₂) ∨ Excused Φ bad ex (D c).2 (v c) (o' c) ∨
        ∃ x, o' c = some (.share x) ∧ Φ.Passes r' (chal g r') c (pub.2 c) x := by
    rintro c hc _ _ rfl rfl gd
    refine (heard_good p₂ (sent_second hc hP) gd).imp_right fun ⟨y, a, b⟩ => ?_
    obtain ⟨d, u, e, e'⟩ := (first c hc (gd.before p₂)).resolve_left fun q => miss ⟨c, hc, by rw [q.1]; rfl⟩
    have eD : D c = (Φ.token d, u • Φ.b) := by simp [hD, e, tokenOf]
    refine (plays_slot free (P := fun st => st.slot (Nat.pair s k) = some (r, d, u)) (Q := fun y _ =>
      Excused Φ bad ex (D c).2 (v c) (some y) ∨ ∃ x, some y = some (.share x) ∧ Φ.Passes r' (chal g r') c (pub.2 c) x)
      p₂ I₁.keys I₁.settled.opened (sent_some.1 (sent_second hc hP)).2 (fun _ _ a b => b.trans a) (fun _ _ _ a _ => a)
      (fun st n q _ sh => ?_) ⟨opened_sent (sent_second hc hP), e'⟩ gd.1 y a).elim fun _ w => by rw [b.trans w.1]; exact w.2
    have tok : r'.aux c = Φ.token d := by simp [hr', eD]
    rw [act_second q tok]
    by_cases h₁ : (if ex then u + v c else n.2) ∈ bad
    · rw [if_pos h₁]
      exact .inl fun q => by subst q; exact ⟨u, rfl, by rw [eD], h₁⟩
    · rw [if_neg h₁]; exact .inr ⟨_, rfl, passes_honest r' _ c tok sh⟩
  have second := fun c hc => second c hc _ _ rfl rfl
  generalize after _ s _ l _ z₁.2.1 u₂ said₂ c₂ = z₂ at I₂ second ⊢
  generalize heard _ s _ l _ z₁.2.1 u₂ said₂ = o' at second ⊢
  refine (leads_bind _ _ _ _).2 ((leads_bind _ _ _ _).2 (leads_oracles _ _ _ fun x hx => ?_))
  obtain rfl := chal_eq g _ x hx
  refine ⟨I₂, ?_⟩
  unfold outcome
  dsimp only
  split_ifs with w e
  · refine ⟨rfl, fun f hf => ?_, fun e => ?_⟩
    · rcases List.mem_append.1 hf with hf | hf
      · obtain ⟨c, hc, rfl⟩ := mem_silent.1 hf
        simp only [mem_filter, mem_sdiff] at hc
        refine ⟨c, hc.1.1.1, rfl, fun gd => ⟨rfl, ?_⟩⟩
        rcases second c hc.1.1.1 gd with q | q | q
        exacts [q.2, absurd ⟨hc.1.1.1, q⟩ hc.1.1.2, absurd q hc.1.2]
      · obtain ⟨c, hc, rfl⟩ := mem_guilty.1 hf
        simp only [mem_filter, mem_sdiff] at hc
        refine ⟨c, hc.1.1.1, rfl, fun gd => ?_⟩
        rcases second c hc.1.1.1 gd with q | q | q
        exacts [absurd q.1 hc.2, absurd ⟨hc.1.1.1, q⟩ hc.1.1.2, absurd q hc.1.2]
    · obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.2 w
      obtain ⟨e₁, e₂⟩ := List.append_eq_nil_iff.1 e
      by_cases q : o' c = none
      · exact absurd q (Finset.filter_eq_empty_iff.1 (silent_nil.1 e₁) hc)
      · exact absurd q (Finset.filter_eq_empty_iff.1 (guilty_nil.1 e₂) hc)
  · refine ⟨rfl, nofun, fun _ => ⟨_, rfl, sum_valid hp r' hT (by rw [hr', hr]; rfl) _ fun c hc => ?_⟩⟩
    rw [e, not_not, Finset.sdiff_empty, Finset.filter_eq_empty_iff] at w
    obtain ⟨x, a, b⟩ := not_not.1 (w hc)
    rw [a]; exact b
  · exact ⟨e, filter_subset _ _⟩
end Common.Threshold.Rounds.Reject
