import Block.Proof.Second.Programs
/-! # The facts on an honest party's machine -/
noncomputable section
namespace Block.Middle.OnCore
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]
variable {g : Table} {bad : ℕ → Prop} {Q : Caps} {J J' : Joint} {s s' : Said} {i n : ℕ} {m : Machine} {cmd cmd' : ℕ → Command τ → Prop}

/-- The party's public parts of the nonces are those of `i₀`. -/
def Joint.Pubs (bad : ℕ → Prop) (J : Joint) (m : Machine) (sid : ℕ) (t : Task) : Prop :=
  (m.got sid false).pub = (lead bad J.b ⟨sid, t, none, []⟩).pub
/-- A run fits the resources, where `cmd` holds of the command that started it. -/
def RunOk (g : Table) (bad : ℕ → Prop) (J : Joint) (s : Said) (i : ℕ) (m : Machine) (cmd : Command τ → Prop) : Run → Prop
  | .keying sid t L => J.Drawn sid t ∧ t.receivers.isSome ∧ (∀ c, t = .keygen c → cmd (.keygen c (.keygen sid))) ∧
      (∀ old h S c, t = .reshare old h S c → s.started i (.reshare h c (.reshare sid old S false))) ∧
      ∀ y sd x, L = [.go, y, .seed sd, x] → J.Passed g bad ⟨sid, t, none, [.seed sd, x]⟩
  | .joining sid t h listed => ∃ old h₀ S c, t = .reshare old h₀ S c ∧ h = ⟨h₀.key, c⟩ ∧
      cmd (.reshare h₀ c (.reshare sid old S true)) ∧ (listed → i ∈ c.parties ∧ J.Named sid t)
  | .batch sid t old h _ => ∃ S k, t = .batch old h S k ∧ J.Drawn sid t ∧ i ∈ S ∧ J.Pubs bad m sid t
  | .online sid a msg _ L => (sid, a) ∈ m.spent ∧ ∃ old h S k D dw, J.Passed g bad ⟨sid, .batch old h S k, none, [.loaded D dw]⟩ ∧
      s.started i (.sign ⟨h, S, msg, .attempt sid a⟩) ∧
      Path g (.batch old h S k) (J.pub g bad sid (.batch old h S k) a) msg D dw (L ++ [.loaded D dw]) ∧
      ∀ msg' L', J.Sent i sid a msg' L' → msg' = msg ∧ L' <:+ L ++ [.loaded D dw]
  | .gathering .. => True
structure Sound (g : Table) (bad : ℕ → Prop) (J : Joint) (s : Said) (i : ℕ) (m : Machine) (cmd : ℕ → Command τ → Prop) : Prop where
  stored : ∀ o x, m.stored o = some x → s.lined x.hold ∧ J.p.key = some x.hold.key ∧ J.p.Kept o
  loaded : ∀ sid b, m.loaded sid = some b → ∃ S k, b.task = .batch b.old b.hold S k ∧ i ∈ S ∧
    J.Passed g bad ⟨sid, b.task, none, [.loaded b.D b.dw]⟩ ∧ J.Pubs bad m sid b.task
  runs : ∀ n r, m.runs n = some r → RunOk g bad J s i m (cmd n) r
  apart : ∀ n n' sid a msg msg' c c' L L', m.runs n = some (.online sid a msg c L) → m.runs n' = some (.online sid a msg' c' L') → n = n'
  spent : ∀ sid a msg L, J.Sent i sid a msg L → (sid, a) ∈ m.spent

theorem Joint.Grows.keeps {c} (e : J.Grows g bad c J') {sid t} (d : J.Drawn sid t) : J'.Drawn sid t := by
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 d.2
  exact ⟨d.1.imp fun _ => e.named _ _, by rw [e.drawn _ _ hf]; rfl⟩
theorem Joint.Grows.lead {c} (e : J.Grows g bad c J') {sid t} (d : J.Drawn sid t) :
    lead bad J'.b ⟨sid, t, none, []⟩ = lead bad J.b ⟨sid, t, none, []⟩ := by
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 d.2
  simp only [Middle.lead, hf, e.drawn _ _ hf]
theorem RunOk.mono {c r} {k k' : Command τ → Prop} {m' : Machine} (h : RunOk g bad J s i m k r) (e : J.Grows g bad c J') (le : s.Le s')
    (hk : ∀ x, k x → k' x) (sp : m.spent ⊆ m'.spent) (pubs : ∀ sid t, J.Drawn sid t → J.Pubs bad m sid t → J'.Pubs bad m' sid t)
    (st : ∀ sid a msg c L, r = .online sid a msg c L → ∀ msg' L', J'.Sent i sid a msg' L' → J.Sent i sid a msg' L') :
    RunOk g bad J' s' i m' k' r := by
  cases r with
  | keying sid t L =>
    exact ⟨e.keeps h.1, h.2.1, fun c q => hk _ (h.2.2.1 c q), fun o x S c q => le.1 _ _ (h.2.2.2.1 o x S c q),
      fun y sd x q => e.passed _ (h.2.2.2.2 y sd x q)⟩
  | joining sid t x l => obtain ⟨o, h₀, S, c, a, b, d, f⟩ := h; exact ⟨o, h₀, S, c, a, b, hk _ d, fun q => (f q).imp_right (.imp fun _ => e.named _ _)⟩
  | batch sid t o x L => obtain ⟨S, z, a, b, d, f⟩ := h; exact ⟨S, z, a, e.keeps b, d, pubs _ _ b f⟩
  | online sid a msg c L =>
    obtain ⟨x, o, h, S, z, D, dw, p, q, r, u⟩ := h
    exact ⟨sp x, o, h, S, z, D, dw, e.passed _ p, le.1 _ _ q, by unfold Joint.pub at r ⊢; rwa [e.lead p.1.1],
      fun m' L' w => u m' L' (st _ _ _ _ _ rfl _ _ w)⟩
  | gathering => trivial
theorem Joint.Pubs.grows {c sid t} (e : J.Grows g bad c J') (d : J.Drawn sid t) (h : J.Pubs bad m sid t) : J'.Pubs bad m sid t :=
  h.trans (congrArg Fetched.pub (e.lead d).symm)
/-- The facts last while the party sends for no attempt. -/
theorem Sound.mono {c} (h : Sound g bad J s i m cmd) (e : J.Grows g bad c J') (le : s.Le s') (hc : ∀ n x, cmd n x → cmd' n x)
    (st : ∀ sid a msg L, J'.Sent i sid a msg L → J.Sent i sid a msg L) : Sound g bad J' s' i m cmd' := by
  refine ⟨fun o x q => ?_, fun sid b q => ?_, fun n r q => (h.runs n r q).mono e le (hc n) subset_rfl (fun _ _ => Joint.Pubs.grows e)
    fun _ _ _ _ _ _ _ _ => st _ _ _ _, h.apart, fun _ _ _ _ q => h.spent _ _ _ _ (st _ _ _ _ q)⟩
  · obtain ⟨a, b, d⟩ := h.stored o x q; exact ⟨le.2 _ a, e.key _ b, e.kept _ d⟩
  · obtain ⟨S, k, a, b, d, f⟩ := h.loaded sid b q; exact ⟨S, k, a, b, e.passed _ d, f.grows e d.1.1⟩
theorem Sound.same {c} (h : Sound g bad J s i m cmd) (e : J.Grows g bad c J') (st : J'.B.sent = J.B.sent) : Sound g bad J' s i m cmd :=
  h.mono e (.refl s) (fun _ _ => id) fun _ _ _ _ q => by unfold Joint.Sent at q ⊢; rwa [st] at q
/-- A new state of a run that is no attempt. -/
theorem Sound.set (h : Sound g bad J s i m cmd) {r : Option Run} (ok : ∀ x ∈ r, RunOk g bad J s i m (cmd n) x)
    (no : ∀ sid a msg c L, r = some (.online sid a msg c L) → ∀ n' msg' c' L', m.runs n' = some (.online sid a msg' c' L') → n' = n) :
    Sound g bad J s i (m.set n r) cmd := by
  have get {n' x} (q : (m.set n r).runs n' = some x) : (n' = n ∧ r = some x) ∨ (n' ≠ n ∧ m.runs n' = some x) := by
    by_cases e : n' = n
    · subst e; exact .inl ⟨rfl, by simpa only [Machine.set, update_self] using q⟩
    · exact .inr ⟨e, (update_of_ne e ..).symm.trans q⟩
  have mv {k x} (q : RunOk g bad J s i m k x) : RunOk g bad J s i (m.set n r) k x :=
    q.mono (.refl none) (.refl s) (fun _ => id) subset_rfl (fun _ _ _ => id) fun _ _ _ _ _ _ _ _ => id
  refine ⟨h.stored, h.loaded, fun n' x q => ?_, fun a b sid k _ _ _ _ _ _ q q' => ?_, h.spent⟩
  · rcases get q with ⟨e, w⟩ | ⟨-, w⟩; exacts [by rw [e]; exact mv (ok x w), mv (h.runs n' x w)]
  · rcases get q with ⟨e₀, w⟩ | ⟨-, w⟩ <;> rcases get q' with ⟨e, w'⟩ | ⟨-, w'⟩
    exacts [e₀.trans e.symm, e₀.trans (no _ _ _ _ _ w _ _ _ _ w').symm, (no _ _ _ _ _ w' _ _ _ _ w).trans e.symm,
      h.apart _ _ _ _ _ _ _ _ _ _ w w']
/-- A fetched part. -/
theorem Sound.fetched (h : Sound g bad J s i m cmd) {sid t new f} (d : J.Drawn sid t) (pub : f.pub = (lead bad J.b ⟨sid, t, none, []⟩).pub) :
    let m' : Machine := { m with got := update m.got sid (update (m.got sid) new f) }
    Sound g bad J s i m' cmd ∧ (new = false → J.Pubs bad m' sid t) := by
  intro m'
  have now (e : new = false) : J.Pubs bad m' sid t := by subst e; simp only [Joint.Pubs, m', update_self]; exact pub
  have pubs x t' (d' : J.Drawn x t') (q : J.Pubs bad m x t') : J.Pubs bad m' x t' := by
    by_cases e : x = sid
    · subst e; obtain rfl := d.1.unique d'.1
      cases new with
      | false => exact now rfl
      | true => simp only [Joint.Pubs, m', update_self, update_of_ne Bool.false_ne_true]; exact q
    · simp only [Joint.Pubs, m', update_of_ne e]; exact q
  refine ⟨⟨h.stored, fun x b q => ?_, fun n r q => (h.runs n r q).mono (.refl none) (.refl s) (fun _ => id) subset_rfl pubs
    fun _ _ _ _ _ _ _ _ => id, h.apart, h.spent⟩, now⟩
  obtain ⟨S, k, a, b, c, e⟩ := h.loaded x b q; exact ⟨S, k, a, b, c, pubs _ _ c.1.1 e⟩

/-- Enough parties of `h` agreed in one session to move its key to `c`. -/
def Said.Agreed (s : Said) (bad : ℕ → Prop) (h : Holding τ) (c : Committee τ) : Prop := ∃ sid old S, S ⊆ h.com.parties ∧ h.com.T ≤ #S ∧
  ∀ j ∈ S, ¬ bad j → s.started j (.reshare h c (.reshare sid old S false))
/-- The line grows by the holding whose key the step announces. -/
structure Extends (bad : ℕ → Prop) (s s' : Said) (i : ℕ) (cmd : Command τ → Prop) (notes : List (Note τ)) : Prop where
  le : s.Le s'
  born : ∀ k c aux, .key k ∈ notes → cmd (.keygen c aux) → s'.lined ⟨k, c⟩
  moved : ∀ h c aux, .key h.key ∈ notes → cmd (.reshare h c aux) → i ∈ c.parties → s.lined h → s.Agreed bad h c → s'.lined ⟨h.key, c⟩
/-- What holds after a step of party `i` in run `n`. `rel` says whether it notes a release. -/
structure Done (g : Table) (bad : ℕ → Prop) (s : Said) (i n : ℕ) (cmd : ℕ → Command τ → Prop) (rel : Prop)
    (r : (Option (ℕ × LateSeed × (Fin 21 → Fq)) × List (Note τ)) × Machine) (J : Joint) : Prop where
  sound : ∀ s', Extends bad s s' i (cmd n) r.1.2 → Sound g bad J s' i r.2 cmd
  lists : ∀ sid sd l, r.1.1 = some (sid, sd, l) → J.Lists g bad sid sd
  key : ∀ k, .key k ∈ r.1.2 → J.p.key = some k ∧
    ((∃ sid c, cmd n (.keygen c (.keygen sid)) ∧ J.Named sid (.keygen c)) ∨ ∃ h c aux, cmd n (.reshare h c aux))
  release : (∃ y, .release y ∈ r.1.2) ↔ rel
theorem Sound.later (h : Sound g bad J s i m cmd) (le : s.Le s') : Sound g bad J s' i m cmd :=
  h.mono (.refl none) le (fun _ _ => id) fun _ _ _ _ => id
theorem Sound.quiet (h : Sound g bad J s i m cmd) : Safe g bad Q s i (Done g bad s i n cmd False) m.quiet J :=
  ⟨fun _ e => h.later e.le, nofun, nofun, by simp⟩
theorem Sound.given (h : Sound g bad J s i m cmd) {p : Party Prop} {k : Machine.Result}
    (hp : (∃ a, p = act (.release a)) ∨ ∃ a, p = act (.passes a))
    (hk : ∀ J', J'.Inv g bad Q s → Sound g bad J' s i m cmd → J.Grows g bad (some i) J' →
      (∀ a : Place, p = act (.passes a.at) → J'.Named a.sid a.task → J'.Passed g bad a) → Safe g bad Q s i (Done g bad s i n cmd False) k J') :
    Safe g bad Q s i (Done g bad s i n cmd False) (m.given p k) J := by
  rcases hp with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · refine ⟨fun _ _ => .inr trivial, fun r J' q => ?_⟩
    show Safe _ _ _ _ _ _ (if r then k else m.quiet) J'
    split_ifs
    exacts [hk J' q.1 (h.same q.2.1 q.2.2) q.2.1 nofun, (h.same q.2.1 q.2.2).quiet]
  · refine ⟨fun _ _ => .inr trivial, fun r J' q => ?_⟩
    show Safe _ _ _ _ _ _ (if r then k else m.quiet) J'
    split_ifs with c
    exacts [hk J' q.1 (h.same q.2.1 q.2.2.1) q.2.1 fun a' e nm => by cases e; exact q.2.2.2 c rfl nm, (h.same q.2.1 q.2.2.1).quiet]
end Block.Middle.OnCore
