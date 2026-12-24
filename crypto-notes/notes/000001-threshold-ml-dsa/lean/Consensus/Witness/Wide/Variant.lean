import Consensus.Proof.Wide.Path
import Consensus.Witness.Script
/-! # The wider rules with switches, and tests that the kernel can run

A copy of the rules of the wider game in which each new test can be switched off. At the setting `whole` the copy equals
the original, and the claim holds (`core_whole`). -/
noncomputable section
namespace Consensus.Witness.Wide
open Common Finset Consensus.Wide Consensus.Frame

/-- Each field keeps a test (true) or drops it. -/
structure Off where
  /-- A nullification covers views of its own span alone. -/
  span : Bool := true
  /-- Only the leader votes early at the start of a span. -/
  leader : Bool := true
  /-- Under deferred tests a voter compares the context of the block. -/
  context : Bool := true
  /-- No nullify vote below a finalize vote, and no finalize vote above a nullify vote, in one span. -/
  (order gate : Bool := true)
  /-- Certification needs a firm parent inside a span, and after the leader's own early vote. -/
  (inside early : Bool := true)
  /-- Under deferred tests certification tests the block, and takes it for a repeat only with cause. -/
  (test cause : Bool := true)
def whole : Off := {}

variable (v : Off) (M : Mode) (G : Setting) (L : WLog) (T : Term) (i j : ℕ) (g : Grounds)
open Classical in
def RuleV : Subject → Prop
  | .notarize p =>
    let y := (digest (S G) g.parent).1
    p.payload = (digest (S G) g.block).1 ∧ epochOf G.length g.block.height = p.epoch ∧ p.parent < p.view ∧
    (∀ w : U64, p.parent < w → w < p.view → ∃ w' : U64, (bif v.span then M.start T p.epoch w ≤ w' else True) ∧ w' ≤ w ∧
      Seen g (.nullify p.epoch w')) ∧
    (M.start T p.epoch p.view ≠ p.view → (p.parent : ℕ) + 1 = p.view) ∧
    (if p.parent = 0 then Origin G L.calls T p.epoch g.parent else ∃ u,
      let r := ⟨p.epoch, p.parent, u, y⟩
      Firm L T i j g r ∨ Hoped L T i j g r ∧ (p.parent : ℕ) + 1 = p.view ∧
        (M.start T p.epoch p.view ≠ p.view ∨ bif v.leader then M.leader T p.epoch p.view = j else True)) ∧
    ((if M.deferred T p.epoch then bif v.context then Embeds L g.block ⟨p.epoch, p.view, p.parent, y⟩ else True
      else Link G g.parent g.block) ∨ g.block = g.parent ∧ IsLast G.length g.block.height)
  | .nullify e w => bif v.order then
      ∀ p, Cast L T i j (.finalize p) → p.epoch = e → M.start T p.epoch p.view ≤ w → p.view ≤ w else True
  | .finalize p => Certified L T i j p ∧ bif v.gate then
    ∀ w : U64, M.start T p.epoch p.view ≤ w → w < p.view → Cast L T i j (.nullify p.epoch w) →
      ∃ r, Seen g (.finalize r) ∧ r.epoch = p.epoch ∧ w ≤ r.view ∧ r.view < p.view else True
  | .attest k d => Consensus.Rule G L.calls T g (.attest k d)
def CertRuleV (p : Proposal) : Prop :=
  Seen g (.notarize p) ∧
  ((bif v.inside then M.start T p.epoch p.view ≠ p.view else False) ∨ (bif v.early then M.leader T p.epoch p.view = j else False) ∧
      (p.parent : ℕ) + 1 = p.view ∧ (∃ r, Cast L T i j (.notarize r) ∧ r.epoch = p.epoch ∧ r.view = p.view) →
    p.parent = 0 ∨ ∃ r, Firm L T i j g r ∧ r.epoch = p.epoch ∧ (r.view : ℕ) + 1 = p.view) ∧
  (M.deferred T p.epoch → p.payload = (digest (S G) g.block).1 ∧ bif v.test then
    ((∃ c, Embeds L g.block c ∧ c.payload = (digest (S G) g.parent).1 ∧ Link G g.parent g.block) ∨
      IsLast G.length g.block.height ∧ bif v.cause then ((∃ c, Embeds L g.block c ∧ c.view < p.view) ∨
        ∃ r, (Firm L T i j g r ∨ Hoped L T i j g r) ∧ r.epoch = p.epoch ∧ r.view < p.view ∧ r.payload = p.payload)
      else True) else True)
def AllowedV : WCall → Prop
  | .base (.vote i T j s g) => Live L.calls i ∧ T.Fits (S G) ∧ Holds L.calls T j i ∧
      (∀ l ∈ g.lists, Passes (S G) T l.1 l.2 ∧ quorum T.size ≤ l.2.length) ∧ RuleV v M G L T i j g s
  | .base c => Consensus.Allowed G L.calls c
  | .certify i T j p g => T.Fits (S G) ∧ Holds L.calls T j i ∧
      (∀ l ∈ g.lists, Passes (S G) T l.1 l.2 ∧ quorum T.size ≤ l.2.length) ∧ CertRuleV v M G L T i j g p
  | .read x c rest => x.body = G.hash (M.embed c rest).1 (M.embed c rest).2
/-- A run under the switches, with no forgery and no collision. -/
structure RunV (W : WLog) : Prop where
  fits : M.Fits
  len : 2 ≤ G.length
  sound : ∀ c r e, (c, r) :: e <:+ W → AllowedV v M G e c
  clean : ∀ c r e, (c, r) :: e <:+ W → ∀ k ∈ c.shows G, CleanAt G W.calls (WLog.calls e) k
  apart : ∀ x ∈ inputs M W, ∀ y ∈ inputs M W, G.hash x.1 x.2 = G.hash y.1 y.2 → x = y
def CoreV : Prop := ∀ M G W, RunV v M G W → ¬ Forked G W.calls ∧ ¬ Framed W.calls

theorem allowed_whole (c : WCall) : AllowedV whole M G L c = Wide.Allowed M G L c := by
  cases c with
  | base c =>
    cases c with
    | vote i T j s g => cases s <;> rfl
    | _ => rfl
  | _ => rfl
theorem RunV.run {M G W} (h : RunV whole M G W) : Run M G W :=
  ⟨h.fits, h.len, fun c r e s => allowed_whole M G e c ▸ h.sound c r e s, h.clean, h.apart⟩
theorem core_whole : CoreV whole := fun _ _ _ h => h.run.safe

/-! ## A toy suite in which the digest of a header differs from its body -/

def toy₂ : Suite := { toy with
  hash label x := if label.length = 20 then ⟨(toy.hash label x).1.modifyHead (· + 1), by simp [(toy.hash label x).2]⟩
    else toy.hash label x }
def chain₂ (n : ℕ) : Setting := { toy₂ with length := n, valid := fun _ _ => true }
/-- The context is the label of the hash, and the body itself its data. -/
def mode (span lead : ℕ) (deferred : Bool) : Mode :=
  ⟨fun _ _ => span, fun _ _ _ => lead, fun _ _ => deferred, fun c rest => ((Subject.notarize c).body, rest)⟩
theorem mode_fits (span lead deferred) : (mode span lead deferred).Fits := fun c c' _ _ e => by
  cases Subject.body_inj (s := .notarize c) (s' := .notarize c') (congrArg Prod.fst e); rfl

/-! ## Tests -/

deriving instance DecidableEq for WCall
instance (y x : Header) : Decidable (Link G y x) :=
  decidable_of_iff (Follows (S G) G.length y x ∧ G.valid y x ∧ x.domain = if y.IsTurn then digest (S G) y else y.domain)
    (by unfold Link; congr!)
instance (S : Suite) (s : Subject) (sig : Bytes) : Decidable (Signs S T j s sig) := by unfold Signs; infer_instance
instance (S : Suite) (s : Subject) (c : Cert) : Decidable (Passes S T s c) := by unfold Passes; infer_instance
instance (log : Log) (e : ℕ) (y : Header) : Decidable (Origin G log T e y) := by unfold Origin; infer_instance
instance (log : Log) (h : Header) (why : Reason) : Decidable (why.Enough G log T h) := by
  cases why <;> unfold Reason.Enough <;> infer_instance
instance (s : Subject) : Decidable (Seen g s) := by unfold Seen; infer_instance
theorem mem_votes (s : Subject) : s ∈ votesB L.calls T j i ↔ Cast L T i j s := by
  simp only [votesB, List.mem_filterMap, Cast, Did]
  constructor
  · rintro ⟨⟨c, r⟩, m, e⟩
    cases c <;> simp at e
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := e
    exact ⟨_, _, m⟩
  · rintro ⟨g, r, m⟩; exact ⟨_, m, by simp⟩
instance (s : Subject) : Decidable (Cast L T i j s) := decidable_of_iff _ (mem_votes L T i j s)
instance (p : Proposal) : Decidable (Certified L T i j p) :=
  decidable_of_iff (L.any (fun | (.certify i' T' j' p' _, _) => i' == i && j' == j && p' == p && T' == T | _ => false)) (by
    simp only [List.any_eq_true, Certified]
    constructor
    · rintro ⟨⟨c, r⟩, m, e⟩
      cases c <;> simp at e
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := e
      exact ⟨_, _, m⟩
    · rintro ⟨g, r, m⟩; exact ⟨_, m, by simp⟩)
instance (x : Header) (c : Proposal) : Decidable (Embeds L x c) :=
  decidable_of_iff (L.any (fun | (.read x' c' _, _) => c' == c && x' == x | _ => false)) (by
    simp only [List.any_eq_true, Embeds]
    constructor
    · rintro ⟨⟨c, r⟩, m, e⟩
      cases c <;> simp at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨_, _, m⟩
    · rintro ⟨g, r, m⟩; exact ⟨_, m, by simp⟩)
instance (p : Proposal) : Decidable (Firm L T i j g p) := by unfold Firm; infer_instance
instance (p : Proposal) : Decidable (Hoped L T i j g p) := by unfold Hoped; infer_instance

variable (ps : List Proposal)
/-- The views below 10, and the proposals and contexts in ps, are all that the runs below need. -/
def views : List U64 := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
def SomeView (P : U64 → Prop) : Prop := ∃ w ∈ views, P w
instance (P : U64 → Prop) [DecidablePred P] : Decidable (SomeView P) := List.decidableBEx P views
def ruleB : Subject → Bool
  | .notarize p =>
    let y := (digest (S G) g.parent).1
    decide (p.payload = (digest (S G) g.block).1 ∧ epochOf G.length g.block.height = p.epoch ∧ p.parent < p.view ∧
    (∀ w : U64, p.parent < w → w < p.view → SomeView fun w' => (bif v.span then M.start T p.epoch w ≤ (w' : ℕ) else True) ∧ w' ≤ w ∧
      Seen g (.nullify p.epoch w')) ∧
    (M.start T p.epoch p.view ≠ p.view → (p.parent : ℕ) + 1 = p.view) ∧
    (if p.parent = 0 then Origin G L.calls T p.epoch g.parent else SomeView fun u =>
      Firm L T i j g ⟨p.epoch, p.parent, u, y⟩ ∨ Hoped L T i j g ⟨p.epoch, p.parent, u, y⟩ ∧ (p.parent : ℕ) + 1 = p.view ∧
        (M.start T p.epoch p.view ≠ p.view ∨ bif v.leader then M.leader T p.epoch p.view = j else True)) ∧
    ((if M.deferred T p.epoch then bif v.context then Embeds L g.block ⟨p.epoch, p.view, p.parent, y⟩ else True
      else Link G g.parent g.block) ∨ g.block = g.parent ∧ IsLast G.length g.block.height))
  | .nullify e w => !v.order || (votesB L.calls T j i).all fun
    | .finalize p => decide (p.epoch = e → M.start T p.epoch p.view ≤ w → p.view ≤ w)
    | _ => true
  | .finalize p => decide (Certified L T i j p) && (!v.gate || (votesB L.calls T j i).all fun
    | .nullify e w => decide (e = p.epoch → M.start T p.epoch p.view ≤ w → w < p.view →
      ∃ r ∈ ps, Seen g (.finalize r) ∧ r.epoch = p.epoch ∧ w ≤ r.view ∧ r.view < p.view)
    | _ => true)
  | .attest .. => false
theorem rule {v M G L T i j g ps s} (h : ruleB v M G L T i j g ps s = true) : RuleV v M G L T i j g s := by
  cases s with
  | notarize p =>
    obtain ⟨a, b, c, d, e, f, k⟩ := of_decide_eq_true h
    refine ⟨a, b, c, fun w x y => let ⟨w', _, z⟩ := d w x y; ⟨w', z⟩, e, ?_, k⟩
    split_ifs at f ⊢
    · exact f
    · exact let ⟨u, _, z⟩ := f; ⟨u, z⟩
  | nullify e w =>
    simp only [ruleB, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true] at h
    unfold RuleV
    cases ho : v.order
    · trivial
    · exact fun p hp => of_decide_eq_true ((h.resolve_left (by simp [ho])) _ ((mem_votes ..).2 hp))
  | finalize p =>
    simp only [ruleB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true] at h
    refine ⟨of_decide_eq_true h.1, ?_⟩
    cases ho : v.gate
    · trivial
    · exact fun w a b c =>
        let ⟨r, _, z⟩ := of_decide_eq_true ((h.2.resolve_left (by simp [ho])) _ ((mem_votes ..).2 c)) rfl a b; ⟨r, z⟩
  | attest => cases h
def certB (p : Proposal) : Bool := decide (Seen g (.notarize p) ∧
  ((bif v.inside then M.start T p.epoch p.view ≠ p.view else False) ∨ (bif v.early then M.leader T p.epoch p.view = j else False) ∧
      (p.parent : ℕ) + 1 = p.view →
    p.parent = 0 ∨ ∃ r ∈ ps, Firm L T i j g r ∧ r.epoch = p.epoch ∧ (r.view : ℕ) + 1 = p.view) ∧
  (M.deferred T p.epoch → p.payload = (digest (S G) g.block).1 ∧ bif v.test then
    ((∃ c ∈ ps, Embeds L g.block c ∧ c.payload = (digest (S G) g.parent).1 ∧ Link G g.parent g.block) ∨
      IsLast G.length g.block.height ∧ bif v.cause then ∃ c ∈ ps, Embeds L g.block c ∧ c.view < p.view else True)
      else True))
theorem cert_rule {v M G L T i j g ps p} (h : certB v M G L T i j g ps p = true) : CertRuleV v M G L T i j g p := by
  obtain ⟨a, b, c⟩ := of_decide_eq_true h
  refine ⟨a, fun x => (b (x.imp_right fun x => ⟨x.1, x.2.1⟩)).imp_right fun ⟨r, _, z⟩ => ⟨r, z⟩, fun d => ⟨(c d).1, ?_⟩⟩
  have := (c d).2
  cases ht : v.test <;> simp only [ht, cond_true, cond_false] at this ⊢
  refine this.imp (fun ⟨r, _, z⟩ => ⟨r, z⟩) fun ⟨x, y⟩ => ⟨x, ?_⟩
  cases hc : v.cause <;> simp only [hc, cond_true, cond_false] at y ⊢
  exact .inl (let ⟨r, _, z⟩ := y; ⟨r, z⟩)
def allowedW : WCall → Bool
  | .base .draw => true
  | .base (.launch g) => decide (g.height = 0) && !launchedB L.calls
  | .base (.vote i T j s g) => decide (Live L.calls i ∧ T.Fits (S G) ∧ Holds L.calls T j i ∧
      ∀ l ∈ g.lists, Passes (S G) T l.1 l.2 ∧ quorum T.size ≤ l.2.length) && ruleB v M G L T i j g ps s
  | .base (.corrupt i) => decide (Live L.calls i)
  | .base (.accept T h why) => decide (T.Fits (S G) ∧ (Did L.calls (.launch T.turn) ∨ ∃ T', Accepted L.calls T' T.turn) ∧
      (∀ l ∈ why.lists G h, Passes (S G) T l.1 l.2) ∧ why.Enough G L.calls T h)
  | .base (.fetch x y) => decide (x.parent = digest (S G) y ∧ x.height ≠ 0)
  | .base _ => false
  | .certify i T j p g => decide (T.Fits (S G) ∧ Holds L.calls T j i ∧
      ∀ l ∈ g.lists, Passes (S G) T l.1 l.2 ∧ quorum T.size ≤ l.2.length) && certB v M G L T i j g ps p
  | .read x c rest => decide (x.body = G.hash (M.embed c rest).1 (M.embed c rest).2)
theorem allowed {v M G L ps c} (h : allowedW v M G L ps c = true) : AllowedV v M G L c := by
  cases c with
  | base c =>
    cases c with
    | draw => trivial
    | launch g =>
      simp only [allowedW, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
      exact ⟨h.1, (launchedB_iff _).1 h.2⟩
    | vote i T j s g =>
      obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 h
      obtain ⟨a1, a2, a3, a4⟩ := of_decide_eq_true a
      exact ⟨a1, a2, a3, a4, rule b⟩
    | corrupt => simp only [allowedW] at h; have := of_decide_eq_true h; exact this
    | accept => simp only [allowedW] at h; have := of_decide_eq_true h; exact this
    | fetch => simp only [allowedW] at h; have := of_decide_eq_true h; exact this
    | _ => cases h
  | certify i T j p g =>
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨a1, a2, a3⟩ := of_decide_eq_true a
    exact ⟨a1, a2, a3, cert_rule b⟩
  | read => simp only [allowedW] at h; have := of_decide_eq_true h; exact this

def eachW (test : WLog → WCall → Bool) : WLog → Bool
  | [] => true
  | x :: early => test early x.1 && eachW test early
theorem eachW_at {test : WLog → WCall → Bool} : ∀ {W}, eachW test W = true → ∀ c r early, (c, r) :: early <:+ W →
    test early c = true
  | [], _, _, _, _, s => by simp at s
  | x :: rest, h, c, r, early, s => by
    simp only [eachW, Bool.and_eq_true] at h
    rcases List.suffix_cons_iff.1 s with e | s
    · cases e; exact h.1
    · exact eachW_at h.2 c r early s
/-- A call of the first game that shows the same signatures. -/
def twin : WCall → Call
  | .base c => c
  | .certify i T j p g => .vote i T j (.finalize p) g
  | .read .. => .draw
theorem cleanAt {G : Setting} {W t : Log} {c : Call} (h : cleanB real G t (keys W) c = true) {k} (hk : k ∈ c.shows G) :
    CleanAt G W t k := by
  rintro pk m sig rfl _ i hi hc
  rw [← shows_real, shows_eq, List.mem_map] at hk
  obtain ⟨x, hx, e⟩ := hk
  cases e
  simp only [cleanB, List.all_eq_true, List.mem_range] at h
  have := h x hx i (List.getElem?_eq_some_iff.1 hi).1
  simp only [hi, bne_self_eq_false, hc, decide_false, Bool.false_or, askedB, List.any_eq_true] at this
  obtain ⟨⟨c', r'⟩, m', e⟩ := this
  cases c' <;> simp [real] at e
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, e⟩ := e
  exact .inl ⟨_, _, _, _, by simp [messageV, real, message, Term.domain, e], _, m'⟩
/-- The inputs us, and those of the blocks that were read. -/
def known (us : List (Bytes × Bytes)) (W : WLog) : List (Bytes × Bytes) :=
  us ++ W.flatMap fun | (.read x c rest, _) => (WCall.read x c rest).inputs M | _ => []
/-- All tests on a log. -/
def goodW (us : List (Bytes × Bytes)) (W : WLog) : Bool :=
  eachW (allowedW v M G · ps) W && eachW (fun e c => cleanB real G e.calls (keys W.calls) (twin c)) W &&
    ((inputs M W).all (· ∈ known M us W) && decide ((known M us W).map fun x => (G.hash x.1 x.2).1).Nodup)
theorem runV {v M G ps us W} (hM : M.Fits) (hL : 2 ≤ G.length) (h : goodW v M G ps us W = true) : RunV v M G W := by
  simp only [goodW, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  refine ⟨hM, hL, fun c r e s => allowed (eachW_at h.1.1 c r e s), fun c r e s k hk =>
    cleanAt (eachW_at h.1.2 c r e s) (by cases c <;> exact hk), fun x hx y hy e => ?_⟩
  exact List.inj_on_of_nodup_map h.2.2 (h.2.1 x hx) (h.2.1 y hy) (congrArg (·.1) e)

/-! ## A log that passes the tests is an outcome of the game -/

theorem can_act₂ {L n : ℕ} (log : Log) (c r) (h : replyB n log (c, r) = true) (tr) :
    ∃ tr', Can ((c.act (chain₂ L)).serve (store toy n) ((keys log).map fun k => (k, k), tr))
      (r, (keys ((c, r) :: log)).map fun k => (k, k), tr') := by
  cases c with
  | draw =>
    simp only [replyB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨b, rfl⟩ : ∃ b, r = some [b] := by
      rcases r with _ | _ | ⟨b, _ | _⟩ <;> simp at h
      exact ⟨b, rfl⟩
    refine ⟨.draw :: tr, ?_⟩
    simp only [Call.act, call, Prog.serve, store, List.length_map, h.1, if_true]
    refine ⟨([b], [b]), ?_, ?_⟩
    · exact (PMF.mem_support_map_iff ..).2 ⟨b, by simp, rfl⟩
    · simp [Can, Prog.bind, Function.comp, keys]
  | vote i T j s g =>
    simp only [replyB, Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at h
    obtain ⟨h, k, rfl⟩ := h
    refine ⟨.sign i (message toy₂ T j s) :: tr, ?_⟩
    simp only [Call.act, call, Prog.serve, store, List.getElem?_map, ← h, Option.map_some]
    exact ⟨some k, (PMF.mem_support_pure_iff ..).2 rfl, rfl⟩
  | other i m =>
    simp only [replyB, Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at h
    obtain ⟨h, k, rfl⟩ := h
    refine ⟨.sign i m :: tr, ?_⟩
    simp only [Call.act, call, Prog.serve, store, List.getElem?_map, ← h, Option.map_some]
    exact ⟨some k, (PMF.mem_support_pure_iff ..).2 rfl, rfl⟩
  | corrupt i =>
    simp only [replyB, Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at h
    obtain ⟨h, k, rfl⟩ := h
    refine ⟨.leak i :: tr, ?_⟩
    simp only [Call.act, call, Prog.serve, store, List.getElem?_map, ← h, Option.map_some]
    rfl
  | _ => simp only [replyB, beq_iff_eq] at h; subst h; exact ⟨tr, rfl⟩
/-- The adversary that makes these calls in order. -/
def scriptW : List WCall → Wide.Adversary
  | [] => .ret ()
  | c :: cs => .ask c fun _ => scriptW cs
def repliesW (n : ℕ) : WLog → Bool
  | [] => true
  | (.base c, r) :: e => replyB n (WLog.calls e) (c, r) && repliesW n e
  | (_, r) :: e => r == none && repliesW n e
theorem can_scriptW {M : Mode} {L n : ℕ} (todo done : WLog)
    (hs : ∀ c r e, (c, r) :: e <:+ todo.reverse ++ done → Wide.Allowed M (chain₂ L) e c)
    (hr : repliesW n (todo.reverse ++ done) = true) (tr) :
    ∃ st, Can (((scriptW (todo.map (·.1))).serve (Wide.answer M (chain₂ L)) done).serve (store toy n)
      ((keys done.calls).map fun k => (k, k), tr)) (((), todo.reverse ++ done), st) := by
  induction todo generalizing done tr with
  | nil => exact ⟨_, rfl⟩
  | cons x todo ih =>
    obtain ⟨c, r⟩ := x
    rw [List.reverse_cons, List.append_assoc] at hs hr ⊢
    have ok := hs c r done (List.suffix_append _ _)
    have rp : repliesW n ((c, r) :: done) = true := by
      generalize todo.reverse = l at hr
      induction l with
      | nil => exact hr
      | cons x _ ih => obtain ⟨_ | _ | _, _⟩ := x <;> exact ih (Bool.and_eq_true_iff.1 hr).2
    obtain ⟨t1, h1⟩ := can_shows (n := n) (c.shows (chain₂ L)) (by
      rw [show c.shows (chain₂ L) = (twin c).shows (chain₂ L) by cases c <;> rfl, ← shows_real, shows_eq]
      simp only [List.mem_map]; rintro k ⟨x, _, rfl⟩; exact ⟨_, _, _, rfl⟩) ((keys done.calls).map fun k => (k, k)) tr
    obtain ⟨t2, h2⟩ : ∃ t2, Can ((c.act (chain₂ L)).serve (store toy n) ((keys done.calls).map fun k => (k, k), t1))
        (r, (keys (WLog.calls ((c, r) :: done))).map fun k => (k, k), t2) := by
      cases c with
      | base c => exact can_act₂ done.calls c r (Bool.and_eq_true_iff.1 rp).1 t1
      | _ => obtain rfl := beq_iff_eq.1 (Bool.and_eq_true_iff.1 rp).1; exact ⟨t1, rfl⟩
    obtain ⟨st, h3⟩ := ih ((c, r) :: done) hs hr t2
    refine ⟨st, ?_⟩
    simp only [List.map_cons, scriptW, Prog.serve, Wide.answer, ok, if_true]
    exact can_serve_bind (a := (r, (c, r) :: done)) (can_serve_bind h1 (can_serve_bind h2 rfl)) h3
theorem in_supportW {M : Mode} {L n : ℕ} (steps : WLog) (hs : Run M (chain₂ L) steps.reverse)
    (hr : repliesW n steps.reverse = true) :
    steps.reverse ∈ (Env.closed.law (Wide.play M (chain₂ L) n (scriptW (steps.map (·.1))))).support := by
  obtain ⟨st, h⟩ := can_scriptW (M := M) (L := L) (n := n) steps [] (by simpa using hs.sound) (by simpa using hr) []
  rw [List.append_nil] at h
  exact can_law _ _ (can_bind (can_serve_bind h rfl) rfl)

end Consensus.Witness.Wide
