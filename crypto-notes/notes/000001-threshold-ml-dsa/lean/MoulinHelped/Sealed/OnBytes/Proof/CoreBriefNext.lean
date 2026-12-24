import MoulinHelped.Sealed.OnBytes.Proof.CoreQuick
import MoulinHelped.Sealed.Proof.Inner.Eval
import MoulinHelped.Proof.Findings.Deal
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
open MoulinHelped.Lineage (Names names_map names_bind)
variable {o : Oracles}

theorem names_fast (t : Task G) (i : Party G) (p ts msg) : Names (fun _ => False) (fastSigning t i p ts msg) := by
  rw [short_eq]
  refine ⟨nofun, fun mu r _ => ⟨nofun, fun pick => ?_⟩⟩
  dsimp only; split_ifs
  exacts [fun _ _ _ _ _ _ => trivial, trivial]
theorem names_of_map {P} {p : PostCommit G α} {f : α → β} (h : Names P (f <$> p)) : Names P p := by
  induction p with
  | ask x k ih => exact ⟨h.1, fun y => ih y (h.2 y)⟩
  | send m k ih => exact fun r l => ih r l (h r l)
  | _ => trivial
theorem names_asked' {p : PostCommit G β} (h : Names (fun _ => False) p) : Names (fun _ => False) (Hop.eval o (Sessions.asked p)) := by
  induction p with
  | ask x k ih => rw [eval_asked]; exact ih _ (h.2 _)
  | _ => exact h
theorem quick_names {a b : Phase G} {ts msg Y} (h : quickAt o a ts msg Y = some b) : ∀ k ∈ b.wait, ∀ r l, Names (fun _ => False) (k r l) := by
  induction Y generalizing b with
  | nil =>
    obtain ⟨p, -, h⟩ := Option.bind_eq_some_iff.1 h
    have := names_asked' (o := o) (names_map (f := fun _ => (none : Option ReadyBatch)) (names_fast a.transcript.task a.party p ts msg))
    split at h
    · rename_i e; cases h; rw [e] at this; rintro _ ⟨⟩; exact this
    · cases h
  | cons y Y ih =>
    obtain ⟨b₀, e₀, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨k, ek, h⟩ := Option.bind_eq_some_iff.1 h
    have := names_asked' (o := o) (ih e₀ k ek { sum := y } 0)
    split at h
    · rename_i e; cases h; rw [e] at this; rintro _ ⟨⟩; exact this
    · cases h
theorem map_send {p : PostCommit G α} {φ : α → β} {f k} (h : φ <$> p = .send f k) : ∃ k', p = .send f k' ∧ k = fun r l => φ <$> k' r l := by
  cases p <;> cases h
  exact ⟨_, rfl, rfl⟩
/-- The state after run c, which is a, has sent the padded message y of the step f under the pads π. -/
def sentFast (s : State G) (c : ℕ) (a : OnlineRun G) (f : Outgoing G OutputShares) (k : Broadcast G → (Party G → Vals) → PostCommit G Unit)
    (π : Party G → Vals) (y : Vals) (w : List (ℕ × Transcript G × Bytes × Bytes)) (rp : List (Party G × KeyInfo)) : State G := { s with
  runs := s.runs.set c { a with log := (f, { sum := f.shown y }) :: a.log }, sessions := w, reports := rp
  fast := { s.fast with waits := (c, k) :: s.fast.waits, pads := (a.transcript, π) :: s.fast.pads, marks := ((a.party, a.transcript), y) :: s.fast.marks } }
theorem fast_go {c x} {p : PostCommit G Unit} (nm : Names (fun _ => False) p) {s : State G} {a} (ha : s.runs[c]? = some a) {f k}
    (q : Hop.eval o (Sessions.asked p) = .send f k) (hd : f.holds (s.last a)) (zero : ∀ y ∈ s.fast.pads, ∑ j ∈ y.1.task.signers \ G.corrupt, y.2 j = 0) :
    ∀ r ∈ (fixed o (State.fastSettle realHooks c x p s)).support, ∃ (π : Party G → Vals) (w : _) (rp : _), (∀ π' ∈ s.fast.pads.lookup a.transcript, π = π') ∧
      ∑ j ∈ a.transcript.task.signers \ G.corrupt, π j = 0 ∧ let y := (f.body (additiveShares a.transcript.task a.party a.own.2)).sum + π a.party + x
      r = (.sent { sum := f.shown y }, sentFast s c a f k π y w rp) := by
  induction p generalizing s with
  | ask z k' ih =>
    obtain ⟨w, rp, e⟩ := serve_eq o s a z fun key sh e => nm.1 key sh e
    rw [eval_asked] at q
    intro r mr
    rw [State.fastSettle, ha] at mr
    have : r ∈ (fixed o (State.fastSettle realHooks c x (k' (Hop.eval o (answered z))) { s with sessions := w, reports := rp })).support := by
      rwa [show fixed o (Option.elim (some a) _ _) = _ from (fixed_bind ..).trans ((congrArg (PMF.bind · _) e).trans (PMF.pure_bind ..))] at mr
    exact ih _ (nm.2 _) (s := { s with sessions := w, reports := rp }) ha q hd zero r this
  | send f' k' =>
    cases q
    intro r mr
    rw [State.fastSettle, ha] at mr
    simp only [Option.elim_some, realHooks, State.padded, if_pos hd, fixed_map, fixed_bind, PMF.mem_support_map_iff, PMF.mem_support_bind_iff] at mr
    obtain ⟨_, ⟨π, mπ, m⟩, rfl⟩ := mr
    cases (PMF.mem_support_pure_iff ..).1 m
    refine ⟨π, s.sessions, s.reports, fun π' e => ?_, ?_, rfl⟩
    · rw [Option.mem_def.1 e] at mπ; exact (PMF.mem_support_pure_iff ..).1 mπ
    · rcases e : s.fast.pads.lookup a.transcript with _ | π'
      · rw [e, Option.elim_none, fixed_map] at mπ
        obtain ⟨T, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 mπ
        exact Find.pads_cancel_of (o := fun j => ⟨fun i => (T j i, T i j), 0, 0⟩) (fun _ _ _ _ _ => rfl) .online
      · rw [e] at mπ; cases (PMF.mem_support_pure_iff ..).1 mπ
        obtain ⟨l₁, l₂, e', -⟩ := List.lookup_eq_some_iff.1 e
        exact zero (a.transcript, π) (by rw [e']; simp)
  | _ => cases q
/-- What a move of four rounds on run n changes: party j has formed y on the transcript d under the pads π. -/
structure Went (s s' : State G) (n : ℕ) (j : Party G) (d : Transcript G) (π : Party G → Vals) (y : Vals) : Prop where
  (runs : ∀ e ≠ n, s'.runs[e]? = s.runs[e]?) (len : s'.runs.length = s.runs.length) (tags : s'.tags = s.tags) (stored : s'.stored = s.stored)
  (met : s'.attemptsSpent = s.attemptsSpent) (pads : s'.fast.pads = (d, π) :: s.fast.pads) (marks : s'.fast.marks = ((j, d), y) :: s.fast.marks)
  (waits : ∀ e ≠ n, s'.fast.waits.lookup e = s.fast.waits.lookup e) (known : ∀ x ∈ s'.fast.waits, x.1 = n ∨ x ∈ s.fast.waits)
theorem lookup_filter {C : Type} (l : List (ℕ × C)) {e n : ℕ} (h : e ≠ n) : (l.filter (·.1 ≠ n)).lookup e = l.lookup e := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨c, v⟩ := x
    by_cases u : c = n
    · subst u; rw [List.filter_cons_of_neg (by simp), ih, List.lookup_cons, beq_false_of_ne h]
    · rw [List.filter_cons_of_pos (by simpa using u), List.lookup_cons, List.lookup_cons, ih]
theorem fast_next {z : GameState G} {r₁ n} {a b₀ b : Phase G} {ts msg Y y d μ δ κ f} (h₀ : quickAt o a ts msg Y = some b₀) (h : quickAt o a ts msg (y :: Y) = some b)
    (wt : Waits z r₁ b₀ n d μ) (hd : b.log.head? = some (f, {})) (low : (∀ c, (δ c).1 = 0) ∧ (Y.length ≠ 2 → δ = 0))
    (ok : Y.length = 2 → ∀ c, Owns a.transcript.task.signers (sizeOf a.transcript.task ts (stepOf b₀)) a.party c → ((y + δ) c).2 + (μ c).2 = 0)
    (zero : ∀ y ∈ z.2.fast.pads, ∑ j ∈ y.1.task.signers \ G.corrupt, y.2 j = 0) :
    let T := a.transcript.task; let dd : Transcript G := ⟨T, { sum := y + δ } :: (rooted r₁ b₀.transcript).past⟩
    ∀ r ∈ (fixed o (State.answer realHooks (.fastNext n { sum := y + δ } (κ + (f.body (additiveShares T a.party (Pi.single .part d))).sum -
      (f.body (additiveShares T a.party 0)).sum)) z.2)).support, ∃ π : Party G → Vals, (∀ π' ∈ z.2.fast.pads.lookup dd, π = π') ∧
      ∑ j ∈ T.signers \ G.corrupt, π j = 0 ∧ let μ' := bodyAt b + κ + π a.party
      r.1 = .sent { sum := leaves T.signers (sizeOf T ts (stepOf b)) (ownOf b) a.party μ' } ∧ Went z.2 r.2 n a.party dd π μ' ∧
      (Y.length ≠ 2 → Waits (z.1, r.2) r₁ b n d μ') := by
  intro T dd r mr
  obtain ⟨a', ha, pa, tr, sm, pt, ⟨k, hk, wk⟩, mk⟩ := wt
  obtain ⟨f₀, k₀, B₀⟩ := quick_brief h₀
  obtain ⟨f₁, k₁, B⟩ := quick_brief h
  obtain rfl : f₁ = f := by have := B.head.symm.trans hd; cases this; rfl
  have nm : Names (fun _ => False) (k { sum := y + δ } 0) := names_of_map (quick_names h₀ _ wk { sum := y + δ } 0)
  have lt : n < z.2.runs.length := (List.getElem?_eq_some_iff.1 ha).1
  have ta : a'.transcript.task = T := by rw [tr, rooted, B₀.script]
  have key : ∃ f' k', Hop.eval o (Sessions.asked (k { sum := y + δ } 0)) = .send f' k' ∧ f'.body = f₁.body ∧ f'.shown = f₁.shown ∧ f'.holds μ ∧
      (Y.length ≠ 2 → k₁ = fun r l => (fun _ => none) <$> k' r l) := by
    by_cases l : Y.length = 2
    · obtain ⟨g₀, _, f', k', kk, ek, e₁, -, e₃, e₄, -, e₆, e₇⟩ := quick_verdict h₀ l h (y' := y + δ) fun c => by simp [low.1 c]
      cases B.head.symm.trans e₁
      cases wk.symm.trans ek
      obtain ⟨k'', e, -⟩ := map_send e₃
      exact ⟨f', k'', by rw [e]; rfl, e₄, e₆, (e₇ μ).2 (ok l), fun u => (u l).elim⟩
    · obtain rfl := low.2 l
      have e := h
      simp only [quickAt, h₀, wk, Option.bind_some] at e
      rw [eval_asked_map] at e
      split at e
      · rename_i f' k' e'
        obtain ⟨k'', e'', rfl⟩ := map_send e'
        cases e
        have e₁ := B.head; have e₂ := B.wait
        simp only [List.head?_cons, Option.some.injEq, Prod.mk.injEq, and_true] at e₁ e₂
        subst e₁
        refine ⟨_, k'', by rw [add_zero]; exact e'', rfl, rfl, B.holds (by have := B₀.le; have := B.le; simp at *; omega) _, fun _ => e₂.symm⟩
      · cases e
  obtain ⟨f', k', q, eb, es, hh, ek⟩ := key
  let a₁ : OnlineRun G := { a' with transcript := ⟨a'.transcript.task, { sum := y + δ } :: a'.transcript.past⟩ }
  let s₁ : State G := { z.2 with runs := z.2.runs.set n a₁, fast.waits := z.2.fast.waits.filter (·.1 ≠ n) }
  have e₁ : s₁.runs[n]? = some a₁ := by simp [s₁, lt]
  have ed : a₁.transcript = dd := by simp only [a₁, dd]; rw [ta, tr]
  simp only [State.answer, Option.mem_def.1 ha, Option.mem_def.1 hk] at mr
  obtain ⟨π, w, rp, p₁, p₂, rfl⟩ := fast_go (s := s₁) nm e₁ q (by
    show f'.holds ((z.2.fast.marks.lookup (a'.party, ⟨a'.transcript.task, a'.transcript.past⟩)).getD 0)
    rw [pa, mk]; exact hh) zero r mr
  have pj : a'.party = a.party := pa.trans B₀.party
  have val : (f'.body (additiveShares a₁.transcript.task a₁.party a₁.own.2)).sum + π a₁.party + (κ + (f₁.body (additiveShares T a.party (Pi.single .part d))).sum -
      (f₁.body (additiveShares T a.party 0)).sum) = bodyAt b + κ + π a.party := by
    have := B.linear a.own a'.own.2 d (B₀.own ▸ sm) (B₀.own ▸ pt)
    simp only [bodyAt, B.head, Option.elim_some, B.party, B.own, show b.transcript.task = T by rw [B.script], eb, a₁, ta, pj]
    rw [show (f₁.body (additiveShares T a.party a.own)).sum = _ from this, imageOf']
    abel
  refine ⟨π, ed ▸ p₁, by rw [← ta]; exact p₂, ?_, ?_, fun l => ?_⟩
  · rw [val, es, B.shown]; simp only [stepOf, ownOf, B.head, Option.elim_some]; rfl
  · rw [val]
    refine ⟨fun e u => ?_, by simp [sentFast, s₁], rfl, rfl, rfl, by rw [← ed]; rfl, by rw [← ed, ← pj]; rfl, fun e u => ?_, fun x m => ?_⟩
    · simp [sentFast, s₁, List.getElem?_set_ne u.symm]
    · show List.lookup e ((n, k') :: _) = _
      rw [List.lookup_cons, beq_false_of_ne u]; exact lookup_filter _ u
    · exact (List.mem_cons.1 m).imp (congrArg Prod.fst) fun m => (List.mem_filter.1 m).1
  · obtain rfl := low.2 l
    rw [val]
    refine ⟨{ a₁ with log := (f', { sum := f'.shown (bodyAt b + κ + π a.party) }) :: a₁.log }, by simp [sentFast, s₁, lt], pj.trans B.party.symm, ?_,
      B.own ▸ B₀.own ▸ sm, B.own ▸ B₀.own ▸ pt, ⟨k', by simp [sentFast], by rw [B.wait, ek l]⟩, ?_⟩
    · rw [ed]; simp only [dd, rooted, B.script, B₀.script, add_zero, List.map_cons, List.cons_append, T]
      rw [List.dropLast_cons_of_ne_nil (by simp)]; rfl
    · show List.lookup _ (((a₁.party, a₁.transcript), _) :: _) = _
      rw [B.party, ← pj]; simp [a₁]
end MoulinHelped.Sealed.OnBytes.Core
