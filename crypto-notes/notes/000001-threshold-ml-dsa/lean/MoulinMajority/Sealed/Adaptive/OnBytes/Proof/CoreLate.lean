import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreMoves
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreCaps
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
open MoulinMajority.Adaptive.Approvals (Does)
open MoulinMajority.Adaptive.Lineage (Names names_map names_loading names_signing)
variable {g : Fix G} {z z' : GameState G} {u : Shelf G} {o : Oracles} {κ τ ok} {t : Task G} {O Q H : Type} {R : Q → Type}

/-! ## The inner steps as functions -/
theorem hear_eval (late) (a : Run G O O Q R β) (r h tags) : Hop.eval (answers o κ τ ok) (hear t late a r h tags) =
    Sessions.took a r h fun j e => ok j e (tags j) := by
  unfold hear Sessions.took
  rcases a.wait with _ | k
  · rfl
  rcases a.log.head? with _ | ⟨m, b⟩
  · rfl
  exact (eval_bind ..).trans (by rw [eval_each]; rfl)
theorem send_eval (late) (a : Run G O O Q R β) (p) : ∃ tags, Hop.eval (answers o κ τ ok) (send t late a p) = ((Sessions.word a.own p, tags), Sessions.next a a.own p) := by
  cases p with
  | send m k =>
    unfold send; dsimp only; split_ifs
    · exact ⟨_, eval_bind ..⟩
    · exact ⟨0, rfl⟩
  | _ => exact ⟨0, rfl⟩
theorem proceed_eval (a : Phase G) (p) : ∃ tags, Hop.eval (answers o κ τ ok) (proceed t a p) =
    ((Sessions.word a.own (Hop.eval o (Sessions.asked p)), tags), Sessions.next a a.own (Hop.eval o (Sessions.asked p))) := by
  obtain ⟨tags, e⟩ := send_eval (o := o) (κ := κ) (τ := τ) (ok := ok) (t := t) true a (Hop.eval o (Sessions.asked p))
  exact ⟨tags, (eval_bind ..).trans (by rw [eval_via]; exact e)⟩
/-- The entries that a reply gives after the step s. -/
abbrev entries (s : Outgoing G O) (r : Broadcast G) (h : Bool → Party G → Vals) : Party G → Vals := if s.spread then h false else r.list
theorem took_pass {a : Run G O O Q R β} {k s b r h} (w : a.wait = some k) (hd : a.log.head? = some (s, b)) (own : s.lists → entries s r h a.party = b.entry a.party) :
    Sessions.took a r h (fun _ _ => true) = some (.inr (k r (entries s r h))) := by
  simp only [Sessions.took, w, hd]
  rw [if_neg fun c => c.2 (own c.1), filter_false_of_mem fun _ _ => by simp]; rfl
theorem took_fail {a : Run G O O Q R β} {k s b r h} (w : a.wait = some k) (hd : a.log.head? = some (s, b))
    (own : ¬ (s.lists → entries s r h a.party = b.entry a.party)) : Sessions.took a r h (fun _ _ => true) = some (.inl .quiet) := by
  simp only [Sessions.took, w, hd]
  rw [if_pos (by simpa using own)]
theorem take_pass {a : Run G H O Q R β} {k s b r h tags named} {apart : Party G → Prop} (w : a.wait = some k) (hd : a.log.head? = some (s, b))
    (own : s.lists → entries s r h a.party = b.entry a.party) (auth : ∀ j ∈ s.echo.erase a.party, j ∉ G.corrupt → ¬ apart j ∧
      ∃ f, (j, a.transcript, f) ∈ tags ∧ f a.party = entries s r h j) : a.take tags apart r ⟨named, h, ∅⟩ = some (.inr (k r (entries s r h))) := by
  simp only [Run.take, w, hd, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  rw [if_neg fun c => c.2 (own c.1), filter_false_of_mem fun j m c => ?_]
  · rfl
  rcases c with c | ⟨c, d⟩
  · cases c
  obtain ⟨n, f, mf, e⟩ := auth j m c
  exact d.elim n fun d => d _ mf ⟨rfl, rfl, e⟩
theorem names_asked {p : PostCommit G β} (h : Names (fun _ => False) p) (o : Oracles) : Names (fun _ => False) (Hop.eval o (Sessions.asked p)) := by
  induction p with
  | ask x k ih => rw [eval_asked]; exact ih _ (h.2 _)
  | _ => exact h

/-! ## Transcripts -/
variable {r₁ r : Broadcast G} {d : Transcript G}
theorem rooted_cons (h : Sessions.Rooted d.past) : rooted r₁ ⟨d.task, r :: d.past⟩ = ⟨(rooted r₁ d).task, r :: (rooted r₁ d).past⟩ := by
  obtain ⟨p, e⟩ := h; simp [rooted, e, List.dropLast_cons_of_ne_nil]
theorem rooted_length (h : Sessions.Rooted d.past) : (rooted r₁ d).past.length = d.past.length := by obtain ⟨p, e⟩ := h; simp [rooted, e]
theorem rooted_sid {root rid} : (rooted (firstReply root rid) d).sid = some (sidOf d.task root rid) := by simp [rooted, Transcript.sid, sidOf, firstReply]
theorem rooted_after (h : Sessions.Rooted d.past) : rooted r₁ d.afterCommit = (rooted r₁ d).afterCommit ∧ Sessions.Rooted d.afterCommit.past ∧
    (rooted r₁ d.afterCommit).reply 4 = d.afterCommit.reply 4 := by
  obtain ⟨t, past⟩ := d
  obtain ⟨p, rfl⟩ : ∃ p, past = p ++ [({} : Broadcast G)] := h
  have (t : Task G) (q : List (Broadcast G)) : (rooted r₁ ⟨t, q ++ [({} : Broadcast G)]⟩).reply 4 = (⟨t, q ++ [({} : Broadcast G)]⟩ : Transcript G).reply 4 := by
    simp [rooted, Transcript.reply]
  by_cases k : t.slots = 0
  · simp only [Transcript.afterCommit, rooted, if_pos k]; exact ⟨(if_pos k).symm, ⟨p, rfl⟩, this t p⟩
  have e (x : Broadcast G) : (⟨t, p ++ [x]⟩ : Transcript G).afterCommit =
      ⟨t.afterCommit, (p.reverse.take 2 ++ p.reverse.getD 5 {} :: p.reverse.drop 4).reverse ++ [x]⟩ := by
    simp [Transcript.afterCommit, k, Transcript.reply]
  rw [e]
  exact ⟨by simp only [rooted, List.dropLast_concat, e], ⟨_, rfl⟩, this ..⟩

/-! ## Moves after the commit point -/
/-- What a move leaves alone. It touches the early run c and the late run c', and may add late runs. -/
structure Moved (c c' : Option ℕ) (z z' : GameState G) : Prop where
  (good : Sessions.Good z') (stored : z'.2.stored = z.2.stored) (len : z'.1.runs.length = z.1.runs.length) (leads : leads z'.1 ≤ leads z.1)
  (early : ∀ e, some e ≠ c → z'.1.runs[e]? = z.1.runs[e]?) (late : ∀ e < z.2.runs.length, some e ≠ c' → z'.2.runs[e]? = z.2.runs[e]?)
  (grow : z.2.runs.length ≤ z'.2.runs.length) (tags : z.1.tags ⊆ z'.1.tags) (tags' : z.2.tags ⊆ z'.2.tags)
  (tables : ∀ I T, z.1.tables.lookup I = some T → z'.1.tables.lookup I = some T)
/-- No new tag opens an online phase, and no attempt is spent. -/
def Plain (z z' : GameState G) : Prop := (∀ F, spentBy F z'.2 ≤ spentBy F z.2) ∧ ∀ τ ∈ z'.2.tags, τ ∈ z.2.tags ∨ Sessions.Shut τ.2.1
theorem Plain.spent (h : Plain z z') : spent z'.2 ≤ spent z.2 := Finset.sup_mono_fun fun F _ => h.1 F
theorem plain_of (hG : G.Ok) (gd : Sessions.Good z) {x y} (q : Lineage.Quiet x) (d : Does o x z y z') (w : ¬ isWave x) : Sessions.Good z' ∧ Plain z z' := by
  obtain ⟨a, -, c⟩ := good_step hG x (.inl q) gd d
  refine ⟨a, fun F => (spentBy_quiet hG x gd q d w F).le, fun τ m => (c τ m).imp_right fun v => v.resolve_right ?_⟩
  rintro ⟨_, _, _, _, rfl, -⟩; exact w rfl
theorem logged_sub {i d} {own : O} {old} (p : PartySteps G O Q R β) : old ⊆ Sessions.logged i d own old p := by
  cases p <;> simp only [Sessions.logged]
  any_goals exact List.Subset.refl _
  split_ifs
  exacts [List.subset_cons_self _ _, List.Subset.refl _]
/-- The run goes on with steps that store nothing. -/
def Flows (b : Phase G) : Prop := ∀ k ∈ b.wait, ∀ r l, Names (fun _ => False) (k r l)
theorem late_go {s : State G} {c} {a : Phase G} {a' p} (at' : s.runs[c]? = some a') (lt : Late r₁ a a') (w : a.wait = none) (nm : Names (fun _ => False) p) :
    let y := Hop.eval (answers o κ τ ok) (proceed t a p)
    ∃ s' b, fixed o (State.settle realHooks c p s) = .pure (y.1.1, s') ∧ s'.runs = s.runs.set c b ∧ Late r₁ y.2 b ∧ Flows y.2 ∧ s'.stored = s.stored ∧
      s'.attemptsSpent = s.attemptsSpent ∧ s'.tags = Sessions.logged a.party (rooted r₁ a.transcript) a.own s.tags (Hop.eval o (Sessions.asked p)) ∧
      y.1.1 = Sessions.word a.own (Hop.eval o (Sessions.asked p)) ∧ y.2 = Sessions.next a a.own (Hop.eval o (Sessions.asked p)) := by
  obtain ⟨kp, wv, rp, ek, e'⟩ := Sessions.settle_eq o nm at'
  obtain ⟨tags, e⟩ := proceed_eval (o := o) (κ := κ) (τ := τ) (ok := ok) (t := t) a p
  have nq := names_asked nm o
  rw [e]
  generalize Hop.eval o (Sessions.asked p) = q at *
  rw [lt.own] at ek e'
  refine ⟨_, { Sessions.next a' a.own q with result := kp }, e', rfl, ?_, ?_, rfl, rfl, by rw [lt.seat, lt.dg], rfl, rfl⟩
  · cases q with
    | send m k => exact ⟨lt.seat, lt.dg, lt.own, rfl, rfl, ek.trans lt.kept⟩
    | done b => exact ⟨lt.seat, lt.dg, lt.own, lt.head, lt.wait, ek⟩
    | _ => exact ⟨lt.seat, lt.dg, lt.own, lt.head, lt.wait, ek.trans lt.kept⟩
  · cases q with
    | send m k => exact fun _ e => by cases e; exact nq
    | _ => exact fun _ e => by cases w.symm.trans e
/-- The run after it has taken the common part r. -/
abbrev heardBy (b : Phase G) (r : Broadcast G) : Phase G := { b with transcript := ⟨b.transcript.task, r :: b.transcript.past⟩, wait := none }
theorem late_next (hG : G.Ok) (gd : Sessions.Good z) {b : Phase G} {a' c k s bd h} (at' : z.2.runs[c]? = some a') (lt : Late r₁ b a')
    (rt : Sessions.Rooted b.transcript.past) (fl : Flows b) (w : b.wait = some k) (hd : b.log.head? = some (s, bd)) (q : r.request.1 = [])
    (own : s.lists → entries s r h b.party = bd.entry b.party) (auth : ∀ j ∈ s.echo.erase b.party, j ∉ G.corrupt →
      ∃ f, (j, rooted r₁ b.transcript, f) ∈ z.2.tags ∧ f b.party = entries s r h j) :
    let y := Hop.eval (answers (ora g) κ τ ok) (proceed t (heardBy b r) (k r (entries s r h)))
    ∃ z' e, rights g (move (.online (.next c r ⟨fun _ => none, h, ∅⟩))) (z, u) = .pure (y.1.1, z', u) ∧ Moved none (some c) z z' ∧ z'.1 = z.1 ∧ Plain z z' ∧
      z'.2.runs.length = z.2.runs.length ∧ z'.2.runs[c]? = some e ∧ Late r₁ y.2 e ∧ (∀ m, y.1.1 = .sent m → ∀ s' ∈ y.2.log.head?, b.party ∈ s'.1.echo →
        (b.party, rooted r₁ y.2.transcript, m.entry) ∈ z'.2.tags) := by
  intro y
  have lt' := (List.getElem?_eq_some_iff.1 at').1
  let a₀ : OnlineRun G := { a' with wait := none, transcript := ⟨a'.transcript.task, r :: a'.transcript.past⟩ }
  obtain ⟨s', e, m, runs, le, -, st, -, tg, yw, yn⟩ := late_go (o := ora g) (κ := κ) (τ := τ) (ok := ok) (t := t) (r₁ := r₁) (c := c) (a := heardBy b r) (a' := a₀)
    (s := { z.2 with runs := z.2.runs.set c a₀ }) (p := k r (entries s r h)) (by simp [lt'])
    ⟨lt.seat, by rw [rooted_cons rt, ← lt.dg], lt.own, lt.head, rfl, lt.kept⟩ rfl (fl k w _ _)
  have tk := take_pass (a := a') (tags := z.2.tags) (apart := fun _ => False) (named := fun _ => none) (r := r) (h := h) (lt.wait.trans w) (lt.head.trans hd)
    (by rw [lt.seat]; exact own) (by rw [lt.seat, lt.dg]; exact fun j mj c => ⟨id, auth j mj c⟩)
  have m' : fixed (ora g) (State.answer realHooks (.next c r ⟨fun _ => none, h, ∅⟩) z.2) = .pure (y.1.1, s') := by
    simp only [State.answer, at', tk]; exact m
  obtain ⟨gd', pl⟩ := plain_of hG gd (x := .online (.next ..)) q (does_of (core_late m')) nofun
  have runs' : s'.runs = z.2.runs.set c e := runs.trans (List.set_set ..)
  refine ⟨(z.1, s'), e, rights_same (fun _ _ _ e => by cases e) none (core_late m'), ⟨gd', st, rfl, le_rfl, fun _ _ => rfl,
    fun e' _ n => by rw [runs', List.getElem?_set_ne fun v => n (by rw [v])], by simp [runs'], List.Subset.refl _, tg ▸ logged_sub _, fun _ _ => id⟩,
    rfl, pl, by simp [runs'], by simp [runs', lt'], le, fun mm em s₁ hs mem => ?_⟩
  show _ ∈ s'.tags
  rw [tg]; rw [show y.1.1 = _ from yw] at em; rw [show y.2 = _ from yn] at hs ⊢
  generalize Hop.eval (ora g) (Sessions.asked (k r (entries s r h))) = p at *
  cases p <;> cases em
  cases hs
  simp only [Sessions.logged]; rw [if_pos mem]; exact .head _
end MoulinMajority.Adaptive.Sealed.OnBytes.Core
