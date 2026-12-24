import MoulinHelped.Sealed.OnBytes.Proof.CoreLate
import MoulinHelped.Sealed.OnBytes.Proof.CorePhase
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
open MoulinHelped.Lineage (Names names_map names_loading names_signing)
variable {g : Fix G} {z z' : GameState G} {u : Shelf G} {o : Oracles} {κ τ ok} {t : Task G} {i : Party G}

theorem after_eval {m : Memory G} {k} {a : Phase G} {r h tags p} (e : Sessions.took a r h (fun j e => ok j e (tags j)) = some (.inr p)) :
    Hop.eval (answers o κ τ ok) (replyAfter t m k a r h tags) = let y := Hop.eval (answers o κ τ ok) (proceed t (heardBy a r) p)
      (y.1, { m with phases := update m.phases k (some y.2) }) := by
  unfold replyAfter
  rw [eval_bind, hear_eval, e]; exact eval_bind ..
theorem after_word {m : Memory G} {k} {a : Phase G} {r h tags y} (e : Sessions.took a r h (fun j e => ok j e (tags j)) = some (.inl y)) :
    (Hop.eval (answers o κ τ ok) (replyAfter t m k a r h tags)).1.1 = y := by
  unfold replyAfter
  rw [eval_bind, hear_eval, e]; rfl
theorem proceed_flows {a : Phase G} {p} (nm : Names (fun _ => False) p ∧ Numb p) (w : a.wait = none) : Flows (Hop.eval (answers o κ τ ok) (proceed t a p)).2 := by
  obtain ⟨tags, e⟩ := proceed_eval (o := o) (κ := κ) (τ := τ) (ok := ok) (t := t) a p
  have nq := names_asked nm.1 o
  have nb := numb_asked nm.2 o
  rw [e]
  generalize Hop.eval o (Sessions.asked p) = q at *
  cases q with
  | send m k => exact fun _ e => by cases e; exact fun r l => ⟨nq r l, nb.2 r l⟩
  | _ => exact fun _ e => by cases w.symm.trans e
variable {a : Phase G} {ts : List ℕ} {msg : Bytes} {X : List (Party G → Vals)}
theorem phase_goes {e k s bd} (w : (phaseAt D o t a ts msg X).2.wait = some k) (hd : (phaseAt D o t a ts msg X).2.log.head? = some (s, bd))
    (sd : Said (phaseAt D o t a ts msg (e :: X))) : (s.lists → entries s (shape D (phaseAt D o t a ts msg X).2 s e).1 (shape D (phaseAt D o t a ts msg X).2 s e).2 (phaseAt D o t a ts msg X).2.party = bd.entry (phaseAt D o t a ts msg X).2.party) ∧
    phaseAt D o t a ts msg (e :: X) = Hop.eval (answers o 0 (fun _ _ => 0) fun _ _ _ => true)
      (proceed t (heardBy (phaseAt D o t a ts msg X).2 (shape D (phaseAt D o t a ts msg X).2 s e).1) (k (shape D (phaseAt D o t a ts msg X).2 s e).1 (entries s (shape D (phaseAt D o t a ts msg X).2 s e).1 (shape D (phaseAt D o t a ts msg X).2 s e).2))) := by
  have own : s.lists → entries s (shape D (phaseAt D o t a ts msg X).2 s e).1 (shape D (phaseAt D o t a ts msg X).2 s e).2 (phaseAt D o t a ts msg X).2.party = bd.entry (phaseAt D o t a ts msg X).2.party := by_contra fun n => by
    obtain ⟨b, sd⟩ := sd
    simp only [phaseAt, hd, Option.elim_some] at sd
    rw [after_word (took_fail w hd n)] at sd; cases sd
  refine ⟨own, ?_⟩
  simp only [phaseAt, hd, Option.elim_some]
  rw [after_eval (took_pass w hd own)]; simp
theorem phase_flows (ld : Loaded t i a) (sd : Said (phaseAt D o t a ts msg X)) : Flows (phaseAt D o t a ts msg X).2 := by
  induction X with
  | nil =>
    refine proceed_flows ?_ rfl
    cases a.result.join
    exacts [⟨trivial, trivial⟩, ⟨names_map names_signing, numb_signing _ _ _ _ _⟩]
  | cons e X ih =>
    obtain ⟨w, -, -, -, s, hd, -⟩ := phase_stage ld (sd.tail ld)
    obtain ⟨k, w⟩ := Option.isSome_iff_exists.1 w
    rw [(phase_goes w hd sd).2]
    exact proceed_flows (ih (sd.tail ld) k w _ _) rfl
theorem formed_quiet (b : Phase G) (s : Outgoing G OutputShares) (e) : (shape D b s e).1.request.1 = [] := by unfold shape; split_ifs <;> rfl

variable (hG : G.Ok) (gd : Sessions.Good z)
include hG gd
/-- An online phase begins. -/
theorem game_sign {a : Phase G} {a' c spent ts msg r₁} (ld : Loaded t i a) (rooted' : Sessions.Rooted a.transcript.past) (at' : z.2.runs[c]? = some a') (lt : Late r₁ (spend spent a) a')
    (w : a.wait = none) (ne : ts ≠ []) (up : ts.Pairwise (· < ·)) (free : ∀ n ∈ ts, ¬ spent n ∧ ∀ pool ∈ a.result.join, pool.image n ≠ none)
    (room : z.2.attemptsSpent + (if a.transcript.task.IsSpender i then ts.length else 0) ≤ G.maxAttempts) : ∃ y z' b b', rights g (move (.online (.sign c ts msg))) (z, u) = .pure (y, z', u) ∧
    Moved none (some c) z z' ∧ z'.1 = z.1 ∧ z'.2.runs.length = z.2.runs.length + 1 ∧ z'.2.runs[c]? = some b ∧ Late r₁ (spend (fun n => spent n ∨ n ∈ ts) a) b ∧ b.own = a'.own ∧
    z'.2.runs[z.2.runs.length]? = some b' ∧ Late r₁ (phaseAt D (ora g) t a ts msg []).2 b' ∧
    z'.2.tags = (i, rooted r₁ (phaseAt D (ora g) t a ts msg []).2.transcript, 0) :: z.2.tags ∧
    z'.2.attemptsSpent = z.2.attemptsSpent + if a.transcript.task.IsSpender i then ts.length else 0 := by
  obtain ⟨pool, hp⟩ := ld.2.2.2.2.2
  have lt' := (List.getElem?_eq_some_iff.1 at').1
  let pool' : ReadyBatch := { pool with image := fun n => if spent n then none else pool.image n }
  have hk : a'.result = some (some pool') := by
    have := lt.kept
    simp only [spend, hp, Option.map_some, Option.join_some] at this
    rcases v : a'.result with _ | _ | _ <;> rw [v] at this <;> cases this; rfl
  have seat : a'.party = i := lt.seat.trans ld.1
  have task : a'.transcript.task = a.transcript.task := by rw [lt.dg]; rfl
  let left : ReadyBatch := { pool' with image := fun n => if n ∈ ts then none else pool'.image n }
  let met := z.2.attemptsSpent + if a'.transcript.task.IsSpender a'.party then ts.length else 0
  have hm : met = z.2.attemptsSpent + if a.transcript.task.IsSpender i then ts.length else 0 := by simp only [met, task, seat]
  let y₀ : Phase G := ⟨a.party, ⟨a.transcript.task, { request := (ts, msg) } :: a.transcript.past⟩, a.own, [], none, none⟩
  let y₀' : OnlineRun G := ⟨a'.party, ⟨a'.transcript.task, { request := (ts, msg) } :: a'.transcript.past⟩, a'.own, [], none, none⟩
  let l₀ := z.2.runs.set c { a' with result := some (some left) }
  have len : l₀.length = z.2.runs.length := List.length_set
  obtain ⟨s', m, runs, le, -, st, mt, fa, tg, yw, yn, pu⟩ := late_go (o := ora g) (κ := 0) (τ := fun _ _ => 0) (ok := fun _ _ _ => true) (t := t) (r₁ := r₁)
    (c := z.2.runs.length) (a := y₀) (a' := y₀') (s := { z.2 with attemptsSpent := met, runs := l₀ ++ [y₀'] })
    (p := (fun _ => none) <$> signing a.transcript.task a.party pool ts msg) (by rw [← len]; simp)
    ⟨lt.seat, by have := lt.dg; simp only [spend] at this; rw [rooted_cons rooted', ← this], lt.own, rfl, rfl, rfl⟩ rfl ⟨names_map names_signing, numb_signing _ _ _ _ _⟩
  have ph : phaseAt D (ora g) t a ts msg [] = Hop.eval (answers (ora g) 0 (fun _ _ => 0) fun _ _ _ => true)
      (proceed t y₀ ((fun _ => none) <$> signing a.transcript.task a.party pool ts msg)) := by simp only [phaseAt, hp]; rfl
  rw [← ph] at le yw yn pu
  obtain ⟨snt, s, hs, echo, -, -, body⟩ := phase_nil (o := ora g) (ts := ts) (msg := msg) ld
  rw [(pu fun b e => by rw [yw, e] at snt; cases snt).1] at m
  generalize (settled y₀' _).2 = e at runs le
  have m' : fixed (ora g) (State.answer realHooks (.sign c ts msg) z.2) = .pure ((phaseAt D (ora g) t a ts msg []).1.1, s') := by
    simp only [State.answer, at', hk]
    rw [if_pos ⟨ne, up, fun n mn => by simpa [pool', (free n mn).1] using (free n mn).2 pool (by simp [hp]), hm.trans_le room⟩, ← m,
      ← signing_pool _ pool fun n mn => (free n mn).1, ← task, ld.1, ← seat]
  have runs' : s'.runs = l₀ ++ [e] := by rw [runs, ← len]; simp
  obtain ⟨gd', -⟩ := good_step hG (.online (.sign ..)) (.inl trivial) gd (does_of (core_late m'))
  refine ⟨_, (z.1, s'), { a' with result := some (some left) }, e, rights_same (fun _ _ _ e => by cases e) none (core_late m'),
    ⟨⟨gd', st, rfl, le_rfl, fun _ _ => rfl, fun e' l n => ?_, by simp [runs', len], List.Subset.refl _, tg ▸ logged_sub _, fun _ _ => id⟩, fa⟩, rfl,
    by simp [runs', len], by rw [runs', List.getElem?_append_left (len ▸ lt')]; simp [l₀, lt'], ⟨lt.seat, lt.dg, lt.own, lt.head, lt.wait, ?_⟩, rfl,
    by rw [runs', ← len]; simp, le, ?_, mt.trans hm⟩
  · rw [runs', List.getElem?_append_left (len ▸ l), List.getElem?_set_ne fun v => n (by rw [v])]
  · simp only [spend, hp, Option.map_some, Option.join_some, left, pool']
    congr 2; funext n
    by_cases c₁ : spent n <;> by_cases c₂ : n ∈ ts <;> simp [c₁, c₂]
  · show s'.tags = _
    rw [tg, yn]; rw [yw] at snt; rw [yn] at hs
    generalize Hop.eval (ora g) (Sessions.asked _) = q at *
    rcases q with _ | _ | ⟨m₁, k₁⟩ | _
    iterate 2 cases snt
    swap; · cases snt
    cases hs
    simp only [Sessions.logged]
    rw [if_pos (by rw [echo]; exact ld.1 ▸ ld.2.2.2.2.1), show m₁.body y₀.own = ({} : Message G) from body, ← ld.1]; rfl
/-- A reply in an online phase that leads to a message. -/
theorem game_next {a : Phase G} {a' c ts msg r₁ X e s} (ld : Loaded t i a) (rooted' : Sessions.Rooted a.transcript.past) (at' : z.2.runs[c]? = some a')
    (lt : Late r₁ (phaseAt D (ora g) t a ts msg X).2 a') (hd : (phaseAt D (ora g) t a ts msg X).2.log.head? = some s) (sd' : Said (phaseAt D (ora g) t a ts msg (e :: X)))
    (heard : let l := if s.1.spread then (shape D (phaseAt D (ora g) t a ts msg X).2 s.1 e).2 false else (shape D (phaseAt D (ora g) t a ts msg X).2 s.1 e).1.list
      (s.1.lists → l i = s.2.entry i) ∧ ∀ j ∈ s.1.echo.erase i, j ∉ G.corrupt →
        ∃ f, (j, rooted r₁ (phaseAt D (ora g) t a ts msg X).2.transcript, f) ∈ z.2.tags ∧ f i = l j) :
    let y := phaseAt D (ora g) t a ts msg (e :: X)
    ∃ z' b, rights g (move (.online (.next c (shape D (phaseAt D (ora g) t a ts msg X).2 s.1 e).1 ⟨fun _ => none, (shape D (phaseAt D (ora g) t a ts msg X).2 s.1 e).2, ∅⟩))) (z, u) = .pure (y.1.1, z', u) ∧
      Moved none (some c) z z' ∧ z'.1 = z.1 ∧ Plain z z' ∧ z'.2.runs.length = z.2.runs.length ∧ z'.2.runs[c]? = some b ∧ Late r₁ y.2 b ∧
      ∀ s' ∈ y.2.log.head?, i ∈ s'.1.echo → (i, rooted r₁ y.2.transcript, (bodyOf y.1.1).entry) ∈ z'.2.tags := by
  intro y
  obtain ⟨w, seat, -, tr, -⟩ := phase_stage ld (sd'.tail ld)
  obtain ⟨k, w⟩ := Option.isSome_iff_exists.1 w
  obtain ⟨own, eq⟩ := phase_goes w (s := s.1) (bd := s.2) hd sd'
  obtain ⟨y', z', b, m, mv, e₁, pl, ln, at₁, le, tg, pu⟩ := late_next (g := g) (u := u) (κ := 0) (τ := fun _ _ => 0) (ok := fun _ _ _ => true) (t := t) hG gd at' lt
    (by obtain ⟨p, v⟩ := rooted'; exact ⟨_, by rw [tr, v, ← List.cons_append, ← List.append_assoc]⟩) (phase_flows ld (sd'.tail ld)) w hd (formed_quiet ..) own
    (by rw [seat]; exact heard.2)
  rw [← eq] at le tg pu
  obtain ⟨mm, em⟩ := sd'
  obtain ⟨rfl, -⟩ := pu.resolve_right fun ⟨_, _, e, _⟩ => by cases em.symm.trans e
  exact ⟨z', b, m, mv, e₁, pl, ln, at₁, le, fun s' hs mem => by rw [show y.1.1 = _ from em, ← seat]; exact tg mm em s' hs (seat ▸ mem)⟩
end MoulinHelped.Sealed.OnBytes.Core
