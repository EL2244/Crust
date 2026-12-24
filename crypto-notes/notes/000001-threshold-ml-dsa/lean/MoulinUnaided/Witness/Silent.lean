import MoulinUnaided.Witness.Main
import MoulinUnaided.Proof.Pick
import Common.Threshold.Proof.Simulate
import Common.Threshold.Proof.Idle
/-! # The goal of `Delivers` fails with a silent signer

These are the controls of `Witness.Delivers`. A network that names no batch never meets the goal, and neither does
one that never hands party 0 the reply that opens round 4. The relay less its naming line leaves party 0 silent after key generation.
It still meets the plain goal `Model.delivered` on the path of zeros, and it never meets the goal of `Delivers`. -/
noncomputable section
namespace MoulinUnaided.Witness.Stops
open Common Common.Threshold Common.Channels Moulin Finset Classical Function Middle
open IdealSigner (Oracle)

abbrev Network := Adversary (scheme caps) (Option (Session τ × Request τ))
/-- The chance to meet the goal of `Delivers`. -/
def chance (A : Network) : ℝ := (model caps).adv (.random Oracle.law) {1} built A
/-- The moves that name a batch, and those that hand party 0 the reply before round 4. -/
def namesBatch : Move (scheme caps) → Bool | .ideal _ (.inl (.name _ (.batch ..) _)) => true | _ => false
def opensLast : Move (scheme caps) → Bool | .step 0 _ (.inr (.sum _)) => true | _ => false
/-- The relay of `sign` less the line that names the batch. It does not stop, and it reads each missing sum as 0. -/
def mute (key : Key) (dq : Vec 5 ℤ) (msg : Bytes) : Relay Unit := do
  let t := Task.batch 0 ⟨key, com⟩ {0, 1} .small
  let (_, d) ← round 1 (.inl (.other (.batch 1 0 {0, 1} .small))) ⟨1, t, none, []⟩
  let y := In.loaded (d .load) (d .dw)
  vow 1 y ⟨1, t, none, [y]⟩; let _ ← go 1 (.inr .go)
  let (_, w) ← round 2 (.inl (.sign (request key msg))) ⟨1, t, some (0, msg), [y]⟩
  let (_, v) ← round 2 (.inr (.W (w .W))) ⟨1, t, some (0, msg), [.W (w .W), y]⟩
  let (_, s) ← round 2 (.inr (.v (v .v))) ⟨1, t, some (0, msg), [.v (v .v), .W (w .W), y]⟩
  let (_, z) ← round 2 (.inr (.sum (s .masked))) ⟨1, t, some (0, msg), [.sum (s .masked), .v (v .v), .W (w .W), y]⟩
  let p ← (Core.pickOn call key msg (unpack (w .W))).via oracle
  let own := embed (scale ((p.map (·.c)).getD 0) (lagrange Fq {0, 1} {0, 1} 1 • modq dq))
  let _ ← go 3 (.inl (.coordinate (request key msg))); let _ ← go 3 (.inr (.last .small 0 (w .W) (z .z + own)))
def muteRelay (msg : Bytes) : Adversary (scheme caps) (Session τ × Request τ) := fun _ => do
  let (key, dq) ← keygen; mute key dq msg; pure (⟨⟨key, com⟩, 0, 3⟩, request key msg)
/-- **No batch, no signature.** -/
def Unnamed : Prop := ∀ A : Network, (∀ i, (A i).Calls namesBatch 0) → chance A = 0
/-- **Round 4 of party 0 is needed** for each request that it signs. -/
def Silent : Prop := ∀ A : Network, (∀ i, (A i).Calls opensLast 0) → (∀ i, Leaves (∀ x ∈ ·, 0 ∈ x.2.signers) (A i)) → chance A = 0
/-- **The goal tells the mute relay from the honest one**, which the plain goal does not. -/
def Mute : Prop := ∀ msg, 0 < (model caps).adv (.random Oracle.law) {1} (model caps).delivered (muteRelay msg) ∧
  chance (fun i => some <$> muteRelay msg i) = 0

/-! ## Invariants of a run -/
theorem leaves_marked {X Y σ α : Type} {R : X → Type} {R' : Y → Type} {mark : X → Bool} {h : (x : X) → σ → Prog Y R' (R x × σ)} {I : σ → Prop}
    {T : α → Prop} (stay : ∀ x s, mark x = false → I s → Leaves (I ·.2) (h x s)) {p : Prog X R α} (c : p.Calls mark 0) (t : Leaves T p) (s)
    (i : I s) : Leaves (fun r => T r.1 ∧ I r.2) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact ⟨t, i⟩
  | draw d k ih => exact fun b => ih b (c b) (t b) s i
  | ask x k ih =>
    have e : mark x = false := by have := c.1; cases hm : mark x; exacts [rfl, by rw [hm] at this; cases this]
    exact Leaves.bind (stay x s e i) fun r j => ih r.1 (by simpa using c.2 r.1) (t r.1) r.2 j
theorem leaves_mapM {α β : Type} {f : α → Prog Oracle Oracle.Answer β} {T : α → β → Prop} (h : ∀ a, Leaves (T a) (f a)) (l : List α) :
    Leaves (List.Forall₂ T l) (l.mapM f) := by
  induction l with
  | nil => exact .nil
  | cons a l ih => rw [List.mapM_cons]; exact Leaves.bind (h a) fun _ x => Leaves.bind ih fun _ y => .cons x y
/-- The goal needs a live session and a signature that is built from the rounds. -/
theorem loses {p r} {g : Config (scheme caps)} (h : (model caps).Live g.log true p r →
    ∀ y, ¬ Built g.log id g.state (shown g.shared.2 g.log.Corrupt r.msg) y p r) : Leaves (¬ ·) (built (some (p, r)) g) := by
  refine Leaves.bind (leaves_mapM (T := fun y c => (y matches .signature _) → c.isSome) (fun y => ?_) _) fun cs hc =>
    Leaves.bind (P := fun v => v → (model caps).Live g.log true p r ∧ ∃ y ∈ g.log.notes p.i p.run, y matches .signature _) ?_ fun v hv ⟨a, b⟩ => ?_
  · cases y <;> first | exact fun _ _ => rfl | exact fun e => Bool.noConfusion e
  · refine Leaves.bind (P := fun v => v → ∃ y ∈ g.log.notes p.i p.run, y matches .signature _) ?_ fun v hv ⟨a, b⟩ => ⟨a, hv b⟩
    refine Leaves.bind (leaves_mapM (T := fun y v => v → y matches .signature _) (fun y => ?_) _) fun ok ho ⟨v, m, t⟩ => ?_
    · cases y <;> first | exact False.elim | exact Leaves.of_forall (fun _ _ => rfl) _
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
      exact ⟨_, List.getElem_mem (ho.length_eq ▸ hi), ho.get (ho.length_eq ▸ hi) hi t⟩
  · obtain ⟨live, y, m, s⟩ := hv a
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
    obtain ⟨c, e⟩ := Option.isSome_iff_exists.1 (hc.get hi (hc.length_eq ▸ hi) s)
    exact h live _ (b c (e ▸ List.get_mem ..))
theorem never {I : Config (scheme caps) → Prop} {mark} {T : Option (Session τ × Request τ) → Prop}
    (start : ∀ s, I ⟨⟨(), ({1} : Finset ℕ).toList.map .corrupt⟩, fun _ => .init, (.empty, s), .init _⟩)
    (stay : ∀ x c, mark x = false → I c → Leaves (I ·.2) ((model caps).answer x c))
    (lose : ∀ p r g, T (some (p, r)) → I g → (model caps).Live g.log true p r →
      ∀ y, ¬ Built g.log id g.state (shown g.shared.2 g.log.Corrupt r.msg) y p r)
    {A : Network} (c : ∀ i, (A i).Calls mark 0) (t : ∀ i, Leaves T (A i)) : chance A = 0 := by
  refine Threshold.Witness.Idle.pr_zero _ _ fun s => ?_
  refine Leaves.bind (leaves_marked stay (c _) (t _) _ (start s)) fun ⟨o, g⟩ ⟨a, i⟩ => ?_
  obtain _ | ⟨p, r⟩ := o
  exacts [id, loses (lose p r g a i)]

/-! ## The calls of a party -/
def isSum : In → Bool | .sum _ => true | _ => false
/-- The place of round 4 of an attempt. -/
def last (a : rounds.At) : Bool := a.1.attempt.isSome && a.1.view.head?.any isSum
/-- A party names no session, and it sends at a place of round 4 only on the reply that opens this round. -/
def stray (opens : Bool) : PCall → Bool
  | .inl (.inr (.name ..)) => true
  | .inr (.send a _) => last a && !opens
  | _ => false
variable {i n : ℕ} {m : Machine} {bad : ℕ → Prop}
attribute [local irreducible] pick digest accepts Attempt.openW Attempt.openCheck Attempt.respond in
theorem step_calls (x : Command τ ⊕ In) : (m.step i n x).Calls (stray (x.elim (fun _ => false) isSum)) 0 := by
  have ask {o α x} {k : _ → Party α} (e : stray o x = false) (h : ∀ r, (k r).Calls (stray o) 0) : (Prog.ask x k).Calls (stray o) 0 :=
    ⟨by rw [e]; rfl, by rw [e]; exact h⟩
  have seq {o α β} {p : Party α} {k : α → Party β} (e : p.Calls (stray o) 0) (h : ∀ r, (k r).Calls (stray o) 0) : (p >>= k).Calls (stray o) 0 :=
    Prog.Calls.bind (a := 0) (b := 0) e h
  have hash {o} (y) : (ora (.hash y)).Calls (stray o) 0 := ask rfl fun _ => trivial
  have dig {o} (pk msg) : (digest (ora <| .hash ·) pk msg).Calls (stray o) 0 := Prog.Calls.digest (k := 0) hash pk msg
  have fetch {o α sid t new} {m : Machine} {k : Option Machine → Party α} (h : ∀ r, (k r).Calls (stray o) 0) :
    (m.fetch sid t new >>= k).Calls (stray o) 0 := seq (ask rfl fun _ => trivial) h
  have keying (o) (m : Machine) (sid t L) : (m.keying i n sid t L).Calls (stray o) 0 := by
    unfold Machine.keying Machine.given
    split
    all_goals repeat' first | trivial | refine ask rfl fun _ => ?_ | dsimp only [Prog.bind] | split
  have batch (o) (m : Machine) (sid t h a L) : (m.batch i n sid t h a L).Calls (stray o) 0 := by
    unfold Machine.batch Machine.given
    split
    all_goals repeat' first | trivial | refine ask rfl fun _ => ?_ | dsimp only [Prog.bind] | split
  have online (m : Machine) (sid a msg c L) : (m.online i n sid a msg c L).Calls (stray (L.head?.any isSum)) 0 := by
    unfold Machine.online
    cases m.loaded sid; · trivial
    refine ask rfl fun _ => ?_
    dsimp only [Prog.bind]
    split
    · refine ask rfl fun _ => ask rfl fun _ => ?_; trivial
    · refine seq (dig ..) fun _ => seq (seq (calls_pick (a := 0) hash ..) fun _ => ?_) fun _ => ?_
      · trivial
      · split; exacts [ask rfl fun _ => trivial, trivial]
    all_goals first | trivial | (refine ask rfl fun _ => ?_; trivial)
  cases x with
  | inl c =>
    simp only [Machine.step]; unfold Machine.start
    split
    case h_4 old _ _ => cases m.stored old; exacts [trivial, fetch fun r => by cases r; exacts [trivial, batch ..]]
    case h_5 => split; exacts [online _ _ _ _ none [], trivial]
    all_goals repeat' first | trivial | exact fetch fun r => by cases r; exacts [trivial, keying ..] | split
  | inr y =>
    simp only [Machine.step]
    split
    · exact keying ..
    · unfold Machine.join Machine.given
      split
      · refine ask rfl fun _ => ?_
        dsimp only [Prog.bind]
        split; exacts [fetch fun r => by cases r; exacts [trivial, ask rfl fun _ => trivial], trivial]
      all_goals repeat' first | trivial | refine ask rfl fun _ => ?_ | dsimp only [Prog.bind] | split
    · exact batch ..
    · exact online _ _ _ _ _ (_ :: _)
    · unfold Machine.gather
      refine seq (ask rfl fun _ => trivial) fun _ => seq (dig ..) fun _ => seq (calls_pick (a := 0) hash ..) fun r => ?_
      cases r
      · trivial
      · refine seq (seq (Prog.Calls.accepts (k := 0) hash _ _ _ _) fun _ => ?_) fun _ => ?_ <;> trivial
    · trivial
abbrev Shared := (Prep × Pair) × Board rounds
abbrev link (bad : ℕ → Prop) (i : ℕ) (y : PCall) (z : Shared) := ((protocol caps).route y).serve ((scheme caps).link bad i) z
theorem fetch_named (c sid t new z) : Leaves (fun r => r.2.1.named = z.1.named ∧ (r.1.isSome → ∃ N, z.1.named sid = some (t, N)))
    ((protocol caps).ideal bad c (.fetch sid t new) z) := by
  obtain ⟨b, s⟩ := z
  obtain _ | i := c
  · exact ⟨rfl, nofun⟩
  simp only [Prep.answer]
  cases q : b.may bad i sid t new with
  | none => exact ⟨rfl, nofun⟩
  | some N =>
    obtain ⟨x, e, q⟩ := Option.bind_eq_some_iff.1 q
    exact Leaves.bind (Leaves.of_forall (fun _ => trivial) _) fun _ _ => ⟨rfl, fun _ => ⟨x.2, e.trans (by rw [← (Option.ite_none_right_eq_some.1 q).1.1])⟩⟩
theorem link_fetch (sid t new) (z : Shared) : Leaves (fun r => r.2.1.1.named = z.1.1.named ∧ (r.1.isSome → ∃ N, z.1.1.named sid = some (t, N)))
    (link bad i (.inl (.inr (.fetch sid t new))) z) :=
  Leaves.bind (Leaves.map _ ((fetch_named (some i) sid t new z.1).mono fun _ h => by exact h)) fun _ => id
/-- What a step keeps: the names, and what party 0 sent at the places of round 4 unless it was asked for this round. -/
def Same (asked : Prop) (z z' : Shared) : Prop := z'.1.1.named = z.1.1.named ∧ (¬ asked → ∀ a, last a → z'.2.sent a 0 = z.2.sent a 0)
theorem step_same {T} (x) (t : Leaves T (m.step i n x)) (z : Shared) : Leaves (fun r => T r.1 ∧ Same (i = 0 ∧ x.elim (fun _ => false) isSum) z r.2)
    ((m.step i n x).serve (link bad i) z) := by
  refine leaves_marked (fun y s e ⟨h₁, h₂⟩ => ?_) (step_calls x) t z ⟨rfl, fun _ _ _ => rfl⟩
  rcases y with (y | _ | ⟨sid, u, new⟩) | y
  · exact fun _ => ⟨h₁, h₂⟩
  · cases e
  · exact Leaves.bind (Leaves.map _ ((fetch_named (some i) sid u new s.1).mono fun _ h => ⟨h.1.trans h₁, h₂⟩)) fun _ => id
  · show Same _ z (ite _ _ _ : _ × Shared).2
    split_ifs
    · exact ⟨h₁, h₂⟩
    refine ⟨h₁, fun q a l => Eq.trans ?_ (h₂ q a l)⟩
    cases y with
    | send a' v =>
      simp only [Board.act]
      split_ifs; swap; · rfl
      refine (put_apply ..).trans (if_neg ?_)
      rintro ⟨rfl, rfl⟩
      simp only [stray, l, Bool.true_and, Bool.not_eq_false'] at e
      exact q ⟨rfl, e⟩
    | release a' => simp only [Board.act]; split; split_ifs <;> rfl; rfl
    | passes a' => simp only [Board.act]; split_ifs <;> rfl
    | _ => rfl
theorem answer_step (I : Config (scheme caps) → Prop) {c x} (h : I c) (s : Leaves (fun r => I ⟨c.log.add (.step i n x r.1.1.1 r.1.1.2),
    update c.state i r.1.2, r.2⟩) (((c.state i).step i n x).serve (link c.log.Corrupt i) c.shared)) :
    Leaves (I ·.2) ((model caps).answer (.step i n x) c) := by
  simp only [Model.answer]
  split_ifs; swap; · exact h
  intro u
  show Leaves _ ((((c.state i).step i n x).via (protocol caps).route).serve ((scheme caps).link c.log.Corrupt i) c.shared >>= _)
  rw [serve_via]
  exact Leaves.bind s fun _ h => by show I _; convert h
theorem answer_other {c : Config (scheme caps)} {x} (h : ∀ i n y, x ≠ .step i n y) : Leaves (fun r => r.2.log = c.log ∧ r.2.state = c.state ∧
    r.2.shared.2.sent = c.shared.2.sent ∧ (r.2.shared.1.1.named = c.shared.1.1.named ∨ ∃ k sid t N, x = .ideal k (.inl (.name sid t N)) ∧
      r.2.shared.1.1.named = update c.shared.1.1.named sid (t, N))) ((model caps).answer x c) := by
  cases x with
  | oracle z => exact fun _ => ⟨rfl, rfl, rfl, .inl rfl⟩
  | step i n x => exact (h _ _ _ rfl).elim
  | corrupt i => simp only [Model.answer, model, capped, Model.static, false_and, if_false]; exact ⟨rfl, rfl, rfl, .inl rfl⟩
  | ideal k y =>
    simp only [Model.answer]
    split_ifs with q; swap; · exact ⟨rfl, rfl, rfl, .inl rfl⟩
    rcases y with (⟨sid, t, N⟩ | ⟨sid, t, new⟩) | y | y
    · have : (c.shared.1.1.name caps c.log.Corrupt sid t N).named = c.shared.1.1.named ∨
          (c.shared.1.1.name caps c.log.Corrupt sid t N).named = update c.shared.1.1.named sid (t, N) := by
        unfold Prep.name; dsimp only; split_ifs; exacts [.inr rfl, .inl rfl]
      cases k <;> exact ⟨rfl, rfl, rfl, this.imp id fun e => ⟨_, _, _, _, rfl, e⟩⟩
    · exact Leaves.map _ (Leaves.map _ ((fetch_named k sid t new c.shared.1).mono fun _ h => ⟨rfl, rfl, rfl, .inl h.1⟩))
    · obtain _ | j := k
      · exact ⟨rfl, rfl, rfl, .inl rfl⟩
      · show Leaves _ (Prog.ret (_, { c with shared := (ite _ _ _ : _ × Shared).2 }))
        rw [if_pos (q j rfl)]; exact ⟨rfl, rfl, rfl, .inl rfl⟩
    · cases y <;> exact ⟨rfl, rfl, rfl, .inl rfl⟩

/-! ## Round 4 is needed -/
theorem silent : Silent := fun A c t => by
  let I (g : Config (scheme caps)) := ¬ g.log.Corrupt 0 ∧ ∀ a, last a → g.shared.2.sent a 0 = none
  refine never (I := I) (fun _ => ⟨by simp [Log.Corrupt], fun _ _ => rfl⟩)
    (fun x g e ⟨h₁, h₂⟩ => ?_) (fun p r g s ⟨h₁, h₂⟩ _ y ⟨sid, a, k, pub, W, Z, _, _, h⟩ => ?_) c t
  · by_cases q : ∀ i n y, x ≠ .step i n y
    · exact (answer_other q).mono fun r ⟨e₁, _, e₃, _⟩ => ⟨e₁ ▸ h₁, e₃ ▸ h₂⟩
    push Not at q
    obtain ⟨i, n, y, rfl⟩ := q
    refine answer_step I ⟨h₁, h₂⟩ ((step_same y (Leaves.of_forall (fun _ => trivial) _) _).mono fun r ⟨_, _, s⟩ =>
      ⟨fun m => h₁ ((List.mem_cons.1 m).resolve_left nofun), fun a l => (s ?_ a l).trans (h₂ a l)⟩)
    rintro ⟨rfl, u⟩
    rcases y with y | y
    · cases u
    · cases y <;> first | exact Bool.noConfusion u | exact Bool.noConfusion e
  · obtain ⟨b, -, -, eS, -, -, w, v, s', z, -, -, -, -, four, -⟩ := h 0 (s _ rfl) h₁
    simp only [shown, Board.look, Channels.total] at four
    split_ifs at four with q
    have := q 0 (by unfold Channels.honest; rw [@mem_filter _ _ (_)]; exact ⟨(eS ▸ s _ rfl : 0 ∈ b.task.S), h₁⟩)
    rw [h₂ _ rfl] at this; cases this

/-! ## A batch is needed -/
/-- The party holds no batch and runs none. -/
def Bare (m : Machine) : Prop := (∀ sid, m.loaded sid = none) ∧ ∀ n sid t o h L, m.runs n ≠ some (.batch sid t o h L)
theorem Bare.set (h : Bare m) {r : Option Run} (e : ∀ sid t o x L, r ≠ some (.batch sid t o x L)) : Bare (m.set n r) :=
  ⟨h.1, fun k _ _ _ _ _ q => by
    by_cases c : k = n
    exacts [e _ _ _ _ _ (by simpa only [Machine.set, c, update_self] using q), h.2 _ _ _ _ _ _ ((update_of_ne c ..).symm.trans q)]⟩
attribute [local irreducible] pick digest assemble in
theorem step_bare (h : Bare m) (x) (hx : ∀ sid old S k, x ≠ .inl (.other (.batch sid old S k))) : Leaves (Bare ·.2) (m.step i n x) := by
  have seq {α} {p : Party α} {k : α → Machine.Result} (h : ∀ a, Leaves (Bare ·.2) (k a)) : Leaves (Bare ·.2) (p >>= k) :=
    Leaves.bind (Leaves.of_forall (fun _ => trivial) p) fun a _ => h a
  have fetch {sid t new} {k : Option Machine → Machine.Result} (no : Leaves (Bare ·.2) (k none))
    (yes : ∀ m', Bare m' → Leaves (Bare ·.2) (k (some m'))) : Leaves (Bare ·.2) (m.fetch sid t new >>= k) := fun r => by
    cases r; exacts [no, yes _ h]
  have keying {m : Machine} (h : Bare m) (sid t L) : Leaves (Bare ·.2) (m.keying i n sid t L) := by
    unfold Machine.keying Machine.given
    dsimp only
    split
    all_goals repeat' first | exact h | exact h.set (r := none) nofun | exact h.set (r := some (.keying ..)) nofun | refine seq fun _ => ?_ | split
  have online {m : Machine} (h : Bare m) (sid a msg c L) : Leaves (Bare ·.2) (m.online i n sid a msg c L) := by
    unfold Machine.online; rw [h.1]; exact h
  cases x with
  | inl c =>
    simp only [Machine.step]; unfold Machine.start
    split
    case h_4 => exact (hx _ _ _ _ rfl).elim
    case h_5 => split; exacts [online (by exact h) .., h]
    all_goals repeat' first | exact h | exact h.set nofun | exact fetch h fun _ h => keying h .. | split
  | inr y =>
    simp only [Machine.step]
    split
    · exact keying h ..
    · unfold Machine.join Machine.given
      split
      · refine seq fun _ => ?_
        split; exacts [fetch h fun _ h _ => h.set nofun, h]
      all_goals repeat' first | exact h | exact h.set (r := none) nofun | refine seq fun _ => ?_ | split
    · rename_i e; exact (h.2 _ _ _ _ _ _ e).elim
    · exact online h ..
    · unfold Machine.gather
      refine seq fun _ => seq fun _ => seq fun r => ?_
      cases r; exacts [h, seq fun _ => h.set (r := none) nofun]
    · exact h
theorem unnamed : Unnamed := fun A c => by
  let I (g : Config (scheme caps)) := (∀ sid old h S k N, g.shared.1.1.named sid ≠ some (.batch old h S k, N)) ∧ ∀ i, Bare (g.state i)
  refine never (T := fun _ => True) (I := I) (fun _ => ⟨nofun, fun _ => ⟨fun _ => rfl, nofun⟩⟩) (fun x g e ⟨h₁, h₂⟩ => ?_)
    (fun p r g _ ⟨_, h₂⟩ ⟨_, _, ⟨sub, le, _⟩, fit, _⟩ y ⟨sid, a, k, pub, W, Z, _, _, h⟩ => ?_) c fun _ => Leaves.of_forall (fun _ => trivial) _
  · by_cases q : ∀ i n y, x ≠ .step i n y
    · refine (answer_other q).mono fun r ⟨_, e₂, _, e₄⟩ => ⟨?_, e₂ ▸ h₂⟩
      obtain e₄ | ⟨_, sid, t, N, rfl, e₄⟩ := e₄ <;> rw [e₄]
      · exact h₁
      · intro j _ _ _ _ _ u
        by_cases c : j = sid
        · subst c; rw [update_self] at u; cases u; cases e
        · exact h₁ _ _ _ _ _ _ ((update_of_ne c ..).symm.trans u)
    push Not at q
    obtain ⟨i, n, y, rfl⟩ := q
    have up {m' z} (b : Bare m') (s : Prep.named z = g.shared.1.1.named) :
        (∀ sid old h S k N, z.named sid ≠ some (.batch old h S k, N)) ∧ ∀ j, Bare (update g.state i m' j) :=
      ⟨s ▸ h₁, fun j => by by_cases c : j = i; exacts [by rw [c, update_self]; exact b, by rw [update_of_ne c]; exact h₂ j]⟩
    refine answer_step I ⟨h₁, h₂⟩ ?_
    by_cases u : ∀ sid old S k, y ≠ .inl (.other (.batch sid old S k))
    · exact (step_same y (step_bare (h₂ i) y u) _).mono fun r ⟨b, s, _⟩ => up b s
    push Not at u
    obtain ⟨sid, old, S, k, rfl⟩ := u
    simp only [Machine.step, Machine.start]
    cases (g.state i).stored old with
    | none => exact up (h₂ i) rfl
    | some x =>
      refine Leaves.bind (link_fetch sid _ false g.shared) fun ⟨f, z⟩ ⟨s, q⟩ => ?_
      cases f with
      | none => exact up (h₂ i) s
      | some f => obtain ⟨N, q⟩ := q rfl; exact (h₁ _ _ _ _ _ _ q).elim
  · obtain ⟨i, hi, cl⟩ : ∃ i ∈ r.signers, g.log.Clean i := by
      by_contra! no
      exact absurd ((card_le_card fun i hi => mem_filter.2 ⟨sub hi, no i hi⟩).trans_lt fit.1) (not_lt.2 le)
    obtain ⟨b, hb, -⟩ := h i hi fun q => cl.2 (party.2 q)
    rw [(h₂ i).1] at hb; cases hb

/-! ## The mute relay -/
theorem held_runs (n) : held.runs n = none := by
  simp only [held, Machine.store, Machine.set, fetched, update_apply]; split_ifs <;> rfl
theorem can_silent {msg : Bytes} {c : Config (scheme caps)} {B : Board rounds} {k k' n notes x p} (F : Fresh B 16)
    (A : At (cmd msg) c k notes held prep0 B) (hx : x.isRight ∧ k' = k ∨ x = .inl (cmd msg k) ∧ n = k ∧ k' = k + 1) (hp : Pair01 p) (r : 16 ≤ rankOf p)
    (h : (((none, []), held), (prep0, 0), B) ∈ (Run0 table (held.step 0 n x) (prep0, 0) B).support) :
    Can table (round n x p) c fun y c' => y = (none, 0) ∧ At (cmd msg) c' k' notes held prep0 B := by
  refine .bind ((can_go (one msg) A hx h).mono fun _ _ ⟨e, A⟩ => .bind ((can_look A _).mono fun _ _ ⟨e', A⟩ => .pure ⟨?_, A⟩))
  have : (B.look bad (.sum p.at)).1 = none := by
    simp only [Board.look, Channels.total, show p.at.2 = {0, 1} from hp.1, honest_eq, mem_singleton, forall_eq, (F p.at r).1,
      Option.isSome_none, Bool.false_eq_true, if_false]
  rw [e, e', this]; rfl
theorem qq (n x) (B : Board rounds) : (((none, []), held), (prep0, 0), B) ∈ (Run0 table (held.step 0 n (.inr x)) (prep0, 0) B).support := by
  simp only [Machine.step, held_runs]; exact mem_pure _
theorem step0 {msg : Bytes} {c : Config (scheme caps)} {B : Board rounds} {k n notes x} (A : At (cmd msg) c k notes held prep0 B) :
    Can table (go n (.inr x)) c fun _ c' => At (cmd msg) c' k notes held prep0 B :=
  (can_go (o := none) (l := []) (m' := held) (b' := prep0) (B' := B) (one msg) A (.inl ⟨rfl, rfl⟩) (qq n x B)).mono fun _ _ h => h.2
theorem vow0 {msg : Bytes} {c : Config (scheme caps)} {B : Board rounds} {k n notes x p} (F : Fresh B 16) (A : At (cmd msg) c k notes held prep0 B) :
    Can table (vow n x p) c fun _ c' => ∃ B', Fresh B' 16 ∧ At (cmd msg) c' k notes held prep0 B' :=
  .bind ((step0 A).mono fun _ _ A => .bind ((can_look A _).mono fun _ _ ⟨_, A⟩ =>
      .bind ((step0 A).mono fun _ _ A => .pure ⟨_, by exact fun a ha => F a ha, A⟩)))
attribute [local irreducible] pick in
theorem can_mute {msg : Bytes} {c : Config (scheme caps)} {B : Board rounds} (F : Fresh B 16) (A : At (cmd msg) c 1 [(0, .key key0)] held prep0 B) :
    Can table (mute key0 0 msg) c fun _ c' => ∃ k, Told (cmd msg) c'.log 4 [(3, .signature (sig0 k)), (0, .key key0)] := by
  have z : (0 : Val) .load = 0 ∧ (0 : Val) .dw = 0 ∧ (0 : Val) .W = 0 ∧ (0 : Val) .masked = 0 ∧ (0 : Val) .z = 0 ∧ (0 : Val) .v = 0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have may : prep0.may bad 0 1 bat false = none := by
    rw [prep0, name0]; simp [Prep.may, Prep.give, Prep.empty]
  refine .bind ((can_silent F A (.inr ⟨rfl, rfl, rfl⟩) (pair1 _ _) (by decide) ?_).mono ?_)
  · simp only [cmd, Machine.step, Machine.start, stored_0, Option.elim]
    refine (PMF.mem_support_bind_iff ..).2 ⟨(none, (prep0, 0), B), (PMF.mem_support_map_iff ..).2 ⟨(none, (prep0, 0)), ?_, rfl⟩, mem_pure _⟩
    have may' := may
    simp only [Prep.answer]
    erw [may']
    exact mem_pure _
  rintro _ _ ⟨rfl, A⟩
  simp only [z]
  refine .bind ((vow0 F A).mono ?_)
  rintro _ _ ⟨B, F, A⟩
  refine .bind ((step0 A).mono fun _ _ A => ?_)
  refine .bind ((can_silent F A (.inr ⟨rfl, rfl, rfl⟩) (pair1 _ _) (by simp [rankOf]) ?_).mono ?_)
  · have no : ¬ ((∃ b ∈ held.loaded 1, b.hold = hold0 ∧ b.task.S = {0, 1}) ∧ ((1, 0) : ℕ × Slot) ∉ held.spent) := fun h => by
      obtain ⟨⟨b, hb, -⟩, -⟩ := h; cases hb
    simp only [cmd, request, Machine.step, Machine.start]
    rw [if_neg no]; exact mem_pure _
  rintro _ _ ⟨rfl, A⟩
  simp only [z]
  refine .bind ((can_silent F A (.inl ⟨rfl, rfl⟩) (pair1 _ _) (by simp [rankOf]) (qq _ _ _)).mono ?_)
  rintro _ _ ⟨rfl, A⟩
  simp only [z]
  refine .bind ((can_silent F A (.inl ⟨rfl, rfl⟩) (pair1 _ _) (by simp [rankOf]) (qq _ _ _)).mono ?_)
  rintro _ _ ⟨rfl, A⟩
  simp only [z]
  refine .bind ((can_silent F A (.inl ⟨rfl, rfl⟩) (pair1 _ _) (by simp [rankOf]) (qq _ _ _)).mono ?_)
  rintro _ _ ⟨rfl, A⟩
  refine .bind ((can_plain (noDraw_pickOn _ _ _) _).mono ?_)
  rintro p _ ⟨-, rfl⟩
  simp only [z, modq_zero, smul_zero, scale_zero, show embed 0 = 0 from funext fun _ => by simp [embed], add_zero]
  refine .bind ((can_go (one msg) A (.inr ⟨rfl, rfl, rfl⟩) (mem_pure _)).mono fun _ _ ⟨_, A⟩ => ?_)
  exact .bind ((can_go (n := 3) (o := none) (l := [.signature (sig0 (pick0 0).offset)]) (m' := (held.set 3 (Run.gathering key0 msg)).set 3 none)
    (b' := prep0) (B' := B) (one msg) A (.inl ⟨rfl, rfl⟩) (mem_of_eq (by simp only [Machine.step, set_runs]; exact g₁ ..))).mono
    fun _ _ ⟨_, A⟩ => .pure ⟨(pick0 0).offset, A.told⟩)
variable {msg : Bytes}
theorem skips : ∀ msg, 0 < (model caps).adv (.random Oracle.law) {1} (model caps).delivered (muteRelay msg) := fun msg => adv_pos (cmd := cmd msg) fun _ c A => by
  refine .bind ((can_keygen (one msg) rfl A).mono ?_)
  rintro _ c ⟨rfl, B, F, A⟩
  refine .bind ((can_mute F A).mono fun _ c ⟨k, T⟩ => .pure ?_)
  have notes (y) : y ∈ c.log.notes 0 3 ↔ y = .signature (sig0 k) := by
    have := T.noted 0 3 y
    simp only [List.mem_cons, Prod.mk.injEq, true_and, List.not_mem_nil, or_false,
      show (3 = 0) = False from by decide, false_and] at this
    rw [← this, Log.notes, List.mem_flatMap]
    constructor
    · rintro ⟨_ | _, h, m⟩
      · dsimp only at m; split_ifs at m with e
        · obtain ⟨rfl, rfl⟩ := e; exact ⟨_, _, _, h, m⟩
        · cases m
      · cases m
    · rintro ⟨x, o, n, h, m⟩; exact ⟨_, h, by simpa using m⟩
  have clean {x : ℕ} (h : ¬ bad x) : c.log.Clean x := ⟨party.2 trivial, fun q => h (T.corrupt ▸ party.1 q)⟩
  have live : (model caps).Live c.log true ⟨hold0, 0, 3⟩ (request key0 msg) := by
    refine ⟨T.corrupt ▸ by simp [bad], (T.started ..).2 ⟨rfl, by decide, rfl⟩, ⟨Subset.rfl, le_rfl, fun x hx cl => ?_, .inl rfl⟩,
      bears fun x p => by_contra fun b => p (clean b), protects T (by decide) (by simp) _, .first⟩
    obtain rfl : x = 0 := (mem_insert.1 hx).resolve_right fun e => cl.2 (party.2 (T.corrupt ▸ mem_singleton.1 e))
    refine ⟨.inr (party.2 ⟨0, _, .inl ((T.started ..).2 ⟨rfl, by decide, rfl⟩), (T.noted ..).2 ⟨rfl, by simp [request]⟩⟩), fun p => ?_,
      party.2 ⟨2, (T.started ..).2 ⟨rfl, by decide, rfl⟩⟩, nofun⟩
    obtain ⟨n, p⟩ := party.1 p; simpa using ((T.noted ..).1 p).2
  exact mem_then True (mem_then _ (mem_mapM _ fun y m => by obtain rfl := (notes y).1 m; exact mem_of_eq (fixed_verify k))
    (mem_true ⟨True, List.mem_map.2 ⟨_, (notes _).2 rfl, rfl⟩, trivial⟩)) (mem_true ⟨live, trivial⟩)
theorem mute_calls (msg i) : (muteRelay msg i).Calls namesBatch 0 := by
  have seq {α β} {p : Relay α} {k : α → Relay β} (e : p.Calls namesBatch 0) (h : ∀ r, (k r).Calls namesBatch 0) : (p >>= k).Calls namesBatch 0 :=
    Prog.Calls.bind (a := 0) (b := 0) e h
  have g (n x) : (go n x).Calls namesBatch 0 := ⟨le_rfl, fun _ => trivial⟩
  have l (y) : (look y).Calls namesBatch 0 := ⟨le_rfl, fun _ => trivial⟩
  have r (n x p) : (round n x p).Calls namesBatch 0 := seq (g ..) fun _ => seq (l _) fun _ => trivial
  have v (n x p) : (vow n x p).Calls namesBatch 0 := seq (g ..) fun _ => seq (l _) fun _ => seq (g ..) fun _ => trivial
  have k : keygen.Calls namesBatch 0 := seq (p := name 0 gen) ⟨le_rfl, fun _ => trivial⟩ fun _ => seq (r ..) fun _ => seq (r ..) fun _ =>
    seq (v ..) fun _ => seq (r ..) fun _ => seq (v ..) fun _ => seq (g ..) fun _ => trivial
  exact seq k fun _ => seq (seq (r ..) fun _ => seq (v ..) fun _ => seq (g ..) fun _ => seq (r ..) fun _ => seq (r ..) fun _ => seq (r ..) fun _ =>
    seq (r ..) fun _ => seq (Prog.Calls.via (o := fun _ => false) (k := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (.none _ 0)) fun _ =>
    seq (g ..) fun _ => seq (g ..) fun _ => trivial) fun _ => trivial
theorem mute_fails : Mute := fun msg => ⟨skips msg, unnamed _ fun i => (mute_calls msg i).map⟩
end MoulinUnaided.Witness.Stops
