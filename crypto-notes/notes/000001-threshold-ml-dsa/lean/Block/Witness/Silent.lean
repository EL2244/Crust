import Block.Witness.Main
import MoulinUnaided.Proof.Pick
import Common.Threshold.Proof.Simulate
import Common.Threshold.Proof.Idle
/-! # The goal of `Delivers` fails with a silent signer

These are the controls of `Witness.Delivers`, at any kit. A network that names no block never meets the goal, and neither does
one that asks for no coin, one that has no party join a session, or one that never hands party 0 the reply that opens round 4. No party ever holds a block on
another coin than the one drawn for its session. The relay less its naming line leaves party 0 silent after the coin. It still
meets the plain goal `Model.delivered` on the path of zeros, and it never meets the goal of `Delivers`. -/
noncomputable section
namespace Block.Witness.Stops
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function Middle
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]

abbrev Network := Adversary (scheme caps) (Option (Session τ × Request τ))
/-- The chance to meet the goal of `Delivers`. -/
def chance (A : Network) : ℝ := (model caps).adv (.random Oracle.law) {1} built A
/-- The moves that name a block, those that ask for a coin, those that have a party join a session, and those that hand party 0 the reply before round 4. -/
def namesBatch : Move (scheme caps) → Bool | .ideal _ (.inl (.name _ (.batch ..) _)) => true | _ => false
def asksCoin : Move (scheme caps) → Bool | .ideal _ (.inl (.coin _)) => true | _ => false
def isCoin : Command τ ⊕ In → Bool | .inl (.other (.coin ..)) => true | _ => false
def joins : Move (scheme caps) → Bool | .step _ _ x => isCoin x | _ => false
def opensLast : Move (scheme caps) → Bool | .step 0 _ (.inr (.sum _)) => true | _ => false
/-- The relay of `sign` less the line that names the block. It does not stop, and it reads each missing sum as 0. -/
def mute (a : Slot) (key : Key) (dq : Vec 5 ℤ) (msg : Bytes) : Relay Unit := do
  let _ ← go 1 (.inl (.other (.coin 1 0))); let k ← coin 1
  let t := Task.batch 0 ⟨key, com⟩ {0, 1} k
  let (_, d) ← round 2 (.inl (.other (.batch 1 0 {0, 1} k))) ⟨1, t, none, []⟩
  let y := In.loaded (d .load) (d .dw)
  vow 2 y ⟨1, t, none, [y]⟩; let _ ← go 2 (.inr .go)
  let (_, w) ← round 3 (.inl (.sign (request key msg a))) ⟨1, t, some (a, msg), [y]⟩
  let (_, v) ← round 3 (.inr (.W (w .W))) ⟨1, t, some (a, msg), [.W (w .W), y]⟩
  let (_, s) ← round 3 (.inr (.v (v .v))) ⟨1, t, some (a, msg), [.v (v .v), .W (w .W), y]⟩
  let (_, z) ← round 3 (.inr (.sum (s .masked))) ⟨1, t, some (a, msg), [.sum (s .masked), .v (v .v), .W (w .W), y]⟩
  let p ← (Core.pickOn call key msg (unpack (w .W))).via oracle
  let own := embed (scale ((p.map (·.c)).getD 0) (lagrange Fq {0, 1} {0, 1} 1 • modq dq))
  let _ ← go 4 (.inl (.coordinate (request key msg a))); let _ ← go 4 (.inr (.last 0 (w .W) (z .z + own)))
def muteRelay (a : Slot) (msg : Bytes) : Adversary (scheme caps) (Session τ × Request τ) := fun _ => do
  let (key, dq) ← keygen; mute a key dq msg; pure (⟨⟨key, com⟩, 0, 4⟩, request key msg a)
/-- A party holds a block whose task names another coin than the one drawn for its session, or a session with no coin. -/
def astray {α : Type} : Goal (scheme caps) α := fun _ g => pure (∃ i sid b o h S k, (g.state i).loaded sid = some b ∧
  b.task = .batch o h S k ∧ g.shared.1.1.coins.lookup sid ≠ some k)
section
omit kit
/-- **No block, no signature.** -/
def Unnamed : Prop := ∀ [Kit] (A : Network), (∀ i, (A i).Calls namesBatch 0) → chance A = 0
/-- **No coin, no signature**, whichever blocks the network names. -/
def Untossed : Prop := ∀ [Kit] (A : Network), (∀ i, (A i).Calls asksCoin 0) → chance A = 0
/-- **No join, no signature**, whichever coins the network asks for. -/
def Unjoined : Prop := ∀ [Kit] (A : Network), (∀ i, (A i).Calls joins 0) → chance A = 0
/-- **A block is made on the drawn coin alone.** -/
def Drawn : Prop := ∀ [Kit] α (A : Adversary (scheme caps) α), (model caps).adv (.random Oracle.law) {1} astray A = 0
/-- **Round 4 of party 0 is needed** for each request that it signs. -/
def Silent : Prop := ∀ [Kit] (A : Network), (∀ i, (A i).Calls opensLast 0) → (∀ i, Leaves (∀ x ∈ ·, 0 ∈ x.2.signers) (A i)) → chance A = 0
/-- **The goal tells the mute relay from the honest one**, which the plain goal does not. -/
def Mute : Prop := ∀ [Kit] a msg, 0 < (model caps).adv (.random Oracle.law) {1} (model caps).delivered (muteRelay a msg) ∧
  chance (fun i => some <$> muteRelay a msg i) = 0
end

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
/-- A party names no session, it asks for no coin, it joins a session only on that command, and it sends at a place of round 4 only on the reply that
opens this round. -/
def stray (tosses opens : Bool) : PCall → Bool
  | .inl (.inr (.name ..)) | .inl (.inr (.coin _)) => true
  | .inl (.inr (.join _)) => !tosses
  | .inr (.send a _) => last a && !opens
  | _ => false
variable {i n : ℕ} {m : Machine} {bad : ℕ → Prop}
attribute [local irreducible] pick digest accepts Attempt.openW Attempt.openCheck Attempt.respond in
theorem step_calls (x : Command τ ⊕ In) {tc : Bool} (hc : isCoin x = tc) : (m.step i n x).Calls (stray tc (x.elim (fun _ => false) isSum)) 0 := by
  have ask {o α x} {k : _ → Party α} (e : stray tc o x = false) (h : ∀ r, (k r).Calls (stray tc o) 0) : (Prog.ask x k).Calls (stray tc o) 0 :=
    ⟨by rw [e]; rfl, by rw [e]; exact h⟩
  have seq {o α β} {p : Party α} {k : α → Party β} (e : p.Calls (stray tc o) 0) (h : ∀ r, (k r).Calls (stray tc o) 0) : (p >>= k).Calls (stray tc o) 0 :=
    Prog.Calls.bind (a := 0) (b := 0) e h
  have hash {o} (y) : (ora (.hash y)).Calls (stray tc o) 0 := ask rfl fun _ => trivial
  have dig {o} (pk msg) : (digest (ora <| .hash ·) pk msg).Calls (stray tc o) 0 := Prog.Calls.digest (k := 0) hash pk msg
  have fetch {o α sid t new} {m : Machine} {k : Option Machine → Party α} (h : ∀ r, (k r).Calls (stray tc o) 0) :
    (m.fetch sid t new >>= k).Calls (stray tc o) 0 := seq (ask rfl fun _ => trivial) h
  have keying (o) (m : Machine) (sid t L) : (m.keying i n sid t L).Calls (stray tc o) 0 := by
    unfold Machine.keying Machine.given
    split
    all_goals repeat' first | trivial | refine ask rfl fun _ => ?_ | dsimp only [Prog.bind] | split
  have batch (o) (m : Machine) (sid t h a L) : (m.batch i n sid t h a L).Calls (stray tc o) 0 := by
    unfold Machine.batch Machine.given
    split
    all_goals repeat' first | trivial | refine ask rfl fun _ => ?_ | dsimp only [Prog.bind] | split
  have online (m : Machine) (sid a msg c L) : (m.online i n sid a msg c L).Calls (stray tc (L.head?.any isSum)) 0 := by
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
    case h_4 => split; exacts [seq (ask (hc ▸ rfl) fun _ => trivial) fun _ => trivial, trivial]
    case h_5 old _ _ => cases m.stored old; exacts [trivial, fetch fun r => by cases r; exacts [trivial, batch ..]]
    case h_6 => split; exacts [online _ _ _ _ none [], trivial]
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
theorem fetch_named (c sid t new z) : Leaves (fun r => (r.2.1.named = z.1.named ∧ r.2.1.coins = z.1.coins ∧ r.2.1.joined = z.1.joined) ∧ (r.1.isSome → ∃ N, z.1.named sid = some (t, N)))
    ((protocol caps).ideal bad c (.fetch sid t new) z) := by
  obtain ⟨b, s⟩ := z
  obtain _ | i := c
  · exact ⟨⟨rfl, rfl, rfl⟩, nofun⟩
  simp only [Prep.answer]
  cases q : b.may bad i sid t new with
  | none => exact ⟨⟨rfl, rfl, rfl⟩, nofun⟩
  | some N =>
    obtain ⟨x, e, q⟩ := Option.bind_eq_some_iff.1 q
    exact Leaves.bind (Leaves.of_forall (fun _ => trivial) _) fun _ _ => ⟨⟨rfl, rfl, rfl⟩, fun _ => ⟨x.2, e.trans (by rw [← (Option.ite_none_right_eq_some.1 q).1.1])⟩⟩
theorem join_named (c sid z) : Leaves (fun r => r.2.1.named = z.1.named ∧ r.2.1.coins = z.1.coins ∧
    ((∀ i ∈ c, bad i) → r.2.1.joined = z.1.joined)) ((protocol caps).ideal bad c (.join sid) z) := by
  obtain ⟨b, s⟩ := z
  have : ∀ b' : Prep, b' = (if ∃ i ∈ c, ¬ bad i then b.join sid else b) →
      b'.named = b.named ∧ b'.coins = b.coins ∧ ((∀ i ∈ c, bad i) → b'.joined = b.joined) := by
    rintro _ rfl
    split_ifs with h
    exacts [⟨rfl, rfl, fun q => let ⟨i, hi, n⟩ := h; (n (q i hi)).elim⟩, ⟨rfl, rfl, fun _ => rfl⟩]
  cases c <;> exact this _ rfl
theorem coin_named (c sid z) : Leaves (fun r => r.2.1.named = z.1.named ∧ r.2.1.joined = z.1.joined ∧ (r.2.1.coins = z.1.coins ∨
    z.1.Tosses caps sid ∧ ∃ k, r.2.1.coins = z.1.coins ++ [(sid, k)])) ((protocol caps).ideal bad c (.coin sid) z) := by
  obtain ⟨b, s⟩ := z
  by_cases h : b.Tosses caps sid
  · rw [show (protocol caps).ideal bad c (.coin sid) (b, s) = _ from by cases c <;> exact if_pos h]
    exact fun k => ⟨rfl, rfl, .inr ⟨h, k, rfl⟩⟩
  · rw [show (protocol caps).ideal bad c (.coin sid) (b, s) = _ from by cases c <;> exact if_neg h]
    exact ⟨rfl, rfl, .inl rfl⟩
theorem link_fetch (sid t new) (z : Shared) : Leaves (fun r => r.1.isSome → ∃ N, z.1.1.named sid = some (t, N))
    (link bad i (.inl (.inr (.fetch sid t new))) z) :=
  Leaves.bind (Leaves.map _ ((fetch_named (some i) sid t new z.1).mono fun _ h => by exact h.2)) fun _ => id
/-- What a step keeps: the names, what party 0 sent at the places of round 4 unless it was asked for this round, the coins, and the
joined sessions unless the step joins one. -/
def Same (asked : Prop) (tosses : Bool) (z z' : Shared) : Prop := z'.1.1.named = z.1.1.named ∧
  (¬ asked → ∀ a, last a → z'.2.sent a 0 = z.2.sent a 0) ∧ z'.1.1.coins = z.1.1.coins ∧ (tosses = false → z'.1.1.joined = z.1.1.joined)
theorem step_same {T} (x) (t : Leaves T (m.step i n x)) (z : Shared) : Leaves (fun r => T r.1 ∧ Same (i = 0 ∧ x.elim (fun _ => false) isSum) (isCoin x) z r.2)
    ((m.step i n x).serve (link bad i) z) := by
  refine leaves_marked (fun y s e ⟨h₁, h₂, h₃, h₄⟩ => ?_) (step_calls x rfl) t z ⟨rfl, fun _ _ _ => rfl, rfl, fun _ => rfl⟩
  rcases y with (y | _ | ⟨sid, u, new⟩ | sid | _) | y
  · exact fun _ => ⟨h₁, h₂, h₃, h₄⟩
  · cases e
  · exact Leaves.bind (Leaves.map _ ((fetch_named (some i) sid u new s.1).mono fun _ h =>
      ⟨h.1.1.trans h₁, h₂, h.1.2.1.trans h₃, fun q => h.1.2.2.trans (h₄ q)⟩)) fun _ => id
  · exact Leaves.bind (Leaves.map _ ((join_named (some i) sid s.1).mono fun _ h =>
      ⟨h.1.trans h₁, h₂, h.2.1.trans h₃, fun q => by rw [q] at e; cases e⟩)) fun _ => id
  · cases e
  · show Same _ _ z (ite _ _ _ : _ × Shared).2
    split_ifs
    · exact ⟨h₁, h₂, h₃, h₄⟩
    refine ⟨h₁, fun q a l => Eq.trans ?_ (h₂ q a l), h₃, h₄⟩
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
    r.2.shared.2.sent = c.shared.2.sent ∧ r.2.shared.1.1.joined = c.shared.1.1.joined ∧ (r.2.shared.1.1.coins = c.shared.1.1.coins ∨
      ∃ k sid v, x = .ideal k (.inl (.coin sid)) ∧ c.shared.1.1.Tosses caps sid ∧ r.2.shared.1.1.coins = c.shared.1.1.coins ++ [(sid, v)]) ∧
    (r.2.shared.1.1.named = c.shared.1.1.named ∨
      ∃ k sid t N, x = .ideal k (.inl (.name sid t N)) ∧ c.shared.1.1.named sid = none ∧ c.shared.1.1.Tossed sid t ∧ r.2.shared.1.1.named = update c.shared.1.1.named sid (t, N))) ((model caps).answer x c) := by
  cases x with
  | oracle z => exact fun _ => ⟨rfl, rfl, rfl, rfl, .inl rfl, .inl rfl⟩
  | step i n x => exact (h _ _ _ rfl).elim
  | corrupt i => simp only [Model.answer, model, capped, Model.static, false_and, if_false]; exact ⟨rfl, rfl, rfl, rfl, .inl rfl, .inl rfl⟩
  | ideal k y =>
    simp only [Model.answer]
    split_ifs with q; swap; · exact ⟨rfl, rfl, rfl, rfl, .inl rfl, .inl rfl⟩
    rcases y with (⟨sid, t, N⟩ | ⟨sid, t, new⟩ | sid | sid) | y | y
    · have : ((c.shared.1.1.name caps c.log.Corrupt sid t N).joined = c.shared.1.1.joined ∧
          (c.shared.1.1.name caps c.log.Corrupt sid t N).coins = c.shared.1.1.coins) ∧
          ((c.shared.1.1.name caps c.log.Corrupt sid t N).named = c.shared.1.1.named ∨ c.shared.1.1.named sid = none ∧
            c.shared.1.1.Tossed sid t ∧ (c.shared.1.1.name caps c.log.Corrupt sid t N).named = update c.shared.1.1.named sid (t, N)) := by
        unfold Prep.name; dsimp only; split_ifs with v; exacts [⟨⟨rfl, rfl⟩, .inr ⟨v.1, v.2.2.2, rfl⟩⟩, ⟨⟨rfl, rfl⟩, .inl rfl⟩]
      cases k <;> exact ⟨rfl, rfl, rfl, this.1.1, .inl this.1.2, this.2.imp id fun e => ⟨_, _, _, _, rfl, e⟩⟩
    · exact Leaves.map _ (Leaves.map _ ((fetch_named k sid t new c.shared.1).mono fun _ h => ⟨rfl, rfl, rfl, h.1.2.2, .inl h.1.2.1, .inl h.1.1⟩))
    · exact Leaves.map _ (Leaves.map _ ((join_named k sid c.shared.1).mono fun _ h => ⟨rfl, rfl, rfl, h.2.2 q, .inl h.2.1, .inl h.1⟩))
    · exact Leaves.map _ (Leaves.map _ ((coin_named (bad := c.log.Corrupt) k sid c.shared.1).mono fun _ h =>
        ⟨rfl, rfl, rfl, h.2.1, h.2.2.imp id fun ⟨t, v, e⟩ => ⟨_, _, v, rfl, t, e⟩, .inl h.1⟩))
    · obtain _ | j := k
      · exact ⟨rfl, rfl, rfl, rfl, .inl rfl, .inl rfl⟩
      · show Leaves _ (Prog.ret (_, { c with shared := (ite _ _ _ : _ × Shared).2 }))
        rw [if_pos (q j rfl)]; exact ⟨rfl, rfl, rfl, rfl, .inl rfl, .inl rfl⟩
    · cases y <;> exact ⟨rfl, rfl, rfl, rfl, .inl rfl, .inl rfl⟩

/-! ## Round 4 is needed -/
omit kit in
theorem silent : Silent := fun A c t => by
  let I (g : Config (scheme caps)) := ¬ g.log.Corrupt 0 ∧ ∀ a, last a → g.shared.2.sent a 0 = none
  refine never (I := I) (fun _ => ⟨by simp [Log.Corrupt], fun _ _ => rfl⟩)
    (fun x g e ⟨h₁, h₂⟩ => ?_) (fun p r g s ⟨h₁, h₂⟩ _ y ⟨sid, a, pub, W, Z, _, _, h⟩ => ?_) c t
  · by_cases q : ∀ i n y, x ≠ .step i n y
    · exact (answer_other q).mono fun r ⟨e₁, _, e₃, _⟩ => ⟨e₁ ▸ h₁, e₃ ▸ h₂⟩
    push Not at q
    obtain ⟨i, n, y, rfl⟩ := q
    refine answer_step I ⟨h₁, h₂⟩ ((step_same y (Leaves.of_forall (fun _ => trivial) _) _).mono fun r ⟨_, _, s, _⟩ =>
      ⟨fun m => h₁ ((List.mem_cons.1 m).resolve_left nofun), fun a l => (s ?_ a l).trans (h₂ a l)⟩)
    rintro ⟨rfl, u⟩
    rcases y with y | y
    · cases u
    · cases y <;> first | exact Bool.noConfusion u | exact Bool.noConfusion e
  · obtain ⟨b, -, -, eS, -, w, v, s', z, -, -, -, -, four, -⟩ := h 0 (s _ rfl) h₁
    simp only [shown, Board.look, Channels.total] at four
    split_ifs at four with q
    have := q 0 (by unfold Channels.honest; rw [@mem_filter _ _ (_)]; exact ⟨(eS ▸ s _ rfl : 0 ∈ b.task.S), h₁⟩)
    rw [h₂ _ rfl] at this; cases this

/-! ## A block and its coin are needed -/
/-- Each block that the party holds or runs meets `P`. -/
def Only (P : ℕ → Task → Prop) (m : Machine) : Prop :=
  (∀ sid l, m.loaded sid = some l → P sid l.task) ∧ ∀ n sid t o h L, m.runs n = some (.batch sid t o h L) → P sid t
variable {P P' : ℕ → Task → Prop}
theorem Only.mono (h : Only P m) (e : ∀ sid t, P sid t → P' sid t) : Only P' m :=
  ⟨fun _ _ q => e _ _ (h.1 _ _ q), fun _ _ _ _ _ _ q => e _ _ (h.2 _ _ _ _ _ _ q)⟩
theorem Only.set (h : Only P m) {r : Option Run} (e : ∀ sid t o x L, r = some (.batch sid t o x L) → P sid t) : Only P (m.set n r) :=
  ⟨h.1, fun k _ _ _ _ _ q => by
    by_cases c : k = n
    exacts [e _ _ _ _ _ (by simpa only [Machine.set, c, update_self] using q), h.2 _ _ _ _ _ _ ((update_of_ne c ..).symm.trans q)]⟩
theorem seq_only {α} {p : Party α} {k : α → Machine.Result} (h : ∀ a, Leaves (Only P ·.2) (k a)) : Leaves (Only P ·.2) (p >>= k) :=
  Leaves.bind (Leaves.of_forall (fun _ => trivial) p) fun a _ => h a
theorem batch_only (h : Only P m) {sid t} (p : P sid t) (o x L) : Leaves (Only P ·.2) (m.batch i n sid t o x L) := by
  have next (L) : Only P (m.set n (Run.batch sid t o x L)) := h.set fun _ _ _ _ _ e => by cases e; exact p
  have load (D dw) : Only P { m.set n none with loaded := update m.loaded sid (some ⟨t, n, o, x, D, dw⟩) } :=
    ⟨fun s l e => by
      by_cases c : s = sid
      · subst c; cases (update_self ..).symm.trans e; exact p
      · exact h.1 _ _ ((update_of_ne c ..).symm.trans e), (h.set (r := none) nofun).2⟩
  unfold Machine.batch Machine.given
  dsimp only
  split
  all_goals repeat' first | exact h | exact next _ | exact load _ _ | refine seq_only fun _ => ?_ | split
attribute [local irreducible] pick digest assemble Attempt.openV in
theorem step_only (h : Only P m) (x) (hx : ∀ sid old S k, x ≠ .inl (.other (.batch sid old S k))) : Leaves (Only P ·.2) (m.step i n x) := by
  have fetch {sid t new} {k : Option Machine → Machine.Result} (no : Leaves (Only P ·.2) (k none))
    (yes : ∀ m', Only P m' → Leaves (Only P ·.2) (k (some m'))) : Leaves (Only P ·.2) (m.fetch sid t new >>= k) := fun r => by
    cases r; exacts [no, yes _ h]
  have keying {m : Machine} (h : Only P m) (sid t L) : Leaves (Only P ·.2) (m.keying i n sid t L) := by
    unfold Machine.keying Machine.given
    dsimp only
    split
    all_goals repeat' first | exact h | exact h.set (r := none) nofun | exact h.set (r := some (.keying ..)) nofun | refine seq_only fun _ => ?_ | split
  have online {m : Machine} (h : Only P m) (sid a msg c L) : Leaves (Only P ·.2) (m.online i n sid a msg c L) := by
    unfold Machine.online
    cases m.loaded sid; · exact h
    refine seq_only fun _ => ?_
    dsimp only
    split
    all_goals repeat' first | exact h | exact h.set (r := none) nofun | exact h.set (r := some (.online ..)) nofun | refine seq_only fun _ => ?_ | split
  cases x with
  | inl c =>
    simp only [Machine.step]; unfold Machine.start
    split
    case h_4 => split; exacts [seq_only fun _ => h, h]
    case h_5 => exact (hx _ _ _ _ rfl).elim
    case h_6 => split; exacts [online (by exact h) .., h]
    all_goals repeat' first | exact h | exact h.set nofun | exact fetch h fun _ h => keying h .. | split
  | inr y =>
    simp only [Machine.step]
    split
    · exact keying h ..
    · unfold Machine.join Machine.given
      split
      · refine seq_only fun _ => ?_
        split; exacts [fetch h fun _ h _ => h.set nofun, h]
      all_goals repeat' first | exact h | exact h.set (r := none) nofun | refine seq_only fun _ => ?_ | split
    · rename_i e; exact batch_only h (h.2 _ _ _ _ _ _ e) ..
    · exact online h ..
    · unfold Machine.gather
      refine seq_only fun _ => seq_only fun _ => seq_only fun r => ?_
      cases r; exacts [h, seq_only fun _ => h.set (r := none) nofun]
    · exact h
/-- The task is a block that was named for the session. -/
def NamedBlock (b : Prep) (sid : ℕ) (t : Task) : Prop := (∃ o h S k, t = .batch o h S k) ∧ ∃ N, b.named sid = some (t, N)
/-- Each named block holds the coin of its session, and parties hold named blocks alone. -/
def Tied (g : Config (scheme caps)) : Prop :=
  (∀ sid t N, g.shared.1.1.named sid = some (t, N) → g.shared.1.1.Tossed sid t) ∧ ∀ i, Only (NamedBlock g.shared.1.1) (g.state i)
theorem tossed_mono {b b' : Prep} (h : ∀ s k, b.coins.lookup s = some k → b'.coins.lookup s = some k) {sid t} (q : b.Tossed sid t) :
    b'.Tossed sid t := by cases t; exacts [trivial, trivial, h _ _ q]
theorem tied_init (w s) : Tied ⟨w, fun _ => .init, (.empty, s), .init _⟩ := ⟨nofun, fun _ => ⟨nofun, nofun⟩⟩
theorem tied (x) (g : Config (scheme caps)) (T : Tied g) : Leaves (Tied ·.2) ((model caps).answer x g) := by
  obtain ⟨h₁, h₂⟩ := T
  by_cases q : ∀ i n y, x ≠ .step i n y
  · refine (answer_other q).mono fun r ⟨_, e₂, _, _, e₃, e₄⟩ => ?_
    have up {sid t} (p : g.shared.1.1.Tossed sid t) : r.2.shared.1.1.Tossed sid t := tossed_mono (fun _ _ e => by
      obtain e₃ | ⟨_, _, _, -, -, e₃⟩ := e₃ <;> rw [e₃]
      exacts [e, by rw [List.lookup_append, e]; rfl]) p
    obtain e₄ | ⟨_, sid, t, N, -, new, ok, e₄⟩ := e₄
    · exact ⟨fun _ _ _ e => up (h₁ _ _ _ (e₄ ▸ e)), fun i => e₂ ▸ (h₂ i).mono fun _ _ p => ⟨p.1, e₄ ▸ p.2⟩⟩
    · refine ⟨fun j _ _ u => ?_, fun i => e₂ ▸ (h₂ i).mono fun j _ p => ⟨p.1, p.2.imp fun _ e => ?_⟩⟩
      · rw [e₄] at u
        by_cases c : j = sid
        · subst c; rw [update_self] at u; cases u; exact up ok
        · exact up (h₁ _ _ _ ((update_of_ne c ..).symm.trans u))
      · rw [e₄]; exact (update_of_ne (fun c => by rw [c, new] at e; cases e) ..).trans e
  push Not at q
  obtain ⟨i, n, y, rfl⟩ := q
  have own : Leaves (fun r => Only (NamedBlock g.shared.1.1) r.1.2) (((g.state i).step i n y).serve (link g.log.Corrupt i) g.shared) := by
    by_cases u : ∀ sid old S k, y ≠ .inl (.other (.batch sid old S k))
    · exact (step_same y (step_only (h₂ i) y u) _).mono fun _ h => h.1
    push Not at u
    obtain ⟨sid, old, S, k, rfl⟩ := u
    simp only [Machine.step, Machine.start]
    cases (g.state i).stored old with
    | none => exact h₂ i
    | some x =>
      refine Leaves.bind (link_fetch sid _ false g.shared) fun ⟨f, z⟩ q => ?_
      cases f with
      | none => exact h₂ i
      | some f =>
        exact (Threshold.Witness.Idle.lv_serve (fun _ => True) (link g.log.Corrupt i) (fun _ _ _ => Leaves.of_forall (fun _ => trivial) _) _ z
          (batch_only (i := i) (n := n) (m := fetched (g.state i) sid false f) (h₂ i) ⟨⟨_, _, _, _, rfl⟩, q rfl⟩ old x.hold []) trivial).mono
          fun _ h => h.1
  refine answer_step Tied ⟨h₁, h₂⟩ ((own.and (step_same y (Leaves.of_forall (fun _ => trivial) _) _)).mono fun r ⟨b, _, s, _, c, _⟩ =>
    ⟨fun _ _ _ e => tossed_mono (fun _ _ e => c ▸ e) (h₁ _ _ _ (s ▸ e)), fun j => Only.mono (P := NamedBlock g.shared.1.1) ?_ fun _ _ p => ⟨p.1, s ▸ p.2⟩⟩)
  show Only _ (update g.state i r.1.2 j)
  by_cases c : j = i
  exacts [by rw [c, update_self]; exact b, by rw [update_of_ne c]; exact h₂ j]
/-- The goal needs a named block. -/
theorem needs {p r y} {g : Config (scheme caps)} (T : Tied g) (live : (model caps).Live g.log true p r)
    (h : Built g.log id g.state (shown g.shared.2 g.log.Corrupt r.msg) y p r) : ∃ sid t, NamedBlock g.shared.1.1 sid t := by
  obtain ⟨_, _, ⟨sub, le, _⟩, fit, _⟩ := live
  obtain ⟨sid, a, pub, W, Z, _, _, h⟩ := h
  obtain ⟨i, hi, cl⟩ : ∃ i ∈ r.signers, g.log.Clean i := by
    by_contra! no
    exact absurd ((card_le_card fun i hi => mem_filter.2 ⟨sub hi, no i hi⟩).trans_lt fit.1) (not_lt.2 le)
  obtain ⟨b, hb, -⟩ := h i hi fun q => cl.2 (party.2 q)
  exact ⟨_, _, (T.2 i).1 _ _ hb⟩
omit kit in
theorem unnamed : Unnamed := fun A c => by
  let I (g : Config (scheme caps)) := ∀ sid t, ¬ NamedBlock g.shared.1.1 sid t
  refine never (T := fun _ => True) (I := fun g => Tied g ∧ I g) (fun _ => ⟨tied_init _ _, fun _ _ h => nomatch h.2⟩)
    (fun x g e ⟨T, h⟩ => (tied x g T).and ?_) (fun p r g _ ⟨T, h⟩ live y b => let ⟨_, _, q⟩ := needs T live b; h _ _ q) c
    fun _ => Leaves.of_forall (fun _ => trivial) _
  by_cases q : ∀ i n y, x ≠ .step i n y
  · refine (answer_other q).mono fun r ⟨_, _, _, _, _, e₄⟩ j t ⟨⟨_, _, _, _, b⟩, N, u⟩ => ?_
    obtain e₄ | ⟨_, sid, t, N, rfl, -, -, e₄⟩ := e₄ <;> rw [e₄] at u
    · exact h _ _ ⟨⟨_, _, _, _, b⟩, N, u⟩
    · by_cases c : j = sid
      · subst c b; rw [update_self] at u; cases u; cases e
      · exact h _ _ ⟨⟨_, _, _, _, b⟩, _, (update_of_ne c ..).symm.trans u⟩
  push Not at q
  obtain ⟨i, n, y, rfl⟩ := q
  exact answer_step I h ((step_same y (Leaves.of_forall (fun _ => trivial) _) _).mono fun r ⟨_, s, _⟩ _ _ p => h _ _ ⟨p.1, s ▸ p.2⟩)
theorem coinless {p r y} {g : Config (scheme caps)} (T : Tied g) (h : g.shared.1.1.coins = []) (live : (model caps).Live g.log true p r) :
    ¬ Built g.log id g.state (shown g.shared.2 g.log.Corrupt r.msg) y p r := fun b => by
  obtain ⟨_, _, ⟨_, _, _, _, rfl⟩, N, q⟩ := needs T live b
  have : g.shared.1.1.coins.lookup _ = some _ := T.1 _ _ _ q
  rw [h] at this; cases this
omit kit in
theorem untossed : Untossed := fun A c => by
  let I (g : Config (scheme caps)) := g.shared.1.1.coins = []
  refine never (T := fun _ => True) (I := fun g => Tied g ∧ I g) (fun _ => ⟨tied_init _ _, rfl⟩)
    (fun x g e ⟨T, h⟩ => (tied x g T).and ?_) (fun p r g _ ⟨T, h⟩ live y => coinless T h live) c fun _ => Leaves.of_forall (fun _ => trivial) _
  by_cases q : ∀ i n y, x ≠ .step i n y
  · refine (answer_other q).mono fun r ⟨_, _, _, _, e₃, _⟩ => ?_
    obtain e₃ | ⟨_, _, _, rfl, -⟩ := e₃
    exacts [e₃.trans h, nomatch e]
  push Not at q
  obtain ⟨i, n, y, rfl⟩ := q
  exact answer_step I h ((step_same y (Leaves.of_forall (fun _ => trivial) _) _).mono fun r ⟨_, _, _, s, _⟩ => s.trans h)
omit kit in
theorem unjoined : Unjoined := fun A c => by
  let I (g : Config (scheme caps)) := g.shared.1.1.coins = [] ∧ g.shared.1.1.joined = ∅
  refine never (T := fun _ => True) (I := fun g => Tied g ∧ I g) (fun _ => ⟨tied_init _ _, rfl, rfl⟩)
    (fun x g e ⟨T, h⟩ => (tied x g T).and ?_) (fun p r g _ ⟨T, h⟩ live y => coinless T h.1 live) c fun _ => Leaves.of_forall (fun _ => trivial) _
  by_cases q : ∀ i n y, x ≠ .step i n y
  · refine (answer_other q).mono fun r ⟨_, _, _, e₂, e₃, _⟩ => ⟨?_, e₂.trans h.2⟩
    obtain e₃ | ⟨_, _, _, -, t, -⟩ := e₃
    · exact e₃.trans h.1
    · have := t.1; rw [h.2] at this; cases this
  push Not at q
  obtain ⟨i, n, y, rfl⟩ := q
  exact answer_step I h ((step_same y (Leaves.of_forall (fun _ => trivial) _) _).mono fun r ⟨_, _, _, s, s'⟩ => ⟨s.trans h.1, (s' e).trans h.2⟩)
omit kit in
theorem drawn : Drawn := fun α A => by
  refine Threshold.Witness.Idle.pr_zero _ _ fun s => ?_
  refine Leaves.bind (Leaves.serve _ tied _ _ (tied_init _ s)) fun ⟨_, g⟩ T ⟨i, sid, b, o, h, S, k, hb, e, no⟩ => ?_
  obtain ⟨-, N, q⟩ := (T.2 i).1 _ _ hb
  have := T.1 _ _ _ q
  rw [e] at this; exact no this

/-! ## The mute relay -/
theorem held_runs (n) : held.runs n = none := by
  simp only [held, Machine.store, Machine.set, fetched, update_apply]; split_ifs <;> rfl
section
variable [Path]
theorem can_silent {msg : Bytes} {c : Config (scheme caps)} {B : Board rounds} {k k' n notes x p} (F : Fresh B 16)
    (A : At (cmd msg) c k notes held prepT B) (hx : x.isRight ∧ k' = k ∨ x = .inl (cmd msg k) ∧ n = k ∧ k' = k + 1) (hp : Pair01 p) (r : 16 ≤ rankOf p)
    (h : (((none, []), held), (prepT, 0), B) ∈ (Run0 table (held.step 0 n x) (prepT, 0) B).support) :
    Can table (round n x p) c fun y c' => y = (none, 0) ∧ At (cmd msg) c' k' notes held prepT B := by
  refine .bind ((can_go (one msg) A hx h).mono fun _ _ ⟨e, A⟩ => .bind ((can_look A _).mono fun _ _ ⟨e', A⟩ => .pure ⟨?_, A⟩))
  have : (B.look bad (.sum p.at)).1 = none := by
    simp only [Board.look, Channels.total, show p.at.2 = {0, 1} from hp.1, honest_eq, mem_singleton, forall_eq, (F p.at r).1,
      Option.isSome_none, Bool.false_eq_true, if_false]
  rw [e, e', this]; rfl
theorem qq (n x) (B : Board rounds) : (((none, []), held), (prepT, 0), B) ∈ (Run0 table (held.step 0 n (.inr x)) (prepT, 0) B).support := by
  simp only [Machine.step, held_runs]; exact mem_pure _
theorem step0 {msg : Bytes} {c : Config (scheme caps)} {B : Board rounds} {k n notes x} (A : At (cmd msg) c k notes held prepT B) :
    Can table (go n (.inr x)) c fun _ c' => At (cmd msg) c' k notes held prepT B :=
  (can_go (o := none) (l := []) (m' := held) (b' := prepT) (B' := B) (one msg) A (.inl ⟨rfl, rfl⟩) (qq n x B)).mono fun _ _ h => h.2
theorem vow0 {msg : Bytes} {c : Config (scheme caps)} {B : Board rounds} {k n notes x p} (F : Fresh B 16) (A : At (cmd msg) c k notes held prepT B) :
    Can table (vow n x p) c fun _ c' => ∃ B', Fresh B' 16 ∧ At (cmd msg) c' k notes held prepT B' :=
  .bind ((step0 A).mono fun _ _ A => .bind ((can_look A _).mono fun _ _ ⟨_, A⟩ =>
      .bind ((step0 A).mono fun _ _ A => .pure ⟨_, by exact fun a ha => F a ha, A⟩)))
attribute [local irreducible] pick in
theorem can_mute {msg : Bytes} {c : Config (scheme caps)} {B : Board rounds} (F : Fresh B 16) (A : At (cmd msg) c 1 [(0, .key key0)] held prep0 B) :
    Can table (mute a₀ key0 0 msg) c fun _ c' => ∃ k, Told (cmd msg) c'.log 5 [(4, .signature (sig0 k)), (1, .token ()), (0, .key key0)] := by
  have z : (0 : Val) .load = 0 ∧ (0 : Val) .dw = 0 ∧ (0 : Val) .W = 0 ∧ (0 : Val) .masked = 0 ∧ (0 : Val) .z = 0 ∧ (0 : Val) .v = 0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have may : prepT.may bad 0 1 bat false = none := by
    rw [prepT, prep0, name0]; simp [Prep.may, Prep.toss, Prep.join, Prep.give, Prep.empty]
  refine .bind ((can_go (one msg) A (.inr ⟨rfl, rfl, rfl⟩) (mem_join (by rw [stored_0]; rfl))).mono fun _ _ ⟨_, A⟩ => ?_)
  refine .bind ((sure_coin A tosses Path.k).can.mono ?_)
  rintro _ _ ⟨rfl, A⟩
  refine .bind ((can_silent F A (.inr ⟨rfl, rfl, rfl⟩) (pair1 _ _) le_rfl ?_).mono ?_)
  · simp only [cmd, Machine.step, Machine.start, stored_0, Option.elim]
    refine (PMF.mem_support_bind_iff ..).2 ⟨(none, (prepT, 0), B), (PMF.mem_support_map_iff ..).2 ⟨(none, (prepT, 0)), ?_, rfl⟩, mem_pure _⟩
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
  · have no : ¬ ((∃ b ∈ held.loaded 1, b.hold = hold0 ∧ b.task.S = {0, 1}) ∧ ((1, a₀) : ℕ × Slot) ∉ held.spent) := fun h => by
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
  exact .bind ((can_go (n := 4) (o := none) (l := [.signature (sig0 (pick0 0).offset)]) (m' := (held.set 4 (Run.gathering key0 msg)).set 4 none)
    (b' := prepT) (B' := B) (one msg) A (.inl ⟨rfl, rfl⟩) (mem_of_eq (by simp only [Machine.step, set_runs]; exact g₁ ..))).mono
    fun _ _ ⟨_, A⟩ => .pure ⟨(pick0 0).offset, A.told⟩)
variable {msg : Bytes}
theorem skips : ∀ msg, 0 < (model caps).adv (.random Oracle.law) {1} (model caps).delivered (muteRelay a₀ msg) := fun msg => adv_pos (cmd := cmd msg) fun _ c A => by
  refine .bind ((can_keygen (one msg) rfl A).mono ?_)
  rintro _ c ⟨rfl, B, F, A⟩
  refine .bind ((can_mute F A).mono fun _ c ⟨k, T⟩ => .pure ?_)
  have notes (y) : y ∈ c.log.notes 0 4 ↔ y = .signature (sig0 k) := by
    have := T.noted 0 4 y
    simp only [List.mem_cons, Prod.mk.injEq, true_and, List.not_mem_nil, or_false,
      show (4 = 1) = False from by decide, show (4 = 0) = False from by decide, false_and] at this
    rw [← this, Log.notes, List.mem_flatMap]
    constructor
    · rintro ⟨_ | _, h, m⟩
      · dsimp only at m; split_ifs at m with e
        · obtain ⟨rfl, rfl⟩ := e; exact ⟨_, _, _, h, m⟩
        · cases m
      · cases m
    · rintro ⟨x, o, n, h, m⟩; exact ⟨_, h, by simpa using m⟩
  have clean {x : ℕ} (h : ¬ bad x) : c.log.Clean x := ⟨party.2 trivial, fun q => h (T.corrupt ▸ party.1 q)⟩
  have live : (model caps).Live c.log true ⟨hold0, 0, 4⟩ (req msg) := by
    refine ⟨T.corrupt ▸ by simp [bad], (T.started ..).2 ⟨rfl, Nat.lt_succ_self 4, rfl⟩, ⟨Subset.rfl, le_rfl, fun x hx cl => ?_, .inl rfl⟩,
      bears fun x p => by_contra fun b => p (clean b), protects (still msg) T (by decide) (by simp) _, .first⟩
    obtain rfl : x = 0 := (mem_insert.1 hx).resolve_right fun e => cl.2 (party.2 (T.corrupt ▸ mem_singleton.1 e))
    refine ⟨.inr (party.2 ⟨0, _, .inl ((T.started ..).2 ⟨rfl, by decide, rfl⟩), (T.noted ..).2 ⟨rfl, by simp [request]⟩⟩), fun p => ?_,
      party.2 ⟨3, (T.started ..).2 ⟨rfl, by decide, rfl⟩⟩, nofun⟩
    obtain ⟨n, p⟩ := party.1 p; simpa using ((T.noted ..).1 p).2
  exact mem_then True (mem_then _ (mem_mapM _ fun y m => by obtain rfl := (notes y).1 m; exact mem_of_eq (fixed_verify k))
    (mem_true ⟨True, List.mem_map.2 ⟨_, (notes _).2 rfl, rfl⟩, trivial⟩)) (mem_true ⟨live, trivial⟩)
theorem mute_calls (msg i) : (muteRelay a₀ msg i).Calls namesBatch 0 := by
  have seq {α β} {p : Relay α} {k : α → Relay β} (e : p.Calls namesBatch 0) (h : ∀ r, (k r).Calls namesBatch 0) : (p >>= k).Calls namesBatch 0 :=
    Prog.Calls.bind (a := 0) (b := 0) e h
  have g (n x) : (go n x).Calls namesBatch 0 := ⟨le_rfl, fun _ => trivial⟩
  have l (y) : (look y).Calls namesBatch 0 := ⟨le_rfl, fun _ => trivial⟩
  have r (n x p) : (round n x p).Calls namesBatch 0 := seq (g ..) fun _ => seq (l _) fun _ => trivial
  have v (n x p) : (vow n x p).Calls namesBatch 0 := seq (g ..) fun _ => seq (l _) fun _ => seq (g ..) fun _ => trivial
  have k : keygen.Calls namesBatch 0 := seq (p := name 0 gen) ⟨le_rfl, fun _ => trivial⟩ fun _ => seq (r ..) fun _ => seq (r ..) fun _ =>
    seq (v ..) fun _ => seq (r ..) fun _ => seq (v ..) fun _ => seq (g ..) fun _ => trivial
  exact seq k fun _ => seq (seq (g ..) fun _ => seq (p := coin 1) ⟨le_rfl, fun _ => trivial⟩ fun _ => seq (r ..) fun _ => seq (v ..) fun _ => seq (g ..) fun _ => seq (r ..) fun _ => seq (r ..) fun _ => seq (r ..) fun _ =>
    seq (r ..) fun _ => seq (Prog.Calls.via (o := fun _ => false) (k := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (.none _ 0)) fun _ =>
    seq (g ..) fun _ => seq (g ..) fun _ => trivial) fun _ => trivial
end
omit kit in
theorem mute_fails : Mute := fun a msg => letI : Path := ⟨a, Classical.arbitrary _⟩
  ⟨skips msg, unnamed _ fun i => (mute_calls msg i).map⟩
end Block.Witness.Stops
