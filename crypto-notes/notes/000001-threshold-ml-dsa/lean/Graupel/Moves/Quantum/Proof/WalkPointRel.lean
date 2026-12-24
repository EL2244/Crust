import Graupel.Moves.Quantum.Proof.WalkPointFixed
/-! # The stores with real keys beside the stores on the box -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Walk
open Classical Finset Common Common.Hop Adaptive.Tables
open Function hiding eval
open Adaptive.Tables.Box (Distinct)
open Graupel.Reshare.Moves.Rare (Sealed Paired more marks aim)
variable {E : Evaluator} {L : Line} {kem : Kem} {n : L.Place → ℕ} {F : Prims E L kem.CT}

/-! ## Stores that differ in the secrets of capsules alone -/
structure Like (v v' : Vault L kem) : Prop where
  (keys : v'.keys = v.keys) (fallen : v'.fallen = v.fallen) (dest : v'.dest = v.dest) (link : v'.link = v.link)
  (origin : v'.origin = v.origin) (inner : v'.inner = v.inner)
  ring : ∀ a, (v'.ring a).hk = (v.ring a).hk ∧ (v'.ring a).held = (v.ring a).held ∧ (v'.ring a).made = (v.ring a).made ∧
    ∀ r k, ((v'.ring a).sent r k).map (·.1) = ((v.ring a).sent r k).map (·.1)
  start : ∀ a, v.start a = { v'.start a with dk := (v.start a).dk }
  log : v'.log.filterMap dim = v.log.filterMap dim
/-- A place of the store that holds no secret of a capsule. -/
def Kept : Under kem.CT → Prop | .sent .. | .got _ => False | _ => True
theorem view_events (g : List (Event L kem.CT)) : view (g.map .event) = (g.filterMap dim).map .event := by
  rw [view, List.filterMap_map, List.map_filterMap]; rfl
theorem view_append (l l' : List (Mark L kem.CT)) : view (l ++ l') = view l ++ view l' := List.filterMap_append
namespace Like
variable {v v' : Vault L kem} (a : Like v v') {s : Seat L} {u : Under kem.CT} {k : Key} {x : PrfIn kem.CT}
include a
theorem hidden : v'.Hidden = v.Hidden := funext fun h => by simp only [Vault.Hidden, a.fallen]
theorem inner' : v'.Inner = v.Inner := funext fun h => by simp only [Vault.Inner, a.inner]
theorem label (o : Kept u) : v'.label s u = v.label s u := by
  cases u <;> first | exact o.elim | simp only [Vault.label, a.origin, a.link]
theorem shown (p : ¬ Paired x) : v'.shown k x = v.shown k x := by
  have one (f : Event L kem.CT → Option (Label L kem.CT)) (h : ∀ e, f e = (dim e).bind f) (g : List (Event L kem.CT)) :
      g.findSome? f = (g.filterMap dim).findSome? f := by
    induction g with
    | nil => rfl
    | cons e g ih => rw [List.findSome?_cons, List.filterMap_cons, h, ih]; cases dim e <;> rfl
  simp only [Vault.shown, a.hidden]
  refine (one _ (fun e => ?_) _).trans (a.log ▸ (one _ (fun e => ?_) _).symm) <;>
  · rcases e with ⟨_, _, _ | _ | _ | _ | _ | _ | _ | _, _ | _⟩ | ⟨_, _ | _ | _ | _ | _ | _ | _ | _⟩ | ⟨_, _, _, _, _ | _⟩ | _ <;> try rfl
    exact if_neg fun z => paired_tag z.2.1 p (by trivial)
theorem toward : v'.toward s = v.toward s := by
  have one (g : List (Event L kem.CT)) : (g.filterMap dim).countP (fun | .wrapped _ _ _ d _ => d = s | _ => false) =
      g.countP fun | .wrapped _ _ _ d _ => d = s | _ => false := by
    rw [List.countP_filterMap]
    refine List.countP_congr fun e _ => ?_
    rcases e with ⟨_, _, _ | _ | _ | _ | _ | _ | _ | _, _⟩ | ⟨_, _ | _ | _ | _ | _ | _ | _ | _⟩ | ⟨_, _, _, _, _ | _⟩ | _ <;> rfl
  exact (one _).symm.trans (a.log ▸ one _)
theorem marks (o : Kept u) : marks v' s u k x = marks v s u k x := by simp only [Rare.marks, a.label o, a.hidden]
theorem aim (o : Kept u) (p : ¬ Paired x) : aim v' s u k x = aim v s u k x := by simp only [Rare.aim, a.label o, a.hidden, a.shown p]
theorem sent (r k) : ((v'.ring s).sent r k).isSome = ((v.ring s).sent r k).isSome := by
  simpa using congrArg Option.isSome ((a.ring s).2.2.2 r k)
theorem warned {l l'} (w : view l = view l') (y : Door L kem) : warned l' v' y = warned l v y := by
  have m {s r me k tid d} : .aimed s r me k tid d ∈ l' ↔ .aimed s r me k tid d ∈ l := ⟨(mem_view w.symm · id nofun), (mem_view w · id nofun)⟩
  rcases y with ⟨s, ek, y⟩ | _ | _ | _ | _ <;> try rfl
  have : Odd l' v' s y ↔ Odd l v s y := by
    rcases y with _ | _ | _ | _ | _ | ⟨_ | _⟩ | ⟨_ | _⟩ | _ <;> simp only [Odd, Vault.Stray, a.origin, a.sent, a.fallen, a.link, m]
  simp only [Moves.warned, this]
theorem noted {w w'} (b : Like w w') (y : Door L kem) (r) : noted F v' w' y r = noted F v w y r := by
  have m (s ref) : v'.shut s ref = v.shut s ref := by cases ref <;> simp only [Vault.shut, a.hidden] <;> rw [a.label (by trivial)]
  unfold Moves.noted
  split <;> simp only [m, a.sent, (a.ring _).1, (b.ring _).2.1]
theorem more {g g'} (e : g'.filterMap dim = g.filterMap dim) : Like (more v g) (more v' g') :=
  { a with log := by simp only [Rare.more, List.filterMap_append, e, a.log] }
end Like

/-! ## The relation -/
variable (σ : Seeded kem) (z : (box L σ n).Coins) (back : Bool)
/-- The name of the capsule of a slot. -/
def nameOf (y : Slot L n × Seat L × PrfIn kem.CT) : Label L kem.CT := .capsule ((shown σ z).2 y.1) y.2.1 y.1.1
/-- The left state holds real keys, and the right state is that of the stores on the box. -/
structure Tied (ρ : Room L) (s s' : St kem n) : Prop where
  like : Like s.1.v s'.1.v
  (used : s'.1.used = s.1.used) (coins : s'.1.coins = s.1.coins) (view : view s.2 = view s'.2) (formed : Formed s.2) (formed' : Formed s'.2)
  keys : s.1.v.keys = (shown σ z).1
  dk : ∀ a, (s.1.v.ring a).dk = (σ.gen (z.1 a)).2 ∧ (s.1.v.start a).dk = (σ.gen (z.1 a)).2 ∧ (s.1.v.start a).sent = fun _ _ => none
  log : ∀ e ∈ s.1.v.log, .event e ∈ s.2
  links : ∀ a r k h, s.1.v.link a r k = some h → ¬ Sealed h
  fallen : ∀ a ∈ s.1.v.fallen, a ∈ ρ.C
  cap : ∀ d, s.1.v.toward d + ρ.cap d ≤ if d.2.val < L.n d.1 then n d.1 else 0
  slots : ∀ y ∈ s.1.used, y.1.2 < s.1.v.toward y.1.1 ∧ s.1.sender y.1 = y.2.1 ∧ (s.1.coins y.1 = none ↔ s.1.v.Hidden (nameOf σ z y)) ∧
    .wrapped ((shown σ z).2 y.1) ((start z).key y.1) y.2.1 y.1.1 true ∈ s.1.v.log
  wraps : ∀ c k a b, .wrapped c k a b true ∈ s.1.v.log → ∃ y ∈ s.1.used, nameOf σ z y = .capsule c a b
  coin : ∀ e u, s.1.coins e = some u → u = z.2 e ∧ ∃ y ∈ s.1.used, y.1 = e
  sent : ∀ a r k c key key', (s.1.v.ring a).sent r k = some (c, key) → (s'.1.v.ring a).sent r k = some (c, key') →
    s.1.v.dest a r k = none ∧ key' = key ∨ ∃ y ∈ s.1.used, s.1.v.dest a r k = some y.1.1 ∧ nameOf σ z y = .capsule c a y.1.1 ∧ key = (start z).key y.1
  claims : ∀ h k (w : Twin kem), .used h k w.input true ∈ s.1.v.log → back → ∃ y ∈ s.1.used, h = nameOf σ z y ∧ k = (start z).key y.1 ∧ (y.1, w) ∈ s'.1.noted
  noted : ∀ e w, (e, w) ∈ s'.1.noted → back ∧ sentIn w.input = some ((shown σ z).2 e) ∧
    ∃ y ∈ s.1.used, y.1 = e ∧ .used (nameOf σ z y) ((start z).key e) w.input true ∈ s.1.v.log
  blind : ∀ h k (w : Twin kem), .used h k w.input true ∉ s'.1.v.log
  aimed : ∀ a r me tid d, .aimed a r me me tid d ∈ s.2 → .odd ∈ s.2
variable (F) in
/-- The win is decided in favour of the stores on the box on the way there, and of the stores with real keys on the way back. -/
def Ends (l l' : List (Mark L kem.CT)) : Prop := if back then Gained F false l ∨ Lost F true l' else Gained F true l' ∨ Lost F true l
variable {σ z back} {ρ : Room L} {s s' : St kem n}
theorem Ends.mono {l l' m m' : List (Mark L kem.CT)} (a : Ends F back l l') (i : l <:+ m) (i' : l' <:+ m') : Ends F back m m' := by
  cases back
  exacts [Or.imp (·.mono i') (·.mono i) a, Or.imp (·.mono i) (·.mono i') a]
theorem Tied.ends (a : Tied σ z back ρ s s') (c : ¬ Calm true s.2) : Ends F back s.2 s'.2 := by
  cases back
  · exact (decided c).imp_left (gained_iff a.view a.formed a.formed').1
  · exact (decided c).imp (fun ⟨e, t, i, o, p⟩ => ⟨e, t, i, bad_seen o _, p⟩) (lost_iff a.view a.formed a.formed').1
theorem Tied.sender (a : Tied σ z back ρ s s') (e) : s'.1.sender e = s.1.sender e := by simp only [Shell.sender, a.used]
theorem paired_twin {x : PrfIn kem.CT} (p : Paired x) : ∃ w : Twin kem, x = w.input := by
  cases x <;> first | exact p.elim | exact ⟨(_, _, _, _, _), rfl⟩
theorem twin_inj {w w' : Twin kem} (e : w.input = w'.input) : w = w' := by
  obtain ⟨_, _, _, _, _⟩ := w; obtain ⟨_, _, _, _, _⟩ := w'; cases e; rfl

/-! ## Values -/
variable (G : (w : Spot L kem.CT ⊕ Pt kem) → Both L kem w) (d : Distinct (shown σ z)) (a : Tied σ z back ρ s s')
/-- The step of the left stores. -/
abbrev stage (back : Bool) : ℕ := if back then 3 else 2
/-- The means of both sides. -/
abbrev left (z : (box L σ n).Coins) (back : Bool) (t : Shell kem n) := coined (stage back) call (fun e => pure (z.2 e)) t none
/-- The value of the public table on capsules. -/
def open' (k : Key) (w : Twin kem) : Key := G (.inr (fun _ => k, w))
theorem eval_hash {p w} (o : ∀ e, p = .sent e ∨ p = .got e → sentIn w.input = some ((shown σ z).2 e)) :
    eval (ans σ G z) (hash p w) = open' G ((start z).value p) w := by
  simp only [hash, eval_map, eval_call, ans]
  rw [if_pos (show (start z).Allows (fun _ => p) w from fun _ e => o e)]; rfl
theorem pull_place (I h) (x : PrfIn kem.CT) : pull G (place I h x).1 = G (.inl (place I h x).1) := by
  rcases moved_cases (place I h x).1 with u | ⟨_, _, _, _, _, _, u⟩
  · rw [pull, u]; rfl
  · rcases place_cases I h x with y | ⟨_, _, _, y⟩ | ⟨_, _, _, _, _, y⟩ | ⟨_, _, _, _, y⟩ | ⟨_, _, _, _, _, y⟩ <;> rw [y] at u <;>
      first | cases u | exact absurd u (signed_ne.1 _)
theorem shut_early {h : Label L kem.CT} (o : ¬ Sealed h) : Shut (stage back) h ↔ Early h := by
  rcases h with _ | ⟨_, _ | _⟩ | ⟨_, _ | _, _⟩ | _ | _ <;> cases back <;> first | exact (o trivial).elim | simp [Shut, Early, stage]
include a
theorem Tied.plain_name {h k x} (m : .used h k x true ∈ s.1.v.log) : Sealed h ↔ Paired x := a.formed _ (a.log _ m) h k x (.inl ⟨rfl, rfl, rfl⟩)
/-- Off the inputs on capsules, both sides read one cell. -/
theorem Tied.named_value {k x} (p : ¬ Paired x) {r} (o : ∀ h ∈ r, ¬ Sealed h) :
    eval (pull G) (reading (left z back s.1) s.1.v k x r) = eval (ans σ G z) (reading (shelled (shown σ z) s'.1) s'.1.v k x r) := by
  have pb : eval (pull G) ((left z back s.1).pub k x) = eval (ans σ G z) ((shelled (shown σ z) s'.1).pub k x) := by
    cases x <;> first | rfl | exact (p trivial).elim
  rcases r with _ | h
  · exact pb
  have up (e : Early h) : eval (pull G) ((upTo (Shut (stage back)) call).secret s.1.v h k x) =
      eval (ans σ G z) ((tabled spot).secret s'.1.v h k x) := by
    simp only [upTo, (shut_early (o h rfl)).2 e, if_true, tabled_secret, eval_map, eval_call, pull_place]; rw [a.like.inner']; rfl
  simp only [reading, Option.elim, coined, shelled]
  by_cases e : Early h
  · simp only [e, if_true]
    cases x <;> try exact up e
    simp only [a.used, a.coins, Option.map, Option.getD]
    cases Option.bind _ _; exacts [up e, rfl]
  · simp only [e, if_false, upTo, shut_early (o h rfl)]; exact pb
include d
theorem Tied.one_slot {y y'} (m : y ∈ s.1.used) (m' : y' ∈ s.1.used) (e : (shown σ z).2 y.1 = (shown σ z).2 y'.1) :
    nameOf σ z y = nameOf σ z y' := by
  have := d _ _ e
  rw [nameOf, nameOf, ← (a.slots y m).2.1, ← (a.slots y' m').2.1, this]
/-- A noted input whose slot is shown is read in private at the secret of this slot, and at no other string. -/
theorem Tied.plain_eq (k) (w : Twin kem) : (∃ y ∈ s.1.used, (y.1, w) ∈ s'.1.noted ∧ ¬ s.1.v.Hidden (nameOf σ z y) ∧ k = (start z).key y.1 ∧
      Steady.plain (shown σ z) s'.1 k w = own (shown σ z) s'.1 y.1 w) ∨
    (∀ y ∈ s.1.used, (y.1, w) ∈ s'.1.noted → k = (start z).key y.1 → s.1.v.Hidden (nameOf σ z y)) ∧
      Steady.plain (shown σ z) s'.1 k w = hash (.str k) w := by
  unfold Steady.plain
  cases f : s'.1.noted.find? _ with
  | some y =>
    obtain ⟨rfl, u, i, rfl⟩ := (by simpa using List.find?_some f : y.2 = w ∧ ∃ u ∈ s'.1.coins y.1, (kem.encaps ((shown σ z).1 y.1.1) u).2 = k)
    obtain ⟨-, -, y', m, e, -⟩ := a.noted y.1 y.2 (List.mem_of_find?_eq_some f)
    rw [a.coins] at i
    obtain ⟨rfl, -⟩ := a.coin _ _ i
    exact .inl ⟨y', m, e ▸ List.mem_of_find?_eq_some f, fun o => by simp [e ▸ (a.slots y' m).2.2.1.2 o] at i, e ▸ rfl, by rw [e]; rfl⟩
  | none =>
    refine .inr ⟨fun y m i e => (a.slots y m).2.2.1.1 ?_, rfl⟩
    rcases u : s.1.coins y.1 with _ | u'; · rfl
    obtain ⟨rfl, -⟩ := a.coin _ _ u
    have := List.find?_eq_none.1 f _ i
    simp only [a.coins, u, Option.mem_def, Option.some.injEq, true_and, decide_eq_true_eq, exists_eq_left'] at this
    exact absurd e.symm this
omit d in
theorem Tied.own_value (b : back) {y} (m : y ∈ s.1.used) (k) (w : Twin kem) :
    eval (pull G) (reading (left z back s.1) s.1.v k w.input (some (nameOf σ z y))) = eval (ans σ G z) (own (shown σ z) s'.1 y.1 w) := by
  subst b
  rw [own, a.sender, (a.slots y m).2.1]
  exact congrArg (eval _) ((if_neg id).trans (if_pos le_rfl))
omit d a in
theorem there_value {h : Label L kem.CT} (o : Sealed h) (t : Shell kem n) (k) (w : Twin kem) :
    eval (pull G) (reading (left z false t) t.v k w.input (some h)) = open' G k w := by
  cases h <;> first | exact o.elim | exact congrArg (eval _) ((if_neg id).trans (if_neg (by decide : ¬ 3 ≤ 2)))
/-- On capsules, a call of the PRF reads one value on both sides. -/
theorem Tied.plain_value (k) (w : Twin kem) : eval (pull G) (reading (left z back s.1) s.1.v k w.input (s.1.v.shown k w.input)) =
    eval (ans σ G z) (Steady.plain (shown σ z) s'.1 k w) := by
  rcases a.plain_eq d k w with ⟨y, m, i, o, rfl, e⟩ | ⟨o, e⟩ <;> rw [e]
  · obtain ⟨b, p, y', m', e', j⟩ := a.noted _ _ i
    rcases f : s.1.v.shown _ _ with _ | h
    · simpa [← a.one_slot d m m' (e' ▸ rfl), o] using List.findSome?_eq_none_iff.1 f _ j
    obtain ⟨-, x, t, j⟩ := Rare.shown_spec f
    obtain rfl := Moves.Single.eq (by trivial) t
    obtain ⟨y'', m'', rfl, -, i'⟩ := a.claims _ _ _ j b
    rw [a.one_slot d m'' m (Option.some.inj ((a.noted _ _ i').2.1.symm.trans p))]
    exact a.own_value G b m _ w
  · rw [eval_hash G fun _ u => by rcases u with u | u <;> cases u]
    rcases f : s.1.v.shown _ _ with _ | h
    · rfl
    obtain ⟨c, x, t, j⟩ := Rare.shown_spec f
    obtain rfl := Moves.Single.eq (by trivial) t
    cases back
    · exact there_value G ((a.plain_name j).2 trivial) ..
    · obtain ⟨y, m, rfl, u, i⟩ := a.claims _ _ _ j rfl; exact absurd (o y m i u) c
/-- A call of the PRF reads one value on both sides. -/
theorem Tied.seen_value (k x) : eval (pull G) (reading (left z back s.1) s.1.v k x (s.1.v.shown k x)) =
    eval (ans σ G z) (reading (shelled (shown σ z) s'.1) s'.1.v k x (s'.1.v.shown k x)) := by
  by_cases p : Paired x
  · obtain ⟨w, rfl⟩ := paired_twin p
    rcases f : s'.1.v.shown k w.input with _ | h
    · exact a.plain_value G d k w
    · obtain ⟨-, x, t, j⟩ := Rare.shown_spec f
      obtain rfl := Moves.Single.eq (by trivial) t
      exact absurd j (a.blind _ _ _)
  · rw [a.like.shown p]
    exact a.named_value G p fun h f => let ⟨_, _, t, j⟩ := Rare.shown_spec f; fun o => paired_tag t p ((a.plain_name j).1 o)
end Graupel.Reshare.Moves.Steady.Walk
