import LedgerRules.ClockPolicy
/-! The host core. All that a host keeps about the chain is a View; only boot, adopt, act, pass, sleep and out make a state.
    Plan files (Q) and advice (A: paths, rows, roots, files) stay outside and are never believed. -/
namespace LedgerRules.HostCore
structure Sys : Type 1 where
  (I B K N Q A F C R : Type)       -- word, block as kept, keys, note, plan file, advice, form, coins, request
  [dI : DecidableEq I]
  gen : I
  tag : K → I
  scan : K → B → List N            -- own notes made in the block
  nid : N → I
  hit : K → B → N → Bool           -- the block shows the note's word
  txids : B → List I
  coins : B → List Nat
  (rid : Q → I) (ins : Q → List I) (txid : Q → Option I) (coin till : Q → Nat)
  lives : Q → Nat → Bool           -- the approval can still be mined above a chain of this length
  may : Q → Nat → Nat → Bool       -- policy: length, anchor
  rins : R → List I
  build : A → K → List B → R → C → Option Q
  prove : A → K → List B → Q → Nat → C → Option F
  anc : F → I
attribute [instance] Sys.dI
variable {S : Sys}
structure Hd (S : Sys) where (id par anc : S.I) (time : Nat)
structure Ent (S : Sys) where (x : S.N) (born dead : Nat)      -- chain lengths; dead 0 = unspent
structure View (S : Sys) where
  tag : S.I
  (ids ancs : Array S.I)
  chain : List S.B
  box : List (Ent S)
  mined : List (S.I × Nat)
  coins : List (Nat × Nat)
  times : Array Nat                -- of the headers
def View.new (k : S.K) : View S := ⟨S.tag k, #[], #[], [], [], [], [], #[]⟩
def View.tip (v : View S) : S.I := v.ids.back?.getD S.gen
/-- length at which the note's word first shows -/
def first (k : S.K) (x : S.N) : List S.B → Nat
  | [] => 0 | b :: ch => let d := first k x ch; if d = 0 ∧ S.hit k b x then ch.length + 1 else d
def Ent.mark (k : S.K) (b : S.B) (l : Nat) (e : Ent S) : Ent S := if e.dead = 0 ∧ S.hit k b e.x then { e with dead := l } else e
def learn (k : S.K) (ch : List S.B) (box : List (Ent S)) (x : S.N) : List (Ent S) :=
  if box.any (S.nid ·.x = S.nid x) then box else box ++ [⟨x, ch.length, first k x ch⟩]
def grow (k : S.K) (b : S.B) (ch : List S.B) (box : List (Ent S)) : List (Ent S) :=
  (S.scan k b).foldl (learn k (b :: ch)) (box.map (·.mark k b (ch.length + 1)))
def trim (f : Nat) (box : List (Ent S)) : List (Ent S) := (box.filter (·.born ≤ f)).map fun e => if f < e.dead then { e with dead := 0 } else e
def View.push (k : S.K) (v : View S) (h : Hd S) (b : S.B) : View S := let l := v.chain.length + 1
  ⟨v.tag, v.ids.push h.id, v.ancs.push h.anc, b :: v.chain, grow k b v.chain v.box, (S.txids b).map (·, l) ++ v.mined, (S.coins b).map (·, l) ++ v.coins, v.times.push h.time⟩
def View.cut (v : View S) (f : Nat) : View S :=
  ⟨v.tag, v.ids.extract 0 f, v.ancs.extract 0 f, v.chain.drop (v.chain.length - f), trim f v.box, v.mined.filter (·.2 ≤ f), v.coins.filter (·.2 ≤ f), v.times.extract 0 f⟩
/-- a header and the test of its block on the chain below -/
abbrev Offer (S : Sys) := Hd S × (List S.B → Option S.B)
def View.take (k : S.K) (v : View S) (x : Offer S) : Option (View S) := if x.1.par = v.tip then (x.2 v.chain).map (v.push k x.1) else none
def View.held (v : View S) : List (Ent S) := v.box.filter (·.dead = 0)
def View.has (v : View S) (i : S.I) : Bool := v.held.any (S.nid ·.x = i)
/-- paid or dead on this chain, and so on all its extensions -/
def View.void (v : View S) (q : S.Q) : Bool := let l := v.chain.length
  v.box.any (fun e => e.dead ≠ 0 && (S.ins q).contains (S.nid e.x)) || v.mined.any (some ·.1 = S.txid q) || v.coins.any (·.1 = S.coin q) ||
  (S.till q ≠ 0 && S.till q < l) || !S.lives q l
def View.due (v : View S) (q : S.Q) : Bool := (S.ins q).all v.has && !v.void q
/-- a plan file is kept, and locks its inputs, until it is void fin blocks below the tip -/
def View.keep (v : View S) (fin : Nat) (q : S.Q) : Bool := !(v.cut (v.chain.length - fin)).void q
def View.free (v : View S) (pend : List S.Q) : List (Ent S) := v.held.filter fun e => pend.all fun q => !(S.ins q).contains (S.nid e.x)

structure St (S : Sys) where
  private mk ::
  k : S.K
  v : View S
  time : Nat                       -- of the tip, if adopted in this life
  got : Nat                        -- the clock when it was adopted
  armed : List (S.I × Nat)         -- RAM only: plan, length at the user's act or the last try
/-- no state without keys; a disk of other keys is dropped -/
def boot (k : S.K) (d : Option (View S)) : St S := ⟨k, (d.filter (·.tag = S.tag k)).getD (.new k), 0, 0, []⟩
def St.adopt (s : St S) (f : Nat) (xs : List (Offer S)) (got : Nat) : Option (St S) :=
  (xs.foldlM (View.take s.k) (s.v.cut f)).map fun v => { s with v, got, time := (xs.getLast?.map (·.1.time)).getD 0 }
/-- the user's act on a plan -/
def St.act (s : St S) (r : S.I) : St S := { s with armed := (r, s.v.chain.length) :: s.armed }
/-- one of the last 11 headers is 15 minutes old at most -/
def View.young (v : View S) (now : Nat) : Bool := (v.times.extract (v.times.size - 11) v.times.size).toList.any (now ≤ · + 900)
/-- the clock that the tests read: the user's word at time ok lifts them for 10 minutes -/
def clock (now ok : Nat) : Nat := if ok ≠ 0 ∧ ok ≤ now ∧ now ≤ ok + 600 then 0 else now
def St.fresh (s : St S) (now : Nat) : Bool := s.time ≠ 0 && now ≤ s.got + 900 && s.v.young now
/-- what is shown -/
def St.show (s : St S) (now : Nat) : Option (List (Ent S)) := if s.fresh now then some s.v.held else none
def St.build (s : St S) (now : Nat) (a : S.A) (r : S.R) (co : S.C) : Option S.Q :=
  if s.fresh now && (S.rins r).all s.v.has then S.build a s.k s.v.chain r co else none
def St.attended (s : St S) (now : Nat) (r : S.I) : Bool := s.fresh now && (s.armed.lookup r).any (s.v.chain.length ≤ · + 40)
def St.gate (s : St S) (now : Nat) (q : S.Q) (an : Nat) : Bool := s.attended now (S.rid q) && s.v.due q && S.may q s.v.chain.length an
/-- the only source of forms: first proof, job, re-proof, bump, resend (proof bytes may be reused for an equal form) -/
def St.out (s : St S) (now : Nat) (a : S.A) (q : S.Q) (an : Nat) (co : S.C) : Option (S.F × St S) :=
  if s.gate now q an then ((S.prove a s.k s.v.chain q an co).filter fun w => an ≠ 0 ∧ s.v.ancs[an - 1]? = some (S.anc w)).map (·, s.act (S.rid q)) else none
/-- a word of the user (r) becomes the act on a plan (r'), once, and never after a form -/
def St.pass (s : St S) (now : Nat) (r r' : S.I) : Option (St S) :=
  if s.attended now r && s.armed.countP (·.1 = r) = 1 then some { s with armed := (r', s.v.chain.length) :: s.armed.filter (·.1 ≠ r) } else none
structure Ask (S : Sys) where (again sure : Bool) (ok : Ent S → Bool) (key : Ent S → Nat) (fits : List (Ent S) → Bool) (k coin : Nat)
/-- void here, not paid: a fork may still mine it -/
def View.lapsed (v : View S) (q : S.Q) : Bool := v.void q && !v.mined.any (some ·.1 = S.txid q)
def meets (c : Nat) (l : List (Ent S)) (q : S.Q) : Bool := (c ≠ 0 && S.coin q = c) || l.any fun e => (S.ins q).contains (S.nid e.x)
def mrg {α} (k : α → Nat) : Nat → List α → List α → List α
  | n + 1, a :: x, b :: y => if k a ≤ k b then a :: mrg k n x (b :: y) else b :: mrg k n (a :: x) y | _, x, y => x ++ y
def srt {α} (k : α → Nat) : Nat → List α → List α
  | n + 1, l@(_ :: _ :: _) => mrg k l.length (srt k n (l.take (l.length / 2))) (srt k n (l.drop (l.length / 2))) | _, l => l
def srtF {α} (k : α → Nat) (n : Nat) (l : List α) : List α := (srt (·.1) n (l.map fun a => (k a, a))).map (·.2)
theorem mrg_key {α} (k : α → Nat) (n x y) : mrg (·.1) n (x.map fun a => (k a, a)) (y.map fun a => (k a, a)) = (mrg k n x y).map fun a => (k a, a) := by
  induction n generalizing x y with
  | zero => simp [mrg]
  | succ n i => cases x <;> cases y <;> simp only [mrg, List.map_cons, List.map_nil, List.map_append]; split <;> simp [← i]
theorem srt_key {α} (k : α → Nat) (n l) : srt (·.1) n (l.map fun a => (k a, a)) = (srt k n l).map fun a => (k a, a) := by
  induction n generalizing l with
  | zero => simp [srt]
  | succ n i => rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩; rfl; rfl; simp only [srt, List.map_cons, ← mrg_key, ← i, List.map_take, List.map_drop, List.length_cons, List.length_map]
@[csimp] theorem srt_once : @srt = @srtF := by funext α k n l; simp [srtF, srt_key, Function.comp_def]
/-- inputs: ok, key, fits, k come from request, coins and length; again: the user spends locked notes. Live plans lock; lapsed plans are met first -/
def View.pick (v : View S) (pend : List S.Q) (a : Ask S) : List (Ent S) × List (Ent S) :=
  let c := (if a.again then v.held.filter fun e => pend.any (meets 0 [e]) else v.free (pend.filter (!v.void ·))).filter a.ok
  let o := srt a.key c.length c
  let m := (pend.filter v.lapsed).foldl (fun l q => if meets a.coin l q then l else l ++ (o.find? fun e => meets 0 [e] q && a.fits (e :: l)).toList) []
  (c, o.foldl (fun l e => if l.length < a.k && a.fits (e :: l) && l.all (S.nid ·.x ≠ S.nid e.x) then l ++ [e] else l) m)
/-- ready is advice and can only refuse; sure: the user's word that a lapsed plan need not be met -/
def St.pick (s : St S) (now : Nat) (pend : List S.Q) (a : Ask S) (ready : Ent S → Bool) : Option (List (Ent S)) := let x := s.v.pick pend a
  if s.fresh now && (x.2.isEmpty || x.1.all ready) && (a.sure || (pend.filter s.v.lapsed).all (meets a.coin x.2)) then some x.2 else none
/-- a form made in this life; it leaves later with no proving -/
structure Made (S : Sys) where
  private mk ::
  (rid : S.I) (an : Nat) (w : S.F)
def St.made (s : St S) (now : Nat) (a : S.A) (q : S.Q) (an : Nat) (co : S.C) : Option (Made S × St S) := (s.out now a q an co).map fun x => (⟨S.rid q, an, x.1⟩, x.2)
def St.leave (s : St S) (now : Nat) (q : S.Q) (m : Made S) : Bool := s.gate now q m.an && S.rid q = m.rid && s.v.ancs[m.an - 1]? = some (S.anc m.w)
theorem made_eq {s t : St S} {n a q an co m} (h : s.made n a q an co = some (m, t)) : s.out n a q an co = some (m.w, t) ∧ m.rid = S.rid q ∧ m.an = an := by
  simp only [St.made, Option.map_eq_some_iff, Prod.mk.injEq] at h; obtain ⟨_, e, rfl, rfl⟩ := h; exact ⟨e, rfl, rfl⟩
/-- any other object built on held notes (a part of a joint bundle) -/
def St.make {α} (s : St S) (now : Nat) (ins : List S.I) (f : S.K → List S.B → Option α) : Option α := if s.fresh now && ins.all s.v.has then f s.k s.v.chain else none
/-- one of the last two headers -/
def St.near (s : St S) (now : Nat) (i : S.I) : Bool := s.fresh now && (s.v.ids.extract (s.v.ids.size - 2) s.v.ids.size).toList.contains i
/-- streaming host: one true block, of which thin keeps what concerns the notes held and found -/
def St.feed (s : St S) (thin : List S.N → S.B → S.B) (f : Nat) (h : Hd S) (b : S.B) (got : Nat) : Option (St S) :=
  s.adopt f [(h, fun _ => some (thin ((s.v.cut f).held.map (·.x)) b))] got
theorem pass_eq {s t : St S} {n r r'} (h : s.pass n r r' = some t) : t.k = s.k ∧ t.v = s.v ∧ t.time = s.time ∧ s.attended n r = true ∧ s.armed.countP (·.1 = r) = 1 ∧
    t.armed = (r', s.v.chain.length) :: s.armed.filter (·.1 ≠ r) := by
  simp only [St.pass, Option.ite_none_right_eq_some, Bool.and_eq_true, decide_eq_true_eq, Option.some.injEq] at h; obtain ⟨⟨a, b⟩, rfl⟩ := h; exact ⟨rfl, rfl, rfl, a, b, rfl⟩
/-- after a sleep no word of the user stands -/
def St.sleep (s : St S) : St S := { s with armed := [] }
theorem sleep_eq (s : St S) : let t := s.sleep; t.k = s.k ∧ t.v = s.v ∧ t.time = s.time ∧ t.got = s.got ∧ t.armed = [] := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem boot_eq (k : S.K) (d) : let s := boot k d; s.k = k ∧ s.v = (d.filter (·.tag = S.tag k)).getD (.new k) ∧ s.time = 0 ∧ s.armed = [] := ⟨rfl, rfl, rfl, rfl⟩
theorem act_eq (s : St S) (r) : let t := s.act r; t.k = s.k ∧ t.v = s.v ∧ t.time = s.time ∧ t.armed = (r, s.v.chain.length) :: s.armed := ⟨rfl, rfl, rfl, rfl⟩
theorem adopt_eq {s t : St S} {f xs g} (h : s.adopt f xs g = some t) : t.k = s.k ∧ xs.foldlM (View.take s.k) (s.v.cut f) = some t.v ∧
    t.time = (xs.getLast?.map (·.1.time)).getD 0 ∧ t.armed = s.armed := by
  simp only [St.adopt, Option.map_eq_some_iff] at h; obtain ⟨v, e, rfl⟩ := h; exact ⟨rfl, e, rfl, rfl⟩
end LedgerRules.HostCore
