import GyreHelped.Links.Proof.Follow.Calc
import GyreHelped.Engine.Proof.Luck.FactsSkel
/-! # What the proofs of the moves take from the calls (`Ops`) and from the engine (`Facts`) -/
noncomputable section
namespace GyreHelped.Links
open Classical Finset Function Common Common.Channels Polynomial GyreHelped.Engine
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key}

/-- Party `a` is linked in run `r`. -/
def St.Up (w : St p L κ) (r : Run p) (a : Role p) : Prop := w.b.ends r (party a) matches .linked ..
/-- The ideal game's answer to a signal, with the state after it. -/
def Ctx.heard (X : Ctx p L κ) (c : Core p) (x : Signal p L) (I : Engine.State p L) : x.Reply × Engine.State p L :=
  eval X.g ((hear (κ := κ) X.cap c x).serve (low X.H X.E X.sl X.ω) I)
/-- A signal that leaves the record alone. -/
def Signal.Plain : Signal p L → Prop | .start .. | .nonce .. | .kid .. => False | _ => True
/-- The state with another ideal state. -/
def St.at (w : St p L κ) (I : Engine.State p L) : St p L κ := { w with I }

/-- The calls, one at a time, and the loops that several moves share. -/
structure Ops (X : Ctx p L κ) : Prop where
  hash : ∀ w y, Wire X w → X.Sim (hash y) (hash y) w fun a b w' =>
    a = X.h y ∧ b = X.h y ∧ y ∈ w'.c.hashed ∧ Wire X w' ∧ Calm ∅ w w'
  coin : ∀ w d t, Wire X w → X.Sim (ask (.coin d t)) (ask (.coin d t)) w fun a b w' =>
    a = b ∧ (∀ y ∈ w.c.coin d t, a = X.g (.inr (.coin y))) ∧ Wire X w' ∧ Calm ∅ w w'
  lock : ∀ w d j v, Wire X w → X.Sim (ask (.lock d j v)) (ask (.lock d j v)) w fun a b w' => a = b ∧ Wire X w' ∧ Calm ∅ w w'
  lockLeft : ∀ w d j v, Wire X w → X.Sim (ask (.lock d j v)) (pure ()) w fun a _ w' =>
    (∀ y ∈ w.c.lock d j v, a = X.g (.inr (.g y))) ∧ Wire X w' ∧ Calm ∅ w w'
  raw : ∀ w x, Wire X w → X.Sim (links (.raw x)) (links (.raw x)) w fun a b w' => a = b ∧ Wire X w' ∧ Calm ∅ w w'
  tag : ∀ w r a b z, Wire X w → w.c.runIn (.inr z) = some r → X.Sim (tag r a b z) (tag r a b z) w fun u v w' =>
    u = v ∧ Wire X w' ∧ Calm {.tag r (party a) (party b) z} w w'
  test : ∀ w r a S z τ, Wire X w → (∀ b ∈ S, w.c.runIn (.inr (z b)) = some r) →
    X.Sim (links (.test r a S z τ)) (links (.test r a S z τ)) w fun u v w' =>
      u = v ∧ (u → ∀ b ∈ S ∩ (net p L).honest, .tag r b a (z b) ∈ w.b.made) ∧ Wire X w' ∧ Calm ∅ w w'
  tested : ∀ w r a z τ, Wire X w → (∀ b, w.c.runIn (.inr (z b)) = some r) → X.Sim (tested r a z τ) (tested r a z τ) w fun u v w' =>
    u = v ∧ (u → ∀ b, b ∉ p.Ch → .inl b ≠ a → .tag r (party (.inl b)) (party a) (z b) ∈ w.b.made) ∧ Wire X w' ∧ Calm ∅ w w'
  useBad : ∀ w r a b out y, Wire X w → b.Bad → X.Sim (use r a b out y) (use r a b out y) w fun u v w' =>
    u = v ∧ Wire X w' ∧ Calm ∅ w w'
  useGood : ∀ w r a b (out : Bool) y, Wire X w → w.Up r a → ¬ b.Bad → w.c.runIn (.inl y) = some r →
    X.Sim (use r a b out y) (pure ()) w fun u _ w' =>
      (∀ n ∈ w.c.value r (party (if out then a else b)) (party (if out then b else a)) y, u = cast n.2 (X.far (.inr n.1))) ∧
      Wire X w' ∧ Calm ∅ w w'
  streams : ∀ w r rid k a out d, Wire X w → w.Up r a → (a.isLeft ∨ p.settingA = false) →
    (rid = none ∧ d = .inr () ∨ ∃ v t ns, rid = some v ∧ w.c.get v = some (.batch ⟨r, t, ns⟩ []) ∧ d = .inl (t, ns)) →
    X.Sim (streams (fun _ => True) r rid k a out) (streams Role.Bad r rid k a out) w fun f f' w' => f' = mask f ∧
      (∀ b, ¬ b.Bad → (b.isLeft ∨ rid = none ∧ k = 0 ∧ p.settingA = false) →
        f b = if out then X.ω.streams r d k a b else X.ω.streams r d k b a) ∧ Wire X w' ∧ Calm ∅ w w'
  /-- The reads before a dealing or a take: the shadow reads the shadow, and the process reads true values. -/
  prepare : ∀ {k} w (x : Proc p L k) dealing d, Wire X w → w.Up x.core.run x.core.party → ¬ x.core.party.Bad →
    (x.core.party.isLeft ∨ p.settingA = false) → TrueStreams X.ω x d →
    (x.rid = none ∧ d = .inr () ∨ ∃ v t ns, x.rid = some v ∧ w.c.get v = some (.batch ⟨x.core.run, t, ns⟩ []) ∧ d = .inl (t, ns)) →
    X.Sim (prepare (fun _ => True) x dealing) (prepare Role.Bad x.face dealing) w fun y y' w' => y' = y.face ∧
      TrueStreams X.ω y d ∧ (∃ nm key blind, y = (if dealing then
          { x with core := { x.core with dealNamed := x.core.dealNamed ++ [nm] }, key, blind }
        else { x with core := { x.core with takeNamed := x.core.takeNamed ++ [nm] } }) ∧
        (if dealing ∧ x.rid = none ∧ x.core.dealNamed = [] then (∀ i ∈ holderOf x.core.party, key = X.ω.key x.core.run i) ∧
          ∀ a, x.core.party = .inl a → blind = X.ω.blind x.core.run a else key = x.key ∧ blind = x.blind)) ∧
      Wire X w' ∧ Calm ∅ w w'
  told : ∀ w x x', Wire X w → x.Plain → x'.Plain → X.Sim (signal x) (signal x') w fun a b w' =>
    a = x.own ∧ b = (X.heard w.c x' w.I).1 ∧ w' = w.at (X.heard w.c x' w.I).2 ∧ Wire X w'
  kid : ∀ w j r dg pk V, Wire X w → .kid r dg pk ∈ w.c.hashed →
    X.Sim (signal (.kid j r (X.h (.kid r dg pk)) V)) (signal (.kid j r (X.h (.kid r dg pk)) V)) w fun _ _ w' =>
      Wire X w' ∧ w.c.Le w'.c ∧ w'.c = w.c.after (L := L) (.kid j r (X.h (.kid r dg pk)) V) ∧ w'.b = w.b ∧ w'.I = w.I
  start : ∀ w j r t x, Wire X w → w.Up r (.inl j) → (w.c.kids r).isSome →
    X.Sim (do let v : Digest ← links (.nonce r (party (.inl j)) x); signal (.start j r t v); pure v)
      (do let v : Digest ← links (.nonce r (party (.inl j)) x); signal (.start j r t v); pure v) w fun a b w' =>
      a = b ∧ Wire X w' ∧ w.c.Le w'.c ∧ w'.c = { w.c with starts := w.c.starts ++ [(j, r, a)] } ∧ w'.b.ends = w.b.ends ∧
        w'.b.made = w.b.made ∧ w'.I = (X.ideal (.start j r t) w.I).2
  nonce : ∀ w i r x, Wire X w → w.Up r (.inr i) → (w.c.kids r).isSome →
    X.Sim (do let v : Digest ← links (.nonce r (party (.inr i)) x); signal (.nonce i r v); pure v)
      (do let v : Digest ← links (.nonce r (party (.inr i)) x); signal (.nonce i r v); pure v) w fun a b w' =>
      a = b ∧ Wire X w' ∧ w.c.Le w'.c ∧ w'.c = { w.c with nonces := w.c.nonces ++ [(i, r, a)] } ∧ w'.b.ends = w.b.ends ∧
        w'.b.made = w.b.made ∧ w'.I = (X.ideal (.nonce i) w.I).2
  third : ∀ w r a cts tags, Wire X w → X.Sim (links (.third r a cts tags)) (links (.third r a cts tags)) w fun u v w' =>
    u = v ∧ Wire X w' ∧ w'.c = w.c ∧ w'.b.made = w.b.made ∧ w'.I = w.I ∧
      (∀ r' a', w.b.ends r' a' matches .linked .. → w'.b.ends r' a' matches .linked ..) ∧
      (u = true → a ∈ (net p L).honest ∧ ¬ (w.b.ends r a matches .linked ..) ∧ w'.b.ends r a matches .linked ..)

/-- Facts on the engine's code: a party's own table against the ideal table, shadows, and reached states. -/
structure Facts (X : Ctx p L κ) : Prop where
  honest : ∀ x : Role p, party x ∈ (net p L).honest ↔ ¬ x.Bad
  partyInl : ∀ a b : Fin p.M, party (p := p) (.inl a) = party (.inl b) → a = b
  partyInr : ∀ a b : Fin p.N, party (p := p) (.inr a) = party (.inr b) → a = b
  holder : ∀ i : Fin p.N, holderOf (role (party (p := p) (.inr i))) = some i ∧ party (keyDealer i) = party (p := p) (.inr i) ∧
    holderOf (keyDealer (p := p) i) = some i
  helper : ∀ a : Fin p.M, role (party (p := p) (.inl a)) = .inl a
  basic : ∀ I, Reached X.H X.E X.sl X.ω I → Basic X.E X.sl X.ω I ∧ Engine.Core X.E X.sl X.ω I
  step : ∀ I mv, Reached X.H X.E X.sl X.ω I → Reached X.H X.E X.sl X.ω (X.ideal mv I).2 ∧ Extends I (X.ideal mv I).2
  coins : ∀ I mv, Reached X.H X.E X.sl X.ω I → Coins X I → Coins X (X.ideal mv I).2
  /-- A process computes on its own table what its ideal process computes on the ideal table. -/
  held : ∀ {k} (x : Proc p L k) d ns V i, TrueStreams X.ω x d → x.core.party.isLeft → ¬ x.core.party.Bad → Engine.Counted x.core →
    takesIn V ≤ takesIn x.core.view → x.held V i = ({ x.face.core with nonces := ns } : Engine.Proc p k).held X.ω d V i
  sent : ∀ {k} (x : Proc p L k) d ns i j b, TrueStreams X.ω x d → x.core.party = .inl j → j ∉ p.Ch → i < x.core.dealNamed.length →
    x.core.streams x.table (.inr ()) i j b = ({ x.face.core with nonces := ns } : Engine.Proc p k).streams X.ω d i j b
  sentLocal : ∀ (g : Geometry) cnt st st' j, (∀ b, st j b = st' j b) → Deal.sent g cnt st j = Deal.sent g cnt st' j
  signAt : ∀ (x : Proc p L p.κ) ns V, TrueStreams X.ω x (.inl (x.core.task, ns)) → x.core.party.isLeft → ¬ x.core.party.Bad →
    Engine.Counted x.core → takesIn V ≤ takesIn x.core.view →
    x.signAt X.E V = ({ x.face.core with nonces := some ns } : Engine.Proc p p.κ).signAt X.E X.ω V
  keyAt : ∀ w (x : Proc p L 1) V, KeyTie X w x → ¬ x.core.party.Bad → Engine.Counted x.core → takesIn V ≤ takesIn x.core.view →
    x.keyAt X.E X.sl V = x.face.core.keyAt X.E X.sl X.ω V ∧
      ∀ j, x.core.party = .inl j → keyBatch1 x.table x.core j V = keyBatch1 X.ω x.face.core j V
  formsSent : ∀ (x : Proc p L 1), TrueStreams X.ω x (.inr ()) → ¬ x.core.party.Bad → (x.core.party.isLeft ∨ p.settingA = false) →
    x.core.dealNamed ≠ [] → (∀ i ∈ holderOf x.core.party, x.key = X.ω.key x.core.run i) →
    (∀ a, x.core.party = .inl a → x.blind = X.ω.blind x.core.run a) → formsSent X.sl x.table x.core = formsSent X.sl X.ω x.face.core
  toHolders : ∀ (x : Proc p L 1) o, TrueStreams X.ω x (.inr ()) → x.rid = none → ¬ x.core.party.Bad → x.core.dealNamed ≠ [] →
    p.settingA = false → x.core.toHolders X.sl x.table o = x.face.core.toHolders X.sl X.ω o
  /-- A shadow's plan has the shape and the public results of the true one. -/
  signShape : ∀ (x : Proc p L p.κ) V, (x.face.signAt X.E V).map Luck.nil (fun o g => (o g).map Luck.nil) =
    (x.signAt X.E V).map Luck.nil fun o g => (o g).map Luck.nil
  keyShape : ∀ (x : Proc p L 1) V, (x.face.keyAt X.E X.sl V).map Luck.nil (Key.Held.map Luck.nil) =
    (x.keyAt X.E X.sl V).map Luck.nil (Key.Held.map Luck.nil)
  /-- Views with the same inputs but for coins are equal, where both stand at a place that is not a coin. -/
  sameBatch : ∀ I, Reached X.H X.E X.sl X.ω I → Coins X I → ∀ R a b x y V W, I.member R a = some x → I.member R b = some y →
    V <+: x.view → W <+: y.view → Input.hashed V = Input.hashed W → (∃ k, x.signAt X.E X.ω V = .echo k) →
    (∃ k, y.signAt X.E X.ω W = .echo k) → V = W
  sameKey : ∀ I, Reached X.H X.E X.sl X.ω I → Coins X I → ∀ r a b x y V W, I.keyProc (.inl a) r = some x →
    I.keyProc (.inl b) r = some y → V <+: x.view → W <+: y.view → Input.hashed V = Input.hashed W →
    ((∃ k, x.keyAt X.E X.sl X.ω V = .echo k) ∨ ∃ v k, x.keyAt X.E X.sl X.ω V = .sealed v k) →
    ((∃ k, y.keyAt X.E X.sl X.ω W = .echo k) ∨ ∃ v k, y.keyAt X.E X.sl X.ω W = .sealed v k) → V = W
  /-- The last echo is the last place before the end. -/
  last : ∀ (x : Engine.Proc p 1) V W o, x.keyAt X.E X.sl X.ω V = .echo (.pass o) → V <+: W → takesIn W ≤ takesIn x.view →
    W = V ∨ x.keyAt X.E X.sl X.ω W = .pass o ∨ x.keyAt X.E X.sl X.ω W = .stop
  born : ∀ I, Reached X.H X.E X.sl X.ω I → (∀ a r V v, (a, .sealed r V v) ∈ I.said → r ∈ I.born) ∧
    ∀ i r, (holderKey X.E X.sl X.ω I i r).isSome → r ∈ I.born
  stored : ∀ I I', Reached X.H X.E X.sl X.ω I → Reached X.H X.E X.sl X.ω I' → Extends I I' → ∀ i r k,
    holderKey X.E X.sl X.ω I i r = some k → holderKey X.E X.sl X.ω I' i r = some k
  /-- `Rel` survives a later record and a later ideal state, but for its parts that name the whole state. -/
  lastMono : ∀ w w' j r V kid x o, Reached X.H X.E X.sl X.ω w.I → w.c.Le w'.c → Extends w.I w'.I → LastEcho X w j r V kid x o →
    ∃ x', LastEcho X w' j r V kid x' o ∧ x'.toHolders X.sl X.ω o = x.toHolders X.sl X.ω o
  vouchMono : ∀ w w' r j b z, Reached X.H X.E X.sl X.ω w.I → w.c.Le w'.c → Extends w.I w'.I → Vouches X w r j b z →
    Vouches X w' r j b z
  calm : ∀ w w' s t T, Rel X w s t → Wire X w' → Calm T w w' →
    (∀ r a b z, .tag r a b z ∈ T → ∃ j, j ∉ p.Ch ∧ a = party (.inl j) ∧ Vouches X w' r j b z) → Rel X w' s t
  /-- The keys that parties and shadows hold. -/
  helperKey : ∀ w s t j r, Rel X w s t →
    ((t.helperKey X.E X.sl j r).map fun k => (k.1, k.2.map Luck.nil)) = ((s.helperKey X.E X.sl j r).map fun k => (k.1, k.2.map Luck.nil)) ∧
    ∀ k ∈ s.helperKey X.E X.sl j r, helperKey X.E X.sl X.ω w.I j r = some k.2 ∧ j ∉ p.Ch ∧ w.Up r (.inl j) ∧
      ∃ V, w.c.kids r = some (k.1, V)
  holderKey : ∀ w s t i r, Rel X w s t →
    (t.holderKey X.E X.sl i r).map Stored.bare = (s.holderKey X.E X.sl i r).map Stored.bare ∧
    (∀ k ∈ s.holderKey X.E X.sl i r, holderKey X.E X.sl X.ω w.I i r = some k.2 ∧ i ∉ p.Cs ∧ w.Up r (.inr i) ∧
      (∃ V, w.c.kids r = some (k.1, V)) ∧ ((s.keyProc (keyDealer i) r).map (·.key)).getD 0 = X.ω.key r i) ∧
    ((holderKey X.E X.sl X.ω w.I i r).isSome → (s.holderKey X.E X.sl i r).isSome)
  runOf : ∀ w r k, Wire X w → w.c.kids r = some k → w.c.runOf k.1 = some r
end GyreHelped.Links
