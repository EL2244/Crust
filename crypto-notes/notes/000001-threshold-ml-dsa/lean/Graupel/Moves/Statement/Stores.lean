import Graupel.Moves.Statement.Imitate
import Graupel.Statement.Resharing.Kem
/-! # Graupel under adaptive corruption across resharing: key stores with hidden keys, and the reduction to ML-KEM

The reductions keep all key stores in one place (Vault) and give each key a name. A key is hidden until one of the machines
at its ends is corrupted. A party's read under a hidden key goes to a private table, and the log notes its input. Once the
key is shown, a call of the PRF at this key reads the private table on the noted inputs, and the public table on all others.
So a call meets at most two hidden keys, those that were read on its input, whatever the number of sharings. The searches in
the log are lookups in a list with one entry for each read. -/
noncomputable section
namespace Graupel.Reshare.Moves
open Classical Finset Function Common
variable {E : Evaluator} {L : Line} {kem : Kem} {CT Z α : Type} {R : Z → Type}

/-- The name of a key: the secret hk of a machine, its coin key or a stored key of two parties with the run that made it,
the secret of a capsule with its sender and receiver, or the pair key of a run with both capsules and both machines. -/
inductive Label (L : Line) (CT : Type)
  | hk (s : Seat L) | coin (s : Seat L) (origin : Option Digest) | pair (c : L.Place) (origin : Option Digest) (i j : Party)
  | capsule (c : CT) (sender dest : Seat L) | link (tid : Digest) (low high : CT) (a b : Seat L)
/-- The machines whose corruption shows the key. -/
def Label.ends : Label L CT → Seat L × Seat L
  | hk s | coin s _ => (s, s) | pair c _ i j => ((c, i), c, j) | capsule _ a b | link _ _ _ a b => (a, b)
/-- What the stores log. A party reads the PRF under a named key, which was hidden then or not. The PRF is called at a key, on the public table or on the private table of a shown key. A
capsule is made, for an honest machine or not. The record of a new share is hashed. -/
inductive Event (L : Line) (CT : Type)
  | used (h : Label L CT) (k : Key) (x : PrfIn CT) (hidden : Bool) | asked (k : Key) (x : PrfIn CT)
  | wrapped (c : CT) (k : Key) (sender dest : Seat L) (hidden : Bool) | recorded (y : RunInput L)
/-- The encapsulation keys of the set-up, the stores now and before the first step, the corrupted machines, the honest receiver of each capsule, the name of
each pair key of a run, the run from which each
machine keeps its share with the handle and the size, the mark of each run that says whether it moves a sharing of
the key, and the log, newest first. -/
structure Vault (L : Line) (kem : Kem) where
  (keys : Seat L → kem.EK) (ring start : Seat L → Ring kem) (fallen : Finset (Seat L))
  (dest : Seat L → ℕ → Number → Option (Seat L)) (link : Seat L → ℕ → Number → Option (Label L kem.CT))
  (origin : Seat L → Option (Digest × Digest × ℕ)) (inner : Digest → Option Bool) (log : List (Event L kem.CT))
/-- All coins of a batch or a run go with the party's string. Each other input stands for itself. -/
def tagOf : PrfIn CT → PrfIn CT
  | .base (.coins i s ..) => .base (.coins i s .coinOpener ⟨0, 0, 0⟩)
  | .draw me fresh .. | .capsule me fresh .. => .draw me fresh .nonce 0
  | x => x
/-- How the stores read the public table of the PRF and a value under a hidden key, make a capsule, and open one. -/
structure Means (L : Line) (kem : Kem) (R : Z → Type) where
  (pub : Key → (x : PrfIn kem.CT) → Prog Z R x.Ans) (secret : Vault L kem → Label L kem.CT → Key → (x : PrfIn kem.CT) → Prog Z R x.Ans)
  (wrap : Vault L kem → Seat L → kem.EK → Key → kem.CT × Key) (unwrap : Vault L kem → Seat L → kem.CT → Prog Z R Key)
namespace Vault
variable (v : Vault L kem) (m : Means L kem R)
def note (e : Event L kem.CT) : Vault L kem := { v with log := e :: v.log }
/-- The first mark of a run stays. -/
def join (rid : Digest) (b : Bool) : Vault L kem := { v with inner := update v.inner rid (some ((v.inner rid).getD b)) }
/-- No end of the key is corrupted. -/
def Hidden (h : Label L kem.CT) : Prop := h.ends.1 ∉ v.fallen ∧ h.ends.2 ∉ v.fallen
/-- The name of the key that the machine s reads. The secret of a capsule has one if both machines were honest when it was made. -/
def label (s : Seat L) : Under kem.CT → Option (Label L kem.CT)
  | .hk => some (.hk s)
  | .held j => let o := (v.origin s).map (·.1); some (if j = s.2 then .coin s o else .pair s.1 o (min s.2 j) (max s.2 j))
  | .sent r k c => (v.dest s r k).map (.capsule c s ·)
  | .got c => v.log.findSome? fun | .wrapped c' _ a b true => if c' = c ∧ b = s then some (.capsule c a s) else none | _ => none
  | .made r k => v.link s r k
/-- A share or a run belongs to a sharing of the key: the share was dealt, or the run has this mark. -/
def Inner (o : Option Digest) : Prop := ∀ rid ∈ o, v.inner rid = some true
/-- The name under which a party read k, on an input that goes with x, while k was hidden, if it is shown by now. -/
def shown (k : Key) (x : PrfIn kem.CT) : Option (Label L kem.CT) := v.log.findSome? fun
  | .used h k' x' true => if k' = k ∧ tagOf x' = tagOf x ∧ ¬ v.Hidden h then some h else none | _ => none
/-- A call of the PRF by anyone who knows the key. -/
def ask (k : Key) (x : PrfIn kem.CT) : Prog Z R (x.Ans × Vault L kem) :=
  (·, v.note (.asked k x)) <$> (v.shown k x).elim (m.pub k x) (m.secret v · k x)
/-- A read by the machine s. Under a hidden key it is logged, and then is run. The input of a new coin key is logged at the
corruption. Under any other key the read is a call as above, whose answer goes to known. -/
def read (s : Seat L) (u : Under kem.CT) (k : Key) (x : PrfIn kem.CT) (then' : Label L kem.CT → Prog Z R α) (known : x.Ans → α) :
    Prog Z R (α × Vault L kem) :=
  match v.label s u with
  | some h => if v.Hidden h then (·, if x matches .coinKey .. then v else v.note (.used h k x true)) <$> then' h
      else Prod.map known id <$> (v.note (.used h k x false)).ask m k x
  | none => Prod.map known id <$> v.ask m k x
end Vault
/-- The needs of the store of s, where ek lists the keys of corrupted machines. -/
def supply (m : Means L kem R) (s : Seat L) (ek : Seat L → kem.EK) : (x : Need L kem.CT) → Vault L kem → Prog Z R (x.Ans × Vault L kem)
  | .prf u k x, v => v.read m s u k x (m.secret v · k x) id
  | .wrap dest u, v => let y := m.wrap v dest (if dest ∈ v.fallen then ek dest else v.keys dest) u
      pure (y, v.note (.wrapped y.1 y.2 s dest (dest ∉ v.fallen)))
  | .unwrap c, v => (·, v) <$> m.unwrap v s c
/-- The state after a call of s, with its new store g and the names of new keys. v is the state before the call. -/
def Vault.after (v v' : Vault L kem) (s : Seat L) (g : Ring kem) (x : KeyCall L kem.CT) : Vault L kem :=
  let v' := { v' with ring := update v'.ring s g }
  match x with
  | .send r _ _ k _ d => { v' with dest := update v.dest s (put (v.dest s) r k (if d ∈ v.fallen then none else some d)) }
  | .link r me k tid got => match ((v.ring s).sent r k).bind fun y => (v.dest s r k).map (y.1, ·) with
    | some (c, d) => { v' with link := update v.link s (put (v.link s) r k
        (some (if me < k then .link tid c got s d else .link tid got c d s))) }
    | none => v'
  | .keep _ rid handle share N => { v'.note (.recorded (.record share fun j => if j.val < N then some (if j = s.2 then 0 else g.held j)
      else none)) with origin := update v.origin s (some (rid, handle, N)) }
  | _ => v'
/-- The calls to the stores: a call of a machine with the list of keys that it read, a call of the PRF, a corruption with
the machine's share, the mark of a run, and the keys that are picked at the change. -/
inductive Door (L : Line) (kem : Kem)
  | key (s : Seat L) (ek : Seat L → kem.EK) (x : KeyCall L kem.CT) | ask (k : Key) (x : PrfIn kem.CT) | fall (s : Seat L) (share : RQ)
  | join (rid : Digest) (inner : Bool) | pick (keys : Party × Party → Key)
/-- A corruption gives the store as it was before the first step, with the picked keys from the change on. -/
abbrev Door.Reply : Door L kem → Type | key _ _ x => x.Ans | ask _ x => x.Ans | fall .. => Ring kem | join .. | pick _ => Unit
variable (F : Prims E L kem.CT)
/-- The answers of the stores. -/
def stores (m : Means L kem R) : (x : Door L kem) → Vault L kem → Prog Z R (x.Reply × Vault L kem)
  | .key s ek x, v => (fun y => (y.1.1, v.after y.2 s y.1.2 x)) <$> (store F s.2 x (v.ring s)).serve (supply m s ek) v
  | .ask k x, v => v.ask m k x
  | .fall s share, v => let g := v.ring s
      let v' := (v.origin s).elim v fun o => v.note (.used (.hk s) g.hk (.coinKey o.2.1 (record F s.2 share o.2.2 g.held)) true)
      pure (v.start s, { v' with fallen := insert s v.fallen })
  | .join rid b, v => pure ((), v.join rid b)
  | .pick keys, v => let g s := picked (· ∈ v.fallen) keys s (v.start s); pure ((), { v with ring := g, start := g })
/-- The stores at the start. -/
def Vault.first (ek : Seat L → kem.EK) (g : Seat L → Ring kem) : Vault L kem := ⟨ek, g, g, ∅, fun _ _ _ => none, fun _ _ _ => none, fun _ => none, fun _ => none, []⟩
/-- Capsules from the stores' own keys. -/
def means (pub : Key → (x : PrfIn kem.CT) → Prog Z R x.Ans)
    (secret : Vault L kem → Label L kem.CT → Key → (x : PrfIn kem.CT) → Prog Z R x.Ans) : Means L kem R := ⟨pub, secret, fun _ _ => kem.encaps, fun v s c => pure (kem.decaps (v.ring s).dk c)⟩

/-! ## Values under hidden keys -/
/-- The tables that stay with the stores: the public table, the coin key of each new share, and a table for each name. -/
abbrev Own (L : Line) (CT : Type) := (Key ⊕ Label L CT) × PrfIn CT ⊕ Seat L
abbrev Own.Ans : Own L CT → Type := Two (fun z => z.2.Ans) fun _ => Key
def Own.law : (z : Own L CT) → PMF z.Ans := laws (fun z => z.2.dist) fun _ => unif Key
/-- Where a value under the hidden key h lies. For a sharing of the key, values of signing lie in the tables of the key's
committee (base), and the streams of points and the bytes of blinds in those of resharing (deal). -/
def secret (base : L.Place → (x : PrfInput) → Prog Z R x.Ans) (deal : (z : Deal.Cell L) → Prog Z R z.Ans)
    (own : (z : Own L kem.CT) → Prog Z R z.Ans) (v : Vault L kem) (h : Label L kem.CT) (_ : Key) (x : PrfIn kem.CT) : Prog Z R x.Ans :=
  let rest : Prog Z R x.Ans := own (.inl (.inr h, x))
  match h, x, rest with
  | .coin (c, _) o, .base x, rest | .pair c o .., .base x, rest => if v.Inner o then base c x else rest
  | _, .point rid lo hi _, rest => if v.Inner (some rid) then deal (.inl (rid, lo.party, hi.party)) else rest
  | .coin s o, .draw me fresh .blinds view, rest => if v.Inner o ∧ me = oldNo s.2 then deal (.inr (s, view, fresh)) else rest
  | .hk s, .coinKey .., _ => own (.inr s)
  | _, _, rest => rest
/-- All these tables: the pads of each committee, the gate values, the coins, those of resharing and the stores' own. -/
inductive Spot (L : Line) (CT : Type)
  | pad (c : L.Place) (z : Wide.Edge) | gate (e : Falls.Gate.Edge) | coins (z : Sums.Place L) | deal (z : Deal.Cell L) | own (z : Own L CT)
abbrev Spot.Ans : Spot L CT → Type | pad .. => Wide.Pads | gate _ => Key | coins z => z.Ans | deal z => z.Ans | own z => z.Ans
def Spot.law : (z : Spot L CT) → PMF z.Ans | pad .. => unif _ | gate _ => unif _ | coins z => z.law | deal z => z.law | own z => z.law
/-- The means on these tables. -/
def tabled (read : (z : Spot L kem.CT) → Prog Z R z.Ans) : Means L kem R :=
  means (fun k x => read (.own (.inl (.inl k, x)))) (secret (fun c => fun
    | .pad i j k x => Wide.part k <$> read (.pad c ((k, x), i, j)) | .gate i j d l => read (.gate ((i, j), d, l))
    | .coins i s u x => read (.coins ⟨c, i, s, u, x⟩)) (fun z => read (.deal z)) fun z => read (.own z))

/-! ## The reduction to ML-KEM -/
/-- The number of capsules that were made for the machine s. -/
def Vault.toward (v : Vault L kem) (s : Seat L) : ℕ := v.log.countP fun | .wrapped _ _ _ d _ => d = s | _ => false
/-- The capsule of the sender in an input of the PRF on both capsules. -/
def sentIn : PrfIn CT → Option CT | .pair a b _ low high => some (if a < b then low else high) | _ => none
instance (x : PrfIn CT) : Nonempty x.Ans := ⟨x.dist.support_nonempty.some⟩
/-- **The reduction to one capsule.** The machine s has the problem's key, and capsule number n for s is the problem's. The
layer runs the stores on hidden keys. It freezes its state, and answers from it with the stores' own keys, once s or the sender of this capsule is corrupted, if it must open
the capsule before it is placed, if two capsules for honest machines equal it, or if coins of a capsule are read twice. It accepts if the capsule was
placed and the PRF was called at the problem's key beside this capsule. -/
def toCca (s : Seat L) (n : ℕ) : Layer (Seat L → kem.EK) (Door.Reply (L := L) (kem := kem)) α (kem.EK × kem.CT × Key)
    (fun _ : kem.CT => Option Key) Bool where
  σ := (kem.CT × Key) × Bool × Vault L kem
  Z := Spot L kem.CT
  V := Spot.Ans
  ν := Spot.law
  first y := (fun k => (update k.1 s y.1, y.2, false, .first (update k.1 s y.1) k.2)) <$> closed (rings L kem)
  host x := fun (y, done, v) =>
    let placed := n < v.toward s
    let stop : Prop := done ∨ match x with
      | .fall d _ => d = s ∨ .wrapped y.1 y.2 d s true ∈ v.log
      | .key d _ (.link r _ k _ c) => d = s ∧ c = y.1 ∧ ¬ placed ∧ ((v.ring d).sent r k).isSome
      | .key _ _ (.send _ me fresh k tid _) => ∃ h κ b, .used h κ (.capsule me fresh k tid) b ∈ v.log
      | _ => False
    let twice (v : Vault L kem) := 2 ≤ v.log.countP fun | .wrapped c _ _ _ true => c = y.1 | _ => false
    let m := tabled fun z => call (Sum.inr z)
    if stop then (fun r => (r.1, y, true, v)) <$> stores F m x v else (fun r => if twice r.2 then (r.1, y, true, v) else (r.1, y, false, r.2)) <$> stores F { m with
      wrap := fun v d ek u => if d = s ∧ v.toward s = n then y else kem.encaps ek u
      unwrap := fun v d c => if d = s then (·.getD y.2) <$> call (Sum.inl c) else m.unwrap v d c } x v
  last _ := fun (y, _, v) => pure (decide (n < v.toward s ∧ ∃ x, .asked y.2 x ∈ v.log ∧ sentIn x = some y.1))
end Graupel.Reshare.Moves
