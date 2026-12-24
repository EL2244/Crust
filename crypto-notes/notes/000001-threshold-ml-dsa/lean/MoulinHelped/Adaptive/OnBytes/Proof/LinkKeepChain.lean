-- Counterpart under static corruption: `MoulinHelped.Proof.LinkKeepChain`.
import MoulinHelped.Adaptive.OnBytes.Proof.LinkKeepRun
import MoulinHelped.Adaptive.OnBytes.Proof.LinkShape
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Keep
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
attribute [local instance] noBad
variable {G : Setup} (k : Kit G) (g : Fix') (s : Wires G) (σ : Mach G)

abbrev wd : World G := σ.1.1.w
abbrev lt : State G := σ.1.1.s
abbrev fl : Finset (Party G) := σ.1.1.fallen
abbrev sh : HiddenStore G := σ.1.2.1
abbrev lg : Log := σ.1.2.2

def Hashed (w : String) (parts : List Bytes) (y : Bytes) : Prop := (encode (label w :: parts), y) ∈ (lg σ).hashes
def Home (y : Bytes) (ρ : ℕ) : Prop := ∃ data, (ρ, data, y) ∈ s.committees
def KeyHashed (key : KeyInfo) (y : Bytes) : Prop :=
  ∃ image : Bytes, image.length = 64 ∧ Hashed σ "key" [List.ofFn key.rho, pack [(true, 1536)] (MoulinMajority.ofQ (nth key.t)), image] y
def Holds (key : KeyInfo) (name : Bytes) (ρ : ℕ) : Prop := key.committee = ρ ∧ ∃ x ∈ s.stored, x.2.1 = name ∧ x.2.2.1 = key
def seatsOf (ρ : ℕ) (seats : Bytes) : Finset (Party G) := (G.members ρ).filter fun i => seats.tail.contains (.ofNat 256 (G.point i))
def Reads (parts : List Bytes) (t : Task G) : Prop := (encode parts).length < 2 ^ 100 ∧
  ∃ v kind K y seats name more ρ, parts = v :: [kind] :: [K] :: y :: seats :: name :: more ∧ Home s y ρ ∧ match t with
    | .keygen ρ' => kind.val = 1 ∧ more = [] ∧ ρ' = ρ
    | .batch S key K' => kind.val = (if K'.slots = 0 then 2 else 4) ∧ S = seatsOf ρ seats ∧ K'.attempts = K.val ∧ Holds s key name ρ ∧ ∃ h,
      (∃ T : Bytes, K'.signers = (T.tail.map (·.val)).toFinset ∧
        (K'.slots = 0 ∧ K'.holderCount = 0 ∧ more = [T, h] ∨ ∃ a b : Fin 256, a ≠ 0 ∧ K'.slots = a ∧ K'.holderCount = b ∧ more = [T, [a, b], h])) ∧ KeyHashed σ key h
    | .reshare S key ρ' => kind.val = 3 ∧ S = seatsOf ρ seats ∧ Holds s key name ρ ∧ ∃ new h, more = [new, h] ∧ Home s new ρ' ∧ KeyHashed σ key h
def Ctx (l : Link G) (y : Bytes) : Prop := if l.task.receivers = ∅ then y = l.parts.getD 3 [] else Hashed σ "task" l.parts y
def Foreign (x : Bytes) : Prop := (∃ d, Hashed σ "cohort" [d] x ∧ x ∈ s.barred) ∨
  ∃ p, Hashed σ "task" p x ∧ (p.getD 3 [] ∈ s.barred ∨ p.getD 6 [] ∈ s.barred)

def stat (l : Link G) : Link G :=
  { party := l.party, task := l.task, parts := l.parts, runBelow := .inl l.first, first := l.first, keys := 0, nonce := l.nonce, seeds := l.seeds, sent := l.sent }
def orig (l : Link G) : Task G := match l.task, l.parts with
  | .batch _ key K, [_, _, _, _, seats, _, _, [a, b], _] => .batch (seatsOf key.committee seats) key ⟨K.attempts, a, b, K.signers⟩
  | t, _ => t
def back (l : Link G) : Link G := { l with task := orig l }
def origins : List (Link G) := s.links.map fun l => stat (back l)
def targets (l : Link G) : List (Party G) := ((l.task.rounds.getD 0 []).filter (l.party ∈ ·.senders l.task)).flatMap (·.targets l.task l.party)
def both (l : Link G) (j : Party G) (ct : Bytes) : List Bytes :=
  if l.task.number l.party < l.task.number j then [(l.sent j).1, ct] else [ct, (l.sent j).1]
def xOf (l : Link G) (j : Party G) (y ct : Bytes) : List Bytes := [l.task.part l.party, l.task.part j, y] ++ both l j ct
def yOf (l : Link G) (j : Party G) (y ct : Bytes) : List Bytes := [l.task.part j, l.task.part l.party, y] ++ both l j ct
structure Made (l : Link G) : Prop where
  ok : l.task.Ok
  seat : l.party ∈ l.task.parties ∪ l.task.receivers
  reads : Reads s σ l.parts l.task
  nonce : l.nonce.length = 64 ∧ integer l.nonce ∈ σ.2.seen
  run : ∃ a ∈ (wd σ).runs[l.first]?, a.party = l.party ∧ a.transcript.task = l.task
  seeds : l.seeds.Nodup ∧ l.seeds ⊆ σ.2.seeded ∧ l.seeds.length = if l.party ∈ l.task.rounders then l.task.candidates else 0
  sent : ∀ j ∈ targets l, (l.sent j).1.length = 1568 ∧ (j ∈ fl σ ∧ (∃ b, (sh σ).kems[(l.sent j).2]? = some (.inr b)) ∨
    ∃ a, (sh σ).kems[(l.sent j).2]? = some (.inl a) ∧ (sh σ).cts[a]? = some (k.host j, (l.sent j).1) ∧ (sh σ).caps[a]? = some (k.host l.party, []))
  own : ∀ j ∈ targets l, ∀ j' ∈ targets l, (l.sent j).2 = (l.sent j').2 → j = j'
  owner : ∀ c ∈ l.seeds, (sh σ).namesOf[c]? = some (some (k.host l.party))
def Unlike (l l' : Link G) : Prop :=
  l.nonce ≠ l'.nonce ∧ l.seeds.Disjoint l'.seeds ∧ ∀ j ∈ targets l, ∀ j' ∈ targets l', (l.sent j).2 ≠ (l'.sent j').2
def Inherits (l : Link G) : Prop := ∀ j ∈ others l, j ∉ targets l → ∃ x ∈ s.stored, x.1 = l.party ∧ x.2.1 = l.parts.getD 5 [] ∧ l.keys j = x.2.2.2 j
def Replied (e : ℕ) : Prop := ∀ l ∈ s.links, l.first = e → l.n = 0 → l.isOpen = false

def Names (j : Party G) (y : Bytes) (v : ℕ ⊕ ℕ) : Prop := (∃ l ∈ origins s, l.party = j ∧ l.nonce = y ∧ v = .inl l.first) ∨
  v = .inr (integer y) ∧ integer y ∈ σ.2.seen ∧ ∀ l ∈ origins s, l.party = j → l.nonce ≠ y
def fieldsAt (t : Task G) (n tries start live taken : ℕ) (short : Bool := false) : List (Field G) :=
  if tries = 0 then t.rounds.getD n [] else (if short then fastRounds t tries live else onlineRounds t tries live taken).getD (n - start) []
def kindOf (past : List (Broadcast G)) (n tries start : ℕ) : Bool := tries ≠ 0 ∧ (past.getD (n - start) {}).fast
def csOf (t : Task G) (F : List (Field G)) (common : Bytes) : Option (List ((Field G × Option (Party G)) × Bytes)) :=
  let cs := F.flatMap fun f => ((f.senders t).map some ++ [none]).zip (f.common t) |>.map (f, ·)
  (cutBy (cs.map (·.2.2)) common).map (cs.map fun x => (x.1, x.2.1)).zip
def commonAt (i : Party G) (t : Task G) (x : Cut G) (n : ℕ) (rid common : Bytes) (nonces : Party G → ℕ ⊕ ℕ) : Broadcast G :=
  { Link.common { party := i, task := t, parts := [], runBelow := .inl 0, first := 0, keys := 0, sid := rid }
      x { pk := fun _ => [] } (if n = 3 ∧ t.attempts ≠ 0 then audits g (encode [rid, x.word]) else 0) common with nonces := nonces }
def Sealed (t : Task G) (tries : ℕ) (y common : Bytes) (m : Option Bytes) (y' : Bytes) : Prop :=
  (∀ p ∈ m, tries ≠ 0 ∧ p.length ≤ 2 ^ 18) ∧ Hashed σ (viewed y common m).1 (viewed y common m).2 y'
variable {σ} in
theorem Sealed.plain {t : Task G} {y common m y'} (h : Sealed σ t 0 y common m y') : m = none := by
  cases m; exacts [rfl, ((h.1 _ rfl).1 rfl).elim]
section
variable (m : Option Bytes) (r : Broadcast G)
theorem marked_nonces : (marked m r).nonces = r.nonces := by cases m <;> rfl
theorem marked_rid : (marked m r).sid = r.sid := by cases m <;> rfl
theorem marked_wave : (marked m r).request = r.request := by cases m <;> rfl
theorem marked_list : (marked m r).list = r.list := by cases m <;> rfl
theorem marked_audited : (marked m r).audited = r.audited := by cases m <;> rfl
end
def Marks (l : Link G) (m : Option Bytes) : Prop := ∀ p ∈ m, l.fast ∧ l.attempts ≠ 0 ∧ p.length ≤ 2 ^ 18
theorem Marks.long {l : Link G} {m} (h : Marks l m) (u : l.fast = false) : m = none := by
  cases m; exacts [rfl, by have := (h _ rfl).1; simp [u] at this]
theorem Marks.plain {l : Link G} {m} (h : Marks l m) (u : l.attempts = 0) : m = none := by
  cases m; exacts [rfl, ((h _ rfl).2.1 u).elim]
theorem facts_long {l : Link G} {x s common} (h : l.fast = false) : l.facts x s common = pure none := if_neg fun u => by simp [h] at u
theorem facts_plain {l : Link G} {x s common} (h : l.attempts = 0) : l.facts x s common = pure none := if_neg fun u => u.2 h
inductive Chained (parts nb : List Bytes) (rid : Bytes) : Task G → Bytes → (n tries start : ℕ) → List (Broadcast G) → Prop
  | base {t} : nb.length ≤ 256 ∧ (∀ x ∈ nb, x.length = 64) → Hashed σ "rid" (parts ++ nb) rid → t.Ok ∧ Reads s σ parts t →
      Chained parts nb rid t rid 0 0 0 []
  | view {t y y' n tries start past m} (i live taken cs common nonces) : Chained parts nb rid t y n tries start past →
      csOf t (fieldsAt t n tries start live taken (kindOf past n tries start)) common = some cs → Sealed σ t tries y common m y' →
      (if n = 0 then nb = (t.partyList ++ t.receiverList).map (Cut.bytes ⟨cs, []⟩) ∧
          ∀ j, if j ∈ t.partyList ++ t.receiverList then Names s σ j (Cut.bytes ⟨cs, []⟩ j) (nonces j) else nonces j = .inr 0
        else nonces = fun j => .inr (integer (Cut.bytes ⟨cs, []⟩ j))) → (t.slots ≠ 0 → n < 18) →
      Chained parts nb rid t y' (n + 1) tries start (marked m (commonAt g i t ⟨cs, []⟩ (n + 1) rid common nonces) :: past)
  | wave {t y y' n past} {short : Bool} (ts msg : Bytes) : Chained parts nb rid t y n 0 0 past → passAt t ≤ n → t.receivers = ∅ → ts.tail ≠ [] →
      ts.length < 2 ^ 100 ∧ ts = counted (ts.tail.map (·.val)) →
      Hashed σ "sign" [y, ts, msg, [if short then 1 else 2]] y' → t.slots = 0 →
      Chained parts nb rid t y' n ts.tail.length n ({ request := (ts.tail.map (·.val), msg), fast := short } :: past)
  | pass {t y past} : Chained parts nb rid t y 18 0 0 past → t.slots ≠ 0 → t.afterCommit.Ok →
      Chained parts nb rid t.afterCommit y 17 0 0 (Transcript.afterCommit ⟨t, past⟩).past
abbrev Chain (t : Task G) (parts nb : List Bytes) (rid : Bytes) := Chained g s σ parts nb rid t
def Digests (l : Link G) (d : Transcript G) : Prop :=
  d.task = l.task ∧ (1 ≤ l.n ∧ l.fast = kindOf d.past l.n l.attempts l.start) ∧ ∃ nb, Chain g s σ l.task l.parts nb l.sid l.digest l.n l.attempts l.start d.past
end MoulinHelped.Adaptive.OnBytes.Linking.Keep
