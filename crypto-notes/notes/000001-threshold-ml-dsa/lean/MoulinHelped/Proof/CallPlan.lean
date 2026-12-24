import Moulin.Proof.Signer.Whole.AlgRingRoot
import MoulinHelped.Model.Bytes.Coordinator
import MoulinHelped.Proof.LinkKeepPut
import MoulinHelped.Proof.LinkMachSound
import MoulinHelped.Proof.Packed.SizeForms
import MoulinHelped.Proof.Simulation.ShapeDigest
open Moulin
noncomputable section
namespace MoulinHelped.ByteBlame.Road
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Keep MoulinHelped.Linking.Mch
open Moulin.Engine (nth)
open Common.Hop (eval)
variable {G : Setup} {α β γ : Type} (k : Kit G) (g : Fix')

def Lawful : Prop := ∀ c : Cell, g (.inr c) ∈ c.law.support
def Quiet (s s' : HiddenStore G) : Prop := ∀ p ∈ s'.disclosed, p.1 ∉ s.disclosed.map (·.1) →
  .inr p.2 ∉ s.names ∧ ∀ p' ∈ s'.disclosed, p'.2 = p.2 → p'.1 = p.1
def Step (x : Vault G) (σ : Mach G) (y : x.Reply) (σ' : Mach G) : Prop :=
  (y, σ') ∈ (fixed g (hostM k x σ)).support ∧ Quiet (sh σ) (sh σ') ∧ ¬ Excused (view σ')
def Path : Prog (Vault G) Vault.Reply β → Mach G → β → Mach G → Prop
  | .ret a, σ, b, σ' => b = a ∧ σ' = σ
  | .draw p f, σ, b, σ' => ∃ a ∈ p.support, Path (f a) σ b σ'
  | .ask x f, σ, b, σ' => ∃ y σ₁, Step k g x σ y σ₁ ∧ Path (f y) σ₁ b σ'
abbrev St (G : Setup) := Wires G × Mach G
def Makes (x : ByteMove G) (z : St G) (y : x.Reply) (z' : St G) : Prop := Path k g (z.1.answer k x) z.2 (y, z'.1) z'.2
def Free (m : List ℕ) : St G → St G → Prop := Relation.ReflTransGen fun z z' => ∃ x, ¬ Holds m x ∧ ∃ y, Makes k g x z y z'
def Steady (I : St G → Prop) : Prop := ∀ x z y z', I z → Makes k g x z y z' → I z'
abbrev oras : Oracles := fun o => g (.inl o)
def begun (pk : Party G → Bytes) (x : Party G → Dig) : St G := ({ pk := pk }, (.init, { seeds := x }, {}), {})

def hashOf (w : String) (y : List Bytes) : Bytes := List.ofFn (n := 64) (g (.inr (.pub (.hash (encode (label w :: y))))))
def tagOf (e : ℕ ⊕ Bytes) (y : List Bytes) : Bytes := Stream.read (eval (onCells g) (HiddenStore.prfAt 1 e "echo" y)) 0 32
variable (s : HiddenStore G)
def seen (w : String) (y : List Bytes) : Stream := eval (onCells g) (s.ask (.g (label w) (encode y)))
def Stands (n : ℕ) (w : String) (y : List Bytes) (u : Stream) : Prop := ∃ e, s.names[n]? = some e ∧
  eval (onCells g) (s.gAt e w y) = u ∧ ∀ c, e = .inl c →
    w = "key" ∨ w = "seed" ∨ c ∈ s.disclosed.map (·.1) ∨ (s.fixed.lookup (2, c, label w, encode y)).isSome
def Shows (n : ℕ) (x : Bytes) : Prop := x.length = 64 ∧ (s.names[n]? = some (.inr x) ∨ ∃ c, s.names[n]? = some (.inl c) ∧ (c, x) ∈ s.disclosed)
structure Clean : Prop where
  long : ∀ b, .inr b ∈ s.names → b.length = 64
  shown : ∀ p ∈ s.disclosed, p.2.length = 64 ∧ ∀ p' ∈ s.disclosed, (p.1 = p'.1 ↔ p.2 = p'.2)
  fixed : ∀ x ∈ s.fixed, (∃ m v, x.2 = (.draws m v, 0) ∧ (∀ (u : Stream) (n : Fin (2 ^ 21)), (u.fill m v).draw m n = v n) ∧
      x.1.2.2.1 ∉ ["key", "seed", "dither"].map label ∧
      ∀ (z : StreamId) y, z.input = some y → x.1.1 = 2 → x.1.2.2 = (label y.1, encode y.2) → m = modulus z.2.1) ∨
    ∃ c y r d, (∃ u : Fin 8 → Stream, ditherOf r (nth u) = d) ∧ x ∈ (Disclosure.dither y r d).points c ∧
      ∀ x' ∈ (Disclosure.dither y r d).points c, s.fixed.lookup x'.1 = some x'.2
structure Later (s' : HiddenStore G) : Prop where
  (names : s.names <+: s'.names) (pairs : s.pairs <+: s'.pairs) (tagged : s.tagged ⊆ s'.tagged)
  (shows : ∀ n x, Shows s n x → Shows s' n x) (stands : ∀ n w y u, Stands g s n w y u → Stands g s' n w y u)
def Good (z : St G) : Prop := Keep.Inv k g z.1 (view z.2) ∧ ¬ Excused (view z.2) ∧ Clean (sh z.2)
def Walks : Prop := ∀ (G : Setup) (k : Kit G) (g : Fix'), k.Ok → (∀ pk x, Keep.Inv k g (begun pk x).1 (begun pk x).2) ∧
  ∀ x s σ, Keep.Inv k g s σ → ¬ Excused σ → Runs k g (fun y σ' => Keep.Inv k g y.2 σ') (Wires.answer k x s) σ

variable (l : Link G)
def Briefed (n : ℕ) (w : String) (y : List Bytes) (x : Bytes) : Prop := ∃ u, Stands g s n w y u ∧ x = u.read 0 192
def Sealed (j : Party G) (y : List Bytes) (τ : Bytes) : Prop :=
  ∃ c, pairOf s l j = some (.inl c) ∧ (c, encode y) ∈ s.tagged ∧ τ = tagOf g (.inl c) y
def Tagged (name : String) (y : Party G → Bytes) (j : Party G) (τ : Bytes) : Prop :=
  τ.length = 32 ∧ (j ∉ G.corrupt → Sealed g s l j (l.tagged name l.party j (y j)) τ)
def Piece (b : Message G) : Field G → List Bytes → Prop
  | .nonces, x => x = [l.nonce] ∧ l.nonce.length = 64
  | .deal d, x => x = ((Field.deal d).targets l.task l.party).map fun j => pack (dealForm l.task d) (b.deal d j)
  | .packed n, x => x = (packing l.task l.party n b).map fun y => pack [y.1] y.2
  | .sum _ f, x => x = [pack f b.sum]
  | .toCoordinator _ f, x => x = [pack f b.toCoordinator]
  | .list f, x => x = [pack f (b.entry l.party)]
  | .echo name by' to' f more, x => let F : Field G := .echo name by' to' f more; let e := pack (F.entry l.task l.party) (b.entry l.party)
      ∃ τ, x = e :: τ ∧ List.Forall₂ (Tagged g s l name fun _ => e) (F.targets l.task l.party) τ
  | .batched name y, x => let F : Field G := .batched name y
      ∃ τ, x = pack [y] b.toCoordinator :: τ ∧ List.Forall₂ (Tagged g s l name fun j => pack (F.piece l.task).1 (b.entry j)) (F.targets l.task l.party) τ
  | .octets _, x => if l.n = 0 then l.seeds.length = l.task.candidates ∧
        List.Forall₂ (fun y : ℕ × ℕ => Briefed g s y.1 "seed" [l.nonce, le 2 (l.task.number l.party), le 2 y.2]) l.seeds.zipIdx x
      else if l.n = 1 then
        List.Forall₂ (fun j => Briefed g s (l.runs j) "key" (l.sid :: (l.ends j).map (le 2 ∘ l.task.number))) (l.task.partners l.party) x
      else #l.audited = l.task.audits ∧ List.Forall₂ (fun c => Shows s (l.seeds.getD c 0)) (l.audited.sort (· ≤ ·)) x
  | _, _ => False
def Wrote (b : Message G) (p : Parts G) : Prop :=
  p.map (·.1) = l.fields ∧ ∀ x ∈ p, if l.party ∈ x.1.senders l.task then Piece g s l b x.1 x.2 else x.2 = []
def flat (p : Parts G) : Bytes := (p.flatMap (·.2)).flatten
def Arced (n : ℕ) (i j : Party G) (a : PairStreams) : Prop := ∀ u ≠ Use.online, ∀ h : Bool, ∃ v : Stream,
  (l.streamId i j u h).input.elim (v = 0) (fun y => Stands g s n y.1 y.2 v) ∧
    ∀ e, if h then (a u e).2 = (v.draw q e : Fq) else (a u e).1 = (v.draw Moulin.P e : Fp)
def Arcs (named : Party G → Option (PairStreams × PairStreams)) : Prop := ∀ j ∈ l.task.partners l.party, ∃ a, named j = some a ∧
  Arced g s l (l.runs j) l.party j a.1 ∧ Arced g s l (l.runs j) j l.party a.2
def Diths (d : ℕ → Pair) : Prop := ∀ c < l.seeds.length, ∃ u : Fin 8 → Stream, d c = ditherOf l.task.roundingRow (nth u) ∧
  ∀ j : Fin 8, Stands g s (l.seeds.getD c 0) "dither" (l.dither c ++ [le 2 j]) (u j)
def Armed : Prop := (∀ c ∈ l.seeds, c < s.names.length) ∧ (1 ≤ l.n → (∀ j ∈ l.task.partners l.party, l.runs j < s.names.length) ∧
  ∀ j ∈ others l, j ∉ G.corrupt → ∃ c, pairOf s l j = some (.inl c))

structure Like (l' : Link G) : Prop where
  (t : l'.task = l.task) (parts : l'.parts = l.parts) (rid : l'.sid = l.sid) (dg : l'.digest = l.digest) (nu : l'.ditherSalt = l.ditherSalt)
  (audited : l'.audited = l.audited) (n : l'.n = l.n) (start : l'.start = l.start) (tries : l'.attempts = l.attempts) (short : l'.fast = l.fast)
def picksOf : MoulinHelped.Step → Bytes
  | .testValue y => (List.range 32).flatMap fun τ => (y τ).elim [] fun c => List.ofFn fun e => .ofNat 256 (c e % 3).toNat
  | _ => []
def pickedAt (s : State G) : Bytes := (l.runBelow.getRight?.bind (s.runs[·]?)).elim [] fun a => picksOf (a.log.head?.elim .other (·.1.step))
theorem pickedAt_left {l : Link G} {e} (h : l.runBelow = .inl e) (s : State G) : pickedAt l s = [] := by rw [pickedAt, h]; rfl
theorem pickedAt_right {l : Link G} {s : State G} {e a m b} (h : l.runBelow = .inr e) (ha : s.runs[e]? = some a) (hl : a.log.head? = some (m, b)) :
    pickedAt l s = picksOf m.step := by simp only [pickedAt, h, Sum.getRight?, Option.bind, ha, Option.elim, hl]
structure Kin (l' : Link G) : Prop where
  (seat : l'.party = l.party) (first : l'.first = l.first) (keys : l'.keys = l.keys) (nonce : l'.nonce = l.nonce)
  (seeds : l'.seeds = l.seeds) (runs : l.n ≠ 0 → l'.runs = l.runs)
variable (x : Cut G) (common : Bytes)
def took : Link G := let rid := if l.n = 0 then hashOf g "rid" (l.parts ++ (l.task.partyList ++ l.task.receiverList).map x.bytes) else l.sid
  { l with sid := rid, n := l.n + 1, digest := hashOf g "view" [if l.n = 0 then rid else l.digest, common] }
def heardAs (w : Wires G) : Broadcast G := let l' := took g l x common
  l'.common x w (if l'.n = 3 ∧ l.task.attempts ≠ 0 then audits g (encode [l'.sid, x.word]) else 0) common
def noWires : Wires G := ⟨fun _ => [], [], [], [], []⟩
def next : Link G := let l' := took g l x common
  { l' with ditherSalt := if l'.n = 2 then x.word else l.ditherSalt, audited := if l'.n = 3 then (heardAs g l x common noWires).audited else l.audited }
def sealedAt (m : Option Bytes) (l' : Link G) : Link G := let v := viewed (if l.n = 0 then (took g l x common).sid else l.digest) common m
  { l' with digest := hashOf g v.1 v.2 }
theorem sealedAt_next : sealedAt g l x common none (next g l x common) = next g l x common := rfl
def Passes (y : (Field G × Party G) × Bytes) : Prop := let spread : Bool := y.1.1 matches .batched ..
  Sealed g s l y.1.2 (l.tagged (nameOf' y.1.1) y.1.2 l.party (if spread then y.2.take (y.2.length - 32) else x.bytes y.1.2))
    (if spread then y.2.drop (y.2.length - 32) else y.2)
def ownEntry (f : Field G) : Bytes := match f with | .nonces => l.nonce | f => pack (f.entry l.task l.party) (l.last.entry l.party)
def Put (c : ℕ) (x : Response G) (y : Option Bytes) (z : St G) : Prop := match x with
  | .sent b => z.1.links[c]? = some (putLink l b) ∧ ∃ p, Wrote g (sh z.2) l b p ∧ y = some (flat p)
  | .complaint j => z.1.links[c]? = some { l with isOpen := false } ∧ y = some (le 1 (l.task.number j))
  | _ => z.1.links[c]? = some { l with isOpen := false } ∧ y = some []
theorem deposits_none {l : Link G} (h : ¬ (l.n = 19 ∧ l.attempts = 0 ∧ l.task.attempts ≠ 0)) (y : Response G) : l.deposits y = y := by
  cases y <;> simp only [Link.deposits, if_neg h]
end MoulinHelped.ByteBlame.Road
