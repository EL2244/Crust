import Refine.GyreHelpedBatch.Statement.Values
/-! # The links

The three steps of the real link service (`GyreHelped.Links.Net.real`) as functions on bytes, for any KEM `K` that the outside
calls compute. The crate differs from that service in these ways. The fresh key pair, the coins of each encapsulation and the
run key of a party with itself hash its lasting decapsulation seed, where the service draws them. A run is named by a digest. A
key or a ciphertext that the KEM refuses, or a message of the wrong length, stops the step. `Statement/Service` ties each
step that answers to a run of the service's step, and carries no bound. -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)

/-- A KEM on bytes: the key of a seed, an encapsulation under given coins, and decapsulation. Keys and ciphertexts have 1,568
bytes, and secrets 32. -/
structure Kem where
  (key : Bytes → Bytes) (enc : Bytes → Bytes → Option (Bytes × Bytes)) (dec : Bytes → Bytes → Option Bytes)
  (key_length : ∀ s, (key s).length = 1568) (enc_length : ∀ e c, ∀ x ∈ enc e c, x.1.length = 1568)
  (enc_secret : ∀ e c, ∀ x ∈ enc e c, x.2.length = 32) (dec_secret : ∀ s c, ∀ x ∈ dec s c, x.length = 32)
/-- The stream `s` gives the bytes `f 0, f 1, …` in order, in parts of any lengths. -/
def Pours (X : Streams) (s : X.Stream) (f : ℕ → Fin 256) : Prop :=
  ∃ R : ℕ → X.Stream → Prop, R 0 s ∧ ∀ n s (out : Slice U8), R n s → X.hash_squeeze s out ⦃ s' o =>
    R (n + out.val.length) s' ∧ bytes o.val = (List.range' n out.val.length).map f ⦄
/-- The outside calls compute the oracles `O`, the KEM `K`, and the bytes `raw` of each stream. -/
structure Outside (X : Streams) (O : Oracles) (K : Kem) (raw : Bytes → List Bytes → ℕ → Fin 256) : Prop extends Draws X O where
  raw : ∀ l p, Input l p → X.hash_stream l p ⦃ s => Pours X s (raw (bytes l.val) (parts p.val)) ⦄
  key : ∀ s, X.kem_key s ⦃ r => bytes r.val = K.key (bytes s.val) ⦄
  enc : ∀ e c, X.encapsulate e c ⦃ r => r.map (fun x => (bytes x.1.val, bytes x.2.val)) = K.enc (bytes e.val) (bytes c.val) ⦄
  dec : ∀ s c, X.decapsulate s c ⦃ r => r.map (fun x => bytes x.val) = K.dec (bytes s.val) (bytes c.val) ⦄

/-- A party of `n` on its way through the links: its number, the run's name, all lasting keys, its three seeds, and for each
party the secret that it sent, the fresh key, the fresh secret that it sent and the pair key. -/
structure Linking where
  (n me : ℕ) (run : Bytes) (keys : ℕ → Bytes) (own fresh coins : Bytes) (sent freshKey freshSent lasting : ℕ → Bytes)
structure IsLinking (x : links.Linking) (y : Linking) : Prop where
  range : y.me < y.n ∧ y.n ≤ 2048 ∧ x.me.val = y.me
  run : bytes x.«name».val = y.run
  keys : owned x.keys.val = (List.range y.n).map y.keys ∧ ∀ p < y.n, (y.keys p).length = 1568
  seeds : bytes x.own.val = y.own ∧ bytes x.fresh.val = y.fresh ∧ bytes x.coins.val = y.coins
  sent : Strings x.sent.val ((List.range y.n).map y.sent)
  freshKey : owned x.fresh_keys.val = (List.range y.n).map y.freshKey ∧ ∀ p < y.n, (y.freshKey p).length ≤ 1568
  freshSent : Strings x.fresh_sent.val ((List.range y.n).map y.freshSent)
  lasting : Strings x.lasting.val ((List.range y.n).map y.lasting)
/-- The value `x` holds the pair keys and the run keys with `n` parties. -/
def IsLinks (n : ℕ) (x : links.Links) (y : (ℕ → Bytes) × (ℕ → Bytes)) : Prop :=
  Strings x.lasting.val ((List.range n).map y.1) ∧ Strings x.run.val ((List.range n).map y.2)

variable (O : Oracles) (K : Kem) (raw : Bytes → List Bytes → ℕ → Fin 256)
/-- A new party, whose private seed stands for its pair key with itself. -/
def Linking.new (n me : ℕ) (run : Bytes) (keys : ℕ → Bytes) (own seed priv : Bytes) : Linking :=
  let f := raw (label "link-seeds") [seed, own, run]
  let zero : ℕ → Bytes := fun _ => List.replicate 32 0
  ⟨n, me, run, keys, own, (List.range 64).map f, (List.range' 64 32).map f, zero, fun _ => [], zero, Function.update zero me priv⟩
namespace Linking
variable (y : Linking)
/-- The other parties, in order. -/
def peers : List ℕ := (List.range y.n).filter (· ≠ y.me)
/-- The `len` bytes from place `a` on in party `p`'s part of a message with `w` bytes for each other party. -/
def part (b : Bytes) (w a len p : ℕ) : Bytes := (b.drop (w * y.peers.idxOf p + a)).take len
/-- An encapsulation to party `p` under the key `e`, in pass 0 (lasting keys) or 1 (fresh keys). -/
def enclose (pass : Fin 256) (e : Bytes) (p : ℕ) : Option (Bytes × Bytes) :=
  K.enc e (ofFn (O.short (label "link-coins") [y.coins, y.own, e, [pass], le 4 p]))
/-- The key with party `p`, from the secret that this party sent and the one that it took: the lower party's first. -/
def ordered (l : String) (p : ℕ) (mine theirs : Bytes) : Bytes :=
  ofFn (O.short (label l) [y.run, le 4 (min y.me p), le 4 (max y.me p), if y.me < p then mine else theirs,
    if y.me < p then theirs else mine])
/-- The MAC of step 2 from `a` to `b`. -/
def mac (k : Bytes) (a b : ℕ) (e e' c : Bytes) : Bytes := ofFn (O.short (label "link") [k, y.run, le 4 a, le 4 b, e, e', c])
/-- A value for each other party, and the old one elsewhere. -/
def put (old new : ℕ → Bytes) : ℕ → Bytes := fun p => if p ∈ y.peers then new p else old p
/-- **Step 1.** -/
def first : Except Abort (Bytes × Linking) :=
  let c (p : ℕ) := y.enclose O K 0 (y.keys p) p
  if ∀ p ∈ y.peers, (c p).isSome then .ok (K.key y.fresh ++ y.peers.flatMap fun p => ((c p).getD ([], [])).1,
    { y with sent := y.put y.sent fun p => ((c p).getD ([], [])).2, freshKey := Function.update y.freshKey y.me (K.key y.fresh) })
  else .error .Rule
/-- **Step 2.** -/
def second (b : Bytes) : Except Abort (Bytes × Linking) :=
  let e := y.part b 3136 0 1568
  let s (p : ℕ) := K.dec y.own (y.part b 3136 1568 1568 p)
  let k (p : ℕ) := y.ordered O "pair" p (y.sent p) ((s p).getD [])
  let c (p : ℕ) := y.enclose O K 1 (e p) p
  if b.length = (y.n - 1) * 3136 ∧ ∀ p ∈ y.peers, (s p).isSome ∧ (c p).isSome then
    .ok (y.peers.flatMap fun p => ((c p).getD ([], [])).1 ++ y.mac O (k p) y.me p (y.freshKey y.me) (e p) ((c p).getD ([], [])).1,
      { y with freshKey := y.put y.freshKey e, lasting := y.put y.lasting k,
               freshSent := y.put y.freshSent fun p => ((c p).getD ([], [])).2 })
  else .error .Malformed
/-- **Step 3**: the pair keys and the run keys. -/
def third (b : Bytes) : Except Abort ((ℕ → Bytes) × (ℕ → Bytes)) :=
  let c := y.part b 1600 0 1568
  if b.length ≠ (y.n - 1) * 1600 then .error .Malformed
  else if ¬ ∀ p ∈ y.peers, y.part b 1600 1568 32 p = y.mac O (y.lasting p) p y.me (y.freshKey p) (y.freshKey y.me) (c p) then .error .Echo
  else if ∀ p ∈ y.peers, (K.dec y.fresh (c p)).isSome then
    .ok (y.lasting, y.put (fun _ => ofFn (O.short (label "run-self") [y.run, y.own]))
      fun p => y.ordered O "run" p (y.freshSent p) ((K.dec y.fresh (c p)).getD []))
  else .error .Malformed
end Linking

/-- **The links.** `new` takes 2 to 2,048 keys of the right length among which the party's own is that of its seed, and each step
gives the specification's reply and state, or its refusal, on any bytes. -/
def Links : Prop := Wide → ∀ (X : Streams) O K raw, Outside X O K raw →
  (∀ (me : Usize) run (keys : alloc.vec.Vec _) key own seed priv, owned keys.val = (List.range keys.val.length).map key →
    let n := keys.val.length
    links.Linking.new me run keys own seed priv ⦃ r => Gives IsLinking r
      (if 2 ≤ n ∧ n ≤ 2048 ∧ me.val < n ∧ (∀ p < n, (key p).length = 1568) ∧ K.key (bytes own.val) = key me then
        .ok (.new raw n me (bytes run.val) key (bytes own.val) (bytes seed.val) (bytes priv.val)) else .error .Rule) ⦄) ∧
  ∀ x y, IsLinking x y →
    x.first ⦃ r x' => Gives (fun v z => Sent v z.1 ∧ IsLinking x' z.2) r (y.first O K) ⦄ ∧
    ∀ b : Slice U8, x.second b ⦃ r x' => Gives (fun v z => Sent v z.1 ∧ IsLinking x' z.2) r (y.second O K (bytes b.val)) ⦄ ∧
      x.third b ⦃ r _ => Gives (IsLinks y.n) r (y.third O K (bytes b.val)) ⦄
end Refine.GyreHelpedBatch
