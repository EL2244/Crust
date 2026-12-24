import Moulin.Engine.Network
/-! # Channels and pairwise keys: the KEM, the inputs of the PRF, and the key store

This module defines a KEM whose keys and ciphertexts come from seeds, a PRF of a 32-byte key and a labelled input, and
a store that derives pairwise keys and evaluates the PRF under them. Level 0 is the protocol. At level 1 the store
takes the key of a ciphertext between honest parties, drawn ahead, by lookup. At level 2 it names the pairwise keys of
honest parties instead of computing them, and at level 3 a tag test fails when no honest party made that tag under the
named key. Ideal: a PRF stream is read as exact uniform draws mod P or mod q that never run out, and the lookup of a
ciphertext drawn ahead is a direct search. -/
open Common.Coin Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise
open Classical Finset
variable {G : Setup}

/-- 32 bytes as 256 bits, so that addition is XOR. -/
abbrev Block := Fin 256 → ZMod 2
/-- 64 bytes as 512 bits. -/
abbrev Wide := Fin 512 → ZMod 2
/-- A KEM whose algorithms take seeds. `gen` maps a 64-byte seed to a public key and a secret key. `enc` maps a public key
and a 32-byte seed to a ciphertext and a shared key, and `dec` returns a shared key. The predicates `key` and `ct` are
the input checks of the test of keys and ciphertexts (C8). -/
structure Kem where
  (gen : Wide → Common.Bytes × Common.Bytes) (enc : Common.Bytes → Block → Common.Bytes × Block) (dec : Common.Bytes → Common.Bytes → Block) (key ct : Common.Bytes → Prop)

/-- The names of the echoes that parties send after the final check. -/
inductive Echoed | omega1 | omega2 | t1 | t2 | key1 | key2 | tie1 | tie2 | weights | handed | stored
/-- The name of an echo, which is either an `Echo` or an echo after the final check. -/
abbrev Title := Echo ⊕ Echoed
/-- The parties of task `t` that send the echo of a given name. For echoes after the final check, the new parties send the
echo of the stored share and the old parties send the others. -/
def senders (t : Moulin.Engine.Task G) : Title → Finset (Party G) | .inl e => e.senders t | .inr .stored => t.new | _ => t.old
/-- The parties of task `t` that test the echo of a given name. Old and new parties test echoes `one` and `four`. New
parties test the echoes of weights, resharing and the stored share, and old parties test the rest. -/
def testers (t : Moulin.Engine.Task G) : Title → Finset (Party G)
  | .inl .one | .inl .four => t.old ∪ t.new | .inr .weights | .inr .handed | .inr .stored => t.new | _ => t.old
/-- The types a game uses for session identifiers, digests, the value `x` of an echo, and the context of a pairwise key.
It also fixes the types that the game reads from the PRF streams for pads, shares and signing requests. These stream
types are finite and nonempty. -/
structure Kinds where
  (Sid D X L Pad Share Long : Type) [fP : Fintype Pad] [nP : Nonempty Pad] [fS : Fintype Share] [nS : Nonempty Share]
  [fL : Fintype Long] [nL : Nonempty Long] [nC : Nonempty L]
attribute [instance] Kinds.fP Kinds.nP Kinds.fS Kinds.nS Kinds.fL Kinds.nL Kinds.nC
/-- The input of a tag from party `i` to party `j`. It consists of the echo name, a digest `d` and a value `x`. -/
structure Heard (G : Setup) (T : Kinds) where (name : Title) (i j : Party G) (d : T.D) (x : T.X)
/-- The PRF inputs, sorted by kind. `pair` derives a pairwise key from parties, a context and two ciphertexts, and
`outside` is such an input whose context is the hash of a committee or a task outside the setup. `echo` computes a
tag. The other inputs serve encryption to one receiver, the pad and share streams of a session, and online rounds 1 to
4 of a signing request. -/
inductive Input (G : Setup) (T : Kinds)
  | pair (i j : Party G) (label : T.L) (ct : Common.Bytes × Common.Bytes) | outside (y : Common.Bytes) | echo (e : Heard G T)
  | encryption (sid : T.Sid) (i j : Party G) | pad (sid : T.Sid) | share (sid : T.Sid) | request (step : Fin 4) (d : T.D)
variable {T : Kinds}
/-- The labels of PRF inputs. A label fixes what is read of the PRF output. -/
inductive Label | pair | echo | encryption | pad | share | request
/-- The label of an input. An `outside` input has the label `pair`. -/
abbrev Input.label : Input G T → Label
  | pair .. | outside _ => .pair | echo _ => .echo | encryption .. => .encryption | pad _ => .pad | share _ => .share | request .. => .request
/-- What is read of the PRF output under a label. Pairwise keys and tags read 32 bytes, and encryption to one receiver
reads a `Dealt` value. Pads, shares and signing requests read the types the game fixes in `T`. -/
abbrev Label.Val (T : Kinds) : Label → Type
  | pair | echo => Block | encryption => Dealt | pad => T.Pad | share => T.Share | request => T.Long
instance (l : Label) : Fintype (l.Val T) := by cases l <;> infer_instance
instance (l : Label) : Nonempty (l.Val T) := by cases l <;> infer_instance
/-- What is read of the PRF output on input `x`, as fixed by its label. -/
abbrev Input.Val (x : Input G T) : Type := x.label.Val T
/-- A PRF maps a 32-byte key and an input to an output whose type depends on the label of the input. -/
abbrev Prf (G : Setup) (T : Kinds) := Block → (x : Input G T) → x.Val

structure Hosts (G : Setup) where (host : Party G → Party G) (cap : Party G → Party G → ℕ)
variable (N : Hosts G)
abbrev Slot := Σ p : {p : Party G × Party G // p.1 ∉ G.C ∧ p.2 ∉ G.C ∧ p.1 ≠ p.2}, Fin (N.cap p.1.1 p.1.2)
variable {N}
def Slot.sender (s : Slot N) : Party G := s.1.1.1
def Slot.receiver (s : Slot N) : Party G := s.1.1.2
/-- The name of a pairwise key of two honest parties at level 2 and above. It records the two parties, the context and
both ciphertexts. -/
inductive Known (G : Setup) (T : Kinds) | made (i j : Party G) (label : T.L) (ct : Common.Bytes × Common.Bytes)
inductive Ora (N : Hosts G) (T : Kinds)
  | dec (a : Party G) (c : Common.Bytes) | table (s : Slot N) (x : Input G T) | named (k : Known G T) (x : Input G T)
abbrev Ora.Reply : Ora N T → Type | dec .. => Block | table _ x | named _ x => x.Val
instance (y : Ora N T) : Fintype y.Reply := by cases y <;> infer_instance
instance (y : Ora N T) : Nonempty y.Reply := by cases y <;> infer_instance
abbrev Asking (N : Hosts G) (T : Kinds) := Prog (Ora N T) Ora.Reply

inductive Svc (N : Hosts G) (T : Kinds)
  | pair (s : Slot N) (label : T.L) (ct : Common.Bytes) | pairC (j : Party G) (i : G.C) (own : Common.Bytes × Block) (label : T.L) (ct : Common.Bytes)
  | outside (a : Party G) (ct y : Common.Bytes) | eval (h : ℕ) (x : Input G T) | test (h : ℕ) (e : Heard G T) (t : Block)
  | agree (h h' : ℕ) | lose | read (h : ℕ)
abbrev Svc.Reply : Svc N T → Type
  | pair .. | pairC .. => ℕ | outside .. => Block | eval _ x => x.Val | test .. => Bool | read _ => Option Block | _ => Unit
structure Vault (G : Setup) (T : Kinds) where
  (keys : List (Bool × (Block ⊕ Known G T))) (sent : List (Known G T × Heard G T)) (lost : Bool)
def Vault.key (v : Vault G T) (h : ℕ) : Block ⊕ Known G T := (v.keys.getD h (false, .inl 0)).2
def Vault.add (v : Vault G T) (shared : Bool) (k : Block ⊕ Known G T) : ℕ × Vault G T :=
  (v.keys.length, { v with keys := v.keys ++ [(shared, k)] })
def Vault.flag (v : Vault G T) (p : Prop) : Unit × Vault G T := ((), { v with lost := v.lost || decide p })
variable (f : Prf G T) (level : ℕ) (tab : Slot N → Common.Bytes)
def opened (a : Party G) (c : Common.Bytes) (x : Input G T) : Asking N T x.Val :=
  if h : 1 ≤ level ∧ ∃ s, N.host s.receiver = a ∧ tab s = c then call (Ora.table h.2.choose x)
  else (f · x) <$> call (Ora.dec a c)
/-- The pair of ciphertexts in the derivation input of a pairwise key, with the ciphertext of the lower party first. `own`
is the ciphertext of party `j` and `ct` is the ciphertext of party `i`. Here parties are ordered over all committees
at once. The bytes that name the parties in the protocol may therefore put the old party first. -/
def ctx (j i : Party G) (own ct : Common.Bytes) : Common.Bytes × Common.Bytes := if j < i then (own, ct) else (ct, own)
def Vault.value (v : Vault G T) (h : ℕ) (x : Input G T) : Asking N T x.Val :=
  (v.key h).elim (fun k => pure (f k x)) fun k => call (Ora.named k x)
def Vault.Unsent (v : Vault G T) (h : ℕ) (e : Heard G T) : Prop := 3 ≤ level ∧ ∃ k, v.key h = .inr k ∧ (k, e) ∉ v.sent
def vault : (y : Svc N T) → Vault G T → Asking N T (y.Reply × Vault G T)
  | .pair s label ct, v => let j := s.sender; let i := s.receiver; let c := ctx j i (tab s) ct
    if 2 ≤ level then pure (v.add false (.inr (.made (min i j) (max i j) label c))) else do
      let mine : Block ← call (Ora.table s (.pair j i label c))
      pure (v.add false (.inl (mine + (← opened f level tab (N.host j) ct (.pair i j label c)))))
  | .pairC j i own label ct, v => let c := ctx j i own.1 ct; do
    pure (v.add true (.inl (f own.2 (.pair j i label c) + (← opened f level tab (N.host j) ct (.pair i j label c)))))
  | .outside a ct y, v => (·, v) <$> opened f level tab a ct (.outside y)
  | .eval h x, v => (·, match x, v.key h with | .echo e, .inr k => { v with sent := (k, e) :: v.sent } | _, _ => v) <$>
      v.value f h x
  | .test h e t, v => if v.Unsent level h e then pure (false, v) else
      (fun t' : Block => (decide (t = t'), v)) <$> v.value f h (.echo e)
  | .agree h h', v => pure (v.flag (v.key h ≠ v.key h'))
  | .lose, v => pure (v.flag True)
  | .read h, v => pure ((v.keys[h]?.filter (·.1)).bind (·.2.getLeft?), v)
end MoulinUnaided.Whole.Pairwise
