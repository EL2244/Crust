import Graupel.Keygen.Links.Bytes.Statement
import Fips204.Statement.Keccak
/-! # The specified digest as a writing

Section 3 and the appendix of specs/moulin-unaided.md, with the task of section 2 of specs/graupel-keygen.md. The labels, the framing by
encode_string, the task, the nonces and the link of round 0 are written out, and H is any function on bytes, SHA3-512 among them. The
common parts of later replies are any bytes that fix a reply among those of one place, up to the nonces of round 0, which they skip.

Nonces are ideal in the model: the number k of an honest run, written here as k below 2 ^ 64, or a number k that the adversary names,
written as 2 ^ 64 + k. The number that a task cites stands for the hash of the committee. No claim shows an adversary whose runs meet
formed histories alone. The relay of JoinedSpec repeats the nonces in each reply and is not one. -/
noncomputable section
namespace Graupel.Keygen.Links.Bytes.Specified
open Classical Function Common
open Moulin.Engine (Setup)

/-! ## The bytes -/
def ascii (s : List Char) : Common.Bytes := s.map fun c => .ofNat 256 c.toNat
/-- The input of Hash: the label and the parts, each by encode_string. -/
def framed (label : List Char) (parts : List Common.Bytes) : Common.Bytes :=
  (ascii (['m', 'o', 'u', 'l', 'i', 'n', '-', 'u', '/'] ++ label) :: parts).flatMap Fips204.Keccak.encodeString
/-- A number in 64 little-endian bytes. -/
def bytes64 (x : ℕ) : Common.Bytes := List.ofFn fun i : Fin 64 => .ofNat 256 (x / 256 ^ i.val)
def nonce (x : ℕ ⊕ ℕ) : Common.Bytes := bytes64 (x.elim id (2 ^ 64 + ·))
def Small (x : ℕ ⊕ ℕ) : Prop := x.elim (· < 2 ^ 64) (2 ^ 64 + · < 2 ^ 512)
/-- The design, the kind, no attempts, the committee, its N parties and an empty name. -/
def task (N no : ℕ) : List Common.Bytes := [ascii ['g', 'r', 'a', 'u', 'p', 'e', 'l', '1'], [1], [0], bytes64 no,
  .ofNat 256 N :: (List.range N).flatMap fun i => [.ofNat 256 (i + 1), 0], []]
section
variable (H : Common.Bytes → Digest) {N : ℕ} (no : ℕ) (ns : Fin N → ℕ ⊕ ℕ)
def sid : Digest := H (framed ['s', 'i', 'd'] (task N no ++ List.ofFn (nonce ∘ ns)))
def linked (dg : Digest) (common : Common.Bytes) : Common.Bytes := framed ['v', 'i', 'e', 'w'] [List.ofFn dg, common]
def view (common : Common.Bytes) (dg : Digest) : Digest := H (linked dg common)
/-- The digest starts at sid, takes the reply to round 0, and then the later common parts, which are listed newest first. -/
def digest (later : List Common.Bytes) : Digest := later.foldr (view H) (view H (List.ofFn (nonce ∘ ns)).flatten (sid H no ns))
/-- The bytes of a name after its label, and the string that H reads for a name or a link. -/
def named : Common.Bytes := (task N no ++ List.ofFn (nonce ∘ ns)).flatMap Fips204.Keccak.encodeString
def string : Common.Bytes ⊕ Digest × Common.Bytes → Common.Bytes := Sum.elim (framed ['s', 'i', 'd'] [] ++ ·) fun x => linked x.1 x.2
/-- Some nonce is that of an honest run, and each nonce fits its 64 bytes. -/
def Lists : Prop := ∃ j, (ns j).isLeft
def Fit : Prop := Lists ns ∧ ∀ j, Small (ns j)
end

/-! ## The replies -/
variable {G : Setup}
abbrev Reply (G : Setup) := Moulin.Engine.Common G ⊕ Part
def nonces : Reply G → Fin G.n → ℕ ⊕ ℕ := Sum.elim (·.nonces) fun _ _ => .inr 0
/-- The common part of each reply to rounds 1 to 31 and the shapes of these replies by their place. A later reply may mark its place in
the field of nonces. -/
structure Format (G : Setup) where
  (common : Reply G → Common.Bytes) (Shape : ℕ → Reply G → Prop)
  fixes : ∀ k c c', Shape k c → Shape k c' → (k = 0 → nonces c = nonces c') → common c = common c' → c = c'
/-- The reply to round 23. -/
def Opened : Reply G → Prop | .inr (.opened ..) => True | _ => False
variable (f : Format G) (gap : Prop)
/-- The common parts that a reply stands for. In a model with a gap, no history holds the empty reply to round 22, and the reply to
round 23 stands for both. -/
def Format.later (c : Reply G) : List Common.Bytes := f.common c :: if gap ∧ Opened c then [[]] else []
/-- Each reply has the shape of its place. The first one carries the nonces, as the model's channel code sets it, and no other does. -/
def Format.Kept (ns : Fin G.n → ℕ ⊕ ℕ) : List (Reply G) → Prop
  | [] => True
  | c :: l => f.Shape l.length c ∧ (if l = [] then nonces c = ns else ¬ Lists (nonces c)) ∧ (gap → (Opened c ↔ l.length = 21)) ∧ Kept ns l
/-- The histories of the session s are formed, and they have the specified bytes under W and the specified digests under h. -/
def Reads {S : Type} (W : Writing S (Reply G) Common.Bytes) (h : S ⊕ Digest × Reply G → Digest) (H : Common.Bytes → Digest) (s : S) (no : ℕ)
    (ns : Fin G.n → ℕ ⊕ ℕ) : Prop := W.Formed (s, []) ∧ W.bytes (s, []) = (named no ns, []) ∧ Channels.chain h s [] = sid H no ns ∧
  ∀ l, l ≠ [] → f.Kept gap ns l → let later := l.flatMap (f.later gap)
    W.Formed (s, l) ∧ W.bytes (s, l) = (named no ns, later ++ [(List.ofFn (nonce ∘ ns)).flatten]) ∧ Channels.chain h s l = digest H no ns later

/-! ## Claims -/
/-- **A collision of the walk is a collision on strings.** -/
def Framing : Prop := Injective string
/-- **The specified digest meets the premise on bytes**, in all sessions of the task that deals nothing. The name of a run before its first
reply, which lists no nonce, is formed too. -/
def Meets : Prop := ∀ T N C R (J₀ : Joint (Program.setup T N C R)) (f : Format (Program.setup T N C R)) H home K, N ≤ 128 →
  ∃ (J : Joint (Program.setup T N C R)) (W : Writing J.late.Name (J.late.Past ⊕ Part) Common.Bytes),
    J = { J₀ with hash := J.hash } ∧ W.Takes J.late.hash (H ∘ string) ∧
    ∀ no < 2 ^ 512, let t : Moulin.Engine.Task _ := ⟨.batch Finset.univ home no K⟩
      W.Formed ((t, fun _ => .inr 0), []) ∧ ∀ ns, Fit ns → Reads f False W J.late.hash H (t, ns) no ns
/-- Some format gives each first reply and each later reply its shape. It writes all fields but the nonces of round 0, and it is not the
specified one. -/
def Kept : Prop := ∀ G : Setup, ∃ f : Format G, ∀ k c, (k = 0 ↔ Lists (nonces c)) → f.Shape k c
/-- Control: the link of round 0 cannot be folded into the bytes of the next one, and names need a form. For every H and two lists of
nonces, the specified bytes of the link of round 1 do not fix both sid and the list. Two nonces of the model have the same 64 bytes. -/
def Control : Prop := (∀ (H : Common.Bytes → Digest) x x' common, ¬ Injective fun y : Digest × Bool => linked (view H (cond y.2 x x') y.1) common) ∧
  ∃ x x', x ≠ x' ∧ nonce x = nonce x'
end Graupel.Keygen.Links.Bytes.Specified
