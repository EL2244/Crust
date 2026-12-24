import NistP.Protocol.EcdsaExec
import NistP.Protocol.Sha2

/-!
# Deterministic nonces for ECDSA (RFC 6979, section 3.2)

An executable specification over any keyed function `mac` with outputs of `hlen` bytes.
The generator is a loop without a bound (heuristically, it ends at once), so its result is a relation. A nonce that
gives `s = 0` is passed over like one that gives `r = 0`, as we read the RFC's erratum 3812.
This file needs no library beyond Lean's core.
-/
namespace NistP.Exec.Rfc6979
variable (c : Params) (mac : Bytes → Bytes → Bytes) (hlen : Nat)

/-- The state `(K, V)` of the generator. -/
structure State where
  K : Bytes
  V : Bytes

/-- `K = mac_K(V || tag || data)`, then `V = mac_K(V)`. -/
def update (s : State) (tag : UInt8) (data : Bytes) : State :=
  let K := mac s.K (s.V ++ [tag] ++ data)
  ⟨K, mac K s.V⟩

/-- Steps b to g, for the private key `d` and the digest `h`. -/
def init (d : Nat) (h : Bytes) : State :=
  let data := beBytes c.bytes d ++ beBytes c.bytes (bits2int c h % c.n)
  update mac (update mac ⟨zeros hlen, List.replicate hlen 1⟩ 0 data) 1 data

/-- Step h.2: `count` more values of `V`, joined, and the last of them. -/
def draw (K : Bytes) : (count : Nat) → (V : Bytes) → Bytes × Bytes
  | 0, V => ([], V)
  | count + 1, V =>
    let V' := mac K V
    let r := draw K count V'
    (V' ++ r.1, r.2)

/-- Step h, one turn: the candidate, and the state for the next turn. -/
def candidate (s : State) : Nat := bits2int c (draw mac s.K ((c.bits + 8 * hlen - 1) / (8 * hlen)) s.V).1
def next (s : State) : State := update mac ⟨s.K, (draw mac s.K ((c.bits + 8 * hlen - 1) / (8 * hlen)) s.V).2⟩ 0 []

/-- What `use` makes of the candidate, if it lies in `[1, n - 1]`. -/
def turn {α : Type} (use : Nat → Option α) (s : State) : Option α :=
  let k := candidate c mac hlen s
  if 0 < k ∧ k < c.n then use k else none

/-- Step h: the loop ends with what `use` makes of the first candidate that it accepts. -/
inductive Finds {α : Type} (use : Nat → Option α) : State → α → Prop
  | found {s a} : turn c mac hlen use s = some a → Finds use s a
  | again {s a} : turn c mac hlen use s = none → Finds use (next c mac hlen s) a → Finds use s a

/-- The first nonce in range. -/
def Nonce (d : Nat) (h : Bytes) : Nat → Prop := Finds c mac hlen some (init c mac hlen d h)

/-- Deterministic ECDSA: the signature by the first nonce in range for which `r` and `s` are not
zero. -/
def Signs (d : Nat) (h : Bytes) : Nat × Nat → Prop :=
  Finds c mac hlen (fun k => ecdsaSign c d k (bits2int c h)) (init c mac hlen d h)

theorem Finds.spec {α : Type} {use : Nat → Option α} {s : State} {a : α}
    (h : Finds c mac hlen use s a) : ∃ k, 0 < k ∧ k < c.n ∧ use k = some a := by
  induction h with
  | found e =>
    simp only [turn] at e
    split at e
    · rename_i hk; exact ⟨_, hk.1, hk.2, e⟩
    · cases e
  | again _ _ ih => exact ih

/-- STATUS: The loop of the RFC 6979 generator has at most one result. -/
theorem Finds.unique {α : Type} {use : Nat → Option α} {s : State} {a b : α}
    (h : Finds c mac hlen use s a) (k : Finds c mac hlen use s b) : a = b := by
  induction h with
  | found e => cases k with
    | found e' => exact Option.some.inj (e.symm.trans e')
    | again e' _ => cases e.symm.trans e'
  | again e _ ih => cases k with
    | found e' => cases e.symm.trans e'
    | again _ k => exact ih k

/-- STATUS: A nonce returned by the RFC 6979 generator lies in `[1, n - 1]`, whatever the keyed
function is. -/
theorem nonce_range {d k : Nat} {h : Bytes} (hk : Nonce c mac hlen d h k) : 0 < k ∧ k < c.n := by
  obtain ⟨k', h0, hn, e⟩ := Finds.spec c mac hlen hk
  cases e; exact ⟨h0, hn⟩

/-- STATUS: A deterministic signature is an ECDSA signature of the digest by some nonce in
`[1, n - 1]`. -/
theorem sign_spec {d : Nat} {h : Bytes} {rs : Nat × Nat} (hs : Signs c mac hlen d h rs) :
    ∃ k, 0 < k ∧ k < c.n ∧ ecdsaSign c d k (bits2int c h) = some rs :=
  Finds.spec c mac hlen hs

/-! ## Test vectors: RFC 6979, appendices A.2.6 (P-384) and A.2.7 (P-521)

These are tests, run by the compiler's evaluator. -/
section
open Hash

/-- What turn number i gives. -/
private def nonceAt (i : Nat) (c : Params) (mac : Bytes → Bytes → Bytes) (hlen d : Nat) (h : Bytes) : Option Nat :=
  turn c mac hlen some (i.repeat (next c mac hlen) (init c mac hlen d h))
private def signAt (i : Nat) (c : Params) (mac : Bytes → Bytes → Bytes) (hlen d : Nat) (h : Bytes) : Option (Nat × Nat) :=
  turn c mac hlen (fun k => ecdsaSign c d k (bits2int c h)) (i.repeat (next c mac hlen) (init c mac hlen d h))

private def d384 : Nat := 0x6B9D3DAD2E1B8C1C05B19875B6659F4DE23C3B667BF297BA9AA47740787137D896D5724E4C70A825F872C9EA60D2EDF5
private def d521 : Nat := 0x0FAD06DAA62BA3B25D2FB40133DA757205DE67F5BB0018FEE8C86E1B68C7E75CAA896EB32F1F47C70855836A6D16FCC1466F6D8FBEC67DB89EC0C08B0E996B83538

#guard nonceAt 0 params384 hmacSha384 48 d384 (sha384 (ascii "sample")) = some
  0x94ED910D1A099DAD3254E9242AE85ABDE4BA15168EAF0CA87A555FD56D10FBCA2907E3E83BA95368623B8C4686915CF9
#guard nonceAt 0 params384 hmacSha512 64 d384 (sha512 (ascii "test")) = some
  0x3780C4F67CB15518B6ACAE34C9F83568D2E12E47DEAB6C50A4E4EE5319D1E8CE0E2CC8A136036DC4B9C00E6888F66B6C
#guard nonceAt 0 params521 hmacSha384 48 d521 (sha384 (ascii "sample")) = some
  0x1546A108BC23A15D6F21872F7DED661FA8431DDBD922D0DCDB77CC878C8553FFAD064C95A920A750AC9137E527390D2D92F153E66196966EA554D9ADFCB109C4211
#guard nonceAt 0 params521 hmacSha512 64 d521 (sha512 (ascii "test")) = some
  0x16200813020EC986863BEDFC1B121F605C1215645018AEA1A7B215A564DE9EB1B38A67AA1128B80CE391C4FB71187654AAA3431027BFC7F395766CA988C964DC56D
#guard signAt 0 params384 hmacSha384 48 d384 (sha384 (ascii "sample")) = some
  (0x94EDBB92A5ECB8AAD4736E56C691916B3F88140666CE9FA73D64C4EA95AD133C81A648152E44ACF96E36DD1E80FABE46,
   0x99EF4AEB15F178CEA1FE40DB2603138F130E740A19624526203B6351D0A3A94FA329C145786E679E7B82C71A38628AC8)
#guard signAt 0 params521 hmacSha512 64 d521 (sha512 (ascii "sample")) = some
  (0x00C328FAFCBD79DD77850370C46325D987CB525569FB63C5D3BC53950E6D4C5F174E25A1EE9017B5D450606ADD152B534931D7D4E8455CC91F9B15BF05EC36E377FA,
   0x00617CCE7CF5064806C467F678D3B4080D6F1CC50AF26CA209417308281B68AF282623EAA63E5B5C0723D8B8C37FF0777B1A20F8CCB1DCCC43997F1EE0E44DA4A67A)

-- With a modulus just above a power of two, half of the candidates are refused; here the first four.
#guard (List.range 4).all fun i => nonceAt i { params521 with n := 2 ^ 520 + 12345 } hmacSha384 48 1 (sha384 (ascii "sample")) = none
#guard nonceAt 4 { params521 with n := 2 ^ 520 + 12345 } hmacSha384 48 1 (sha384 (ascii "sample")) = some
  0x73bc448f404470a8877a7ea34337747bf790c7033bae293008e76066e6f665c0c60ebd8496f32d47676f236dbc06e0ad343ddf4975e2d1515ae229e65039b7c8b3

end

end NistP.Exec.Rfc6979
