import Refine.MoulinUnaided.Statement.Tools
/-! # Pads, tags and commitments are those of Common.Channels

Common.Channels passes from real messages to the board, for any suite of primitives. Here a suite reads its pads and tags
from PRF and its commitments from G, as the code does. Then its zero-shares, commitments and the tags of a check are those
of Chan. The tags that tell watchers that a check passed stay outside. The map from the model's views to the code's digests
stays free, since the code's digest also takes in preprocessing, the picks and all attempts of a request. -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Common Common.Channels _root_.Moulin _root_.MoulinUnaided Classical

/-- What a view fixes on the wire: the parties' numbers, the digest, the names of the two echoes of a check, and for a
padded round its purpose, its input and how its values are written in a row. -/
structure Seen where
  (number : ℕ → Bytes) (dg : Bytes) (commits opens label : String) (input : List Bytes) (count : ℕ)
  write : Val →+ (Fin count → Fp)
variable (O : Calls) (Γ : Suite rounds)
/-- The bytes of the suite's values, and the laws that make them the code's. A context names sid, the opening echo and the
parties' numbers. -/
structure Built where
  (key : Γ.K → Bytes) (seen : Γ.Dig → Seen) (tag : Γ.Tag → Bytes) (rnd : Γ.Rnd → Bytes) (fp : Γ.Fp → Bytes) (w : Γ.W → Bytes)
  (context : ℕ × ℕ → Bytes × String × (ℕ → Bytes))
  (tag_inj : tag.Injective) (fp_inj : fp.Injective) (fp_len : ∀ x, (fp x).length = 64) (w_len : ∀ x, (w x).length = 17)
  (add : ∀ a b, w (a + b) = xor (w a) (w b)) (sub : ∀ a b, w (a - b) = xor (w b) (w a))
  (enc : ∀ δ, w (Γ.enc δ) = packMod (List.ofFn (coords δ)))
  (dec : ∀ x, Γ.dec x = if Fits [.mod P 3] (w x) then some (coords.symm fun a => (readMod P (w x)).getD a 0) else none)
  pad : ∀ k i j d, let s := seen d; s.write (Γ.F k (.pad, i, j, d)).1 =
    filled P s.count (O.prf (key k) (purpose s.label) ([s.number i, s.number j] ++ s.input))
  check : ∀ k i j d, let s := seen d; coords (Γ.F k (.check, i, j, d)).2.1 =
    filled P 3 (O.prf (key k) (purpose "check") ([s.number i, s.number j] ++ [s.dg]))
  commitment : ∀ k c i j d, let s := seen d; tag (Γ.F k (.commitment c, i, j, d)).2.2 =
    (O.prf (key k) (purpose "echo") [ascii s.commits, s.number i, s.number j, s.dg, fp c.1 ++ w c.2]).first 32
  opening : ∀ k r i j d, let s := seen d; tag (Γ.F k (.opening r, i, j, d)).2.2 =
    (O.prf (key k) (purpose "echo") [ascii s.opens, s.number i, s.number j, s.dg, rnd r]).first 32
variable {O Γ} (B : Built O Γ)
/-- The table G of commitments holds the code's G. -/
def Built.Veils (G : ℕ × ℕ → ℕ → Γ.Rnd → Γ.Fp × Γ.W) : Prop := ∀ c j r,
  (B.fp (G c j r).1, B.w (G c j r).2) = veil O (B.context c).1 ((B.context c).2.2 j) (ascii (B.context c).2.1) (B.rnd r) 17
/-- Runs channel code that draws nothing, under the keys K with each peer and the table G. -/
def run (K : ℕ → Γ.K) (G : ℕ × ℕ → ℕ → Γ.Rnd → Γ.Fp × Γ.W) {α : Type} : Γ.Code α → Option α
  | .ret a => some a
  | .ask (.stream j x) k => run K G (k (Γ.F (K j) (Γ.hashed x)))
  | .ask (.G c j r) k => run K G (k (G c j r))
  | _ => none
/-- The channel ch is that of party i of the set S at the view v. Places follow the order of S. -/
structure Built.Sees (ch : Chan) (K : ℕ → Γ.K) (i : ℕ) (S : Finset ℕ) (v : Γ.View) : Prop where
  (party : ch.party) (count : ch.parties.signers.length = S.card) (place : (S.sort (· ≤ ·))[ch.place]? = some i)
  dg : (B.seen (Γ.digest v)).dg = ch.dg
  context : B.context (rounds.ctx v.1.1) = (ch.sid, (B.seen (Γ.digest v)).opens, (B.seen (Γ.digest v)).number)
  peers : ∀ p j, (S.sort (· ≤ ·))[p]? = some j → ch.key p = B.key (K j) ∧ (B.seen (Γ.digest v)).number j = ch.parties.number p

/-- Zero-shares, tags, the test of tags, commitments and openings. -/
def Wired : Prop := ∀ O Γ (B : Built O Γ) K G ch i S v, B.Veils G → B.Sees ch K i S v → let s := B.seen (Γ.digest v)
  (∃ y, run K G (Suite.zeroShare i (·.1) .pad v S) = some y ∧ s.write y = ch.zero O s.label s.input P s.count) ∧
  (∃ y, run K G (Suite.zeroShare i (·.2.1) .check v S) = some y ∧ coords y = ch.zero O "check" [ch.dg] P 3) ∧
  (∀ c, ∃ ts, run K G (Suite.tagsTo i (.commitment c) v S) = some ts ∧ ts.map B.tag =
    (ch.parties.others .signers ch.place).map fun p => ch.tag O (ascii s.commits) ch.place p (B.fp c.1 ++ B.w c.2)) ∧
  (∀ r, ∃ ts, run K G (Suite.tagsTo i (.opening r) v S) = some ts ∧ ts.map B.tag =
    (ch.parties.others .signers ch.place).map fun p => ch.tag O (ascii s.opens) ch.place p (B.rnd r)) ∧
  (∀ (c : ℕ → Γ.Com) (r : ℕ → Γ.Rnd) tags, v.1.2 = S → let sender p := (S.sort (· ≤ ·)).getD p 0
    let test title (x : ℕ → Bytes) := ∀ p ∈ ch.parties.others .signers ch.place,
      B.tag (tags (sender p)) = ch.tag O (ascii title) p ch.place (x (sender p))
    run K G (Suite.tagged i (fun j => .commitment (c j)) v tags) = some (test s.commits fun j => B.fp (c j).1 ++ B.w (c j).2) ∧
    run K G (Suite.tagged i (fun j => .opening (r j)) v tags) = some (test s.opens fun j => B.rnd (r j))) ∧
  ∀ p j r, (S.sort (· ≤ ·))[p]? = some j → let y := G (rounds.ctx v.1.1) j r; let n := ch.parties.number p
    (∀ δ, B.fp y.1 ++ B.w (y.2 + Γ.enc δ) = commit O ch.sid n (ascii s.opens) (packMod (List.ofFn (coords δ))) (B.rnd r)) ∧
    ∀ c, run K G (Suite.opened v.1 j c r) = some (do
      let x ← uncommit O ch.sid n (ascii s.opens) (B.fp c.1 ++ B.w c.2) (B.rnd r) 17
      if Fits [.mod P 3] x then some (coords.symm fun a => (readMod P x).getD a 0) else none)
/-- A witness that the premises of Wired can be met. Such a suite exists for each map of contexts and each map from places and
lengths of the history to what they fix, if that map writes values onto all of F_P^count. Its keys, tags, openings,
fingerprints and veiled values reach all strings of their lengths. Its digest is picked for one run and does not read the
commitments. So the suite is not MoulinUnaided.suite f, and the theorem on channels gives no bound for it. -/
def HasSuite : Prop := ∀ O (see : rounds.At → ℕ → Seen) context, (∀ a n, Function.Surjective (see a n).write) → ∃ Γ, ∃ B : Built O Γ,
  let Onto {α : Type} (f : α → Bytes) (n : ℕ) := ∀ y : Bytes, y.length = n → ∃ x, f x = y
  (∀ v, B.seen (Γ.digest v) = see v.1 v.2.length) ∧ B.context = context ∧ (∃ G, B.Veils G) ∧
    Onto B.key 32 ∧ Onto B.tag 32 ∧ Onto B.rnd 64 ∧ Onto B.fp 64 ∧ Onto B.w 17
end Refine.MoulinUnaided.Wire
