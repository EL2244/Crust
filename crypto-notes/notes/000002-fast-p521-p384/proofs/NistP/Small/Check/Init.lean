import NistP.Small.Check.Flat
/-! # Curve::new and fastp_init over the assembly: the entry and the drivers (part of the statements), and the check (not trusted: Small/Init/Sound.lean) -/
namespace NistP.Small.Init
open Isa NistP.Edge.Sym NistP.Small.Inv NistP.Small.Prep
variable (D : Dump)

/-- Where the work area lies among the inputs -/
def workAt : Nat := curveWords + 128
/-- Where the second comb of G begins, from the first on: on a cache line -/
def up (n : Nat) : Nat := (n + 7) / 8 * 8
/-- Inputs: what the storage and the work area hold before.  Results: n words before the tables, both combs of G, and the status. -/
def entry (n : Nat) : Sum :=
  ⟨"fastp_make", [.arr 0 true false, .arr 1 false true], [⟨8, 8 * (workAt + givenWords), false⟩, ⟨8, 8 * (n + up (Seam.words D 0) + Seam.words D 1), true⟩], false, true, 0, none⟩
/-- The two writers in a row, for Prep.shim. -/
def both : Dump := { D with writers := [D.writers.getD 0 [] ++ D.writers.getD 1 []] }

/-- Curve::new on room words; the results begin with the curve and n words of programs. -/
def maker (cpu pad n : Nat) (room := Rust.curveRoom) (objects : Nat) : String :=
  Rust.declared ++ s!"int fastp_make(const uint64_t *in, uint64_t *out) \{
{Rust.layout D.form.size objects 0 0 pad 0 0}
  given[8] = store + {8 * pad};
  copy(fastp_at(W, B, store), in, {pad + Rust.curveRoom}), copy(fastp_at(W, B, c), in + {Rust.curveRoom + 8}, {Rust.ownWords}), {Rust.toWork s!"in + {workAt}"};
  int status = (int)fastp_rust(W, B, {D.form.size / 66}, g, 8, {cpu}, {room}, 0, 0);
  copy(out, fastp_at(W, B, c), {Rust.ownWords}), copy(out + {Rust.ownWords}, fastp_at(W, B, store + {8 * (pad + (8 - pad) % 8)}), {n + up (Seam.words D 0) + Seam.words D 1});
  return status;
}\n"

/-- fastp_init with bits that name no curve, then all functions on what it left: the results are their values, and the status is that of fastp_init. -/
def unmade (bits : Int) (cpu : Nat) : String :=
  Text.packing ++ s!"int fastp_unmade(const uint64_t *in, uint64_t *out) \{
  fastp_curve c;
  fastp_work w;
  fastp_key key;
  fastp_peer peer;
  uint8_t a[132], b[132], o[132];
  copy(c.opaque, in, {curveWords}), copy(w.opaque, in + {workAt}, {workWords}), copy(key.opaque, in + 100, {keyWords}), copy(peer.opaque, in + 200, {peerWords});
  unpack(a, in + {curveWords}, 132), unpack(b, in + {curveWords + 17}, 132), unpack(o, in + {curveWords + 34}, 132);
  int status = fastp_init(&c, &w, {bits}, {cpu});
  out[0] = (uint64_t)fastp_public_key(&c, &w, o, a), out[1] = (uint64_t)fastp_ecdh(&c, &w, o, a, b, a), out[2] = (uint64_t)fastp_sign(&c, &w, o, a, b, a, 64);
  out[3] = (uint64_t)fastp_verify(&c, &w, a, a, 64, b), out[4] = (uint64_t)fastp_verify_prepared(&c, &w, &key, a, 64, b), out[5] = (uint64_t)fastp_ecdh_prepared(&c, &w, o, a, &peer);
  out[6] = (uint64_t)fastp_prepare_key(&c, &w, &key, a), out[7] = (uint64_t)fastp_prepare_peer(&c, &w, &peer, a, b);
  out[8] = key.opaque[{keyTables}], out[9] = peer.opaque[{peerTables}];
  return status;
}\n"
def unmadeSum : Sum := ⟨"fastp_unmade", [.arr 0 true false, .arr 1 false true], [⟨8, 8 * (workAt + givenWords), false⟩, ⟨8, 8 * 10, true⟩], false, true, 0, none⟩
def refusals : List (Nat × Atom) := (List.range 10).map fun j => (j, .c (if j < 8 then 1 else 0))

/-! ## The check -/

def constant : List Atom → Option Nat
  | [] => some 0
  | .c v :: r => (constant r).map (v.toNat + 2 ^ 64 * ·)
  | _ => none

/-- For comb i, whose first run is function r, whose test is result i and whose tables begin at result a. -/
def pairs (tab : List (Nat × List Nat × List Nat × Nat)) (limbs : Nat) (flip : Bool) (t r i a : Nat) (o : Nat → Atom) (s : Sites) : List (Ask × Ask) :=
  (⟨if flip then t + 26 else t + 16, [o i], 1⟩, ⟨t + 18, nodes ((site s r).1 + 1 + slot 20) 9, 1⟩) :: made tab limbs t r a o s

def chained (r n x y b : Nat) (s : Sites) : Bool :=
  Prep.chain s r n && [(17, x), (18, y), (20, b)].all fun e => constant ((number9 (1 + slot e.1)).map ((site s r).2.getD · (.c 0))) == some e.2

def fieldOk (T : Word.Table) (canon : Fn) (lanes : List (Nat × Nat × List Lane)) (le : Nat → Nat → Bool) (load below zero : Nat) : Bool :=
  canon.outs.length == D.form.limbs && Word.wfTable 0 (table D T canon load below zero 0) && fits {} lanes le [.data 0 (number9 0) 0] (zeroFn zero) [.data 0 [0]] zeroTree

/-- x, y: the generator; known: how many words of head are written. -/
def waysOk (z z' : Sizes) (tab tab' : List (Nat × List Nat × List Nat × Nat)) (inl : Isa.Sym.Trie Fn) (laws : Isa.Sym.Trie Pair) (t r x y b : Nat) (head : List Nat) (known : Nat) (ws : List Way) (H : (Bool × List Hints) × List Pair) : Bool :=
  let h := H.1
  H.2.all (·.ok inl 8) && (ws.zip h.2).any fun (w, g) =>
    let parts := every 255 w.rev 0 0 .nil
    let s := sitesAt parts g.sites
    let o := g.rope.over g.n w.outs
    let (a, a') := (2 + head.length, 2 + head.length + up z.words)
    w.π == [!h.1, !h.1] && (g.rope.eats 0 g.n w.outs).isSome && chained r z.pieces x y b s && chained (r + z.pieces) z'.pieces x y b s && 2 ≤ w.outs.length && o (a' + z'.words) == .c 0 && a' + z'.words < w.outs.length &&
      ((w.outs.drop 2).take known == (head.take known).map fun v => .c (.ofNat 64 v)) &&
      usesOk (adding laws 1000 H.2) parts (pairs tab z.limbs h.1 t r 0 a o s ++ pairs tab' z.limbs h.1 t (r + z.pieces) 1 a' o s) g.uses

end NistP.Small.Init
