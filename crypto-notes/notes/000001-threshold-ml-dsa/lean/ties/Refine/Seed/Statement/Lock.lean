import Refine.Seed.Statement.Keys
import Refine.Seed.Statement.Tree
import Seed.Statement.Timelock

/-!
# The keys of keyed views, sealing and opening refine the model

A keyed view's key is an ML-KEM-1024 encapsulation key, ByteEncode12 of t in NTT form and then ρ, and its leaf adds the
packed secret less the view's tail. A sender seals a message under it, and once the view opens a reader rebuilds the
decapsulation key from a candidate secret, tests it, and unseals. The claims say what each call of key.rs gives, with
no panic on any bytes that arrive, and that sealing and unsealing are the model's sealMsg and openMsg (Seed.Timelock)
under the code's hashes, and that the reader's test is the model's: the candidate is canonical and t - A s is short.
ML-KEM's Encaps and Decaps are outside calls, tied to pure functions by premises.
-/

namespace Refine.Seed

open Aeneas Aeneas.Std Aeneas.Std.WP varve_keys Classical

/-! ## Outside calls -/

/-- Pure functions for the hashes of key.rs and for ML-KEM. -/
structure Locks where
  tag : Dig → ℕ → Key → List ℕ → List ℕ → Key → Key
  mask : Key → List ℕ → Key
  reject : Dig → ℕ → List ℕ → Key
  keyHash : List ℕ → Key
  keyLeaf : Dig → ℕ → List ℕ → Dig
  keysRoot : Dig → Dig → Dig → Dig
  encaps : List ℕ → Key → Option (List ℕ × Key)
  decaps : List ℕ → List ℕ → Option Key
  kemValid : List ℕ → Bool

/-- The code's calls return, with the values of L. H(tag; ·) is asked on labels of at most 2^20 bytes, since its body
overflows on a label of 2^61 bytes. Encaps gives ciphertexts of 1,568 bytes. -/
def LocksAre [varve_keys.Ext] (L : Locks) : Prop :=
  (∀ r v k (l : Slice U8) c m, l.length ≤ 2 ^ 20 → hash.tag r v k l c m ⦃ t =>
    key t = L.tag (dig r) v.val (key k) (Rust.nats l.val) (Rust.nats c.val) (key m) ⦄) ∧
  (∀ k t, hash.mask k t ⦃ y => key y = L.mask (key k) (Rust.nats t.val) ⦄) ∧
  (∀ r v c, hash.reject r v c ⦃ y => key y = L.reject (dig r) v.val (Rust.nats c.val) ⦄) ∧
  (∀ e, hash.key_hash e ⦃ y => key y = L.keyHash (Rust.nats e.val) ⦄) ∧
  (∀ r v b, hash.key_leaf r v b ⦃ d => dig d = L.keyLeaf (dig r) v.val (Rust.nats b.val) ⦄) ∧
  (∀ s r t, hash.keys_root s r t ⦃ d => dig d = L.keysRoot (dig s) (dig r) (dig t) ⦄) ∧
  (∀ e c, varve.ext.encapsulate e c ⦃ r => r.map (fun y => (Rust.nats y.1.val, key y.2.val)) =
    L.encaps (Rust.nats e.val) (key c) ⦄) ∧
  (∀ d c, varve.ext.decapsulate d c ⦃ r => r.map (fun y => key y.val) = L.decaps (Rust.nats d.val) (Rust.nats c.val) ⦄) ∧
  (∀ e, varve.ext.kem_key_valid e ⦃ y => y = L.kemValid (Rust.nats e.val) ⦄) ∧
  ∀ e c x, L.encaps e c = some x → x.1.length = 1568

/-! ## Specifications -/

/-- The bytes of a key as bits, low bit of byte 0 first. -/
def bitsOf (k : Key) : _root_.Seed.Timelock.Word := fun i => if (k ⟨i.val / 8, by omega⟩).val.testBit (i.val % 8) then 1 else 0
/-- The 1,632 bytes of a sealed message. -/
def sealedBytes (c : List ℕ) (t y : Key) : List ℕ := c ++ List.ofFn (fun i => (t i).val) ++ List.ofFn (fun i => (y i).val)
/-- Bytewise exclusive or. -/
def xorKey (a b : Key) : Key := fun i => ⟨(a i).val ^^^ (b i).val, Nat.xor_lt_two_pow (n := 8) (a i).isLt (b i).isLt⟩

/-- Labels of at most 2^20 bytes, and ciphertexts of 1,568 bytes, as finite types, and their bytes. -/
abbrev Label := Σ n : Fin (2 ^ 20 + 1), Fin n.val → Fin 256
abbrev Capsule := Fin 1568 → Fin 256
def labelBytes (l : Label) : List ℕ := List.ofFn fun i => (l.2 i).val
def capsuleBytes (c : Capsule) : List ℕ := List.ofFn fun i => (c i).val

/-- The model's tables of H(tag; ·) and H(mask; ·) for one view under the code's hashes, on bits; a label is the code's
label bytes, and a ciphertext its bytes. H(reject; ·) is the code's on the packed candidate. -/
noncomputable def tablesOf (L : Locks) (run : Dig) (view : ℕ) :
    _root_.Seed.Timelock.Tables Label Capsule :=
  (fun x => bitsOf (L.tag run view (Classical.epsilon fun k => bitsOf k = x.1) (labelBytes x.2.1) (capsuleBytes x.2.2.1)
      (Classical.epsilon fun k => bitsOf k = x.2.2.2)),
   fun x => bitsOf (L.mask (Classical.epsilon fun k => bitsOf k = x.1)
      (List.ofFn fun i : Fin 32 => ((Classical.epsilon fun k => bitsOf k = x.2) i).val)),
   fun u => bitsOf (L.reject run view (pack12 (List.ofFn fun g => (u g).val))))

/-- The run under which a message is sealed and opened. -/
def keyRun (k : key.Key) : Dig := dig k.run

/-! ## The claims -/

/-- Sealing: the bytes of wrap are the model's sealMsg under the code's tables, and seal refuses a key of another session
than the setup's and a view that may be open, and otherwise wraps what Encaps gives. seal_with makes the same tests, and wraps what the caller gives.
That this is an output of Encaps on the key is the caller's duty, and no bound of LockTop speaks of seal_with. -/
def Seals [varve_keys.Ext] : Prop := ∀ L, LocksAre L →
  (∀ (k : key.Key) (l : Slice U8) (m : Array U8 32#usize) (c : Slice U8) (κ : Array U8 32#usize),
    l.length ≤ 2 ^ 20 → c.length ≤ 2 ^ 20 →
    key.Key.wrap k l m c κ ⦃ out => Rust.nats out.val =
      let t := L.tag (keyRun k) k.view.val (key κ) (Rust.nats l.val) (Rust.nats c.val) (key m)
      sealedBytes (Rust.nats c.val) t (xorKey (L.mask (key κ) (List.ofFn fun i => (t i).val)) (key m)) ⦄ ∧
    ∀ (st : varve.setup.Setup) (up : U64), key.Key.seal_with k st l m up c κ =
      if k.sid ≠ st.sid ∨ k.view.val ≤ up.val then .ok none else some <$> key.Key.wrap k l m c κ) ∧
  (∀ (k : key.Key) (l : Label) (m κ : Key) (c : Capsule),
    let s := _root_.Seed.Timelock.sealMsg (tablesOf L (keyRun k) k.view.val) (bitsOf κ, c) l (bitsOf m)
    let t := L.tag (keyRun k) k.view.val κ (labelBytes l) (capsuleBytes c) m
    s = (c, bitsOf t, bitsOf (xorKey (L.mask κ (List.ofFn fun i => (t i).val)) m))) ∧
  ∀ (k : key.Key) (st : varve.setup.Setup) (l : Slice U8) (m : Array U8 32#usize) (up : U64) (coins : Array U8 32#usize),
    l.length ≤ 2 ^ 20 →
    key.Key.seal k st l m up coins ⦃ r => r.map (fun y => Rust.nats y.val) =
      if k.sid ≠ st.sid ∨ k.view.val ≤ up.val then none else
        (L.encaps (Rust.nats k.ek.val) (key coins)).map fun x =>
          let t := L.tag (keyRun k) k.view.val x.2 (Rust.nats l.val) x.1 (key m)
          sealedBytes x.1 t (xorKey (L.mask x.2 (List.ofFn fun i => (t i).val)) (key m)) ⦄

/-- Unsealing: a message exactly when the bytes have 1,632 bytes, Decaps gives a key, and the tag fits; this is the
model's openMsg on what Decaps gives. -/
def Unseals [varve_keys.Ext] : Prop := ∀ L, LocksAre L →
  (∀ (k : key.Key) (l : Label) (κ t y : Key) (c : Capsule),
    _root_.Seed.Timelock.openMsg (tablesOf L (keyRun k) k.view.val) (bitsOf κ) l (c, bitsOf t, bitsOf y) =
      let m := xorKey (L.mask κ (List.ofFn fun i => (t i).val)) y
      if L.tag (keyRun k) k.view.val κ (labelBytes l) (capsuleBytes c) m = t then some (bitsOf m) else none) ∧
  ∀ (o : key.Opened) (l : Slice U8) (b : Slice U8), l.length ≤ 2 ^ 20 →
    key.Opened.unseal o l b ⦃ r => r.map key =
      if b.length = 1632 then (L.decaps (Rust.nats o.dk.val) (Rust.nats (b.val.take 1568))).bind fun κ =>
        let t : Key := fun i => Rust.byte (b.val.getD (1568 + i.val) 0#u8)
        let m := xorKey (L.mask κ (List.ofFn fun i => (t i).val)) (fun i => Rust.byte (b.val.getD (1600 + i.val) 0#u8))
        if L.tag (keyRun o.key) o.key.view.val κ (Rust.nats l.val) (Rust.nats (b.val.take 1568)) m = t then some m
        else none
      else none ⦄

/-- The reader's test: open gives a key exactly when the candidate is canonical, the key's first 1,536 bytes unpack,
and t - A s is short, where t and A are the polynomials whose transforms the key holds and matrix_entry gives on ρ; the
decapsulation key is then FIPS 203's, with H(reject; ·) on the packed candidate as its seed of implicit rejection. -/
def KeyOpens [varve_keys.Ext] : Prop := ∀ L, LocksAre L →
  ∀ (k : key.Key) (cand : Slice U16) (t : _root_.Seed.Keys.Vec) (A : _root_.Seed.Keys.Mat) (rho : Slice U8),
    k.ek.length = 1568 → Rust.nats rho.val = Rust.nats (k.ek.val.drop 1536) →
    (∀ v, unpack12 (Rust.nats (k.ek.val.take 1536)) 1024 = some v → ∀ i : Fin 4,
      block (v.map fun x => (x : F)) i = nttOne (t i)) →
    (∀ i j : Usize, i.val < 4 → j.val < 4 → hash.matrix_entry rho i j ⦃ e =>
      e.length = 256 ∧ Reduced e.val ∧ ∀ i' j' : Fin 4, i'.val = i.val → j'.val = j.val →
        block (fvs e.val) 0 = nttOne (A i' j') ⦄) →
    key.Key.open k cand ⦃ r => (r.isSome ↔
      cand.length = 205 ∧ (∀ g < 204, cand.val[g]!.val < 3125) ∧ cand.val[204]!.val < 625 ∧
      (unpack12 (Rust.nats (k.ek.val.take 1536)) 1024).isSome ∧
      _root_.Seed.Keys.InRange 2 (t - _root_.Seed.Keys.app A (_root_.Seed.Keys.unpack fun g => fv cand.val[g.val]!))) ∧
      ∀ o ∈ r, o.key = k ∧ Rust.nats o.dk.val =
        pack12 (List.ofFn fun c : Fin 1024 => (nttOne ((_root_.Seed.Keys.unpack fun g => fv cand.val[g.val]!)
          ⟨c.val / 256, by omega⟩) ⟨c.val % 256, Nat.mod_lt _ (by norm_num)⟩).val) ++ Rust.nats k.ek.val ++
        List.ofFn (fun i => (L.keyHash (Rust.nats k.ek.val) i).val) ++
        List.ofFn (fun i => (L.reject (keyRun k) k.view.val (pack12 (Rust.nats cand.val)) i).val) ⦄

/-- The packed secret from the value that the votes open: the offset plus the tail. -/
def Releases : Prop := ∀ (k : key.Key) (value : Slice U16), k.offset.length = 205 → Reduced value.val →
  key.Key.released k value ⦃ r => (∀ y ∈ r, Reduced y.val) ∧ r.map (fun y => fvs y.val) =
    if value.length = 226 then some (List.zipWith (· + ·) (fvs k.offset.val) (fvs (value.val.drop 21))) else none ⦄

/-- A key as values: session, run, view, the encapsulation key's bytes and the offset. -/
def keyView (k : key.Key) : Dig × List ℕ × ℕ × List ℕ × List ℕ :=
  (dig k.sid, Rust.nats k.run.val, k.view.val, Rust.nats k.ek.val, Rust.nats k.offset.val)

/-- What a view's leaf says, against a given root of the keys. That the root is certified, and that the setup is the one that Setup::new made
under this name, is the caller's duty. A view above the first views or one that is not keyed has no key, if it comes with an empty leaf and one
digest whose root with the session is the given root, and else there is no verdict. For a keyed view, none unless the path climbs from the leaf's digest to a top whose root with the session is
the given root, then no key for an empty leaf, and else the key and offset that the leaf holds, if the key passes
ML-KEM's input check and the offset unpacks. -/
noncomputable def keyOf (L : Locks) (H : Digests) (st : varve.setup.Setup) (root run : Dig) (view : ℕ) (leaf : List U8) (path : List Dig) :
    Option (Option (Dig × List ℕ × ℕ × List ℕ × List ℕ)) :=
  let unkeyed := if leaf = [] ∧ ∃ top, path = [top] ∧ L.keysRoot (dig st.sid) run top = root then some none else none
  if view ≤ st.plan.views.val then
    match rankOf st.plan view with
    | none => unkeyed
    | some rank =>
      (climbOf H.node st.plan.count.val rank (L.keyLeaf run view (Rust.nats leaf)) path).bind fun top =>
        if L.keysRoot (dig st.sid) run top = root then
          if leaf = [] then some none
          else if 1568 ≤ leaf.length ∧ L.kemValid (Rust.nats (leaf.take 1568)) then
            (unpack12 (Rust.nats (leaf.drop 1568)) 205).map fun o =>
              some (dig st.sid, List.ofFn (fun i : Fin 48 => (run i).val), view, Rust.nats (leaf.take 1568), o)
          else none
        else none
  else unkeyed

/-- Leaves, the keys' tree, its root, top and paths, and a leaf read from its path. -/
def KeyTree [varve_keys.Ext] : Prop := ∀ (L : Locks) (H : Digests), LocksAre L → DigestsAre H →
  (∀ k : Option key.Key, (∀ x ∈ k, x.ek.length = 1568 ∧ x.offset.length = 205 ∧ ∀ y ∈ x.offset.val, y.val < 4096) →
    key.leaf k ⦃ b => Rust.nats b.val = match k with
      | none => []
      | some x => Rust.nats x.ek.val ++ pack12 (Rust.nats x.offset.val) ⦄) ∧
  (∀ (ks : key.Keys), 2 ≤ ks.tree.length →
    key.Keys.root ks ⦃ d => dig d = L.keysRoot (dig ks.sid) (dig ks.run) ((ks.tree.val.map dig).getD 1 0) ⦄ ∧
    key.Keys.top ks ⦃ d => dig d = (ks.tree.val.map dig).getD 1 0 ⦄) ∧
  (∀ (ks : key.Keys) (rank : Usize), ks.tree.length % 2 = 0 → ks.keys.length ≤ ks.tree.length / 2 →
    key.Keys.path ks rank ⦃ r => r.val.map dig = if rank.val < ks.keys.length then
      siblings (ks.tree.val.map dig) (ks.tree.length / 2 + rank.val) else [] ⦄) ∧
  ∀ (st : varve.setup.Setup) (root run : Array U8 48#usize) (view : U64) (leaf : Slice U8) (path : Slice (Array U8 48#usize)),
    SetupOk st →
    key.from_path st root run view leaf path ⦃ r => r.map (·.map keyView) =
      keyOf L H st (dig root) (dig run) view.val leaf.val (path.val.map dig) ⦄

/-- The bytes of a keyed view's leaf. -/
def leafBytes : Option key.Key → List ℕ
  | none => []
  | some x => Rust.nats x.ek.val ++ pack12 (Rust.nats x.offset.val)

/-- A key from its parts, and the keys of a batch with their tree over the leaves of the keyed views in turn. -/
def KeyNew [varve_keys.Ext] : Prop := ∀ (L : Locks) (H : Digests), LocksAre L → DigestsAre H →
  (∀ (sid run : Array U8 48#usize) (view : Usize) (vector : Slice U16) (rho : Array U8 32#usize) (offset : Slice U16),
    (∀ y ∈ vector.val, y.val < 4096) → vector.length ≤ 2 ^ 20 → offset.length ≤ 2 ^ 20 →
    key.Key.new sid run view vector rho offset ⦃ k => (k.sid = sid ∧ k.run = run) ∧ k.view = view ∧
      Rust.nats k.ek.val = pack12 (Rust.nats vector.val) ++ Rust.nats rho.val ∧ k.offset.val = offset.val ⦄) ∧
  ∀ (st : varve.setup.Setup) (run : Array U8 48#usize) (keys : alloc.vec.Vec (Option key.Key)), SetupOk st →
    keys.length ≤ st.plan.count.val →
    (∀ x ∈ keys.val, ∀ k ∈ x, k.ek.length = 1568 ∧ k.offset.length = 205 ∧ ∀ y ∈ k.offset.val, y.val < 4096) →
    key.Keys.new st run keys ⦃ ks => ks.sid = st.sid ∧ ks.run = run ∧ ks.keys = keys ∧
      ks.tree.val.map dig = nodesOf H.node ((List.range keys.length).map fun rank =>
        L.keyLeaf (dig run) (st.plan.first.val + rank * st.plan.every.val) (leafBytes (keys.val.getD rank none))) ⦄

end Refine.Seed
