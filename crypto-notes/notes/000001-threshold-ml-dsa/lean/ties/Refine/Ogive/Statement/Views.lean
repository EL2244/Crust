import Refine.Ogive.Statement.Apart
/-! # The public inputs of the framed hash in key generation

The claims of Statement/Apart for names, digests and views, on the same heads. They speak of the text alone, hold for all functions and bound no chance. -/
noncomputable section
namespace Refine.Ogive
open Classical Common
open Rust (le)
open Rime (ascii)
open Refine.Mldsa (read)

/-- A view reads the view before it, the round and the digest of each entry. Signed values, the name of the key and certifications read all that they bind, and the
identifier of a seed is the part of a stream behind the key of its piece. The draws for messages and signatures have their own titles. Round 2 and the
certification sign these values, and deals, images and secrets travel under their pads. -/
def Views : Prop := ∀ φ : Fns,
  (∀ d : Description, IsHK φ (d.did φ) "description" [d.bytes]) ∧
  (∀ did view pub, ∃ y, IsHK φ y "public" [pub] ∧ IsHK φ (keyName φ did view pub) "group" [did, view, y]) ∧
  (∀ gid i box, IsHK φ (certified φ gid i box) "certify" [gid, le 2 i, box]) ∧
  (∀ F seed sid U, ∃ y, IsH φ F y "piece/key" [seed, sid, le 2 U] 96 ∧ seedId φ F seed sid U = y.drop 32) ∧
  (∀ F key sid i l, ∃ y, IsH φ F y "id" [sid] ∧ keyId φ F key sid i l = φ.F key 1 (2 ^ 8 * min i l + 2 ^ 20 * max i l) y 64) ∧
  (∀ t : Board, let F := t.d.τ.form
    (∀ j c, IsH φ F (t.coinDigest φ j c) "dkg/coin" [t.d.did φ, le 2 j, c] (if F = .three then 96 else 64)) ∧
    (∀ i l x, IsH φ F (t.dealDigest φ i l x) "dkg/deal" [t.d.did φ, le 2 i, le 2 l, x]) ∧
    (∀ j e, ∃ y, IsHK φ y "entry" [e] ∧ IsHK φ (t.signed φ j e) "round" [t.view, le 2 t.round, le 2 j, y]) ∧
    ∀ l t', t.close φ l = .ok t' → ∃ (all : List Bytes) (v : Bytes), t'.entries = t.entries ++ [all] ∧ t'.views = t.views ++ [v] ∧
      IsHK φ v "view" [t.view, le 2 t.round, all.flatMap fun e => read (φ.h (hk "entry" [e])) 0 64, []] ∧
      (t.round = 2 → IsH φ F (t'.rho ++ t'.sid) "dkg/rho" [t.view, all.flatMap (·.drop 1568)] 96)) ∧
  (∀ (u : KeyRun) title more n, IsHK φ (u.draw φ title more n) "draw" ([u.run, u.t.view, ascii title] ++ more) n) ∧
  (∀ (u u' : KeyRun) m, u.second φ = .ok (.round u' m) → let entry := (φ.rime.ek (Rust.fix 64 u'.dz)).bytes ++ u.coin φ
    ∃ σ, identitySign φ u.seed "round" (u.t.signed φ u.i entry) (u.draw φ "sig" [] 32) = .ok σ ∧ m = entry ++ σ) ∧
  (∀ (u u' : KeyRun) m, u.third φ = .ok (.round u' m) →
    let sent (l : ℕ) := φ.rime.enc (Rust.fix 1568 ((u.t.entry 2 l).take 1568)) (Rust.fix 32 (u.draw φ "m" [le 2 l, (u.t.entry 2 l).take 1568] 32))
    let ps (l : ℕ) := pairSecret φ (sent l).2.bytes u.t.views[2]! u.i l (sent l).1.bytes
    let x (l : ℕ) := padded φ (ps l) (u.dealTo φ l)
    u'.upper = (u.τ.above u.i).flatMap (fun l => pairKey φ u.τ.form (ps l)) ∧ m = u'.mine ++ (u.τ.above u.i).flatMap (fun l => (sent l).1.bytes ++ x l) ∧
      ∃ ids y, u.hidden φ = .ok y ∧ u'.mine = (u.τ.above u.i).flatMap (fun l => dealTag φ (ps l) (x l)) ++ ids ++ y) ∧
  ∀ [ogive.Ext] (u : KeyRun) m, u.certify φ = .ok (.certified m) →
    let gid := keyName φ (u.t.d.did φ) u.t.view u.t.pub; let box := closeBox φ u.seed gid u.i (u.secret φ)
    ∃ σ, identitySign φ u.seed "certify" (certified φ gid u.i box) (u.draw φ "sig" [] 32) = .ok σ ∧ m = box ++ σ

/-- The value g differs under two hashes, with the outside calls of φ. -/
def Varies (φ : Fns) (g : Fns → Bytes) : Prop := ∃ h h', g { φ with h := h } ≠ g { φ with h := h' }
/-- The value g varies, and g and g' are equal under all hashes only if their parts p and p' are equal, for parts whose lengths fit in eight bytes. -/
def Fixes (φ : Fns) (g g' : Fns → Bytes) (p p' : List Bytes) : Prop :=
  Varies φ g ∧ ((∀ x ∈ p ++ p', x.length < 2 ^ 64) → (∀ h, g { φ with h := h } = g' { φ with h := h }) → p = p')
/-- **Binding.** This claim does not write the values out. It fails for a text in which one of them reads no hash or leaves out a part. The values that the rounds sign, the
name of the key, the digests of coins and deals and the MACs of pools fix their parts, and a string that is not empty varies under the pad of a deal, a box or a pool. -/
def Binds : Prop := ∀ φ : Fns,
  (∀ (t t' : Board) j j' e e', Fixes φ (t.signed · j e) (t'.signed · j' e') [t.view, le 2 t.round, le 2 j, e] [t'.view, le 2 t'.round, le 2 j', e']) ∧
  (∀ a a' b b' c c', Fixes φ (keyName · a b c) (keyName · a' b' c') [a, b, c] [a', b', c']) ∧
  (∀ (t t' : Board) j j' c c', Fixes φ (t.coinDigest · j c) (t'.coinDigest · j' c') [t.d.bytes, le 2 j, c] [t'.d.bytes, le 2 j', c']) ∧
  (∀ (t t' : Board) i i' l l' x x', Fixes φ (t.dealDigest · i l x) (t'.dealDigest · i' l' x') [t.d.bytes, le 2 i, le 2 l, x] [t'.d.bytes, le 2 i', le 2 l', x']) ∧
  (∀ (r r' : Run) s s' n n' i i' x x' y y', let G := r.links[s]!; let G' := r'.links[s']!
    Fixes φ (r.mac · s n i x y) (r'.mac · s' n' i' x' y') [G.key, G.pid, le 2 G.set, le 2 n, le 2 i, r.seen[s]!, x, y]
      [G'.key, G'.pid, le 2 G'.set, le 2 n', le 2 i', r'.seen[s']!, x', y']) ∧
  ∀ x ≠ [], (∀ ps, Varies φ (padded · ps x)) ∧ (∀ seed gid i, Varies φ fun φ => (closeBox φ seed gid i x).take x.length) ∧
    ∀ (r : Run) side round sender, Varies φ (r.hide · side round sender x)
end Refine.Ogive
