import Refine.RimeEarned.Statement.Session
/-! # The uses of the hash H in a session lie apart

The claims on calls compare the crate with Statement/Session, so they hold as well for a crate and a text that both put two uses under one label or leave a value out of
an input. The claims here speak of the text alone and exclude this for the values that the steps of a session form. They hold for all functions and bound no chance. That a message
carries its pads, masks and tags is not claimed here. Key generation, deals,
the key check, the host and the purposes of F are outside. -/
noncomputable section
namespace Refine.RimeEarned
open Classical Rust Fips204 RimeCapped
open Rime (ascii)
open RimeCappedLevers (tri place)

def label (tag : String) : Bytes := ascii ("rime-earned/" ++ tag)
/-- The functions φ on the inputs of H that keep names, and f on all others. -/
def Fns.only (φ : Fns) (keep : (label input : Bytes) → Prop) (f : Bytes → Bytes → ℕ → Fin 256) : Fns :=
  { φ with labelled := fun l x => if keep l x then φ.labelled l x else f l x }
/-- The value g reads H on no input but those that keep names. -/
def Reads {α : Type} (keep : (label input : Bytes) → Prop) (g : Fns → α) : Prop := ∀ φ f, g (φ.only keep f) = g φ
def Under (tag : String) (l _ : Bytes) : Prop := l = label tag
/-- The input of Bytes, and the inputs for the listed uses of attempt j under the token tk. -/
def cell (tk : Bytes) (use j r s : ℕ) : Bytes := framed [tk, le 1 use, le 2 j, le 2 r, le 1 s]
def Drawn (tk : Bytes) (uses : List ℕ) (j : ℕ) (l x : Bytes) : Prop := l = label "draw" ∧ ∃ u ∈ uses, ∃ r < 2 ^ 16, ∃ s < 2 ^ 8, x = cell tk u j r s
/-- Strings whose lengths fit in eight bytes. -/
def Short (l : List Bytes) : Prop := ∀ x ∈ l, x.length < 2 ^ 64

def labels : List String := ["echo", "wait", "low", "high", "view", "view2", "view3", "order", "pick", "tag", "mask", "draw", "token", "seeds", "file", "row"]
/-- **Labels.** The labels differ, and each value reads H under no label but its own. A value that reads no hash meets this too, and Written excludes it. -/
def Labels : Prop := (labels.map label).Nodup ∧
  Reads (Under "echo") echo ∧ Reads (Under "wait") wait ∧ Reads (Under "low") Group.low ∧ Reads (Under "high") Group.high ∧ Reads (Under "view") Group.view ∧
  Reads (Under "view2") Group.view₂ ∧ Reads (Under "view3") Group.view₃ ∧ Reads (Under "order") Group.places ∧ Reads (Under "pick") Group.picks ∧
  Reads (Under "tag") Signer.tag ∧ Reads (Under "mask") Signer.masked
/-- The bytes x are H of these parts under a listed label. -/
def Hashed (φ : Fns) (x : Bytes) (tag : String) (parts : List Bytes) (size := 64) : Prop := x = first (φ.labelled (label tag) (framed parts)) size ∧ tag ∈ labels
/-- **Parts.** Each value is formed from H under its label on the named parts. Pads, order, pick, masks, draws and Finer are written out around these bytes. -/
def Written : Prop := ∀ φ : Fns,
  (∀ request x, Hashed φ (echo φ request x) "echo" [request, x] 16 ∧ Hashed φ (wait φ request) "wait" [request] 16) ∧
  (∀ g : Group, let ρ := g.ρ
    (∀ l sd, let n := ρ.nP - 256; let len := room ρ.L0 (256 * ρ.K)
      ∃ b, Hashed φ b "low" [g.gid, le 2 l, sd] (64 + len + room ρ.L (n * ρ.K)) ∧ g.low φ l sd = do
        let zero ← digits (part b 64 len) ρ.L0 (256 * ρ.K); let rest ← digits (b.drop (64 + len)) ρ.L (n * ρ.K)
        pure (b.take 64, (List.range ρ.K).flatMap fun j => part zero (256 * j) 256 ++ part rest (n * j) n)) ∧
    (∀ l sd, let n := ρ.nR * ρ.K; let tops := ρ.nP / 2 * ρ.K
      ∃ b, Hashed φ b "high" [g.gid, le 2 l, sd] (64 + tops + room ρ.L'' n) ∧
        g.high φ l sd = (digits (b.drop (64 + tops)) ρ.L'' n).map (b.take 64, unpacked 4 (part b 64 tops), ·)) ∧
    (∀ fd set list sums, Hashed φ (g.view φ fd set list sums) "view" (if ρ.kind = .fixed then [g.gid, fd, list, sums] else [g.gid, fd, le 8 set, list, sums])) ∧
    (ρ.kind ≠ .fixed → ∀ a b c d, Hashed φ (g.view₂ φ a b c d) "view2" [a, b, c, d] ∧ Hashed φ (g.view₃ φ a b c d) "view3" [a, b, c, d]) ∧
    (∀ vw seeds j base o, ∃ keys, Hashed φ keys "order" [vw, seeds, le 2 j] (4 * (ρ.nP - 256)) ∧
      let rank (p : ℕ) : ℤ := 2 ^ 32 * g.gain base o p - num keys (4 * (p - 256)) 4
      let I := (List.range' 256 (ρ.nP - 256)).filter fun p => ((Finset.range ρ.nP).filter fun p' => p' / 256 = p / 256 ∧ rank p < rank p').card < ρ.m
      g.places φ vw seeds j base o = if g.score base o ≤ ρ.S0 ∧ I.length = ρ.nR then some I else none) ∧
    (∀ mu vw seeds base pads j o I S', ∃ y, Hashed φ y "pick" [vw, seeds, le 2 j] ∧
      g.picks φ mu vw seeds base pads j o I S' = g.pick φ mu (number y) (g.point base pads j o I S') I) ∧
    ∀ mu U a I, let x (p : ℕ) := place (a p)
      let move (n p : ℕ) : ℤ := if ∃ i ∈ moves[n]!, (Group.near x I)[i]! = p then (if 0 < x p then 1 else -1) else 0
      let w₁ (n p : ℕ) : ℤ := ((a p + G / 2 - 1) / G + move n p) % 16
      let ctilde (n : ℕ) := first (φ.shake (mu ++ w1Encode ρ.P (polys ρ.k (w₁ n)))) (ρ.P.lambda / 4)
      let found := ((List.range ρ.nl).filterMap fun n => (fit φ ρ (ctilde n)).map (n, ·)).take ρ.ng
      let score (y : ℕ × R) := ∑ p ∈ Finset.range ρ.nP,
        tri (6 * ρ.T * 2 ^ 40 / ρ.weight I p).sqrt (G / 2 - |x p + times y.2 g.t₀ p - G * move y.1 p|)
      let before (y : ℕ × R) := found.countP fun z => score z < score y ∨ score z = score y ∧ z.1 < y.1
      g.pick φ mu U a I = if found.length < ρ.ng then none else (found.find? (before · = U % ρ.nk)).map fun y => ⟨w₁ y.1, ctilde y.1, y.2⟩) ∧
  (∀ key i l vw, ∃ y, Hashed φ y "tag" [vw, le 2 i, le 2 l] ∧ Signer.tag φ key i l vw = (φ.block key 17 0 y).take 32) ∧
  (∀ a : Signer, let ρ := a.g.ρ
    (∀ lb l, let values (n : ℕ) := unpacked 20 ((List.range n).flatMap (φ.block (a.pair l) 18 · lb))
      let v := ((List.range 1849).map (values 34)).filter (· < (prime : ℤ))
      a.mask φ lb l = if ρ.kind = .groups then if 256 * ρ.l ≤ v.length then some (v[·]!) else none else some (values (640 * ρ.l ⌈/⌉ 136))) ∧
    ∀ set vw Z j x, ∃ lb, Hashed φ lb "mask" [vw, le 2 j, x.ctilde, signs x.c] ∧ a.masked φ set vw Z j x = do
      let m ← (a.others set).mapM fun l => (a.mask φ lb l).map fun v p => if a.i < l then v p else -v p
      pure (packed 20 ρ.l fun p => (x.y p + times x.c Z p + (m.map (· p)).sum) % (if ρ.kind = .groups then prime else 2 ^ 20))) ∧
  ∀ (ρ : Row) A tk j, let bytes (use r s n : ℕ) := first (φ.labelled (label "draw") (cell tk use j r s)) n
    (∀ r, draw φ ρ A tk j r = do
      let y ← ρ.First (bytes 1 r 0 (8 * ρ.words)); let u := entries (A.times y)
      let k ← every ρ.nP fun p => (ρ.grid p).coarse.round (u p) (num (bytes 2 r (p / 256) 3072) (12 * (p % 256)) 12)
      pure ⟨y, k, fun p => (ρ.grid p).gA (k p) - u p⟩) ∧
    nonce φ ρ A tk j = (List.range 1024).findSome? (draw φ ρ A tk j) ∧
    ∀ x I, finer φ ρ tk j x I = do
      let y ← every I.length fun i => ρ.finerAt (x.k I[i]!) (x.n I[i]!) (num (bytes 3 0 0 (12 * ρ.nR)) (12 * i) 12)
      pure (fun i => (y i).1, fun p => if p ∈ I then (y (I.idxOf p)).2 else x.n p)
/-- **Streams.** An input of Bytes fixes token, use, attempt, draw and row. The nonce of attempt j reads the uses 1 and 2 of j alone, its vector y the use 1, its rounding
the use 2 beside y, and Finer the use 3. -/
def Streamed : Prop :=
  (∀ tk tk' u u' j j' r r' s s', Short [tk, tk'] → u < 2 ^ 8 → u' < 2 ^ 8 → j < 2 ^ 16 → j' < 2 ^ 16 → r < 2 ^ 16 → r' < 2 ^ 16 → s < 2 ^ 8 → s' < 2 ^ 8 →
    cell tk u j r s = cell tk' u' j' r' s' → (tk, u, j, r, s) = (tk', u', j', r', s')) ∧
  ∀ (ρ : Row) A tk j, Reads (Drawn tk [1, 2] j) (nonce · ρ A tk j) ∧ Reads (Drawn tk [3] j) (finer · ρ tk j) ∧
    ∀ φ f, ∀ r < 2 ^ 16, ∀ x ∈ draw φ ρ A tk j r, (∀ x' ∈ draw (φ.only (Drawn tk [1] j) f) ρ A tk j r, x'.y = x.y) ∧
      ∀ x' ∈ draw (φ.only (Drawn tk [2] j) f) ρ A tk j r, x'.y = x.y → x' = x
/-- The token of party i under its own key. -/
def token (φ : Fns) (own gid : Bytes) (i : ℕ) (fresh : Bytes) (made date : ℕ) (names : Bytes) : Bytes :=
  (φ.block own 15 0 (φ.H "token" [gid, le 2 i, fresh, le 8 made ++ le 8 date ++ names])).take 64
/-- **Steps.** Commit keeps the token, the nonce of each attempt and the seeds of the pads under it, and raises the count. A set flag rests on the kept nonce, on the admission and on the test at the use
4 of its attempt. The masks of a response read the view, the attempt and the pick. -/
def Stepped : Prop :=
  (∀ φ p account fresh b d reply, (commit φ p account fresh b).1 = .ok (d, reply) → (commit φ p account fresh b).2.made = (p.made + 1) % 2 ^ 64 ∧
    ∃ x ∈ p.key d.owner.gid, d.tk = token φ x.a.own x.a.g.gid x.a.i fresh p.made x.date p.names ∧ (∀ j < x.a.g.ρ.K, nonce φ x.a.g.ρ x.a.g.A d.tk j = some (d.nonces j)) ∧
      Hashed φ d.seeds "seeds" [d.tk] 96 ∧ (∃ low, x.a.g.low φ x.a.i (d.seeds.take 48) = some (d.owner.cm, low)) ∧
      ∃ top, x.a.g.high φ x.a.i (d.seeds.drop 48) = some (d.cm', top, d.fine)) ∧
  (∀ φ p account (v : Revealed) b f reply, (v.sign φ p account b).1 = .next f reply → ∃ x ∈ p.key v.owner.gid, ∀ j, ∀ z ∈ f.ready j, ∃ k ∈ v.kept j,
    z.y = k.y ∧ Admits x.a.g.ρ k.I z.c ∧ Accepts (x.a.g.ρ.exponent v.formed.X z.c k.y k.n k.I) (number (first (φ.labelled (label "draw") (cell v.tk 4 j 0 0)) 12))) ∧
  ∀ (a : Signer) set vw Z j x, Reads (fun l y => l = label "mask" ∧ y = framed [vw, le 2 j, x.ctilde, signs x.c]) (a.masked · set vw Z j x)
/-- **Binding.** Values that are equal under all functions have equal inputs: a token its key name, party, fresh bytes, count, date and names, a tag its view, sender and
receiver, and each view all that it takes. A fixed set has the first view alone, with no set. Framing keeps parts apart. -/
def Binding : Prop :=
  (∀ l l', Short l → Short l' → framed l = framed l' → l = l') ∧
  (∀ own gid gid' i i' fresh fresh' made made' date date' names names', Short [gid, gid', fresh, fresh'] → names.length < 2 ^ 32 → names'.length < 2 ^ 32 → i < 2 ^ 16 → i' < 2 ^ 16 →
    made < 2 ^ 64 → made' < 2 ^ 64 → date < 2 ^ 64 → date' < 2 ^ 64 → (∀ φ, token φ own gid i fresh made date names = token φ own gid' i' fresh' made' date' names') →
    (gid, i, fresh, made, date, names) = (gid', i', fresh', made', date', names')) ∧
  (∀ key vw vw' i i' l l', Short [vw, vw'] → i < 2 ^ 16 → i' < 2 ^ 16 → l < 2 ^ 16 → l' < 2 ^ 16 →
    (∀ φ, Signer.tag φ key i l vw = Signer.tag φ key i' l' vw') → (vw, i, l) = (vw', i', l')) ∧
  ∀ g g' : Group, g.ρ = g'.ρ →
    (∀ fd fd' set set' list list' sums sums', Short [g.gid, g'.gid, fd, fd', list, list', sums, sums'] → set < 2 ^ 64 → set' < 2 ^ 64 →
      (∀ φ, g.view φ fd set list sums = g'.view φ fd' set' list' sums') → (g.gid, fd, list, sums) = (g'.gid, fd', list', sums') ∧ (g.ρ.kind ≠ .fixed → set = set')) ∧
    (g.ρ.kind ≠ .fixed → ∀ a a' b b' c c' d d', Short [a, a', b, b', c, c', d, d'] →
      ((∀ φ, g.view₂ φ a b c d = g'.view₂ φ a' b' c' d') ∨ ∀ φ, g.view₃ φ a b c d = g'.view₃ φ a' b' c' d') → (a, b, c, d) = (a', b', c', d'))
/-- **Approval.** Reveal passes only on an approval of the key of the state and of the context and message of the request, and mu and the last view rest on them. -/
def Consents : Prop := ∀ φ p account (r : Refined) gid ctx msg b v reply, (r.reveal φ p account gid ctx msg b).1 = .next v reply →
  gid = r.owner.gid ∧ ctx ++ msg <:+ b ∧ ∃ x ∈ p.key gid, v.mu = x.a.g.mu φ ctx msg ∧ ∃ live sums, v.vw = x.a.g.view₃ φ r.vw v.mu live sums
end Refine.RimeEarned
