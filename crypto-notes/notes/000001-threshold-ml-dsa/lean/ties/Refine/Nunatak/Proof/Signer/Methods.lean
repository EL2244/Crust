import Refine.Nunatak.Proof.Signer.After
/-! # What the proofs of read, write and exchange take from the methods below them -/
noncomputable section
namespace Refine.Nunatak.Engine.Exchange
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical
open _root_.Nunatak.Engine.Inputs (halvesOf coinsIn levelsIn coinsOut levelsOut otherFromPart)
open nunatak (Abort)
variable {S : Setup} {I : In} {P : Got} {st st' : St} {x : nunatak.engine.Signer}
open nunatak.engine

variable (S I P) in
/-- The lemmas of Bytes, Adding and Proving, in one place. -/
structure Methods [nunatak.Ext] : Prop where
  take : ∀ (y : Slice U8) (a n : Usize), a.val ≤ y.val.length → y.val.length < 2 ^ 40 → n.val < 2 ^ 40 →
    take y a n ⦃ r a' => Follows (cut n.val) y a.val r a'.val fun v s => bytes s.val = v ∧ a'.val = a.val + n.val ⦄
  flag : ∀ (y : Slice U8) (a : Usize), a.val ≤ y.val.length → y.val.length < 2 ^ 40 →
    read_flag y a ⦃ r a' => Follows flagged y a.val r a'.val fun v z => z = v ∧ a'.val = a.val + 1 ⦄
  total : ∀ x, Fixed S I P x → total x.plan ⦃ n => n.val = I.total ⦄
  put : ∀ (out : alloc.vec.Vec U8) e, out.val.length + 32 ≤ Usize.max →
    put out e ⦃ y => bytes y.val = bytes out.val ++ fieldBytes (gf e) ⦄
  joined : ∀ a b : Slice U8, a.val.length + b.val.length ≤ Usize.max → joined a b ⦃ y => y.val = a.val ++ b.val ⦄
  append : ∀ (a : alloc.vec.Vec U8) (b : Slice U8), a.val.length < 2 ^ 40 → b.val.length < 2 ^ 40 →
    append a b ⦃ y => y.val = a.val ++ b.val ⦄
  label : ∀ s ∈ ["pad", "body", "end"], ∀ (first : Bool) i, first = decide (i = 0) →
    label (Rust.toStr s) first ⦃ l => bytes l.val = labelOf s i ⦄
  key : ∀ x, Fixed S I P x → exchange_key x.common x.sid ⦃ k => bytes k.val.val = b32Bytes (I.seedC I.sid).exchangeMac ⦄
  pad : ∀ k s (l : Slice U8) n i (y : Slice U8), bytes k.val = S.common → bytes l.val = labelOf "pad" i → pad k s l n y ⦃ z =>
    bytes z.val = xorWith (bytes y.val) (Mldsa.read (S.pad (bytes s.val) i n.val) 0 y.val.length) ⦄
  unframe : ∀ k s (first : Bool) i n (T y : Slice U8), bytes k.val = S.common → bytes s.val = b64Bytes I.sid →
    first = decide (i = 0) → T.val.length < 2 ^ 40 → y.val.length < 2 ^ 40 → unframe k s first n T y ⦃ r =>
      match unwrap S I i n.val (bytes T.val) (bytes y.val) with
      | .error e => r = .Err e
      | .ok z => ∃ w, r = .Ok w ∧ bytes w.val.val = z ⦄
  readEnd : ∀ st x (y : Slice U8) (a : Usize) b, Fixed S I P x → bytes x.transcript.val = told S I P st →
    x.transcript.val.length < 2 ^ 40 → NormalRun I.rq.plan (I.transcript 0 st.mine st.theirs).2 →
    x.peer_ended = decide (Ended st.theirs) → Ended st.theirs ∨ st.mine.length + I.me.val = st.theirs.length + 1 →
    a.val ≤ y.val.length → y.val.length < 2 ^ 40 → b.fin = none → Normal I.rq.plan (atTheirs I st) b →
    (bytes y.val).take a.val = (bodyBytes gfEnc I.rq.plan (atTheirs I st) b).dropLast ++ [1] →
    Signer.read_end x y a ⦃ r x' => x'.failed = x.failed ∧ Follows (readEnd S I P st b) y a.val r (a.val + 32) fun _ _ =>
      x' = { x with peer_ended := true } ⦄
  half : ∀ st x, Core S I P st x → mineN st = theirsN st → theirsN st < I.total → Signer.half x ⦃ r x' => ∃ v, r = .Ok v ∧
    IsHalves I.rq.plan (mineN st) [v] [I.myHalf P st (mineN st)] ∧ Kept x x' ∧ x'.prover = x.prover ∧ x'.sent = x.sent ∧
    ∀ n : Usize, n.val = x.sent.val + 1 → CoreAt S I P { view st with mine := (view st).mine ++ [I.myHalf P st (mineN st)] }
      { x' with sent := n } ⦄
  readHalf : ∀ st x (y : Slice U8) (a : Usize) (mine : alloc.vec.Vec (alloc.vec.Vec U64)), Core S I P st x →
    a.val ≤ y.val.length → y.val.length < 2 ^ 40 → mine.val.length < 2 ^ 20 → Signer.read_half x y a mine ⦃ r x' a' mine' =>
      x'.failed = x.failed ∧ Follows (readHalf I (theirsN st)) y a.val r a'.val fun g _ =>
        let hs := if mineN st = theirsN st then [I.myHalf P st (mineN st)] else []
        (∃ v, mine'.val = mine.val ++ v ∧ IsHalves I.rq.plan (mineN st) v hs) ∧ Kept x x' ∧ x'.prover = x.prover ∧
        CoreAt S I P { view st with mine := (view st).mine ++ hs, theirs := (view st).theirs ++ [g] } x' ⦄
  at_ : ∀ st x, Core S I P st x → CoreAt S I P (view st) x
  first : ∀ st st', val S.ans (I.firstPart P st) = val S.ans (I.firstPart P st')
  halves : ∀ st st' x hs, Adding I P st' x → halvesOf st' true = halvesOf st true ++ hs →
    halvesOf st' false = halvesOf st false → mineN st' = min (theirsN st + 1) I.total → hs = nextHalves I P st
  values : ∀ st x, Core S I P st x → theirsN st = I.total → (Signer.fresh_roundings x ⦃ g => g.val.length = I.rq.plan.fresh ∧
      ∀ k, ∀ z ∈ g.val[k]?, Below 8 z.val (I.gFresh st (toCap k)) ⦄) ∧ ∃ e ∈ x.commit,
    (do let o ← e.output; let v ← o.unslice; masked_of v.deref x.plan.attempts.len) ⦃ w =>
      w.val.length = I.rq.plan.attempts.length ∧ ∀ a, ∀ z ∈ w.val[a]?, Below 16 z.val (I.w1Hat st (toCap a)) ⦄
  start : ∀ st x, Core S I P st x → theirsN st = I.total → x.prover = none → Signer.start_proofs x ⦃ r x' =>
    r = .Ok () ∧ Core S I P st x' ∧ Kept x x' ∧ x'.prover.isSome ⦄
  swap : ∀ st x (y : Slice U8) (a : Usize), Core S I P st x → a.val ≤ y.val.length → y.val.length < 2 ^ 40 →
    Signer.read_swap x y a ⦃ r x' a' => x'.failed = x.failed ∧
      Follows (readFirst S I P st) y a.val r a'.val fun _ _ => x' = { x with swapped := true } ⦄
  readCoin : ∀ st x (y : Slice U8) (a : Usize), Core S I P st x → a.val ≤ y.val.length → y.val.length < 2 ^ 40 →
    Signer.read_coin x y a ⦃ r x' a' => x'.failed = x.failed ∧ Follows (readCoin I st (mineN st)) y a.val r a'.val fun c _ =>
      Kept x x' ∧ x'.prover = x.prover ∧ CoreAt S I P { view st with coins := (view st).coins ++ [c] } x' ⦄
  readLevel : ∀ st x (y : Slice U8) (a : Usize), Core S I P st x → a.val ≤ y.val.length → y.val.length < 2 ^ 40 →
    Signer.read_level x y a ⦃ r x' a' => x'.failed = x.failed ∧ Follows (readLevel S I P st) y a.val r a'.val fun v _ =>
      Kept x x' ∧ x'.prover = x.prover ∧ CoreAt S I P { view st with levels := (view st).levels ++ [v] } x' ⦄
  writeCoin : ∀ st x (z : alloc.vec.Vec U8), Core S I P st x → (theirsN st = I.total → x.prover.isSome) →
    z.val.length < 2 ^ 40 → Signer.write_coin x z ⦃ r x' z' => r = .Ok () ∧
      bytes z'.val = bytes z.val ++ coinBytes (nextCoin I P st) ∧ Kept x x' ∧ x'.prover = x.prover ∧
      CoreAt S I P { view st with shown := (view st).shown + (nextCoin I P st).toList.length } x' ⦄
  writeLevel : ∀ st x (z : alloc.vec.Vec U8), Core S I P st x → z.val.length < 2 ^ 40 → Signer.write_level x z ⦃ r x' z' =>
    x'.failed = x.failed ∧ if x.prover = none then r = .Ok () ∧ x' = x ∧ bytes z'.val = bytes z.val ++ [0]
    else if 0 < levelsOut st ∧ ∃ c ∈ (coinsIn st)[levelsOut st]?, ∃ i, c.1 = gfNode i then r = .Err .Malformed
    else r = .Ok () ∧ bytes z'.val = bytes z.val ++ levelBytes (levelCount I.rq.plan (levelsOut st)) (nextLevel S I P st) ∧
      Kept x x' ∧ x'.prover.isSome ∧
      CoreAt S I P { view st with sent := (view st).sent + (nextLevel S I P st).toList.length } x' ⦄

end Refine.Nunatak.Engine.Exchange
