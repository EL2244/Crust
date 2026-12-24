import Refine.Nunatak.Statement.Party
/-!
# The steps on bytes are the model's steps

Statement.Steps writes the five steps of an attempt on bytes, each for its signer. This file says that once the model's guards
hold for that signer and the model receives the message that the sealed bytes name, Protocol.parties at the specification's
rule for step 3 gives the same reply: a failed tag is the model's none, a failure after the tag at step 5 is its some none, and a
step that goes on keeps the same challenge and top bits. Reads gives the lengths of the bodies, and says that the bytes of a
sealed body name the message that was sealed and that a transcript names its batch, attempt and message.
-/
noncomputable section
namespace Refine.Nunatak
open Common _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open nunatak (Abort)

/-- The model's parties under SHAKE256, with the rule of specs/nunatak.md at step 3. -/
abbrev parties' (c : Corruption) (K : Keys) := @Protocol.parties etaMac EarlyRule.specified Wire.world c K.a K.s K.piece
/-- The attempt with the record r on the nonce n, under the key K. -/
abbrev Keys.setting (K : Keys) (r : Protocol.AttemptRec etaMac) (n : Protocol.NonceRec) : Setting :=
  ⟨K.a, image K.a.2 K.s, K.piece, n, r⟩

/-- **The steps agree with the model.** -/
structure Agrees : Prop where
  one : ∀ (c : Corruption) (K : Keys) (st : Protocol.State etaMac) j r n (L : Link) log msg, st.find j = some (r, n) → ¬ c.At n.roles 1 →
    r.message 0 = none → n.spent 0 = false → n.live 0 = none → ∃ m st',
      parties' c K (.inr (.step1 j msg)) st = pure (some m, st') ∧ step1 (K.setting r n) L log = L.seal "1" log (body1 m)
  two : ∀ (c : Corruption) (K : Keys) (st : Protocol.State etaMac) j r n (L : Link) log msg x, st.find j = some (r, n) → ¬ c.At n.roles 2 →
    r.message 1 = none → n.spent 1 = false → x.length = 832 → L.Sealed "1" log x →
    received (c.At n.roles 1) (read1 x) r.sent1 = some (read1 x) → (c.At n.roles 1 ∨ r.message 0 = some msg) →
    match step2 (K.setting r n) L log msg x with
    | .ok (ch, y) => ∃ m st', parties' c K (.inr (.step2 j msg (read1 x))) st = pure (some m, st') ∧
        y = L.seal "2" (log ++ x) (body2 m) ∧ ∃ r' ∈ st'.attempts[j]?, r'.challenge 1 = some ch
    | .error e => e = .Tag ∧ ∃ st', parties' c K (.inr (.step2 j msg (read1 x))) st = pure (none, st')
  three : ∀ (c : Corruption) (K : Keys) (st : Protocol.State etaMac) j r n (L : Link) log msg x, st.find j = some (r, n) → ¬ c.At n.roles 1 →
    r.message 0 = some msg → n.live 0 = some j → n.spent 0 = false → x.length = 3904 → L.Sealed "2" log x →
    received (c.At n.roles 2) (read2 x) r.sent2 = some (read2 x) → ¬ EarlyRule.specified.drops (read2 x).2.2 →
    match step3 (K.setting r n) L log msg x with
    | .ok (some (ch, hi), y) => ∃ m st', parties' c K (.inr (.step3 j (read2 x))) st = pure (some (some m), st') ∧
        y = L.seal "3" (log ++ x) (body3 m) ∧ ∃ r' ∈ st'.attempts[j]?, r'.challenge 0 = some ch ∧ r'.topHeard = some hi
    | .ok (none, y) => (∃ st', parties' c K (.inr (.step3 j (read2 x))) st = pure (some none, st')) ∧
        y = L.tag "close" (log ++ x)
    | .error e => e = .Tag ∧ ∃ st', parties' c K (.inr (.step3 j (read2 x))) st = pure (none, st')
  four : ∀ (c : Corruption) (K : Keys) (st : Protocol.State etaMac) j r n (L : Link) log msg ch x m, st.find j = some (r, n) → ¬ c.At n.roles 2 →
    r.message 1 = some msg → r.challenge 1 = some ch → n.live 1 = some j → n.spent 1 = false → x.length = 8155 →
    L.Sealed "3" log x → read3 x = some m → received (c.At n.roles 1) m r.sent3 = some m →
    match step4 (K.setting r n) L log ch x with
    | .ok (pass, y) => ∃ o st', parties' c K (.inr (.step4 j m)) st = pure (some o, st') ∧ pass = o.isSome ∧
        y = L.seal "4" (log ++ x) (body4 o)
    | .error e => e = .Tag ∧ ∃ st', parties' c K (.inr (.step4 j m)) st = pure (none, st')
  five : ∀ (c : Corruption) (K : Keys) (st : Protocol.State etaMac) j r n (L : Link) log msg ch hi x named, st.find j = some (r, n) →
    ¬ c.At n.roles 1 → r.message 0 = some msg → r.challenge 0 = some ch → r.topHeard = some hi → n.live 0 = some j →
    n.spent 0 = true → L.Sealed "4" log x →
    (x.length = 33 ∧ x.head? = some 0 ∧ named = none ∨ x.length = 7004 ∧ x.head? = some 1 ∧ read4 hi x = named ∧ named ≠ none) →
    received (c.At n.roles 2) named r.sent4 = some named → ∃ reply st',
      parties' c K (.inr (.step5 j named)) st = pure (reply, st') ∧ match step5 (K.setting r n) L log msg ch hi x with
      | .ok none => reply = some none
      | .ok (some b) => ∃ σ, reply = some (some σ) ∧ b = sigBytes σ
      | .error e => e = .Tag ∧ reply = none ∨ e = .Verify ∧ reply = some none
  close : ∀ (c : Corruption) (K : Keys) (st : Protocol.State etaMac) j r n, st.find j = some (r, n) → ¬ c.At n.roles 2 →
    (c.At n.roles 1 ∨ r.closed = true) → n.live 1 = some j → n.spent 1 = false →
    parties' c K (.inr (.close j)) st = pure ((), st.put j r (n.serve 1 none) [])
  skip : ∀ (c : Corruption) (K : Keys) (st : Protocol.State etaMac) j r n (L : Link) log x m y, st.find j = some (r, n) → ¬ c.At n.roles 2 →
    n.live 1 = some j → n.spent 1 = false → received (c.At n.roles 1) m r.sent3 = some m → skipOf L log x = .ok y →
    (∃ st', parties' c K (.inr (.skip j m)) st = pure (some (), st')) ∧ y = L.tag "skip" (log ++ x)

/-- **The bytes of the messages.** -/
structure Reads : Prop where
  lengths : (∀ m, (body1 m).length = 800) ∧ (∀ m, (body2 m).length = 3872) ∧ (∀ m, (body3 m).length = 8123) ∧
    (∀ m, (body4 (some m)).length = 6972) ∧ body4 none = [0] ∧ ∀ (L : Link) p log b, (L.seal p log b).length = b.length + 32
  one : ∀ (L : Link) p log m, read1 (L.seal p log (body1 m)) = m
  two : ∀ (L : Link) p log m, read2 (L.seal p log (body2 m)) = m
  three : ∀ (L : Link) p log m, read3 (L.seal p log (body3 m)) = some m
  four : ∀ (L : Link) p log hi (m : Msg4), InRange hi m.1 → MaskRange m.2.2.2.2 →
    read4 hi (L.seal p log (body4 (some m))) = some m
  header : ∀ sid sid' msg msg' x x' (n n' : ℕ), sid.length = 64 → sid'.length = 64 → n < 2 ^ 32 → n' < 2 ^ 32 →
    msg.length < 2 ^ 64 → msg'.length < 2 ^ 64 → header sid n msg ++ x = header sid' n' msg' ++ x' →
    sid = sid' ∧ n = n' ∧ msg = msg' ∧ x = x'

end Refine.Nunatak
