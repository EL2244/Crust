import Sylvanite.Proof.Defs.Tokens.SameKey
/-!
The keys under which clients show tokens. A token is requested under the key selected at the start of a period and
shown in the next period only. With consistent lists (`Keys.Common`), all tokens shown in one period have one key.
-/
open Aeneas Aeneas.Std Result sylvanite_tokens
namespace Sylvanite.Tok.Runs
open machine Impl Impl.Tok Keys

variable (c : ℕ → accept.Config) (T : ℕ → Prop) (l : (objects c).Log)

/-- The store answers a read of the wallet by object `i` with `b`, after the moves `r`. -/
def Reads (i : ℕ) (b : alloc.vec.Vec U8) (r : (objects c).Log) : Prop :=
  (i, Move.got (.Bytes b)) :: r <:+ l ∧ (objects c).last r i = .Read 2#u8

/-- A wallet that an object of `T` reads is empty, or one of them for the same issuer asked to store it before. An
honest store gives this, also one that is rolled back. -/
def Stocked : Prop := ∀ i b r, T i → Reads c l i b r →
  b.val = [] ∨ ∃ j r' old, r' <:+ r ∧ T j ∧ (c j).issuer = (c i).issuer ∧ (objects c).last r' j = .Swap 2#u8 old b

/-- An object of `T` for the issuer of `i` blinded the input `x` in an operation that had `e` as its key for
requests. Its period started at the reading `a`, and the next one ends at `z`. -/
def Issued (i : ℕ) (x : Bytes) (e : directory.Entry) (a z : ℕ) : Prop :=
  ∃ j o d, T j ∧ (c j).issuer = (c i).issuer ∧ Visits c l j o ∧ Current (c j) o d e ∧ begun (c j) o = a ∧ till (c j) o = z ∧
    x ∈ inputs o.cur ∧ ∃ digest, Input (c j) digest e x

/-- Object `i` finds the token `x` in its wallet, after the moves `r`. -/
def Finds (i : ℕ) (x : record.Held) (r : (objects c).Log) : Prop :=
  ∃ b w, Reads c l i b r ∧ record.read_wallet b.deref = .ok (some w) ∧ x ∈ w.held.val

/-- In the state `o`, after the moves `l`, object `i` shows the token `t`. -/
def ShowsNow (i : ℕ) (o : Run) (t : Token) : Prop :=
  after (c i) ((objects c).moves l i) = some o ∧ t.WF ∧ ∃ h ext, o.act = .Header h ∧ str h = headerOf t ext

/-- A stored token has the type and the id of the key under which it was requested, and ends with the next period. -/
def Carried : Prop :=
  ∀ c T l i x r, (∀ j, accept.config_ok (c j) = .ok true) → Stocked c T l → T i → Finds c l i x r →
    ∃ e a, Issued c T r i (tokenV x.token).input e a x.ends.val ∧ x.token.kind = e.kind ∧ bytesV x.token.key_id.val = sha256 (str e.key)

/-- A token is shown under the key of its request, of the configured type, before the stored end `z`, which lies
within the life of the key and before the end of the period after this one. -/
def ShownUnder : Prop :=
  ∀ c T l i o t, (∀ j, accept.config_ok (c j) = .ok true) → Stocked c T l → T i → ShowsNow c l i o t →
    ∃ e a z, Issued c T l i t.input e a z ∧ e.kind = (c i).kind.value ∧ t.keyId = sha256 (str e.key) ∧
      e.not_before.val ≤ a ∧ o.now.val < z ∧ z ≤ e.not_after.val ∧ z < till (c i) o

open Classical in
/-- Only three operations write the wallet. Forget empties it, and where a token is taken it loses exactly the tokens
that are not live, and one more. What a refill writes is stated by `WalletOk`. -/
def Keeps : Prop :=
  ∀ c o old new, Reach c o → o.act = .Swap 2#u8 old new → ∃ w', record.read_wallet new.deref = .ok (some w') ∧
    (o.op = 3#u8 ∧ w'.held.val = [] ∨ o.op = 1#u8 ∨
      ∃ w a x b, o.op = 0#u8 ∧ (.Read 2#u8, .Bytes old) ∈ o.cur ∧ record.read_wallet old.deref = .ok (some w) ∧
        w.held.val = a ++ x :: b ∧ w'.held.val = (a ++ b).filter (Live c o.now ·))

/-- The objects that fill the wallet of `i` with tokens of type `k` have the period `P`, and have always been given lists
that `Read` allows. -/
def Home (k : U16) (P : ℕ) (Read : directory.Directory → ℕ → Prop) (i : ℕ) : Prop :=
  ∀ j, T j → (c j).issuer = (c i).issuer → (c j).kind.value = k → User c l k Read j ∧ (c j).period.val = P

/-- A client with an honest wallet shows `t`. -/
structure Shows (k : U16) (P : ℕ) (Read : directory.Directory → ℕ → Prop) (i : ℕ) (o : Run) (t : Token) : Prop where
  ok : ∀ j, accept.config_ok (c j) = .ok true
  stocked : Stocked c T l
  own : T i ∧ (c i).kind.value = k
  home : Home c T l k P Read i
  shows : ShowsNow c l i o t

/-- With consistent lists and a lag of at most the period, tokens that two clients of one type and period show in the
same period, each by its own clock, were requested in the period before, under one key. Clients whose clocks differ
are in different periods for as long at each boundary. -/
def OneShown : Prop :=
  ∀ w lag k P Read S c T l i o t c' T' l' i' o' t', Common w lag k Read S → lag ≤ P →
    Shows c T l k P Read i o t → Shows c' T' l' k P Read i' o' t' → begun (c i) o = begun (c' i') o' →
    ∃ e a, S e ∧ a + P = begun (c i) o ∧ Issued c T l i t.input e a (a + 2 * P) ∧ Issued c' T' l' i' t'.input e a (a + 2 * P) ∧
      t.keyId = sha256 (str e.key) ∧ t'.keyId = t.keyId

end Sylvanite.Tok.Runs
