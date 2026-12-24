import Sylvanite.Gen.Tokens.Mirror
/-!
Key consistency (SPEC 11), on the Rust functions of a mirror and of clients. Times are in seconds.
The mirror's clock is the true time.
-/
open Aeneas Aeneas.Std Result sylvanite_tokens
namespace Sylvanite.Tok.Keys

/-- The states of a mirror with window `w`, newest first. A refused version leaves no trace. The mirror never loses or rolls
back its state, and shows everyone the same one. -/
inductive History (w : U64) : List mirror.Mirror → Prop
  | first {d now m} : mirror.first d now w = ok (.Ok m) → History w [m]
  | next {m h d now m'} : History w (m :: h) → mirror.next m d now w = ok (.Ok m') → History w (m' :: m :: h)

/-- A client whose clock reads `a`, at most `s` ahead, holds a version `d` that was still in service `g` seconds ago:
every later version came after that. -/
def Fresh (s g : ℕ) (h : List mirror.Mirror) (d : directory.Directory) (a : ℕ) : Prop :=
  ∃ t later m earlier, a ≤ t + s ∧ h = later ++ m :: earlier ∧ m.served = d ∧ ∀ y ∈ later, t ≤ y.at.val + g

/-- Two clients that select keys at readings `n ≤ n'`, each less than a window after it got its list, select the same key,
unless the later key starts between the readings. Either client may be left with no key. -/
def OneKey (s g : ℕ) : Prop :=
  ∀ w h (c c' : directory.Consistent) a a' k (n n' : U64) e e', History w h → Fresh s g h c.listed a →
    Fresh s g h c'.listed a' → n.val < a + w.val → n'.val < a' + w.val → n.val ≤ n'.val →
    directory.current c k n = ok (some e) → directory.current c' k n' = ok (some e') →
    e = e' ∨ (n.val < e'.not_before.val ∧ e'.not_before.val ≤ n'.val)

def ValidAt (e : directory.Entry) (t : ℕ) : Prop := e.not_before.val ≤ t ∧ t < e.not_after.val

/-- `e` is valid at `n`, and the newest key of its type in the list that has started. -/
def Newest (keys : List directory.Entry) (n : ℕ) (e : directory.Entry) : Prop :=
  e ∈ keys ∧ ValidAt e n ∧ ∀ x ∈ keys, x.kind = e.kind → x.not_before.val ≤ n → x ≠ e → x.not_before.val < e.not_before.val

/-- The rules on a set of entries. A key occurs in one entry only, so its times never change. Keys of a type start a window
apart and last a window, at most two are valid at a time, and each ends at most 30 days after a newer one starts. -/
structure Rules (w : ℕ) (S : directory.Entry → Prop) : Prop where
  kid : ∀ a b, S a → S b → a.key.val = b.key.val → a = b
  gap : ∀ a b, S a → S b → a.kind = b.kind → a ≠ b →
    b.not_before.val + max w 1 ≤ a.not_before.val ∨ a.not_before.val + max w 1 ≤ b.not_before.val
  long : ∀ a, S a → max w 1 ≤ a.not_after.val - a.not_before.val
  two : ∀ a b c t, S a → S b → S c → a.kind = b.kind → b.kind = c.kind → ValidAt a t → ValidAt b t → ValidAt c t →
    a = b ∨ b = c ∨ a = c
  tail : ∀ a b, S a → S b → a.kind = b.kind → a.not_before < b.not_before → a.not_after.val ≤ b.not_before.val + 2592000

/-- All entries that the mirror ever serves keep the rules. -/
def FewKeys : Prop := ∀ w h, History w h → Rules w.val fun e => ∃ m ∈ h, e ∈ m.served.keys.val

/-- Every version of the mirror passes `directory::shipped`, the client's test of the rules, at any window up to the mirror's.
The client's tests of size, syntax, date and address are not part of this. -/
def NoRefusal : Prop := ∀ w h m w', History w h → m ∈ h → w' ≤ w → directory.shipped m.served w' = ok (.Ok ⟨m.served⟩)

/-- A new version has the same URI and gives a window and a day of notice for new keys of known types. A dropped key is
noted for good, and no key is listed that starts before a noted key and ends after its start. A key stays listed until its
end. No new key has ended, and no key ends more than 800 days ahead. -/
def MirrorRules : Prop :=
  ∀ m d now w m', mirror.next m d now w = ok (.Ok m') → m.at.val ≤ now.val ∧ m'.served = d ∧ m'.at = now ∧ d.uri = m.served.uri ∧
    (∀ e, e ∈ m'.seen.val ↔ e ∈ m.seen.val ∨ e ∈ d.keys.val) ∧
    (∀ e ∈ d.keys.val, e ∉ m.served.keys.val → (∃ x ∈ m.seen.val, x.kind = e.kind) → 0 < e.not_after.val →
      now.val + w.val + 86400 ≤ e.not_before.val) ∧
    (∀ x, x ∈ m.dropped.val ∨ (x ∈ m.served.keys.val ∧ x ∉ d.keys.val ∧ 0 < x.not_after.val) → x ∈ m'.dropped.val) ∧
    (∀ x ∈ m'.dropped.val, ∀ e ∈ d.keys.val, e.kind = x.kind → e.not_before.val < x.not_before.val →
      e.not_after.val ≤ x.not_before.val) ∧
    (∀ x ∈ m.served.keys.val, now < x.not_after → x ∈ d.keys.val) ∧
    ∀ e ∈ d.keys.val, (e ∉ m.seen.val → now < e.not_after) ∧ e.not_after.val ≤ now.val + 69120000

/-- The rule of selection. `directory::current` returns. A key that it selects has the type asked for and is the `Newest` of
the list at the reading, and from a list that passes `directory::shipped` it selects such a key if there is one. -/
def Selection : Prop :=
  ∀ c k n, ∃ r, directory.current c k n = ok r ∧ (∀ e ∈ r, e.kind = k ∧ Newest c.listed.keys.val n.val e) ∧
    ∀ w e, directory.shipped c.listed w = ok (.Ok c) → e.kind = k → Newest c.listed.keys.val n.val e → r = some e

end Sylvanite.Tok.Keys
