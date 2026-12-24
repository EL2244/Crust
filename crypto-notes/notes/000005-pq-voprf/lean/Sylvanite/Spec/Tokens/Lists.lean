import Sylvanite.Spec.Tokens.Directory
import Sylvanite.Gen.Tokens.Json
import Sylvanite.Spec.Tokens.Code
import Sylvanite.Gen.Tokens.Lists
/-! Key consistency as a hypothesis on the lists that clients are given, and ways to meet it. -/
open Aeneas Aeneas.Std Result sylvanite_tokens
namespace Sylvanite.Tok.Keys
open Impl

/-- The key that the list selects for the time `n`, by the rule of `Selection`. -/
abbrev picks (d : directory.Directory) (k : U16) (n : U64) := directory.current ⟨d⟩ k n

/-- `Read d n`: the list `d` may be given to a client whose clock reads `n`. `S` holds all keys of such lists. Lists select
alike unless a key starts or ends between the readings, or ends up to `o` seconds later. A selected key is selected by
all who read a list, from its start for at least a window less `o`; it ends within 30 days of that span, and no older key
follows it. Nothing says that lists are read throughout the span: the first list may come near its end. -/
structure Common (w o : ℕ) (k : U16) (Read : directory.Directory → ℕ → Prop) (S : directory.Entry → Prop) : Prop where
  rules : Rules w S
  mem : ∀ d n, Read d n → ∀ e ∈ d.keys.val, S e
  uri : ∀ d n d' n', Read d n → Read d' n' → d.uri = d'.uri
  alike : ∀ d d' (n n' : U64), Read d n.val → Read d' n'.val → n ≤ n' → picks d k n = picks d' k n' ∨
    ∃ x, S x ∧ x.kind = k ∧ (n < x.not_before ∧ x.not_before ≤ n' ∨ n < x.not_after ∧ x.not_after.val ≤ n'.val + o)
  span : ∀ d (n : U64) e, Read d n.val → picks d k n = ok (some e) →
    ∃ b, e.not_before.val + max w 1 ≤ b ∧ b ≤ e.not_after.val ∧ e.not_after.val ≤ b + 2592000 ∧
      ∀ d' (n' : U64), Read d' n'.val → e.not_before ≤ n' →
        (n'.val < b → picks d' k n' = ok (some e) ∨ e.not_after.val ≤ n'.val + o) ∧
        ∀ e', picks d' k n' = ok (some e') → e.not_before ≤ e'.not_before
  /-- Lists are also asked about an earlier time, the start of a period. A key selected for time `a` is selected from
  every list read since, while it has more than `o` seconds left; and no older key is selected for a later time. -/
  back : ∀ d n d' n' (a a' : U64) e, Read d n → Read d' n' → a.val ≤ n → a'.val ≤ n' → picks d k a = ok (some e) →
    (a = a' → n' + o < e.not_after.val → picks d' k a' = ok (some e)) ∧
      ∀ e', a ≤ a' → picks d' k a' = ok (some e') → e.not_before ≤ e'.not_before
  lag : o < max w 1

/-- A source of lists. The adversary moves it by inputs `X`, each at a time of the true clock. `Read` and `S` are those of `Common`, in
the state `h` of the source. -/
structure Lists where
  (H X : Type)
  init : H
  next : X → ℕ → H → H
  Read : H → directory.Directory → ℕ → Prop
  S : H → directory.Entry → Prop

inductive Lists.Reached (L : Lists) : L.H → Prop
  | init : L.Reached L.init
  | next {h} (x t) : L.Reached h → L.Reached (L.next x t h)

/-- The hypothesis: the lists are common at every point, and what was read stays read. -/
def Lists.Sound (L : Lists) (w o : ℕ) (k : U16) : Prop :=
  ∀ h, L.Reached h → Common w o k (L.Read h) (L.S h) ∧
    ∀ x t, (∀ d n, L.Read h d n → L.Read (L.next x t h) d n) ∧ ∀ e, L.S h e → L.S (L.next x t h) e

/-- One list for life: the first that keeps the rules. -/
noncomputable def fixed (w : U64) : Lists where
  H := Option directory.Directory
  X := directory.Directory
  init := none
  next d _ h := h.or (match val (directory.shipped d w) with | some (.Ok _) => some d | _ => none)
  Read h d _ := h = some d
  S h e := ∃ d ∈ h, e ∈ d.keys.val

/-- A version is published if mirror.rs accepts it. The first must list the type, which mirror.rs does not
test: nothing is claimed for a type that comes later. -/
noncomputable def publish (w : U64) (k : U16) (d : directory.Directory) (now : U64) (h : List mirror.Mirror) :
    List mirror.Mirror :=
  match val (h.head?.elim (mirror.first d now w) fun m => mirror.next m d now w) with
  | some (.Ok m) => if h = [] ∧ ∀ x ∈ d.keys.val, x.kind ≠ k then h else m :: h
  | _ => h

def Served (s o g : ℕ) (h : ℕ × List mirror.Mirror) (d : directory.Directory) (n : ℕ) : Prop :=
  ∃ t later m earlier, t ≤ h.1 ∧ n ≤ t + s ∧ t ≤ n + o ∧ h.2 = later ++ m :: earlier ∧ m.served = d ∧
    m.at.val ≤ t ∧ ∀ y ∈ later, t ≤ y.at.val + g

/-- Versions of a list, checked by their publisher, which has the true clock and never loses
its state. The state holds the time so far; `none` only lets it pass. A list was read at a true time `t`, by a clock at
most `s` ahead and `o` behind, and was in service `g` seconds before or later. -/
noncomputable def updated (w : U64) (k : U16) (s o g : ℕ) : Lists where
  H := ℕ × List mirror.Mirror
  X := Option directory.Directory
  init := (0, [])
  next x t h := (max h.1 t, match x with
    | some d => if e : max h.1 t < 2 ^ 64 then publish w k d (.ofNatCore _ e) h.2 else h.2
    | none => h.2)
  Read := Served s o g
  S h e := ∃ m ∈ h.2, e ∈ m.served.keys.val

/-- The lead of clocks and the age of the copy stay below a window and a day, and the lag below a window. -/
def UpdatedSound : Prop := ∀ w k s o g, s + g < w.val + 86400 → o < max w.val 1 → (updated w k s o g).Sound w.val o k

end Sylvanite.Tok.Keys
