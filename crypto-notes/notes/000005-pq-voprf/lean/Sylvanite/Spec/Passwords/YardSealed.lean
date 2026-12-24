import Sylvanite.Spec.Passwords.Yard
/-!
Secrecy of data keys on the whole web server. The game is that of Yard. Each key that the machine draws when it enrols an
account of `tested` with the hidden password gets a random stand-in; one world shows the keys and the other shows the
stand-ins in their place. Moves, and changes from the hidden password to itself, keep the key. `tested` is fixed in advance.
The claim lapses, for all keys at once: as in Yard (more than `g` guesses, an exposed key that the adversary holds, a
bent answer); with the first forgery; when a renewal of a tested key under a known password begins; and when a tested key
or a stand-in comes out of a call without the hidden password, as it does if the adversary plants a record that holds it.
-/
open ENNReal
namespace Sylvanite.Pw.Yard
open Final Final.Model Harden Web Account
variable [Raid.Channel] {K St SK : Type} (shape : Bytes → Option Shape) (rates : Rate × Rate) (tenant : Bytes)
  (tested : Bytes → Bool)

/-- The tested keys with their stand-ins, and all keys that are drawn for other calls, come out of a call without the
hidden password, or are set under a known one. -/
structure Veil where
  pairs : List (Bytes × Bytes) := []
  plain : List Bytes := []

namespace Veil
variable (v : Veil)
def both : List Bytes := v.pairs.flatMap fun e => [e.1, e.2]
/-- No tested key or stand-in occurs twice or among the others. -/
def Whole : Prop := v.both.Nodup ∧ ∀ k ∈ v.plain, k ∉ v.both
def hide (real : Bool) : Seen → Seen
  | .send m => .send m
  | .passed k => .passed (if real then k else (v.pairs.lookup k).getD k)
  | .done k => .done (if real then k else (v.pairs.lookup k).getD k)
end Veil

def Seen.key : Seen → Option Bytes | .send _ => none | .passed k | .done k => some k
def Out.key (o : Out) : Option Bytes := o.bind fun x => x.1.toOption.bind Seen.key

/-- The key of the call that began between `s` and `t`, if it sets a password. -/
def State.drawn (s t : State K St SK) : List Bytes := (t.jobs.drop s.jobs.length).filterMap fun
  | some (.set _ k _, _) => some k
  | _ => none

noncomputable def veiled (real : Bool) : ∀ q : Op, State K St SK × Veil → Hon K St SK (q.Ans × State K St SK × Veil)
  | .enrol c d a pw, (s, v) => do
    let x ← Comp.ask (R := Call.Ans) (.rand 32)
    let (o, t) ← s.step shape rates tenant (.enrol c d a pw)
    pure (o, t, if pw = none ∧ tested a then { v with pairs := v.pairs ++ (s.drawn t).map (·, x) }
      else { v with plain := s.drawn t ++ v.plain })
  | .renew c d i, (s, v) => (fun o => (o.1, o.2, { v with
      plain := ((s.renewals[i]?.join.filter (!·.2)).toList.map (·.1.secret)) ++ v.plain })) <$>
      s.step shape rates tenant (.renew c d i)
  | .answer d j src clash, (s, v) => (fun o =>
      ((o.1.1, o.1.2.map (Prod.map (Except.map (v.hide real)) id)), o.2, { v with
        plain := (if s.jobs[j]?.join.any (·.2.mark = .other) then (Out.key o.1.2).toList else []) ++ v.plain })) <$>
      s.step shape rates tenant (.answer d j src clash)
  | q, (s, v) => (fun o => (o.1, o.2, v)) <$> s.step shape rates tenant q

noncomputable def kept {α} (real : Bool) (win : ∀ {K St SK}, α → State K St SK → Prop) : Game Op Op.Ans α where
  σ K St SK := State K St SK × Veil
  init := pure ({}, {})
  step := veiled shape rates tenant tested real
  tick _ s := s
  judge a s := by classical exact decide (win a s.1 ∧ s.2.Whole)

variable (g : ℕ) (p : ℝ≥0∞)
/-- The adversary tells the keys from their stand-ins within `g` guesses, and has forged no record. -/
noncomputable def sealed (real : Bool) := kept shape rates tenant tested real fun (b : Bool) s =>
  b ∧ s.book.Fair false g g p ∧ s.first = none

variable {Leak : Type} {M : Model Bytes H} (Γ : Played M Leak) (o : Oprf M Leak) (work : Budget → ℕ)
  (μ : (g T : ℕ) → ℝ≥0∞) (δ : (calls T : ℕ) → ℝ≥0∞) (β : Budget → ℝ≥0∞)

/-- The bound of `Raid.Secure.sealed` at the adversary `thief tenant tested A`, with `β` as in `Raided` for each world. -/
def Guarded (thief : Bytes → (Bytes → Bool) → Adv M Leak Op Op.Ans Bool → Adv M Leak Raid.Op Raid.Op.Ans Bool) : Prop :=
  ∀ rates tenant tested g p A b m T, Calls A (Sum.elim Op.fee fun _ => 0) m → Op.weights.Bounds A b →
    let b := b.playing m
    let A' := thief tenant tested A
    o.fits (Op.weights.count b) (Op.weights.extra b) T → o.Covers Raid.Op.weights b T A' ∧
    adv (Γ (sealed shape rates tenant tested g p false) A) (Γ (sealed shape rates tenant tested g p true) A) ≤
      p + μ g (work b) + o.at' Raid.Op.weights b T (Raid.sealed shape rates false g p false) A' +
        o.at' Raid.Op.weights b T (Raid.sealed shape rates false g p true) A' + δ b.calls (work b) + 2 * β b

end Sylvanite.Pw.Yard
