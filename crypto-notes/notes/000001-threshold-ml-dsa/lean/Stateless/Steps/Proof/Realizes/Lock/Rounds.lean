import Stateless.Steps.Proof.Realizes.Lock.Specs
/-! # Two runs in step: what each reply does

`Ready` is the state of a party after the draws of a round, `Spoke` what the plain part of a reply of steps 1 to 5 gives, and `Late`
the state in steps 6 to 9. -/
noncomputable section
namespace Stateless.Steps.Ops.Fix
open Classical Finset Function Common
open Nunatak.Engine (B32 B64)
open Stateless.Sessions (Index Item Book Claims Finals label send6 send7 send8 Takes7 Starts)

variable {P : Setup} (X : Fix P)
/-- A party in place `y` has opened delivery `d` and drawn the streams of round `n`. Its last reply has a record, whose messages are
`old` and `old'`. -/
structure Ready (D : Recs P) (z : Notes) (a : St P) (b : St P × Book) (s : Sess) (mu : Bytes) (y : Place) (n : ℕ) (slots : ℕ → Slots)
    (d : Delivery P) (old old' : Msgs P) (w : Run P Unit) (w' : Run P Shown) (inbox inbox' : Place → Option (Payload P)) : Prop where
  inv : X.Inv D z a b
  blank : s.blank = s
  started : X.Started z b.2 s mu y
  drewA : X.Drew a s mu y n slots w
  drewB : X.Drew b.1 s mu y n slots w'
  views : w'.views = w.views
  first : n = 0 → w.got = 0 ∧ w.mine = 0 ∧ w.theirs = 0 ∧ w'.got = 0 ∧ w'.mine = 0 ∧ w'.theirs = 0
  prev : ∀ m, n = m + 1 → ∃ ρ, D (s.party y, w.views m) = some ρ ∧ ρ.s = s ∧ ρ.mu = mu ∧ ρ.y = y ∧ ρ.n = m ∧
    (∀ k < m, ρ.slots k = slots k) ∧ old = ρ.one.msg ∧ old' = ρ.two.msg ∧ w.views = update ρ.one.z.views n (w.views n) ∧
    w = { ρ.one.z with views := w.views, stA := w.stA, stB := w.stB } ∧
    w' = { ρ.two.z with views := w.views, stA := w'.stA, stB := w'.stB } ∧
    d.slots = slots m ∧ X.Heard D a s mu y m (w.views m) w.sent d inbox inbox'
/-- Each message that was due is one of steps 1 to 5. -/
def Sealed (s : Sess) (y : Place) (n : ℕ) (inbox inbox' : Place → Option (Payload P)) : Prop :=
  ∀ m x, n = m + 1 → s.Due m x y → ∃ c c', inbox x = some (.sealed c) ∧ inbox' x = some (.sealed c')
/-- The links carried the messages of all rounds before `n`. -/
def CarSpec : Prop := ∀ D z a b s mu y n slots d old old' w w' inbox inbox' out out',
  X.Ready D z a b s mu y n slots d old old' w w' inbox inbox' → Sealed s y n inbox inbox' →
  let msg := extend s old n y inbox out; let msg' := extend s old' n y inbox' out'
  ∀ m < n, ∀ x x', x = y ∨ x' = y → s.Due m x x' → X.Car a s w.views slots m x x' (msg m x x') ∧
    X.Car b.1 s w.views slots m x x' (msg' m x x') ∧ X.Alike s m x x' (msg m x x') (msg' m x x')
/-- What the plain part of a reply of steps 1 to 5 gives. -/
structure Spoke (a a' b b' : St P) (s : Sess) (mu : Bytes) (y : Place) (n : ℕ) (old old' : Msgs P) (w : Run P Unit) (w' : Run P Shown)
    (inbox inbox' : Place → Option (Payload P)) (v : Said P × Run P Unit) (v' : Said P × Run P Shown) : Prop where
  frameA : v.2.views = w.views ∧ v.2.stA = w.stA ∧ v.2.stB = w.stB ∧ a'.kept.chan = a.kept.chan
  frameB : v'.2.views = w'.views ∧ v'.2.stA = w'.stA ∧ v'.2.stB = w'.stB ∧ b'.kept.chan = b.kept.chan
  sealed : Sealed s y n inbox inbox'
  out : ∀ x, if s.Due n y x then ∃ m m', v.1.out x = some (.sealed m) ∧ v'.1.out x = some (.sealed m')
    else v.1.out x = none ∧ v'.1.out x = none
  quiet : v.1.facts = [] ∧ v.1.sig = (fun _ => none) ∧ v'.1.facts = [] ∧ v'.1.sig = fun _ => none
  ownA : X.Own X.one a' s mu y n v.2 (extend s old n y inbox v.1.out)
  ownB : X.Own X.two b' s mu y n v'.2 (extend s old' n y inbox' v'.1.out)
  rel : X.Rel s y n v.2 v'.2 (extend s old n y inbox v.1.out) (extend s old' n y inbox' v'.1.out)
/-- A reply up to `E + 2` that runs for the first time, at the places and rounds that `C` names. -/
def SpeakSpec (C : Sess → Place → ℕ → Prop) : Prop := ∀ D z a b s mu y n slots d old old' w w' inbox inbox',
  X.Ready D z a b s mu y n slots d old old' w w' inbox inbox' → C s y n →
  Free a (s.party y) y (w.views n) → Free b.1 (s.party y) y (w.views n) →
  X.SyncO (Moves (some (s.party y, y, w.views n)) ∅) a b
    (speak X.one.F X.one.settle X.A s (label mu) (X.g (label mu)) y n inbox w)
    (speak X.two.F X.two.settle X.A s (label mu) (X.g (label mu)) y n inbox' w')
    fun v v' a' b' => X.Spoke a a' b.1 b' s mu y n old old' w w' inbox inbox' v v'
def DealerSpec : Prop := X.SpeakSpec fun s y n => y = 0 ∧ n ≤ s.C.E + 2
def OpenerSpec : Prop := X.SpeakSpec fun s y n => y ≠ 0 ∧ n ≤ s.C.E + 1
def VerifierSpec : Prop := X.SpeakSpec fun s y n => y ≠ 0 ∧ n = s.C.E + 2

/-! ## From step 5 on -/
/-- The request of an evaluator: the session `s` with its message, and true roundings of the listed nonces. -/
structure Asking (z : Notes) (s : Sess) (y : Place) (g : Index → Vec 5 (ZMod 8)) : Prop where
  place : y ≠ 0
  started : s.kind = .attempts → s.S ∈ z.started
  asked : s.S.msg ∈ z.asked
  true' : s.kind = .attempts → ∀ i ∈ s.list, g i.1 = X.g (s.S.label X.H X.pk) i.1
/-- The session passed step 5 in the game of sessions. -/
def Through (b : Book) (s : Sess) (y : Place) : Prop := (s.kind = .attempts → s.S ∈ b.passed) ∧
  (s.kind = .nonces → ∀ i ∈ s.list, (s.party y, s.S.label X.H X.pk, Sessions.Fact.rounded i.1) ∈ b.cookies)
/-- Reply `E + 3`, for the first time or again. -/
def UnmaskSpec : Prop := ∀ D z a b (s : Sess) y g slots d old old' w w' inbox inbox', let mu := muOf X.H X.pk s.S.msg
  X.Ready D z a b s.blank mu y (s.C.E + 3) slots d old old' w w' inbox inbox' → X.Asking z s y g →
  X.Both a b (unmasker X.one.F X.A s (label mu) g y inbox w).run (unmasker X.two.F X.A s (label mu) g y inbox' w').run
    fun o o' a' b' => a' = a ∧ b'.1 = b.1 ∧ Fuller b.2 b'.2 ∧ X.End z b'.2 ∧ ((o = none ∧ o' = none) ∨ ∃ v v', o = some v ∧ o' = some v' ∧
      X.Through b'.2 s y ∧ X.Spoke a a b.1 b.1 s.blank mu y (s.C.E + 3) old old' w w' inbox inbox' v v' ∧
      let u := X.one.um s.blank mu y (w.views (s.C.E + 1)) (topsOf s.blank (halfE X.one.F X.A s.blank (label mu) y w)) w.macD
      let u' := X.two.um s.blank mu y (w.views (s.C.E + 1)) (topsOf s.blank (halfE X.two.F X.A s.blank (label mu) y w')) w'.macD
      v = (.only (toOne (across y) (.sealed (planesOf u.1, 0, 0, 0, 0, u.2.1, 0))), { w with memo := some u.2.2 }) ∧
      v' = (.only (toOne (across y) (.sealed (planesOf u'.1, 0, 0, 0, 0, u'.2.1, 0))), { w' with memo := some u'.2.2 }))
/-- What the hooks read in steps 6 to 9. -/
structure Agree (b : Book) (x x' : Ctx) (o : Rounded) (m : Shown) : Prop where
  same : x'.me = x.me ∧ x'.sess = x.sess ∧ x'.l = x.l
  place : x.me ≠ 0
  valid : x.sess.Valid
  kind : x.sess.kind = .attempts
  label : x.l = x.sess.S.label X.H X.pk
  honest : x.sess.party x.me ≠ X.J
  g : ∀ i ∈ x.sess.list, x.g i.1 = X.g x.l i.1
  shown : m = X.shown x.sess.blank (muOf X.H X.pk x.sess.S.msg)
  out : ∀ i ∈ x.sess.list, o i = m.1 i
  tags : if x.sess.S.D = X.J then x'.tags = x.tags
    else ∀ i ∈ x.sess.list, x.tags i = X.one.tagsOf x.l (x.sess.party x.me) (x.sess.party (across x.me)) i
  passed : x.sess.S ∈ b.passed
/-- Only cookies were added. -/
def Cookied (b b' : Book) : Prop := b'.passed = b.passed ∧ b'.approved = b.approved ∧ b.cookies ⊆ b'.cookies
/-- The hooks of the two games on steps 5 to 9. -/
structure SignSpec : Prop where
  five : ∀ b (x : Ctx) V η t, x.sess.Valid → x.me ≠ 0 → x.sess.party x.me ≠ X.J → x.l = x.sess.S.label X.H X.pk →
    (x.sess.kind = .attempts → Starts X.H X.pk X.J b x.sess.S ∧ ∀ i ∈ x.sess.list, x.g i.1 = X.g x.l i.1) →
    let r := X.sim (.unmask x V η t) b
    r.1 = some (X.two.um x.sess.blank (muOf X.H X.pk x.sess.S.msg) x.me V η t) ∧ Fuller b r.2 ∧ X.Through r.2 x.sess x.me ∧
      r.2.approved ⊆ insert x.sess.S.msg b.approved ∧
      r.2.passed ⊆ (if x.sess.kind = .attempts then insert x.sess.S b.passed else b.passed)
  six : ∀ b x x' o o' m, X.Agree b x x' o m → x.me = 2 → let v := X.values (muOf X.H X.pk x.sess.S.msg)
    ∃ m6, X.real (.step6 x () o) = some m6 ∧ X.sim (.step6 x' m o') b = (some m6, b) ∧ ∃ d, m6 = moveClaims d (send6 v x.sess.S)
  seven : ∀ b x x' o o' m m6, X.Agree b x x' o m → x.me = 1 → let v := X.values (muOf X.H X.pk x.sess.S.msg); let S := x.sess.S
    (S.E₂ ≠ X.J → ∃ d, m6 = moveClaims d (send6 v S)) → let r := X.sim (.step7 x' m o' m6) b
    r.1 = X.real (.step7 x () o m6) ∧ Cookied b r.2 ∧ ∀ m7 ∈ r.1, (∀ f ∈ facts7 x.sess m7, X.FactOK r.2 S.E₁ x.l f) ∧
      (S.E₂ ≠ X.J → ∃ d, m7 = moveClaims d (send7 X.H X.pk X.t v S (send6 v S)))
  eight : ∀ b x x' o o' m m7, X.Agree b x x' o m → x.me = 2 → let v := X.values (muOf X.H X.pk x.sess.S.msg); let S := x.sess.S
    let true7 := send7 X.H X.pk X.t v S (send6 v S)
    (S.E₁ ≠ X.J → ∃ d, m7 = moveClaims d true7) → let r := X.sim (.step8 x' m o' m7) b
    r.1 = X.real (.step8 x () o m7) ∧ Cookied b r.2 ∧ ∀ m8 ∈ r.1, (∀ f ∈ facts8 x.sess m7 m8, X.FactOK r.2 S.E₂ x.l f) ∧
      (S.E₁ ≠ X.J → Takes7 X.H X.pk X.t v S true7 ∧ ∃ d, m8 = moveFinals d (send8 v S true7))
  nine : ∀ b x x' o o' m m6 m7 m8, X.Agree b x x' o m → x.me = 1 → let v := X.values (muOf X.H X.pk x.sess.S.msg); let S := x.sess.S
    let true7 := send7 X.H X.pk X.t v S (send6 v S)
    X.real (.step7 x () o m6) = some m7 → Formed8 S m7 m8 → (S.E₂ ≠ X.J → (∃ d, m6 = moveClaims d (send6 v S)) ∧
      Takes7 X.H X.pk X.t v S true7 ∧ ∃ d, m8 = moveFinals d (send8 v S true7)) → let r := X.sim (.step9 x' m o' m6 m8) b
    r.1 = X.real (.step9 x () o m6 m8) ∧ Cookied b r.2 ∧ (r.1.isSome → ∀ f ∈ facts9 x.sess m8, X.FactOK r.2 S.E₁ x.l f)
/-- The state of an evaluator after reply `n ≥ E + 4`. -/
structure Late (b : Book) (s : Sess) (y : Place) (g : Index → Vec 5 (ZMod 8)) (n : ℕ) (w : Run P Unit) (w' : Run P Shown) : Prop where
  memo : w.memo = some () ∧ w'.memo = some (X.shown s.blank (muOf X.H X.pk s.S.msg))
  agree : s.kind = .attempts → X.Agree b (ctxOf s (s.S.label X.H X.pk) g y w) (ctxOf s (s.S.label X.H X.pk) g y w') w.out
    (X.shown s.blank (muOf X.H X.pk s.S.msg))
  seven : y = 1 → s.C.E + 5 ≤ n → w'.m6 = w.m6 ∧ w'.m7 = w.m7 ∧
    X.real (.step7 (ctxOf s (s.S.label X.H X.pk) g y w) () w.out w.m6) = some w.m7 ∧
    (s.S.E₂ ≠ X.J → ∃ d, w.m6 = moveClaims d (send6 (X.values (muOf X.H X.pk s.S.msg)) s.S))
/-- What a reply from `E + 4` on gives: the same reply in both games, with messages and facts that the game of sessions allows. -/
def Told (D : Recs P) (z : Notes) (a : St P) (b : St P × Book) (s : Sess) (y : Place) (g : Index → Vec 5 (ZMod 8)) (n : ℕ)
    (w : Run P Unit) (w' : Run P Shown) (o : Option (Said P × Run P Unit)) (o' : Option (Said P × Run P Shown))
    (a' : St P) (b' : St P × Book) : Prop :=
  X.Inv D z a' b' ∧ Calm a a' ∧ Calm b.1 b'.1 ∧ Fuller b.2 b'.2 ∧ ((o = none ∧ o' = none) ∨ ∃ v v', o = some v ∧ o' = some v' ∧
    v'.1 = v.1 ∧ X.Late b'.2 s y g n v.2 v'.2 ∧
    (v.2.views = w.views ∧ v.2.stA = w.stA ∧ v.2.stB = w.stB) ∧ (v'.2.views = w'.views ∧ v'.2.stA = w'.stA ∧ v'.2.stB = w'.stB) ∧
    (∀ x m, v.1.out x = some m → (∀ c, m ≠ .sealed c) ∧ (s.party x ≠ X.J → X.Clear a'.T (w.views n) m)) ∧
    ∀ f ∈ v.1.facts, X.FactOK b'.2 (s.party y) (s.S.label X.H X.pk) f)
/-- Reply `E + 4`. -/
def RounderSpec : Prop := ∀ D z a b (s : Sess) y g slots d old old' w w' inbox inbox', let mu := muOf X.H X.pk s.S.msg
  X.Ready D z a b s.blank mu y (s.C.E + 4) slots d old old' w w' inbox inbox' → X.Asking z s y g → X.Through b.2 s y →
  X.Both a b (late X.one.F X.one.settle X.A s (label mu) g y (s.C.E + 4) inbox w).run
    (late X.two.F X.two.settle X.A s (label mu) g y (s.C.E + 4) inbox' w').run (X.Told D z a b s y g (s.C.E + 4) w w')
/-- Replies `E + 5` to `E + 7`. -/
def SignerSpec : Prop := ∀ D z a b (s : Sess) y g n slots d (w : Run P Unit) (w' : Run P Shown) inbox inbox',
  let mu := muOf X.H X.pk s.S.msg
  X.Inv D z a b → s.Valid → s.kind = .attempts → y ≠ 0 → s.C.E + 4 ≤ n → Hist a.T s.blank (label mu) w.views slots (n + 1) →
  X.Late b.2 s y g n w w' → X.Heard D a s.blank mu y n (w.views n) w.sent d inbox inbox' →
  X.Both a b (late X.one.F X.one.settle X.A s (label mu) g y (n + 1) inbox w).run
    (late X.two.F X.two.settle X.A s (label mu) g y (n + 1) inbox' w').run (X.Told D z a b s y g (n + 1) w w')
end Stateless.Steps.Ops.Fix
