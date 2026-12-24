import Rime.Estimates.Repair.Proof.KeyGeneration.DrawStill
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Couple
open Classical Function Shared.Games Common
variable {G : Setting} {T : Signer G} {S S' : Type} {C' : PieceSet G} {ld : Party G} {lv lv' : ℕ} {h : Host T S} {h' : Host T S'}
  {Rel : Core G → S → S' → Prop} {s : Box' T}
attribute [local irreducible] Cp Cq
abbrev Moves (C' : PieceSet G) (ld : Party G) (lv lv' : ℕ) (h : Host T S) (h' : Host T S') (Rel : Core G → S → S' → Prop) (s : Box' T)
    (x : Op T) : Prop := Cp h h' True (fun _ _ => True) (Rel (core s)) (fun a => Rel (core a.2)) (act C' ld lv s x) (act C' ld lv' s x)
abbrev Goes {α : Type} (h : Host T S) (h' : Host T S') (A B : S → S' → Prop) (p p' : Act T α) : Prop :=
  Cp h h' True (fun _ _ => True) A (fun _ => B) p p'
def Sub (A B : S → S' → Prop) : Prop := ∀ t t', A t t' → B t t'
theorem cp_sub {α : Type} {D N} {A A' : S → S' → Prop} {B} {p p' : Act T α} (a : Sub A A') (e : Cp h h' D N A' B p p') :
    Cp h h' D N A B p p' := cp_weak e a fun _ _ _ r => r
theorem cp_starOf {β : Type} {D N} {A : S → S' → Prop} {B} {a : Party G} {f f' : ℕ → Act T β} (n : ∀ t t', A t t' → N t t')
    (e : ∀ ms, Honest a → s.star = some ms → (s.made (ms a)).isSome → Cp h h' D N A B (f (ms a)) (f' (ms a))) :
    Cp h h' D N A B (starOf s a >>= f) (starOf s a >>= f') := by
  simp only [starOf, LawfulMonad.bind_assoc, pure_bind, Functor.discard, map_const, Function.comp, bind_map_left]
  exact cp_must n fun i => cp_got n fun ms j => cp_got n fun _ k => e ms i j (by simp [k])
def ownOk (c : Core G) (i : Party G) : SeedUse → Prop
  | .host => True | .run V _ => c.pid ≠ some V | .mac gid .. => ∀ x ∈ c.closed, (x.1, x.2.1) ≠ (i, gid)
  | .box m => ∀ x ∈ c.closed, (x.1, x.2.2) ≠ (i, m)
def ownCore (c : Core G) (i : Party G) : SeedUse → Core G
  | .host => c | .run V _ => { c with roots := V :: c.roots } | .mac gid .. => { c with macs := (i, gid) :: c.macs }
  | .box m => { c with pads := (i, m) :: c.pads }
theorem moves_own {i x} (e : ownOk (core s) i x →
    Cq h h' (Rel (core s)) (fun _ => Rel (ownCore (core s) i x)) (cell (.seed i x)) (cell (.seed i x))) :
    Moves C' ld lv lv' h h' Rel s (.own i x) := by
  cases x <;> simp only [Moves, act, LawfulMonad.bind_assoc, pure_bind]
  · exact cp_map (cp_up (e trivial))
  all_goals exact cp_must yes fun g => cp_map (cp_up (e g))
def madeBox (s : Box' T) (m : ℕ) (i : Party G) (pid : Dig) (mine : Bool) (r : Key) : Box' T :=
  { s with pid := pid, made := update s.made m (some (i, r)), mine := if mine then m else s.mine }
def MakeOk (s : Box' T) (m : ℕ) (i : Party G) (pid : Dig) (mine : Bool) : Prop :=
  s.made m = none ∧ m < G.W.qRun ∧ pid ∉ s.roots ∧ (∀ p ∈ s.pid, p = pid) ∧ (mine → s.mine = none ∧ i = G.W.h)
theorem moves_make {m i pid mine} (l : lv ≤ 3) (l' : lv' ≤ 3) (e : MakeOk s m i pid mine → ∀ r, let s₁ := madeBox s m i pid mine r
    Goes h h' (Rel (core s)) (Rel (core s₁)) (drawOf lv s₁ m pid .nonce) (drawOf lv' s₁ m pid .nonce)) :
    Moves C' ld lv lv' h h' Rel s (.make m i pid mine) := by
  simp only [Moves, act, not_le l, not_le l']
  exact cp_must yes fun g => cp_next (cp_up (cq_sample _)) fun r => cp_bind (e g r) fun _ => cp_pure fun _ _ r => r
theorem moves_draw {m V x} (e : Goes h h' (Rel (core s)) (Rel (core s)) (drawOf lv s m V .sig) (drawOf lv' s m V .sig))
    (e' : ∀ j ek, (∀ ms ∈ s.star, ∀ a b : Party G, Honest a → Honest b → ms a = m → number b ≠ j) →
      Goes h h' (Rel (core s)) (Rel { core s with past := m :: s.past }) (drawOf lv s m V (.m j ek)) (drawOf lv' s m V (.m j ek))) :
    Moves C' ld lv lv' h h' Rel s (.draw m V x) := by
  cases x <;> simp only [Moves, act, LawfulMonad.bind_assoc, pure_bind]
  case sig => exact cp_map e
  case m j ek => exact cp_must yes fun g => cp_map (e' j ek g)
  all_goals exact cp_lose trivial
variable (At : ∀ s : Box' T, Atoms ld lv lv' h h' (Rel (core s)) s)
include At
theorem moves_deal {m x} (e : (x = .coin → s.mine ≠ some m) →
    (∀ ms ∈ s.star, ∀ a, Honest a → ms a = m → Late C' x → a ≠ ld ∧ x matches .opening _) →
    let c := if Late C' x then { core s with past := m :: s.past } else core s
    Sub (Rel (core s)) (Rel c) ∧ Goes h h' (Rel c) (Rel c) (dealOf lv s m x) (dealOf lv' s m x)) :
    Moves C' ld lv lv' h h' Rel s (.deal m x) := by
  simp only [Moves, act]
  refine cp_must yes fun g => ?_
  obtain ⟨a, b⟩ := e g.1 g.2
  by_cases l : Late C' x <;> simp only [l, if_true, if_false] at a b ⊢ <;> refine cp_sub a ?_
  · cases x <;> first
      | (simp only [pure_bind]; exact cp_map b)
      | (refine cp_ite (fun _ => ?_) fun _ => ?_
         · simp only [bind_map_left]; exact cp_next ((At { s with past := m :: s.past }).seed m _ _ _ yes) fun _ => cp_map b
         · simp only [pure_bind]; exact cp_map b)
  · cases x <;> first
      | (simp only [pure_bind]; exact cp_map b)
      | (refine cp_ite (fun _ => ?_) fun _ => ?_
         · simp only [bind_map_left]; exact cp_next ((At s).seed m _ _ _ yes) fun _ => cp_map b
         · simp only [pure_bind]; exact cp_map b)
theorem moves_ek {m V} (e : s.kem m = none → (s.made m).isSome → Sub (Rel (core s)) (Rel { core s with kem := update s.kem m (some V) })) :
    Moves C' ld lv lv' h h' Rel s (.ek m V) :=
  cp_must yes fun g => cp_sub (e g.1 g.2) (cp_next ((At { s with kem := update s.kem m (some V) }).kem m _ _ yes) fun _ => cp_pure fun _ _ r => r)
theorem moves_dec {m ct} (e : Sub (Rel (core s)) (Rel { core s with past := m :: s.past })) : Moves C' ld lv lv' h h' Rel s (.dec m ct) :=
  cp_must yes fun _ => cp_next ((At s).kem m _ _ yes) fun _ => cp_pure e
omit At in
theorem moves_star {ms} (e : s.star = none → s.mine = some (ms G.W.h) → (∀ a, Honest a → ms a ∉ s.past ∧ (s.made (ms a)).map (·.1) = some a) →
    Sub (Rel (core s)) (Rel { core s with star := some ms })) : Moves C' ld lv lv' h h' Rel s (.star ms) :=
  cp_must yes fun g => cp_pure (e g.1 g.2.1 g.2.2)
def sentBox (s : Box' T) (a j : Party G) (y : G.W.kem.CT × Key × Dig) : Box' T :=
  { s with sent := update s.sent a (update (s.sent a) j (some y)) }
theorem moves_send {a j V rest} (e : ∀ ms ek, Honest a → Honest j → s.star = some ms → (s.made (ms a)).isSome → s.sent a j = none →
    Goes h h' (Rel (core s)) (fun t t' => ∀ y, Rel (core (sentBox s a j y)) t t')
      (if 3 ≤ lv then up (cell (.enc a j)) else drawOf lv s (ms a) V (.m (number j) ek))
      (if 3 ≤ lv' then up (cell (.enc a j)) else drawOf lv' s (ms a) V (.m (number j) ek))) :
    Moves C' ld lv lv' h h' Rel s (.send a j V rest) := by
  simp only [Moves, act, not_le (At s).low, not_le (At s).low', if_false]
  refine cp_starOf yes fun ms ha st md => cp_starOf yes fun _ hj _ _ => cp_next ((At s).kem _ _ _ yes) fun k => cp_must yes fun g => ?_
  have rest' (x : Key) := let y := G.W.kem.enc k.1 x; let s₁ := sentBox s a j (y.1, y.2, V); let at' := At s₁
    cp_sub (A := fun t t' => ∀ y, Rel (core (sentBox s a j y)) t t') (fun _ _ r => r (y.1, y.2, V))
      (cp_next (at'.pair s₁ a j V (number a) True _ yes) fun p =>
        cp_next (at'.seeds (C' := C') (sent a j) (fun _ => ms a) (fill (sent a j) rest) True _ yes) fun z =>
        cp_next (at'.pt (.pad p)) fun pad => cp_next (at'.pt (.tag p (hide z pad))) fun tag =>
        cp_pure (B := fun a : (Parcel G × Dig) × Box' T => Rel (core a.2)) (a := (((y.1, hide z pad), tag), s₁)) fun _ _ r => r)
  have := cp_bind (e ms k.1 ha hj st md g.2.1) rest'
  by_cases a3 : 3 ≤ lv <;> by_cases b3 : 3 ≤ lv' <;>
    simp only [a3, b3, if_true, if_false, and_self] at this ⊢ <;> exact this
theorem moves_image {V ims} (e : s.image = none →
    Goes h h' (Rel (core s)) (Rel { core s with image := some V }) (siOf ld lv s V) (siOf ld lv' s V)) :
    Moves C' ld lv lv' h h' Rel s (.image V ims) := by
  simp only [Moves, act, not_le (At s).low, not_le (At s).low', if_false, LawfulMonad.bind_assoc, pure_bind]
  exact cp_must yes fun g => cp_got yes fun _ _ => cp_got yes fun _ _ => cp_got yes fun _ _ => cp_bind (e g.1) fun x =>
    cp_next ((At { s with image := some (V, [], 0, []) }).pt (.image V ld x)) fun _ => cp_pure fun _ _ r => r
omit At in
theorem moves_close {i gid seed} (l : 1 ≤ lv) (l' : 1 ≤ lv') (e : ∀ mac, Sub (Rel (core s)) (Rel { core s with closed := (i, gid, mac) :: s.closed })) :
    Moves C' ld lv lv' h h' Rel s (.close i gid seed) := by
  simp only [Moves, act, settled, l, l', if_true, LawfulMonad.bind_assoc, pure_bind]
  exact cp_got yes fun _ _ => cp_must yes fun _ => cp_must yes fun _ => cp_next (cp_up (cq_sample _)) fun mac =>
    cp_next (cp_up (cq_sample _)) fun _ => cp_pure (e mac)
theorem moves_still {x : Op T} (p : still x) : Moves C' ld lv lv' h h' Rel s x :=
  cp_weak ((At s).still x p) (fun _ _ r => r) fun _ _ _ r => r.2 ▸ r.1
end Rime.Estimates.Repair.Still.Keygen.Couple
