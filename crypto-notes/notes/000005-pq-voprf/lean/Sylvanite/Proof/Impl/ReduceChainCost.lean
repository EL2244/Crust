import Sylvanite.Proof.Impl.ReduceCacheTime
import Sylvanite.Proof.Impl.ReduceGuessCost
import Sylvanite.Proof.Impl.ReduceForgerCost
import Sylvanite.Proof.Impl.ReduceVictimBound
import Sylvanite.Proof.Impl.ReduceOmuBase
import Sylvanite.Proof.Math.Cost.TimedLeak
/-! Linear weights are pulled back through the layers. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce
namespace Sylvanite.Impl.Chain
open Cost Final Final.Model Scheme
open Seeding (WOQ WOR WForgery)
open Sylvanite.Comp hiding pure

/-- `u` per tick, `v` per hash call, `v'` per hashed byte, `κ` per call by opcode and `x` per byte of a call. -/
structure Lin where
  (u v v' x : ℕ)
  κ : ℕ → ℕ

structure Under (τ : ℕ) (w : (timed.E ⊕ Bytes) ⊕ Srv → ℕ) (Λ : Lin) : Prop where
  tick : ∀ n : ℕ, w (.inl (.inl n)) ≤ Λ.u * n
  hash : ∀ b : Bytes, b.length < τ → w (.inl (.inr b)) ≤ Λ.v + Λ.v' * b.length
  call : ∀ q, Forger.Small (.inr q) → w (.inr q) ≤ Λ.κ (srvMsg q).1.val + Λ.x * size (srvMsg q).2

theorem op_val : (2#u8).val = 2 ∧ (3#u8).val = 3 ∧ (4#u8).val = 4 ∧ (5#u8).val = 5 ∧ (6#u8).val = 6 ∧
    (7#u8).val = 7 ∧ (8#u8).val = 8 ∧ (9#u8).val = 9 ∧ (10#u8).val = 10 := by decide

section top
variable {α Lk : Type} {A : timed.Adv Srv (Srv.Ans Lk) α} {out t l} (e : Effort A srvNums srvStrs out t l)

theorem fits {q : Srv} {l : ℕ} (h : (if ∀ i ∈ srvNums q, i < 2 ^ 128 then
      if (srvStrs q).length ≤ 2 ^ 10 ∧ ∀ b ∈ srvStrs q, b.length < 2 ^ 30 then size (srvStrs q) + 1 else l + 1
      else l + 1) ≤ l) :
    (∀ i ∈ srvNums q, i < 2 ^ 128) ∧ (srvStrs q).length ≤ 2 ^ 10 ∧ ∀ b ∈ srvStrs q, b.length < 2 ^ 30 := by
  split_ifs at h with a b
  exacts [⟨a, b⟩, by omega, by omega]

theorem small_of {q : Srv} (h : (∀ i ∈ srvNums q, i < 2 ^ 128) ∧ (srvStrs q).length ≤ 2 ^ 10 ∧
    ∀ b ∈ srvStrs q, b.length < 2 ^ 30) : Forger.Small (.inr q) := by
  obtain ⟨h1, h2, h3⟩ := h
  rcases q with (_ | ⟨j, s⟩) | _ | _ | _ | _ | _ | _ | _ | _ <;>
    simp only [Forger.Small, srvMsg, srvNums, srvStrs, List.forall_mem_cons, length_num, List.length_cons,
      Option.toList, List.map, Option.mem_def, List.length_nil] at * <;> simp_all <;> omega

theorem size_le (q : Srv) : size (srvMsg q).2 ≤ size (srvStrs q) + if q.wSession = 1 then 19 else 17 := by
  rcases q with (_ | ⟨j, s⟩) | _ | _ | _ | _ | _ | _ | _ | _ <;>
    simp [srvMsg, srvStrs, size, Srv.wSession] <;> omega

theorem srv_bound {n} (h : AtServers A n) :
    SrvBound A n.hash n.key n.upkeep n.eval n.value n.check n.session n.close := by
  refine ⟨h.hash, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  exacts [h.key.mono_weight (by simp), h.upkeep.mono_weight (by simp), h.eval.mono_weight (by simp),
    h.value.mono_weight (by simp), h.check.mono_weight (by simp), h.session.mono_weight (by simp),
    h.close.mono_weight (by simp)]

theorem bound_and {Q β} {R : Q → Type} {c : Comp Q R β} {w w' n n' p p'} (h : c.Bound w n p) (h' : c.Bound w' n' p') :
    c.Bound w n fun a => p a ∧ p' a := by
  induction c generalizing n n' with
  | pure a => exact ⟨h, h'⟩
  | query q f ih => exact ⟨h.1, fun r => ih r (h.2 r) (h'.2 r)⟩
  | sample q f ih => exact fun b => ih b (h b) (h' b)

end top

section one
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (n : Cache.Nums) (cs ch cb ce : ℕ → ℕ)

/-- Rates at the bottom: a request weighs `e₀` and a test `c₀`. -/
structure Bottom (w : (timed.E ⊕ Bytes) ⊕ WOQ (C.suite N) → ℕ) (u v v' e₀ c₀ x : ℕ) : Prop where
  tick : ∀ k : ℕ, w (.inl (.inl k)) ≤ u * k
  hash : ∀ b : Bytes, b.length < 2 ^ 31 → w (.inl (.inr b)) ≤ v + v' * b.length
  eval : ∀ i r : Bytes, i.length < 2 ^ 30 → r.length < 2 ^ 30 → w (.inr (.eval i r)) ≤ e₀ + x * size [i, r]
  check : ∀ (i a : Bytes) y, i.length < 2 ^ 30 → a.length < 2 ^ 30 →
    w (.inr (.check i a y)) ≤ c₀ + x * size [i, a]

/-- The weight above cache, and above guess. -/
def aboveCache (w : (timed.E ⊕ Bytes) ⊕ WOQ (C.suite N) → ℕ) (u v v' : ℕ) : (timed.E ⊕ Bytes) ⊕ One → ℕ :=
  Sum.elim (fun q => w (.inl q)) fun q => Cache.toll n u v v' q + Cache.passed w q
def aboveGuess (w : (timed.E ⊕ Bytes) ⊕ WOQ (C.suite N) → ℕ) (u v v' : ℕ) : (timed.E ⊕ Bytes) ⊕ Srv → ℕ :=
  Sum.elim (fun q => w (.inl q)) fun q =>
    Guess.toll cs ch cb ce u v v' q + Guess.passed (aboveCache n w u v v') q

def linOne (E u v v' e₀ c₀ x : ℕ) : Lin where
  u := u
  v := v
  v' := v'
  x := 2 * u + (u + v') * E + (u * (2 * n.b + 2) + v' + x)
  κ op := u * (2 ^ 28 + 12) + Guess.price cs ch cb ce u v v' op 0 +
    (if op = 2 then Guess.price cs ch cb ce u v v' 1 0 else 0) + Guess.price cs ch cb ce u v v' 0 (2 ^ 27) +
    if op = 5 then u * (n.s₁ + n.a + 2 + (n.b + 2) * (2 ^ 24 + 9)) + v * n.h₁ + v' * n.l₁ + e₀
    else if op = 7 then u * (2 * n.a + n.b + 12) + c₀
    else if op = 4 then u * (n.s₁ + n.a + (2 ^ 24 + 9)) + v * n.h₁ + v' * n.l₁ else 0

variable {n cs ch cb ce} {w : (timed.E ⊕ Bytes) ⊕ WOQ (C.suite N) → ℕ} {u v v' e₀ c₀ x E : ℕ}

theorem Bottom.under (h : Bottom w u v v' e₀ c₀ x) (hE : ∀ k, ce k ≤ E) :
    Under (2 ^ 31) (aboveGuess n cs ch cb ce w u v v') (linOne n cs ch cb ce E u v v' e₀ c₀ x) := by
  refine ⟨h.tick, h.hash, fun q s => ?_⟩
  have p : ∀ k z, Guess.price cs ch cb ce u v v' k z ≤ Guess.price cs ch cb ce u v v' k 0 + (u + v') * E * z :=
    fun k z => by
      have := Nat.mul_le_mul_right z (hE k)
      have a := Nat.mul_le_mul_left u this
      have b := Nat.mul_le_mul_left v' this
      simp only [Guess.price, mul_add, add_mul, mul_zero, mul_assoc] at *; omega
  have := p (srvMsg q).1.val (size (srvMsg q).2)
  simp -implicitDefEqProofs only [aboveGuess, linOne, Sum.elim_inr, Guess.toll, Guess.charge]
  generalize Guess.price cs ch cb ce u v v' 0 (2 ^ 27) = p0 at *
  generalize Guess.price cs ch cb ce u v v' 1 0 = p1 at *
  rcases q with (_ | _) | _ | _ | ⟨i, t, r⟩ | _ | ⟨i, t, a, y⟩ | _ | _ | _
  case eval =>
    have k := h.eval t r (s.2.1 _ (by simp [srvMsg])) (s.2.1 _ (by simp [srvMsg]))
    simp -implicitDefEqProofs only [srvMsg, Srv.wKey, Guess.passed, aboveCache, Sum.elim_inr, Cache.toll, Cache.passed, size, List.map,
      List.sum_cons, List.sum_nil, length_num, op_val] at k this ⊢
    norm_num at k this ⊢
    ring_nf at k this ⊢; omega
  case check =>
    have k := h.check t a (readDigest y) (s.2.1 _ (by simp [srvMsg])) (s.2.1 _ (by simp [srvMsg]))
    simp -implicitDefEqProofs only [srvMsg, Srv.wKey, Guess.passed, aboveCache, Sum.elim_inr, Cache.toll, Cache.passed, size, List.map,
      List.sum_cons, List.sum_nil, length_num, op_val] at k this ⊢
    norm_num at k this ⊢
    ring_nf at k this ⊢; omega
  all_goals
    simp -implicitDefEqProofs only [srvMsg, Srv.wKey, Guess.passed, aboveCache, Sum.elim_inr, Cache.toll, Cache.passed,
      op_val] at this ⊢
    norm_num at this ⊢
    ring_nf at this ⊢; omega
end one

section forger
variable (n : Forger.Nums) (d : ℕ)

def linForger (Λ : Lin) : Lin :=
  let ℓ := Λ.u * n.per + Λ.v'
  let ρ := n.weight d Λ.u Λ.v Λ.v'
  { u := Λ.u
    v := Forger.price Λ.u ℓ ρ 1 1 + (Λ.κ 7 + num(digestBytes + 20) * Λ.x)
    v' := Λ.u + 3 * (ℓ + Λ.u) + Λ.x
    x := Λ.u + 1066 * (ℓ + Λ.u) + Λ.x
    κ := fun op => Forger.price Λ.u ℓ ρ op 0 + if op = 3 ∨ op = 4 ∨ op = 5 then Λ.κ op else 0 }

theorem price_le (a ℓ ρ op z) : Forger.price a ℓ ρ op z ≤ Forger.price a ℓ ρ op 0 + (a + 1066 * (ℓ + a)) * z := by
  simp only [Forger.price]
  generalize ℓ + a = L
  generalize (if op = 8 ∨ op = 9 then 307200 else 1024) = c
  unfold Forger.rest
  split <;> (ring_nf; omega)

variable {n d} in
theorem Under.forger {τ w Λ} (h : Under τ w Λ) {wc : ℕ → ℕ}
    (hc : ∀ l < 2 ^ 30, wc l ≤ Λ.κ 7 + Λ.x * (l + num(digestBytes + 20))) :
    Under (2 ^ 30) (Forger.above w Λ.u (Λ.u * n.per + Λ.v') (n.weight d Λ.u Λ.v Λ.v') wc)
      (linForger n d Λ) := by
  refine ⟨h.tick, fun b s => (add_le_add le_rfl (hc _ s)).trans ?_, fun q s => ?_⟩
  · simp only [Forger.above, linForger, Forger.price, Forger.rest]
    norm_num
    ring_nf; omega
  · have a := price_le Λ.u (Λ.u * n.per + Λ.v') (n.weight d Λ.u Λ.v Λ.v') (srvMsg q).1.val (size (srvMsg q).2)
    have b := h.call q s
    simp only [Forger.above, linForger]
    generalize Forger.price _ _ _ _ 0 = p0 at *
    generalize Forger.price _ _ _ _ _ = p1 at *
    rcases q with (_ | _) | _ | _ | _ | _ | _ | _ | _ | _ <;>
      simp only [srvMsg, Forger.passes, op_val] at a b ⊢ <;> norm_num at a b ⊢ <;>
      ring_nf at a b ⊢ <;> omega
end forger

/-- Under every linear weight `Λ` the adversary costs at most `φ Λ`, and its result satisfies `p`. -/
def Shape {α Lk} (τ : ℕ) (A : timed.Adv Srv (Srv.Ans Lk) (Option α)) (φ : Lin → ℕ) (p : α → Prop) : Prop :=
  ∀ w Λ, Under τ w Λ → A.Bound w (φ Λ) fun o => ∃ a, o = some a ∧ p a

def Brief (lo : ℕ) (f : Forgery) : Prop := Cache.ShortOut f.2 ∧ Guess.written f ≤ lo

/-- Only calls weigh. -/
def Lin.calls (κ : ℕ → ℕ) : Lin := ⟨0, 0, 0, 0, κ⟩

theorem Shape.calls {α Lk τ} {A : timed.Adv Srv (Srv.Ans Lk) (Option α)} {φ p} (h : Shape τ A φ p) {v : Srv → ℕ} {κ}
    (hv : ∀ q, Forger.Small (.inr q) → v q ≤ κ (srvMsg q).1.val) : Calls A v (φ (.calls κ)) :=
  (h (Sum.elim (fun _ => 0) v) _ ⟨fun _ => Nat.zero_le _, fun _ _ => Nat.zero_le _,
    fun q s => (hv q s).trans (Nat.le_add_right ..)⟩).cost

theorem Shape.large {α Lk} {A : timed.Adv Srv (Srv.Ans Lk) (Option α)} {φ p} (h : Shape (2 ^ 30) A φ p)
    (z : φ (.calls fun _ => 0) = 0) : A.Cost Forger.large 0 := z ▸ (h _ _ ⟨fun _ => Nat.zero_le _,
  fun b s => by have : Forger.Small (.inl b) := s; simp [Forger.large, this],
  fun q s => by simp [Forger.large, s]⟩).cost

section forged
variable {cx : params_ctx.Ctx} {S : Scheme Bytes (fun _ => Block) ℕ} {L : S.Last} {X : S.ClientSim}
  {E : S.Echo X} {ε : ENNReal} {K : ClientCode cx S L X E ε} {u : U128} {n : Forger.Nums} {d : ℕ}

def linUses : Lin := .calls fun op => if op = 8 ∨ op = 9 then 64 else if op = 2 ∨ op = 5 then 2 else 0

def viaCost (n : Forger.Nums) (d u : ℕ) (φ : Lin → ℕ) (Λ : Lin) : ℕ :=
  let ρ := n.weight d Λ.u Λ.v Λ.v'
  (u + 2) * (ρ 0 + num(2 * digestWords) * Λ.u) + Λ.u * 2 ^ 27 + u * (Λ.u * (2 ^ 26 + 2) + Λ.κ 2) + φ (linForger n d Λ) +
    (ρ 255 + ρ 24 + (1024 * φ linUses + 1) * ρ 25 + (1024 * φ linUses + 3) * (Λ.u * 2 ^ 17))

theorem brief_of {m f} (h : Forger.Output m f) : Brief (2 ^ 17 + (1024 * m + 1) * 2 ^ 18) f := by
  obtain ⟨-, a, b, c⟩ := h
  refine ⟨⟨by omega, fun io x => by have := c io x; omega⟩, ?_⟩
  have : ∀ l : List (Bytes × Bytes), (∀ p ∈ l, p.1.length < 2 ^ 17 ∧ p.2.length < 2 ^ 17) →
      size (l.flatMap fun io => [io.1, io.2]) ≤ l.length * 2 ^ 18 := by
    intro l hl
    induction l with
    | nil => simp [size]
    | cons p l ih =>
      have := hl p (by simp)
      have := ih fun q x => hl q (by simp [x])
      simp only [size, List.flatMap_cons, List.map_append, List.sum_append, List.map, List.sum_cons,
        List.sum_nil, List.length_cons] at *
      omega
  have k := (this _ c).trans (Nat.mul_le_mul_right _ b)
  exact (add_le_add (show f.2.1.length + 1 ≤ 2 ^ 17 from a) k :)

end forged

section bottom
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {T : Setting C N} {cx : params_ctx.Ctx}
  {K : Cache.Core T cx} {n : Cache.Nums} (St : Cache.Steps K n) {id : U8} {S : Scheme Bytes (Bridge.RB Bytes Block) ℕ}
  (Γ : Guess.Ground id S) {cs ch cb ce : ℕ → ℕ} {E i : ℕ} (π : Guess.Priced id (u128 i) cs ch cb ce)
  (hE : ∀ k, ce k ≤ E) {A : timed.Adv Srv (Srv.Ans ℕ) (Option Forgery)} {φ lo} (h : Shape (2 ^ 31) A φ (Brief lo))
  (z : φ (.calls fun op => if op = 6 ∨ 8 ≤ op then 1 else 0) = 0)
  (few : φ (.calls fun op => if op = 2 then 1 else 0) < 2 ^ 128)

def oneCost (n : Cache.Nums) (cs ch cb ce : ℕ → ℕ) (E : ℕ) (φ : Lin → ℕ) (lo u v v' e₀ c₀ x : ℕ) : ℕ :=
  u * (n.s₀ + 2 ^ 25 + num(digestBytes + 11)) + v * n.h₀ + v' * n.l₀ +
    (u * 2 ^ 27 + Guess.price cs ch cb ce u v v' 0 (2 ^ 27) + φ (linOne n cs ch cb ce E u v v' e₀ c₀ x) +
      ((2 * u + Guess.price cs ch cb ce u v v' 0 1) * lo + Guess.price cs ch cb ce u v v' 0 0)) +
    u * (n.a * (lo + 1) + (n.b + 2) * lo)

include h z in
theorem guess_small : Calls A Guess.wBig 0 := z ▸ h.calls fun q s => by
  by_cases g : Guess.Small q
  · simp [Guess.wBig, g]
  · rcases q with (_ | _) | _ | _ | _ | _ | _ | _ | _ | _ <;>
      simp_all [Guess.wBig, Forger.Small, Guess.Small, srvMsg]

include h in
theorem guess_keys : Calls A Srv.wKey (φ (.calls fun op => if op = 2 then 1 else 0)) := h.calls (by
  rintro ((_ | _) | _ | _ | _ | _ | _ | _ | _ | _) - <;> simp [Srv.wKey, srvMsg])

theorem parts_le {lo} {f : Forgery} (h : Brief lo f) :
    (Cache.parts f.2).length ≤ lo ∧ ((Cache.parts f.2).map size).sum ≤ lo := by
  have : ∀ l : List (Bytes × Bytes), l.length ≤ size (l.flatMap fun io => [io.1, io.2]) ∧
      ((l.map fun io => [io.1, io.2]).map size).sum = size (l.flatMap fun io => [io.1, io.2]) := by
    intro l
    induction l with
    | nil => simp [size]
    | cons p l ih => simp only [size, List.flatMap_cons, List.map_append, List.sum_append, List.map,
        List.sum_cons, List.sum_nil, List.length_cons] at *; omega
  have a := this f.2.2
  have b : f.2.1.length + 1 + size _ ≤ lo := h.2
  refine ⟨?_, le_trans (le_of_eq ?_) b⟩
  · simp only [Cache.parts, List.length_cons, List.length_map]
    exact le_trans (by rw [Nat.add_comm]; exact add_le_add (Nat.le_add_left ..) a.1) b
  · exact congrArg₂ (· + ·) (by simp [size]) a.2

theorem Brief.writable {lo f} (h : Brief lo f) : Guess.Writable f :=
  h.1

include Γ π h z few in
theorem guessed_short (k) : ((guessLayer id (u128 i)).run (fun _ => A) k).Bound
    (Sum.elim (fun _ => 0) Cache.long) 0 fun o => ∃ f, o = some f ∧ Cache.ShortOut f := by
  have b := h (fun _ => 0) (.calls fun _ => 0) ⟨fun _ => Nat.zero_le _, fun _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _⟩
  refine (Guess.run_bound Γ π (w := Sum.elim (fun _ => 0) Cache.long) (u := 0) (v := 0) (v' := 0) (t := 0) (l := lo)
    ⟨fun _ => Nat.zero_le _, fun _ _ => Nat.zero_le _⟩ (P := Brief lo)
    ((Cache.bound_of_cost (Comp.Cost.mono_weight ?_ (guess_small h z)) b).mono le_rfl ?_) (guess_keys h) few
    (guess_small h z) k).mono (by simp [Guess.price]) ?_
  · rintro (q | q)
    · exact Nat.zero_le _
    · have e : Guess.toll cs ch cb ce 0 0 0 q = 0 := by
        cases q <;> simp [Guess.toll, Guess.charge, Guess.price, Guess.passed]
      change _ + _ ≤ Guess.wBig q
      rw [e, Nat.zero_add, Guess.wBig]
      split_ifs with g
      · cases q <;> simp_all [Guess.passed, Cache.long, oneCodec, Guess.Small]
      · cases q <;> simp only [Guess.passed, Sum.elim, Cache.long] <;> first | split <;> omega | omega
  · rintro _ ⟨f, rfl, x⟩; exact ⟨f, rfl, x.writable, x.2, x⟩
  · rintro _ ⟨_, rfl, f, x, rfl⟩; exact ⟨_, rfl, x.1⟩

end bottom

section victim
variable {cx : params_ctx.Ctx} {S : Scheme Bytes (fun _ => Block) ℕ} {L : S.Last} {X : S.ClientSim}
  {E : S.Echo X} {ε : ENNReal} {K : ClientCode cx S L X E ε} {n : Victim.Nums}

/-- The weight of the call that victim passes on. -/
def sentCost (Λ : Lin) : Told → ℕ
  | .pw (.srv g) => Λ.κ (srvMsg g).1.val + Λ.x * size (srvMsg g).2
  | .pw (.steal _ t) => Λ.κ 6 + Λ.x * (t.length + 2 ^ 17)
  | .pw (.watch _ t) => Λ.κ 8 + Λ.x * (t.length + 2 ^ 22)
  | .pw (.start _ t) => Λ.κ 9 + Λ.x * (t.length + 2 ^ 22)
  | _ => 0

theorem told_small {q : Told} (h : (∀ i ∈ toldNums q, i < 2 ^ 128) ∧ (toldStrs q).length ≤ 2 ^ 10 ∧
    ∀ b ∈ toldStrs q, b.length < 2 ^ 30) : Victim.Small q ∧ (∀ D, q ≠ .pw (.enrol D)) := by
  rcases q with (g | D | _ | _ | _ | (⟨pk, _ | r⟩ | _) | _ | _) | x
  · exact ⟨small_of h, nofun⟩
  · simp [toldNums] at h
  case set => exact ⟨by_contra fun e => by
    have := h.1; simp [toldNums, if_neg (show ¬ x.length < 65535 from e)] at this, nofun⟩
  all_goals exact ⟨by simp_all [toldNums, toldStrs, Victim.Small], nofun⟩

theorem fits' {p q : Prop} [Decidable p] [Decidable q] {a l : ℕ}
    (h : (if p then if q then a else l + 1 else l + 1) ≤ l) : p ∧ q := by
  split_ifs at h with a b
  exacts [⟨a, b⟩, by omega, by omega]

theorem rt_eq (u v v' x z) : Victim.rt n u v v' x z = Victim.rt n u v v' x 0 + u * n.b * z := by
  simp only [Victim.rt]; ring

theorem toll_end (u v v') : u * num(digestBytes + 15) + Victim.rt n u v v' (n.light, 0, 0) 0 =
    Victim.toll n u v v' (.pw (.enrol (.pure []))) := by
  simp only [Victim.toll, Victim.rest, toldMsg, Victim.Nums.first, size]
  norm_num
  ring

theorem told_big {Lk α} {B : timed.Adv Told (Told.Out Lk) α} {out t l}
    (e : Effort B toldNums toldStrs out t l) : Calls B Victim.big 0 :=
    ((bound_dominate (W := Sum.elim (fun _ => 0) Victim.big) (β := 0) e.writes (Cost.zero B) (by
      rintro (q | q) hq
      · exact Nat.zero_le _
      · simp [Victim.big, (told_small (fits' hq)).1])).cost).mono (by simp)

end victim

end Sylvanite.Impl.Chain
