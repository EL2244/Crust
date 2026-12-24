import Sylvanite.Proof.Impl.ReduceGuessCost
import Sylvanite.Proof.Impl.ReduceGuessPriced
import Sylvanite.Spec.ParSteps
/-! Finer prices of a test and of a corruption in `guessLayer`. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce

namespace Sylvanite.Impl.Guess
open Final Bridge Code Cost Model Scheme
open _root_.Sylvanite.Comp hiding pure

/-- Steps, steps per byte, hash calls, hashed bytes and hashed bytes per byte of a test. -/
structure Quick where
  (s e h b e' : ℕ)

def quickU : Quick := ⟨num(stepsQuick + 30000), 410, 2, num(bytesQuick + 512), 8⟩
def quickT : Quick := ⟨num(stepsQuickT + 40000), 540, 67, num(bytesQuick + bytesTags + 69 * 128), 138⟩

structure Sharp (id : U8) (col : U128) (n : Quick) : Prop where
  test : ∀ O st m w, Wf 0 st → Brief (ofMsg m) → let r := (guessProgram id col).code (.Ready st) 7#u8 m w O
    r.val.isSome → r.steps ≤ n.s + n.e * size (ofMsg m) ∧ r.asked.length ≤ n.h ∧
      (r.asked.map List.length).sum ≤ n.b + n.e' * size (ofMsg m)
  tested : ∀ O st m w p x, Wf 0 st → Brief (ofMsg m) →
    (guessProgram id col).step O (.Ready st) 7#u8 m w = .ok (p, .Return x) → size (ofMsg x) ≤ 20
  corrupt : ∀ O st m w, Wf 0 st → Five 16 m → let r := (guessProgram id col).code (.Ready st) 3#u8 m w O
    r.val.isSome → r.steps ≤ 2 ^ 21 ∧ r.asked.length ≤ 0
  given : ∀ O st m w p x, Wf 0 st → Five 16 m →
    (guessProgram id col).step O (.Ready st) 3#u8 m w = .ok (p, .Return x) → size (ofMsg x) ≤ 2 ^ 22 + 4

/-- What the layer adds to a call. -/
def tollQ (cs ch cb ce : ℕ → ℕ) (n : Quick) (u v v' : ℕ) (q : Srv) : ℕ :=
  match q with
  | .check .. => u * (2 * size (srvMsg q).2 + 2 ^ 25 + 40 + n.s + n.e * size (srvMsg q).2) + v * n.h +
      v' * (n.b + n.e' * size (srvMsg q).2) + price cs ch cb ce u v v' 0 (2 ^ 24 + 9)
  | .corrupt _ => u * 2 ^ 23
  | _ => toll cs ch cb ce u v v' q

variable {id : U8} {col : U128} {S : Scheme Bytes (RB Bytes Block) ℕ} (Γ : Ground id S)
  {cs ch cb ce : ℕ → ℕ} (π : Priced id col cs ch cb ce) {n : Quick} (σ : Sharp id col n)
  {w : (timed.E ⊕ Bytes) ⊕ One → ℕ} {u v v' : ℕ} (ρ : Rates w u v v')

include π ρ in
theorem step_fine {st op m} (hm : Brief m) (hp : Wf 0 st) {post : (Bytes → Block) → guess.GuessPhase × act.Act → Prop}
    (hs : ∀ O m' w, ofMsg m' = m → wordsV w.val = [] →
      WP.spec (@guess.step (Hasher.oracle O) id col (.Ready st) op m' w) (post O)) {a h b z}
    (hc : ∀ O m' w, ofMsg m' = m → let r := (guessProgram id col).code (.Ready st) op m' w O
      r.val.isSome → r.steps ≤ a ∧ r.asked.length ≤ h ∧ (r.asked.map List.length).sum ≤ b)
    (hr : ∀ O m' w p x, ofMsg m' = m → (guessProgram id col).step O (.Ready st) op m' w = .ok (p, .Return x) →
      size (ofMsg x) ≤ z) {k X Q}
    (nx : ∀ O o, post O o → (∀ x, o.2 = .Return x → size (ofMsg x) ≤ z) →
      ((env id col).next (guessProgram id col) k o).Bound w X Q) :
    (go id col (k + 1) (.Ready st) false (op, m) []).Bound w (u * size m + (u * a + v * h + v' * b) + X) Q := by
  obtain ⟨m', w', e1, e2, e3, l, f, sp⟩ := fine π (p := .Ready st) (ws := []) hm (by simp) hp hs
  rw [go, Env.go_succ _ _ e1 e3]
  refine (tick_bound ρ _).bind (fun _ _ => ?_) (Nat.add_assoc ..).ge
  refine (Cost.run_bound _ _ ρ.tick (fun _ => le_rfl) f (W := u * a + v * h + v' * b)
    (Q := fun r => ∃ O o, r = some o ∧ post O o ∧ ∀ x, o.2 = .Return x → size (ofMsg x) ≤ z)
    (fun O => ?_) fun O => ?_).bind ?_ le_rfl
  · obtain ⟨-, -, -, d⟩ := π.cost O (.Ready st) op m' w' hp l (e2 ▸ hm) (f.total O)
    obtain ⟨a, b, c⟩ := hc O m' w' e2 (f.total O)
    have : ∀ l : List Bytes, (l.map fun b => v + v' * b.length).sum =
        v * l.length + v' * (l.map List.length).sum := fun l => by
      induction l <;> simp_all; ring
    refine (Nat.add_le_add_left (List.sum_le_sum fun x hx => ρ.hash x (d x hx)) _).trans ?_
    rw [this, Nat.add_assoc]; gcongr
  · obtain ⟨⟨p', a⟩, e, h⟩ := sp O
    exact ⟨O, _, code_val e, h, by rintro x ⟨⟩; exact hr O m' w' p' x e2 e⟩
  · rintro _ ⟨O, o, rfl, h, h'⟩; exact nx O o h h'

include Γ π σ ρ in
theorem served_sharp (q : Srv) (hq : Small q) {m p} (h : Sound (q.wKey + m) p) :
    (go id col Env.fuel p false (srvMsg q) []).Bound w (tollQ cs ch cb ce n u v v' q + passed w q)
      fun o => ∃ p' r, o = some (p', r) ∧ Sound m p' := by
  have old := (served_bound Γ π ρ q hq h).mono (charge_eq q).le fun _ h => h
  obtain ⟨st, rfl, wf⟩ := h
  obtain ⟨k, en⟩ := fuel2
  have w0 := wf.mono (Nat.zero_le _)
  cases q
  case check j t x y =>
    have wm : Wf m st := by simpa [Srv.wKey] using wf
    rw [en]
    refine (step_fine π ρ hq.short w0 (fun O m' ws e _ => @keyed_spec O (Hashing.oracle O) id S (Γ.own O)
      (Γ.total O) col st (.check j t x y) j rfl hq.1 m' e ws) (fun O m' ws e => e ▸ σ.test O st m' ws w0 (e ▸ hq.short))
      (fun O m' ws p x e => σ.tested O st m' ws p x w0 (e ▸ hq.short))
      (X := u * (size (srvMsg (.check j t x y)).2 + 2 ^ 25 + 40) + price cs ch cb ce u v v' 0 (2 ^ 24 + 9) +
        w (.inr (.check t x y))) ?_).mono (by simp only [tollQ, passed, Nat.mul_add, Nat.two_mul]; omega) fun _ h => h
    rintro O ⟨p, a⟩ (⟨c, rfl, z, rfl, hz⟩ | ⟨-, rfl, z, rfl, -⟩) r
    · have e1 : oneBelow.dec (ofMsg z) = some (.check t x y) := by rw [hz]; rfl
      have e3 : size (ofMsg z) ≤ size (srvMsg (.check j t x y)).2 := by rw [hz]; simp [size, srvMsg]
      refine (tick_bound ρ _).bind
        (m := w (.inr (.check t x y)) + (u * (2 ^ 25 + 18) + price cs ch cb ce u v v' 0 (2 ^ 24 + 9)))
        (fun _ _ => ?_) (by have := Nat.mul_le_mul_left u e3; simp only [Nat.mul_add]; omega)
      simp only [layerEnv, e1, Option.elim, Env.andThen]
      refine ⟨Nat.le_add_right .., fun o => ?_⟩
      have z : size (Cost.clip (oneBelow.enc (.check t x y) o)) ≤ 2 ^ 24 + 9 := by
        simp [oneBelow, One.srv, Reply.enc, Reply.of, Cost.clip, size]
      refine (echo_bound π ρ _ (.inl rfl) w0 (brief_clip (m := oneBelow.enc (.check t x y) o) (Nat.le_succ 4)) k).mono ?_
        fun _ h => ⟨_, _, h, st, rfl, wm⟩
      have := price_mono (cs := cs) (ch := ch) (cb := cb) (ce := ce) (u := u) (v := v) (v' := v') (k := 0) z
      have := Nat.mul_le_mul_left u
        (show 2 * size (Cost.clip (oneBelow.enc (.check t x y) o)) ≤ 2 ^ 25 + 18 by omega)
      omega
    · exact return_bound ρ (by have := Nat.mul_le_mul_left u (r z rfl); simp only [Nat.mul_add]; omega)
        ⟨_, _, rfl, st, rfl, wm⟩
  case corrupt j =>
    have wm : Wf m st := by simpa [Srv.wKey] using wf
    have f : ∀ {m'}, ofMsg m' = (srvMsg (.corrupt j)).2 → Five 16 m' := fun {m'} e =>
      ⟨by simpa [ofMsg, srvMsg] using (congrArg List.length e).le.trans (by simp [srvMsg] : _ ≤ 5), fun b hb => by
        have : bytesV b.val ∈ ofMsg m' := List.mem_map_of_mem hb
        rw [e] at this
        have := congrArg List.length (List.mem_singleton.1 this)
        rw [length_num] at this
        simpa [bytesV] using this.le⟩
    rw [en]
    refine (step_fine π ρ hq.short w0 (fun O m' ws e _ => @keyed_spec O (Hashing.oracle O) id S (Γ.own O)
      (Γ.total O) col st (.corrupt j) j rfl hq m' e ws) (a := 2 ^ 21) (h := 0) (b := 0)
      (fun O m' ws e r => by
        have := σ.corrupt O st m' ws w0 (f e) r
        exact ⟨this.1, this.2, by erw [List.length_eq_zero_iff.1 (Nat.le_zero.1 this.2)]; rfl⟩)
      (fun O m' ws p x e => σ.given O st m' ws p x w0 (f e)) (X := u * (2 ^ 22 + 4)) ?_).mono
      (by simp only [tollQ, passed, srvMsg, size, List.map, List.sum_cons, List.sum_nil, length_num]; omega)
      fun _ h => h
    rintro O ⟨p, a⟩ (⟨c, -⟩ | ⟨-, rfl, z, rfl, -⟩) r
    · exact c.elim
    · exact return_bound ρ (Nat.mul_le_mul_left u (r z rfl)) ⟨_, _, rfl, st, rfl, wm⟩
  all_goals exact old

include Γ π σ ρ in
/-- **Cost**, with the finer prices. -/
theorem run_sharp {A : timed.Adv Srv (Srv.Ans ℕ) (Option Forgery)} {keys t l : ℕ} {P : Forgery → Prop}
    (hA : A.Bound (Sum.elim (fun q => w (.inl q)) fun q => tollQ cs ch cb ce n u v v' q + passed w q) t
      fun o => ∃ f, o = some f ∧ Writable f ∧ written f ≤ l ∧ P f)
    (hk : Calls A Srv.wKey keys) (few : keys < 2 ^ 128) (small : Calls A wBig 0) (k) :
    ((guessLayer id col).run (fun _ => A) k).Bound w
      (u * 2 ^ 27 + price cs ch cb ce u v v' 0 (2 ^ 27) + t +
        ((2 * u + price cs ch cb ce u v v' 0 1) * l + price cs ch cb ce u v v' 0 0))
      fun o => ∃ b, o = some b ∧ ∃ f, P f ∧ b = f.2 :=
  guess_bound_of π ρ (fun _ => le_rfl) (fun q s _ _ h => served_sharp Γ π σ ρ q s h) hk few small hA k

section
open Leak Leak.Bound

abbrev Rd (O id col st op msg P c) := @B Wt.steps _ (@guess.ready (Hasher.oracle O) id col st op msg)
  (@Of.sylvanite_reduce.guess.ready.tr (Hasher.oracle O) oracleTr id col st op msg) P c

theorem four {k} {x : RMsg} (h : x.val.length = 4 ∧ All (fun v => v.val.length ≤ k) x.val) :
    size (ofMsg x) ≤ 4 * (k + 1) := by
  have := List.sum_le_card_nsmul ((ofMsg x).map (·.length + 1)) (k + 1) (by
    simp only [ofMsg, List.map_map, List.mem_map]
    rintro _ ⟨v, hv, rfl⟩; have := h.2 v hv; simp only [Function.comp, bytesV, List.length_map] at this ⊢; omega)
  rwa [List.length_map, smul_eq_mul, show (ofMsg x).length = x.val.length from List.length_map _, h.1] at this

theorem ready_within {O st op m w P c} (ho : ¬ op > 10#u8) (h : Rd O id col st op m P c)
    (hv : ((guessProgram id col).code (.Ready st) op m w O).val.isSome) :
    let r := (guessProgram id col).code (.Ready st) op m w O
    r.steps ≤ c.s + 8 ∧ r.asked.length ≤ c.h ∧ (r.asked.map List.length).sum ≤ c.b := by
  obtain ⟨a, e⟩ : ∃ a, @guess.step (Hasher.oracle O) id col (.Ready st) op m w = .ok a := by
    simp only [code, Run.of, Option.ofResult] at hv
    split at hv
    exacts [⟨_, Result.match.isOk.1 ‹_›⟩, by cases hv]
  letI := Wt.steps
  unfold guess.step at e
  dsimp only at e
  rw [if_neg ho] at e
  simp only [code, Run.of, Of.sylvanite_reduce.guess.step.tr, if_neg ho]
  have b := ((B.arm 1 (B.arm 1 h.call)).within e).2
  refine ⟨b.steps.trans ?_, b.calls.trans ?_, b.bytes.trans ?_⟩ <;> simp [Bound.Cost.add, Bound.one] <;> omega

theorem sharp_of {s e b e' s' b'}
    (caps : ∀ O st msg k, Wf 0 st → 7 ≤ k → k ≤ 16 → Five (2 ^ k) msg →
      Rd O id col st 7#u8 msg (fun _ => True) ⟨s + e * 2 ^ k, 0 + 262144, n.h, b + e' * 2 ^ k⟩)
    (long : ∀ O st msg l, Wf 0 st → Five l msg →
      Rd O id col st 7#u8 msg (fun _ => True) ⟨s' + 203 * l, l + 262144, n.h, b' + 2 * l⟩)
    (reply : ∀ O st msg p x, Wf 0 st → Five (2 ^ 30) msg →
      @guess.ready (Hasher.oracle O) id col st 7#u8 msg = .ok (p, .Return x) →
      x.val.length = 4 ∧ All (fun v => v.val.length ≤ 4) x.val)
    (give : ∀ O st msg, Wf 0 st → Five 16 msg → Rd O id col st 3#u8 msg (fun o => ∀ x, o.2 = .Return x →
      x.val.length = 4 ∧ All (fun v => v.val.length ≤ 1048576) x.val) ⟨1052000, 1048576, 0, 0⟩)
    (num : s + 8 + e * 128 ≤ n.s ∧ 2 * e ≤ n.e ∧ b + e' * 128 ≤ n.b ∧ 2 * e' ≤ n.e' ∧
      s' + 8 + 203 * 2 ^ 16 ≤ n.s + n.e * 2 ^ 16 ∧ 203 ≤ n.e ∧ b' + 2 * 2 ^ 16 ≤ n.b + n.e' * 2 ^ 16 ∧ 2 ≤ n.e') :
    Sharp id col n where
  test O st m w wf hm hv := by
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := num
    have f : Five (size (ofMsg m)) m := ⟨hm.five.1, hm.five.2.mono fun _ a => a.trans (min_le_left ..)⟩
    generalize size (ofMsg m) = z at *
    by_cases c : 2 ^ 16 ≤ z
    · obtain ⟨a1, a2, a3⟩ := ready_within (by decide) (long O st m z wf f) hv
      obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le c
      have := Nat.mul_le_mul_right y n6
      have := Nat.mul_le_mul_right y n8
      exact ⟨a1.trans (by simp only [Nat.mul_add] at *; omega), a2, a3.trans (by simp only [Nat.mul_add] at *; omega)⟩
    · obtain ⟨k, k1, k2, k3, k4⟩ : ∃ k, 7 ≤ k ∧ k ≤ 16 ∧ z ≤ 2 ^ k ∧ 2 ^ k ≤ 128 + 2 * z := by
        by_contra h
        simp only [not_exists, not_and, not_le] at h
        have := h 7; have := h 8; have := h 9; have := h 10; have := h 11; have := h 12; have := h 13
        have := h 14; have := h 15; have := h 16
        omega
      obtain ⟨a1, a2, a3⟩ := ready_within (by decide)
        (caps O st m k wf k1 k2 ⟨f.1, f.2.mono fun _ a => a.trans k3⟩) hv
      have x1 := Nat.mul_le_mul_left e k4
      have x2 := Nat.mul_le_mul_left e' k4
      have y1 := Nat.mul_le_mul_right z n2
      have y2 := Nat.mul_le_mul_right z n4
      exact ⟨a1.trans (by dsimp only; nlinarith), a2, a3.trans (by dsimp only; nlinarith)⟩
  tested O st m w p x wf hm e := by
    replace e : @guess.step (Hasher.oracle O) id col (.Ready st) 7#u8 m w = .ok (p, .Return x) := e
    unfold guess.step at e
    dsimp only at e
    rw [if_neg (by decide)] at e
    exact four (reply O st m p x wf ⟨hm.five.1, hm.five.2.mono fun _ a => a.trans (min_le_right ..)⟩ e)
  corrupt O st m w wf f hv := by
    obtain ⟨a1, a2, -⟩ := ready_within (by decide) (give O st m wf f) hv
    exact ⟨a1.trans (by norm_num), a2⟩
  given O st m w p x wf f e := by
    replace e : @guess.step (Hasher.oracle O) id col (.Ready st) 3#u8 m w = .ok (p, .Return x) := e
    unfold guess.step at e
    dsimp only at e
    rw [if_neg (by decide)] at e
    exact (four ((give O st m wf f _ e).1 x rfl)).trans (by norm_num)
end

end Sylvanite.Impl.Guess
