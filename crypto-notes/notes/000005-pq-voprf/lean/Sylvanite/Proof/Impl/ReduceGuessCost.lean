import Sylvanite.Proof.Impl.ReduceGuessSim
/-! What the layer `guessLayer` costs, on every path. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce

namespace Sylvanite.Impl.Guess
open Final Bridge Code Cost Model Scheme
open _root_.Sylvanite.Comp hiding pure

variable {id : U8} {col : U128} {S : Scheme Bytes (RB Bytes Block) ℕ} (Γ : Ground id S)
  {cs ch cb ce : ℕ → ℕ} (π : Priced id col cs ch cb ce)

/-- A weight below the layer: `u` per step, `v` per hash call and `v'` per hashed byte. -/
structure Rates (w : (timed.E ⊕ Bytes) ⊕ One → ℕ) (u v v' : ℕ) : Prop where
  tick : ∀ n : ℕ, w (.inl (.inl n)) ≤ u * n
  hash : ∀ b : Bytes, b.length < 2 ^ 31 → w (.inl (.inr b)) ≤ v + v' * b.length

/-- The weight of a step of kind `k` on a message of size `n`. -/
def price (cs ch cb ce : ℕ → ℕ) (u v v' k n : ℕ) : ℕ :=
  u * (cs k + ce k * n) + v * ch k + v' * (cb k + ce k * n)

variable {w : (timed.E ⊕ Bytes) ⊕ One → ℕ} {u v v' : ℕ} (ρ : Rates w u v v')

noncomputable abbrev env (id : U8) (col : U128) := layerEnv (guessProgram id col) oneBelow

theorem price_mono {k n n'} (h : n ≤ n') : price cs ch cb ce u v v' k n ≤ price cs ch cb ce u v v' k n' := by
  unfold price; gcongr

include ρ in
theorem tick_bound (n) : ((env id col).tick n).Bound w (u * n) fun _ => True :=
  ⟨ρ.tick n, fun _ => trivial⟩

include π ρ in
theorem step_bound {p op m ws} (hm : Brief m) (hw : ws.length ≤ num(digestWords)) (hp : WfP 0 p)
    {post : (Bytes → Block) → guess.GuessPhase × act.Act → Prop}
    (hs : ∀ O m' w, ofMsg m' = m → wordsV w.val = ws →
      WP.spec (@guess.step (Hasher.oracle O) id col p op m' w) (post O)) {n X Q}
    (k : ∀ O o, post O o → (∀ x, o.2 = .Return x → size (ofMsg x) ≤ 2 ^ 27 + size m) →
      ((env id col).next (guessProgram id col) n o).Bound w X Q) :
    (go id col (n + 1) p false (op, m) ws).Bound w
      (u * (size m + ws.length) + price cs ch cb ce u v v' (kind p op) (size m) + X) Q := by
  obtain ⟨m', w', e1, e2, e3, l, f, st⟩ := fine π hm hw hp hs
  rw [go, Env.go_succ _ _ e1 e3]
  refine (tick_bound ρ _).bind (fun _ _ => ?_) (Nat.add_assoc ..).ge
  refine (run_bound _ _ ρ.tick (fun _ => le_rfl) f (W := price cs ch cb ce u v v' (kind p op) (size m))
    (Q := fun r => ∃ O o, r = some o ∧ post O o ∧ ∀ x, o.2 = .Return x → size (ofMsg x) ≤ 2 ^ 27 + size m)
    (fun O => ?_) fun O => ?_).bind ?_ le_rfl
  · obtain ⟨a, b, c, d⟩ := π.cost O p op m' w' hp l (e2 ▸ hm) (f.total O)
    rw [e2] at a c
    have : ∀ l : List Bytes, (l.map fun b => v + v' * b.length).sum =
        v * l.length + v' * (l.map List.length).sum := fun l => by
      induction l <;> simp_all; ring
    refine (Nat.add_le_add_left (List.sum_le_sum fun x hx => ρ.hash x (d x hx)) _).trans ?_
    rw [this, price, Nat.add_assoc]; gcongr
  · obtain ⟨⟨p', a⟩, e, h⟩ := st O
    exact ⟨O, _, code_val e, h, by rintro x ⟨⟩; exact e2 ▸ π.reply O p op m' w' p' x hp (e2 ▸ hm) e⟩
  · rintro _ ⟨O, o, rfl, h, h'⟩; exact k O o h h'

include ρ in
theorem return_bound {n p x X} {Q : Option (guess.GuessPhase × List Bytes) → Prop}
    (h : u * size (ofMsg x) ≤ X) (hQ : Q (some (p, ofMsg x))) :
    ((env id col).next (guessProgram id col) n (p, .Return x)).Bound w X Q :=
  ((tick_bound ρ _).map _ fun _ _ => hQ).mono h fun _ h => h

include π ρ in
theorem echo_bound {st op} (p : guess.GuessPhase) (hp : p = .Passing st ∨ p = .Ready st ∧ op > 10#u8)
    (h : Wf 0 st) {m} (hm : Brief m) (n) : (go id col (n + 1) p false (op, m) []).Bound w
      (u * (2 * size m) + price cs ch cb ce u v v' 0 (size m)) (· = some (.Ready st, m)) := by
  have e : kind p op = 0 := by
    rcases hp with rfl | ⟨rfl, c⟩
    exacts [rfl, if_pos c]
  refine (step_bound π ρ (p := p) (op := op) (ws := []) hm (by simp)
    (by rcases hp with rfl | ⟨rfl, -⟩ <;> exact h)
    (post := fun _ o => ∃ x, ofMsg x = m ∧ o = (.Ready st, .Return x))
    (fun O m' w e _ => WP.spec_mono (echo_spec p hp m' w) fun _ h => ⟨m', e, h⟩) (X := u * size m)
    ?_).mono (by rw [e]; simp; ring_nf; omega) fun _ h => h
  rintro _ _ ⟨x, rfl, rfl⟩ -
  exact return_bound ρ le_rfl rfl

/-- The weight of the call that is passed down. -/
def passed (w : (timed.E ⊕ Bytes) ⊕ One → ℕ) : Srv → ℕ
  | .upkeep _ => w (.inr .upkeep)
  | .eval _ t r => w (.inr (.eval t r))
  | .check _ t x y => w (.inr (.check t x y))
  | _ => 0

/-- The weight of serving a call. -/
def charge (cs ch cb ce : ℕ → ℕ) (w : (timed.E ⊕ Bytes) ⊕ One → ℕ) (u v v' : ℕ) (q : Srv) : ℕ :=
  u * (2 * size (srvMsg q).2 + 2 ^ 28 + 12) +
    price cs ch cb ce u v v' (srvMsg q).1.val (size (srvMsg q).2) +
    (q.wKey * price cs ch cb ce u v v' 1 0 + price cs ch cb ce u v v' 0 (2 ^ 27) + passed w q)

def Sound (m : ℕ) (p : guess.GuessPhase) : Prop := ∃ st, p = .Ready st ∧ Wf m st

include Γ π ρ in
theorem served_bound (q : Srv) (hq : Small q) {m p} (h : Sound (q.wKey + m) p) :
    (go id col Env.fuel p false (srvMsg q) []).Bound w (charge cs ch cb ce w u v v' q)
      fun o => ∃ p' r, o = some (p', r) ∧ Sound m p' := by
  obtain ⟨st, rfl, wf⟩ := h
  obtain ⟨n, en⟩ := fuel2
  have w0 := wf.mono (Nat.zero_le _)
  have ek : kind (.Ready st) (srvMsg q).1 = (srvMsg q).1.val := by
    rcases q with (_ | _) | _ | _ | _ | _ | _ | _ | _ | _ <;> rfl
  have fit : ∀ X, u * (size (srvMsg q).2 + ([] : List Word).length) +
      price cs ch cb ce u v v' (kind (.Ready st) (srvMsg q).1) (size (srvMsg q).2) +
      (u * (size (srvMsg q).2 + 2 ^ 28 + 12) + X) =
      u * (2 * size (srvMsg q).2 + 2 ^ 28 + 12) +
        price cs ch cb ce u v v' (srvMsg q).1.val (size (srvMsg q).2) + X := fun X => by
    rw [ek, List.length_nil]; ring
  have ret : ∀ {x X}, x ≤ 2 ^ 27 + size (srvMsg q).2 → u * x ≤ u * (size (srvMsg q).2 + 2 ^ 28 + 12) + X :=
    fun h => le_add_right (Nat.mul_le_mul_left _ (by omega))
  rw [en, charge, ← fit]
  have keyed : ∀ j, Keyed q = some j → j < 2 ^ 128 → q.wKey = 0 → _ := fun j kq hj k0 =>
    step_bound π ρ (p := .Ready st) (ws := []) (n := n + 1) hq.short (by simp) w0
      (fun O m' w e _ => @keyed_spec O (Hashing.oracle O) id S (Γ.own O) (Γ.total O) col st q j kq hj m' e w)
      (Q := fun o => ∃ p' r, o = some (p', r) ∧ Sound m p')
      (X := u * (size (srvMsg q).2 + 2 ^ 28 + 12) + (q.wKey * price cs ch cb ce u v v' 1 0 +
        price cs ch cb ce u v v' 0 (2 ^ 27) + passed w q)) (by
    have wm : Wf m st := by simpa [k0] using wf
    rintro O ⟨p, a⟩ (⟨c, rfl, x, rfl, hx⟩ | ⟨-, rfl, x, rfl, -⟩) r
    · obtain ⟨g, e1, e2, e3⟩ : ∃ g : One, oneBelow.dec (ofMsg x) = some g ∧ w (.inr g) = passed w q ∧
          size (ofMsg x) ≤ size (srvMsg q).2 := by
        rw [hx]
        cases q <;> cases kq
        · exact c.elim
        all_goals exact ⟨_, rfl, rfl, by simp [size, srvMsg]⟩
      refine (tick_bound ρ _).bind (m := passed w q + (u * 2 ^ 28 + price cs ch cb ce u v v' 0 (2 ^ 27)))
        (fun _ _ => ?_) (by have := Nat.mul_le_mul_left u e3; simp only [Nat.mul_add]; omega)
      simp only [layerEnv, e1, Option.elim, Env.andThen]
      refine ⟨e2.le.trans (Nat.le_add_right ..), fun y => ?_⟩
      have z : size (Cost.clip (oneBelow.enc g y)) ≤ 2 ^ 27 := size_clip (by cases g <;> exact Nat.le_succ 4)
      refine (echo_bound π ρ _ (.inl rfl) w0 (brief_clip (by cases g <;> exact Nat.le_succ 4)) n).mono ?_ fun _ h => ⟨_, _, h, st, rfl, wm⟩
      have := price_mono (cs := cs) (ch := ch) (cb := cb) (ce := ce) (u := u) (v := v) (v' := v') (k := 0) z
      have := Nat.mul_le_mul_left u (show 2 * size (Cost.clip (oneBelow.enc g y)) ≤ 2 ^ 28 by omega)
      erw [e2]; omega
    · exact return_bound ρ (ret (r x rfl)) ⟨_, _, rfl, st, rfl, wm⟩)
  cases q with
  | corrupt j | upkeep j => exact keyed j rfl hq rfl
  | eval j | check j => exact keyed j rfl hq.1 rfl
  | key src =>
    have room := wf.room
    refine step_bound π ρ (p := .Ready st) (ws := []) hq.short (by simp) w0
      (fun O m' ws e _ => @key_spec O (Hashing.oracle O) id S (Γ.own O) col st m wf src hq m' e ws) ?_
    simp only [Srv.wKey] at room
    rintro O ⟨p, a⟩ (⟨x, i, rfl, -, hi, rfl, -⟩ | ⟨tr, ok, ⟨-, x, i, rfl, -, hi, rfl⟩ | ⟨-, rfl, rfl⟩, -⟩) r
    · exact return_bound ρ (ret (r x rfl)) ⟨_, _, rfl, _, rfl, { wf with room := by dsimp only; omega }⟩
    · exact return_bound ρ (ret (r x rfl))
        ⟨_, _, rfl, _, rfl, wf.keys, ok, by dsimp only at hi ⊢; omega, wf.chal, wf.vals⟩
    · have w1 : Wf (1 + m) { st with labels := tr } := ⟨wf.keys, ok, wf.room, wf.chal, wf.vals⟩
      refine (words_bound _ _ ρ.tick num(digestWords)).bind
        (m := u * num(digestWords) + price cs ch cb ce u v v' 1 0 + u * 2 ^ 27) (fun ws hw => ?_)
        (by simp only [Nat.mul_add, Srv.wKey]; omega)
      obtain ⟨d, rfl⟩ : ∃ d : Digest, List.ofFn d = ws := by
        have hw : num(digestWords) = ws.length := hw.symm
        exact ⟨fun i => ws.get (i.cast hw), (List.ofFn_congr hw _).trans (by simp)⟩
      refine (step_bound π ρ (p := .Seeding _) (op := 0#u8) (m := []) ⟨by simp, by simp⟩ (by simp)
        (w1.mono (Nat.zero_le _)) (fun O m' ws _ e => @seeding_spec O (Hashing.oracle O) id S (Γ.own O)
          (Γ.total O) col _ m (Γ.keeps O) w1 0#u8 m' ws (by simpa [wordsV] using congrArg List.length e) d e.symm
          (Γ.seed ▸ mem_uniformDigest.2 ⟨d, rfl⟩) (Γ.upkeep O _) (π.lens O _)) (X := u * 2 ^ 27) ?_).mono
        (by simp [size, kind]) fun _ h => h
      rintro O ⟨p, a⟩ ⟨st', x, o, rfl, w', rfl, -⟩ r
      exact return_bound ρ (Nat.mul_le_mul_left _ (r x rfl)) ⟨_, _, rfl, st', rfl, w'⟩
  | _ => exact hq.elim

include π ρ in
theorem finish_bound {st} (wf : Wf 0 st) (ms : List Msg) (h : ∀ m ∈ ms, m.1 > 10#u8 ∧ Brief m.2) :
    ((guessLayer id col).finish ms (2 ^ 128) (.Ready st)).Bound w
      ((ms.map fun m => u * (2 * size m.2) + price cs ch cb ce u v v' 0 (size m.2)).sum +
        price cs ch cb ce u v v' 0 0) (· = some (ms.map Prod.snd)) := by
  obtain ⟨n, en⟩ := fuel2
  induction ms with
  | nil =>
    rw [show 2 ^ 128 = (2 ^ 128 - 1) + 1 by norm_num, Layer.finish, Env.andThen, en]
    refine (echo_bound π ρ _ (.inr ⟨rfl, by decide⟩) wf ⟨by simp, by simp⟩ _).bind (m := 0) ?_
      (by simp [size])
    rintro _ rfl; rfl
  | cons m ms ih =>
    rw [Layer.finish, Env.andThen, en]
    refine (echo_bound π ρ _ (.inr ⟨rfl, (h m (by simp)).1⟩) wf (h m (by simp)).2 _).bind ?_
      (by rw [List.map_cons, List.sum_cons, Nat.add_assoc _ (List.sum _)])
    rintro _ rfl
    exact (ih fun x hx => h x (by simp [hx])).map _ (by rintro _ rfl; rfl)

/-- The size of a forgery as it is written. -/
def written (f : Forgery) : ℕ := size (f.2.1 :: f.2.2.flatMap fun io => [io.1, io.2])

theorem out_sum (f : Forgery) : (((guessLayer id col).out f).map fun m =>
    u * (2 * size m.2) + price cs ch cb ce u v v' 0 (size m.2)).sum ≤
      (2 * u + price cs ch cb ce u v v' 0 1) * written f := by
  have one : ∀ n, 1 ≤ n → u * (2 * n) + price cs ch cb ce u v v' 0 n ≤
      (2 * u + price cs ch cb ce u v v' 0 1) * n := fun n h => by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
    simp only [price]; nlinarith [Nat.zero_le (u * cs 0 * n), Nat.zero_le (v * ch 0 * n), Nat.zero_le (v' * cb 0 * n)]
  obtain ⟨i, t, l⟩ := f
  simp only [written, List.map_cons, List.sum_cons, List.map_map]
  rw [show size (t :: l.flatMap fun io => [io.1, io.2]) = size [t] + size (l.flatMap fun io => [io.1, io.2]) by
    simp [size], Nat.mul_add]
  refine Nat.add_le_add (one _ (by simp [size])) ?_
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [show size ((a :: l).flatMap fun io => [io.1, io.2]) =
      size [a.1, a.2] + size (l.flatMap fun io => [io.1, io.2]) by simp [size]; omega, Nat.mul_add]
    exact Nat.add_le_add (one _ (by simp [size]; omega)) ih

include π ρ in
/-- From the weight of serving each call. -/
theorem guess_bound_of {A : timed.Adv Srv (Srv.Ans ℕ) (Option Forgery)} {keys n l : ℕ} {P : Forgery → Prop}
    {w₀ : (timed.E ⊕ Bytes) ⊕ Srv → ℕ} (h₁ : ∀ q, w (.inl q) ≤ w₀ (.inl q))
    (h₂ : ∀ q, Small q → ∀ {m p}, Sound (q.wKey + m) p → (go id col Env.fuel p false (srvMsg q) []).Bound w
      (w₀ (.inr q)) fun o => ∃ p' r, o = some (p', r) ∧ Sound m p')
    (hk : Calls A Srv.wKey keys) (few : keys < 2 ^ 128) (small : Calls A wBig 0)
    (hA : A.Bound w₀ n fun o => ∃ f, o = some f ∧ Writable f ∧ written f ≤ l ∧ P f) (k) :
    ((guessLayer id col).run (fun _ => A) k).Bound w
      (u * 2 ^ 27 + price cs ch cb ce u v v' 0 (2 ^ 27) + n +
        ((2 * u + price cs ch cb ce u v v' 0 1) * l + price cs ch cb ce u v v' 0 0))
      fun o => ∃ b, o = some b ∧ ∃ f, P f ∧ b = f.2 := by
  refine Layer.run_bound _ Sound (fun _ _ _ e ⟨st, a, b⟩ => ⟨st, a, b.mono e⟩) ?_ ?_ ?_
    (fun _ => hA) (fun _ => hk) fun _ => small
  · obtain ⟨n, en⟩ := fuel2
    have z : size (Cost.clip (Reply.of (.key none) k).enc) ≤ 2 ^ 27 := size_clip (Nat.le_succ 4)
    rw [en]
    refine (step_bound π ρ (p := .Fresh) (op := 0#u8) (ws := [])
      (brief_clip (m := (Reply.of (.key none) k).enc) (Nat.le_succ 4)) (by simp) trivial
      (post := fun _ o => ∃ x, ofMsg x = Cost.clip (Reply.of (.key none) k).enc ∧
        o = (.Ready ⟨x, false, 0#u128, .Empty, .Empty⟩, .Return (alloc.vec.Vec.new _)))
      (fun O m' w e _ => by unfold guess.step; exact (WP.spec_ok _).2 ⟨m', e, rfl⟩) (X := 0) ?_).mono
      (by rw [Nat.add_zero]; exact Nat.add_le_add (Nat.mul_le_mul_left _ z) (price_mono z)) fun _ h => h
    rintro _ _ ⟨x, e, rfl⟩ -
    exact return_bound ρ (by simp [size, ofMsg]) ⟨_, _, rfl, _, rfl, start_wf e few⟩
  · rintro ((q | q) | q) s m hq h
    iterate 2 exact ⟨h₁ _, fun _ => ⟨s, rfl, by simpa using h⟩⟩
    have sm : Small q := by by_contra c; simp [wBig, c] at hq
    exact (h₂ q sm h).map _ (by rintro _ ⟨p, r, rfl, h⟩; exact ⟨p, rfl, h⟩)
  · rintro f _ ⟨a, b, c⟩ ⟨st, rfl, wf⟩
    refine (finish_bound π ρ wf _ (out_ok a)).mono (Nat.add_le_add_right
      ((out_sum f).trans (Nat.mul_le_mul_left _ b)) _) ?_
    rintro _ rfl
    exact ⟨_, rfl, f, c, result_out f⟩

include Γ π ρ in
/-- **Cost.** Let `A` make small calls only, ask for fewer than 2^128 keys, and weigh `n`, where ticks and hash calls
weigh as below and a call its `charge`. Then the forger weighs `n` and a little more, never refuses, and returns the
tag and the pairs of `A`. -/
theorem guess_bound {A : timed.Adv Srv (Srv.Ans ℕ) (Option Forgery)} {keys n l : ℕ} {P : Forgery → Prop}
    {w₀ : (timed.E ⊕ Bytes) ⊕ Srv → ℕ} (h₁ : ∀ q, w (.inl q) ≤ w₀ (.inl q))
    (h₂ : ∀ q, Small q → charge cs ch cb ce w u v v' q ≤ w₀ (.inr q))
    (hk : Calls A Srv.wKey keys) (few : keys < 2 ^ 128) (small : Calls A wBig 0)
    (hA : A.Bound w₀ n fun o => ∃ f, o = some f ∧ Writable f ∧ written f ≤ l ∧ P f) (k) :
    ((guessLayer id col).run (fun _ => A) k).Bound w
      (u * 2 ^ 27 + price cs ch cb ce u v v' 0 (2 ^ 27) + n +
        ((2 * u + price cs ch cb ce u v v' 0 1) * l + price cs ch cb ce u v v' 0 0))
      fun o => ∃ b, o = some b ∧ ∃ f, P f ∧ b = f.2 :=
  guess_bound_of π ρ h₁ (fun q s _ _ h => (served_bound Γ π ρ q s h).mono (h₂ q s) fun _ h => h) hk few small hA k

/-- The weight of serving a call, without the call that is passed down. -/
def toll (cs ch cb ce : ℕ → ℕ) (u v v' : ℕ) (q : Srv) : ℕ := charge cs ch cb ce (fun _ => 0) u v v' q

theorem charge_eq (q) : charge cs ch cb ce w u v v' q = toll cs ch cb ce u v v' q + passed w q := by
  have : passed (fun _ => 0) q = 0 := by cases q <;> rfl
  simp only [toll, charge, this]; omega

include Γ π ρ in
/-- The same, with the weight above written out. -/
theorem run_bound {A : timed.Adv Srv (Srv.Ans ℕ) (Option Forgery)} {keys t l : ℕ} {P : Forgery → Prop}
    (hA : A.Bound (Sum.elim (fun q => w (.inl q)) fun q => toll cs ch cb ce u v v' q + passed w q) t
      fun o => ∃ f, o = some f ∧ Writable f ∧ written f ≤ l ∧ P f)
    (hk : Calls A Srv.wKey keys) (few : keys < 2 ^ 128) (small : Calls A wBig 0) (k) :
    ((guessLayer id col).run (fun _ => A) k).Bound w
      (u * 2 ^ 27 + price cs ch cb ce u v v' 0 (2 ^ 27) + t +
        ((2 * u + price cs ch cb ce u v v' 0 1) * l + price cs ch cb ce u v v' 0 0))
      fun o => ∃ b, o = some b ∧ ∃ f, P f ∧ b = f.2 :=
  guess_bound Γ π ρ (fun _ => le_rfl) (fun q _ => (charge_eq q).le) hk few small hA k

end Sylvanite.Impl.Guess
