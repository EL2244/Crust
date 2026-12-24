import LowerBounds.Aggregate.Sets.Proof.Game
import LowerBounds.Aggregate.Witness.Tight
/-! # Two sets under the stock signer

The honest party holds a key of ML-DSA-65, and the signed string names the set. It serves up to `n` numbered sessions, each
once: it computes the digest of the set and message that the request names, and signs on fresh nonces. The corrupt side sees
the public key. A win in the game of `Statement/Game.lean` is then an existential forgery under chosen messages, so for
each corrupt side the premise on the forger follows from the unforgeability of ML-DSA-65. Keys are those of `Statement/MLDSA.lean`, nonces are
uniform, and the digest of a set and message is one call of a random oracle.

Here the corrupt side asks for both of two sets and verifies the replies. The premises of `Late` hold with an error below
`2^-382`, which needs no assumption, and each set is completed except with chance `2^-53`. In the control the corrupt side
holds all that signing needs, and the forger wins the game. -/
noncomputable section
namespace LowerBounds.Aggregate.Sets.Stock
open Classical Function Finset

section Signer
variable {K P Y W C Sg A D O : Type} (G : Signer K P Y W C Sg)

/-- Signing as a move, with one call for each attempt, and `g` applied to the result. -/
def signStep (k : K) (d : D) (g : Option Sg → O) : {L : ℕ} → (Fin L → Y) → Step A D W C O
  | 0, _ => .ret (g none)
  | _ + 1, ys => .hash (d, G.commit k (ys 0)) fun c => match G.respond k (ys 0) c with
    | some σ => .ret (g (some σ))
    | none => signStep k d g fun i => ys i.succ

theorem eval_signStep (H : D × W → C) (μ : A → D) (k : K) (d : D) (g : Option Sg → O) : ∀ {L : ℕ} (ys : Fin L → Y),
    (signStep (A := A) G k d g ys).eval H μ = g (G.sign k (fun w => H (d, w)) ys)
  | 0, _ => rfl
  | _ + 1, ys => by
    rw [signStep, Step.eval, Signer.sign, first_succ, Signer.attempt]
    cases G.respond k (ys 0) (H (d, G.commit k (ys 0))) with
    | some σ => rfl
    | none => exact eval_signStep H μ k d g _

theorem within_signStep {O' : Type} (k : K) (d : D) (g : Option Sg → O) (f : O → Run A D W C O') {q : ℕ}
    (hf : ∀ o n, q ≤ n → (f o).Within n) : ∀ {L : ℕ} (ys : Fin L → Y) (n), q + L ≤ n →
    ((signStep G k d g ys).andThen f).Within n
  | 0, _, n, h => hf _ n h
  | L + 1, ys, n, h => ⟨by omega, fun c => by
    dsimp only
    cases G.respond k (ys 0) c with
    | some σ => exact hf _ (n - 1) (by omega)
    | none => exact within_signStep k d g f hf _ (n - 1) (by omega)⟩

theorem calls_andThen {O' : Type} (H : D × W → C) (μ : A → D) (p : Step A D W C O) (f : O → Run A D W C O') :
    (∀ x, (false, x) ∈ (p.andThen f).calls H μ ↔ (false, x) ∈ (f (p.eval H μ)).calls H μ) ∧
    ((p.andThen f).calls H μ).countP (fun c => !c.1 && c.2.isLeft) =
      ((f (p.eval H μ)).calls H μ).countP (fun c => !c.1 && c.2.isLeft) := by
  induction p with
  | ret o => exact ⟨fun _ => Iff.rfl, rfl⟩
  | hash x k ih => simpa [Step.andThen, Run.calls, Step.eval] using ih (H x)
  | digest a k ih => simpa [Step.andThen, Run.calls, Step.eval] using ih (μ a)

variable {S M : Type} {n L : ℕ}
/-- The signer's state: the key, the nonces of each session, and the message of each session that is used. -/
abbrev State (K Y M : Type) (n L : ℕ) := K × (Fin n → Fin L → Y) × (Fin n → Option M)

/-- The reply to a request for session `i.1` on the set and message `i.2`. -/
def serve (h : State K Y M n L) (i : Fin n × S × M) : Step (S × M) D W C (Option Sg × State K Y M n L) :=
  if h.2.2 i.1 = none then .digest i.2 fun d =>
    signStep G h.1 d (fun o => (o, h.1, h.2.1, update h.2.2 i.1 (some i.2.2))) (h.2.1 i.1) else .ret (none, h)

/-- The two calls that verify a reply for the set `s`. -/
def check {I J : Type} (p : P) (s : S) (m : M) (o : Option Sg) (rest : Side (S × M) D W C I J O) :
    Side (S × M) D W C I J O :=
  .digest (s, m) fun d => match o with
    | none => rest
    | some σ => .hash (d, G.point p σ) fun _ => rest

/-- The corrupt side asks for both sets, verifies both replies and returns them. -/
def ask (p : P) (m : M) : Side (Bool × M) D W C (Fin 2 × Bool × M) (Option Sg) (Bool → Option Sg) :=
  .send (0, false, m) fun o0 => .send (1, true, m) fun o1 =>
    check G p false m o0 (check G p true m o1 (.ret fun s => if s then o1 else o0))

/-- The run after both replies. -/
def tail (p : P) (m : M) (o0 o1 : Option Sg) (h : State K Y M 2 L) :
    Run (Bool × M) D W C ((Bool → Option Sg) × State K Y M 2 L) :=
  (check G p false m o0 (check G p true m o1 (.ret fun s => if s then o1 else o0))).play (serve (S := Bool) G) h

theorem play_ask (p : P) (m : M) (h : State K Y M 2 L) : (ask (D := D) G p m).play (serve G) h =
    (serve G h (0, false, m)).andThen fun r => (serve G r.2 (1, true, m)).andThen fun r' => tail G p m r.1 r'.1 r'.2 := rfl

theorem tail_spec (H : D × W → C) (μ : Bool × M → D) (p : P) (m m' : M) (o0 o1 : Option Sg) (h : State K Y M 2 L) :
    (tail G p m o0 o1 h).eval H μ = (fun s => if s then o1 else o0, h) ∧
    (∀ t, (redirect H μ m m' (tail G p m o0 o1 h) [] t).1 = (fun s => if s then o1 else o0, h)) ∧
    ((tail G p m o0 o1 h).calls H μ).countP (fun c => !c.1 && c.2.isLeft) ≤ 2 ∧
    ∀ (s : Bool) σ, (if s then o1 else o0) = some σ →
      (false, .inl (μ (s, m), G.point p σ)) ∈ (tail G p m o0 o1 h).calls H μ ∧
      (false, .inr (s, m)) ∈ (tail G p m o0 o1 h).calls H μ := by
  refine ⟨?_, fun t => ?_, ?_, fun s σ e => ?_⟩
  · cases o0 <;> cases o1 <;> rfl
  · cases o0 <;> cases o1 <;> rcases t with _ | _ | t <;> simp [tail, check, Side.play, redirect, Run.pinned]
  · cases o0 <;> cases o1 <;> simp [tail, check, Side.play, Run.calls]
  · cases s <;> simp only [if_true, if_false, Bool.false_eq_true] at e <;> subst e
    · cases o1 <;> simp [tail, check, Side.play, Run.calls]
    · cases o0 <;> simp [tail, check, Side.play, Run.calls]

theorem within_tail (p : P) (m : M) (o0 o1 : Option Sg) (h : State K Y M 2 L) (n : ℕ) (hn : 4 ≤ n) :
    (tail (D := D) G p m o0 o1 h).Within n := by
  cases o0 <;> cases o1 <;> simp only [tail, check, Side.play, Run.Within, implies_true, and_true, forall_and] <;>
    refine ⟨by omega, ?_⟩ <;> (repeat' constructor) <;> intros <;> omega

theorem corrupt_ask (H : D × W → C) (μ : Bool × M → D) (p : P) (m : M) (h : State K Y M 2 L) :
    (((ask G p m).play (serve G) h).calls H μ).countP (fun c => !c.1 && c.2.isLeft) ≤ 2 := by
  rw [play_ask, (calls_andThen H μ _ _).2, (calls_andThen H μ _ _).2]
  exact (tail_spec G H μ p m m _ _ _).2.2.1

theorem within_serve {O' : Type} (h : State K Y M n L) (i : Fin n × S × M) (f : _ → Run (S × M) D W C O') {q : ℕ}
    (hf : ∀ o n, q ≤ n → (f o).Within n) (b : ℕ) (hb : q + L + 1 ≤ b) : ((serve G h i).andThen f).Within b := by
  unfold serve
  split_ifs
  · exact ⟨by omega, fun d => within_signStep G _ _ _ f hf _ _ (by omega)⟩
  · exact hf _ _ (by omega)

theorem eval_serve (H : D × W → C) (μ : S × M → D) {h : State K Y M n L} {i : Fin n × S × M} (e : h.2.2 i.1 = none) :
    (serve G h i).eval H μ = (G.sign h.1 (fun w => H (μ i.2, w)) (h.2.1 i.1), h.1, h.2.1, update h.2.2 i.1 (some i.2.2)) := by
  rw [serve, if_pos e, Step.eval, eval_signStep]

/-- The signature for the set `s` on the message `m`. -/
def sig (H : D × W → C) (μ : Bool × M → D) (k : K) (ys : Fin 2 → Fin L → Y) (m : M) (s : Bool) : Option Sg :=
  G.sign k (fun w => H (μ (s, m), w)) (ys (if s then 1 else 0))

/-- What honest moves pass on can be read off the tail. -/
theorem through {α : Type} (H : D × W → C) (μ : Bool × M → D) (p : P) (k : K) (ys : Fin 2 → Fin L → Y) (m : M)
    (φ : Run (Bool × M) D W C ((Bool → Option Sg) × State K Y M 2 L) → α)
    (h : ∀ (p : Step (Bool × M) D W C (Option Sg × State K Y M 2 L)) f, φ (p.andThen f) = φ (f (p.eval H μ))) :
    φ ((ask G p m).play (serve G) (k, ys, fun _ => none)) =
      φ (tail G p m (sig G H μ k ys m false) (sig G H μ k ys m true) (k, ys, fun _ => some m)) := by
  rw [play_ask, h, eval_serve G H μ rfl, h, eval_serve G H μ (update_of_ne (show (1 : Fin 2) ≠ 0 by decide) (some m) fun _ => none)]
  have e : update (update (fun _ : Fin 2 => none) 0 (some m)) 1 (some m) = fun _ => some m := by
    funext i; fin_cases i <;> simp
  exact congrArg (fun u => φ (tail G p m _ _ (k, ys, u))) e

variable (ok : P → Sg → Prop) {Ω : Type} [Fintype Ω] [Nonempty Ω] [Fintype Y] [Nonempty Y] (key : Ω → K)

/-- A signer that serves `n` numbered sessions. The check `ok` stands for the verifier's limits on sizes. -/
def onRequest (S M D : Type) (n L : ℕ) : Protocol S M D W C where
  Ω := Ω × (Fin n → Fin L → Y)
  Hs := State K Y M n L
  View := P
  I := Fin n × S × M
  J := Option Sg
  Sig := Sg
  before ω := .ret ((key ω.1, ω.2, fun _ => none), G.pub (key ω.1))
  honest := serve G
  joined h := (List.ofFn h.2.2).filterMap id
  reads p _ σ := if ok p σ then some (G.point p σ, G.hash σ) else none

/-- The scheme with the corrupt side that asks for both sets. -/
def both (M D : Type) (L : ℕ) : Combining Bool M D W C := (onRequest G ok key Bool M D 2 L).combining (ask G) fun o => o

variable {Γ F : Type} (msg : Γ → M) (pick : F → M) (z : Coins (Ω × (Fin 2 → Fin L → Y)) (Bool × M) D W C Γ F)

theorem outcome :
    ((both G ok key M D L).run msg z).eval z.H z.μ = (sig G z.H z.μ (key z.ω.1) z.ω.2 (msg z.g), key z.ω.1, z.ω.2,
      fun _ => some (msg z.g)) ∧
    ∀ t, (redirect z.H z.μ (msg z.g) (pick z.f) ((both G ok key M D L).run msg z) [] t).1 =
      (sig G z.H z.μ (key z.ω.1) z.ω.2 (msg z.g), key z.ω.1, z.ω.2, fun _ => some (msg z.g)) := by
  have e : (fun s : Bool => if s then sig G z.H z.μ (key z.ω.1) z.ω.2 (msg z.g) true else
      sig G z.H z.μ (key z.ω.1) z.ω.2 (msg z.g) false) = sig G z.H z.μ (key z.ω.1) z.ω.2 (msg z.g) := by
    funext s; cases s <;> rfl
  have t := tail_spec G z.H z.μ (G.pub (key z.ω.1)) (msg z.g) (pick z.f) (sig G z.H z.μ (key z.ω.1) z.ω.2 (msg z.g) false)
    (sig G z.H z.μ (key z.ω.1) z.ω.2 (msg z.g) true) (key z.ω.1, z.ω.2, fun _ => some (msg z.g))
  rw [e] at t
  exact ⟨(through G z.H z.μ _ _ _ _ _ (Step.eval_andThen _ _)).trans t.1, fun n =>
    (through G z.H z.μ _ _ _ _ (fun R => (redirect z.H z.μ (msg z.g) (pick z.f) R [] n).1) fun p f =>
      congrArg Prod.fst (Step.redirect_andThen _ _ _ _ p f _ _)).trans (t.2.1 n)⟩

/-- A signature that is returned completes its set. -/
theorem completed (hok : ∀ k y c σ, G.respond k y c = some σ → ok (G.pub k) σ) (s : Bool)
    (h : (sig G z.H z.μ (key z.ω.1) z.ω.2 (msg z.g) s).isSome) : ∃ w, (both G ok key M D L).Completed msg z s w := by
  obtain ⟨σ, e⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨i, h1, h2, h3⟩ := G.sign_some e
  refine ⟨G.point (G.pub (key z.ω.1)) σ, σ, (congrArg (·.1 s) (outcome G ok key msg (fun _ => msg z.g) z).1).trans e, ?_⟩
  exact (if_pos (hok _ _ _ _ h1)).trans (congrArg (fun c => some (_, c)) (h3.trans (by rw [h2])))

/-- The signature for `s` also fits the forger's message. -/
def Collide (s : Bool) : Prop := pick z.f ≠ msg z.g ∧ ∃ σ, sig G z.H z.μ (key z.ω.1) z.ω.2 (msg z.g) s = some σ ∧
  G.hash σ = z.H (z.μ (s, pick z.f), G.point (G.pub (key z.ω.1)) σ)

omit [Fintype Y] [Nonempty Y] in
theorem reads_some {p : P} {σ : Sg} {x : W × C} (h : (if ok p σ then some (G.point p σ, G.hash σ) else none) = some x) :
    (G.point p σ, G.hash σ) = x := by
  split_ifs at h
  exact Option.some.inj h

theorem collide_of_forges (t : ℕ) (h : (both G ok key M D L).Forges msg pick z t) :
    Collide G key msg pick z false ∨ Collide G key msg pick z true := by
  obtain ⟨s, w, -, ⟨σ, h2, h3⟩, h4⟩ := h
  have e := (outcome G ok key msg pick z).2 t
  have h5 := reads_some G ok h3
  have : Collide G key msg pick z s := by
    refine ⟨fun c => h4 ((congrArg (fun r => pick z.f ∈ (both G ok key M D L).joined r) e).mpr ?_), σ,
      (congrArg (·.1 s) e).symm.trans h2, (congrArg Prod.snd h5).trans ?_⟩
    · simp [both, Protocol.combining, onRequest, c]
    · exact congrArg (fun w => z.H (_, w)) (congrArg Prod.fst h5).symm
  cases s
  · exact .inl this
  · exact .inr this

/-- The coins of the key, and the values of `H` under the digest `d`. -/
def keyRow {Ω Ω' A D W C Γ F : Type} (d : (A → D) → Γ → F → D) : Lens (Coins (Ω × Ω') A D W C Γ F) (Ω × (W → C)) where
  get z := (z.ω.1, fun w => z.H (d z.μ z.g z.f, w))
  set z p := { z with ω := (p.1, z.ω.2), H := fun q => if q.1 = d z.μ z.g z.f then p.2 q.2 else z.H q }
  get_set := by simp
  set_get z := by
    have : (fun q : D × W => if q.1 = d z.μ z.g z.f then z.H (d z.μ z.g z.f, q.2) else z.H q) = z.H := by
      funext q; split_ifs with h
      · rw [← h]
      · rfl
    simp only [this]
  set_set z b b' := by
    have : (fun q : D × W => if q.1 = d z.μ z.g z.f then b'.2 q.2 else if q.1 = d z.μ z.g z.f then b.2 q.2 else z.H q) =
        fun q => if q.1 = d z.μ z.g z.f then b'.2 q.2 else z.H q := by
      funext q; split_ifs <;> rfl
    simp only [this]

variable [Fintype M] [Fintype D] [Fintype W] [Fintype C] [Fintype Γ] [Fintype F] [Nonempty D] [Nonempty C] [Nonempty Γ]
  [Nonempty F]

theorem Pr_collide (s : Bool) : (Pr fun z : Coins (Ω × (Fin 2 → Fin L → Y)) (Bool × M) D W C Γ F =>
    Collide G key msg pick z s) ≤ 1 / Fintype.card D + 1 / Fintype.card C := by
  let lμ : Lens (Coins (Ω × (Fin 2 → Fin L → Y)) (Bool × M) D W C Γ F) D :=
    ⟨fun z => z.μ (s, pick z.f), fun z d => { z with μ := update z.μ (s, pick z.f) d }, by simp, by simp, by simp⟩
  let row : Lens (Coins (Ω × (Fin 2 → Fin L → Y)) (Bool × M) D W C Γ F) (W → C) :=
    (keyRow fun μ _ f => μ (s, pick f)).comp Lens.snd
  have h1 : (Pr fun z : Coins (Ω × (Fin 2 → Fin L → Y)) (Bool × M) D W C Γ F =>
      pick z.f ≠ msg z.g ∧ z.μ (s, msg z.g) = z.μ (s, pick z.f)) ≤ 1 / Fintype.card D :=
    lμ.Pr_le fun z => Pr_le_inv fun a b ha hb => by
      simp only [lμ, update_self] at ha hb
      rw [update_of_ne (by simpa using ha.1.symm)] at ha hb
      rw [← ha.2, ← hb.2]
  have h2 : (Pr fun z : Coins (Ω × (Fin 2 → Fin L → Y)) (Bool × M) D W C Γ F =>
      z.μ (s, msg z.g) ≠ z.μ (s, pick z.f) ∧ Collide G key msg pick z s) ≤ 1 / Fintype.card C := row.Pr_le fun z => by
    by_cases hne : z.μ (s, msg z.g) = z.μ (s, pick z.f)
    · exact (Pr_mono (F := fun _ => False) fun g hg => hg.1 hne).trans (Pr_false.trans_le (by positivity))
    have same : ∀ g, sig G (row.set z g).H z.μ (key z.ω.1) z.ω.2 (msg z.g) s = sig G z.H z.μ (key z.ω.1) z.ω.2 (msg z.g) s :=
      fun g => G.sign_congr _ _ fun i => if_neg hne
    cases e : sig G z.H z.μ (key z.ω.1) z.ω.2 (msg z.g) s with
    | none =>
      refine (Pr_mono (F := fun _ => False) fun g ⟨_, _, σ, hs, _⟩ => ?_).trans (Pr_false.trans_le (by positivity))
      exact Option.some_ne_none σ (hs.symm.trans ((same g).trans e))
    | some σ =>
      refine (Pr_mono fun g ⟨_, _, σ', hs, hh⟩ => ?_).trans (((Lens.at (G.point (G.pub (key z.ω.1)) σ)).Pr_get
        fun c => G.hash σ = c).trans_le (Pr_le_inv fun a b ha hb => ha.symm.trans hb))
      obtain rfl : σ' = σ := Option.some.inj (hs.symm.trans ((same g).trans e))
      exact hh.trans (if_pos rfl)
  exact (Pr_mono fun z hz => (Classical.em _).imp (fun c => ⟨hz.1, c⟩) fun c => ⟨c, hz⟩).trans
    ((Pr_or _ _).trans (add_le_add h1 h2))

/-- The premises hold for each signer. -/
theorem premises : (both G ok key M D L).Premises msg pick 0 (2 * L + 6) 2 2
    (2 * (1 / Fintype.card D + 1 / Fintype.card C)) where
  before _ := trivial
  session st m := within_serve G _ _ _ (q := L + 5) (fun r n hn =>
    within_serve G _ _ _ (fun r' => within_tail G _ m r.1 r'.1 r'.2) n (by omega)) _ (by omega)
  corrupt st m H μ := corrupt_ask G H μ st.2 m st.1
  joined _ := (List.length_filterMap_le ..).trans List.length_ofFn.le
  verified z s w := by
    rintro ⟨σ, h1, h2⟩
    have e := (congrArg (·.1 s) (outcome G ok key msg pick z).1).symm.trans h1
    obtain rfl : G.point (G.pub (key z.ω.1)) σ = w := congrArg Prod.fst (reads_some G ok h2)
    have t := (tail_spec G z.H z.μ (G.pub (key z.ω.1)) (msg z.g) (msg z.g) _ _ (key z.ω.1, z.ω.2, fun _ => some (msg z.g))).2.2.2
      s σ (by cases s <;> exact e)
    have go := fun x => through G z.H z.μ (G.pub (key z.ω.1)) (key z.ω.1) z.ω.2 (msg z.g)
      (fun R => (false, x) ∈ R.calls z.H z.μ) fun p f => propext ((calls_andThen z.H z.μ p f).1 x)
    exact ⟨List.mem_map_of_mem ((go _).mpr t.1), List.mem_map_of_mem ((go _).mpr t.2)⟩
  unforged t _ := (Pr_mono fun z hz => collide_of_forges G ok key msg pick z t hz).trans ((Pr_or _ _).trans
    ((add_le_add (Pr_collide G key msg pick false) (Pr_collide G key msg pick true)).trans_eq (two_mul _).symm))

/-- A signer whose attempts pass at rate `α`, but for a share `β` of keys and oracles, fails with chance `β + (1 - α)^L`. -/
theorem Pr_unsigned {α β : ℝ} (hα : α ≤ 1) (h : (Pr fun p : Ω × (W → C) => G.rate (key p.1) p.2 < α) ≤ β) (s : Bool) :
    (Pr fun z : Coins (Ω × (Fin 2 → Fin L → Y)) (Bool × M) D W C Γ F =>
      ¬ (sig G z.H z.μ (key z.ω.1) z.ω.2 (msg z.g) s).isSome) ≤ β + (1 - α) ^ L := by
  have h1 := ((keyRow (Ω' := Fin 2 → Fin L → Y) (D := D) (F := F) fun μ g _ => μ (s, msg g)).Pr_get
    fun p : Ω × (W → C) => G.rate (key p.1) p.2 < α).trans_le h
  let l : Lens (Coins (Ω × (Fin 2 → Fin L → Y)) (Bool × M) D W C Γ F) (Fin L → Y) :=
    ⟨fun z => z.ω.2 (if s then 1 else 0), fun z y => { z with ω := (z.ω.1, update z.ω.2 (if s then 1 else 0) y) },
      by simp, by simp, by simp⟩
  have h2 : (Pr fun z : Coins (Ω × (Fin 2 → Fin L → Y)) (Bool × M) D W C Γ F =>
      α ≤ G.rate (key z.ω.1) (fun w => z.H (z.μ (s, msg z.g), w)) ∧
        ¬ (sig G z.H z.μ (key z.ω.1) z.ω.2 (msg z.g) s).isSome) ≤ (1 - α) ^ L := l.Pr_le fun z => by
    simp only [l, sig, update_self]
    by_cases hr : α ≤ G.rate (key z.ω.1) fun w => z.H (z.μ (s, msg z.g), w)
    · exact (Pr_mono fun ys hy => hy.2).trans (MLDSA.Pr_none G _ _ hr _)
    · exact (Pr_mono (F := fun _ => False) fun ys hy => hr hy.1).trans (Pr_false.trans_le (pow_nonneg (sub_nonneg.2 hα) _))
  exact (Pr_mono fun z hz => (lt_or_ge _ _).imp_right fun l => ⟨l, hz⟩).trans ((Pr_or _ _).trans (add_le_add h1 h2))
end Signer

open MLDSA Common
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 14000

/-- The limits that the verifier of ML-DSA-65 checks besides the hash: `‖z‖∞ < γ₁ - β` and at most 55 hints. -/
def short (_ : Pub) (σ : Signature) : Prop := Common.size (centred σ.z) < 524288 - 196 ∧ weight σ.h ≤ 55

theorem short_of_respond (k : Key) (y : Nonce) (c : Seed) (σ : Signature) (h : signer.respond k y c = some σ) :
    short (signer.pub k) σ := by
  rw [signer_respond] at h
  unfold respond at h
  simp only at h
  split_ifs at h with e
  obtain rfl := Option.some.inj h
  simp only [short]
  exact ⟨e.1, e.2.2.2⟩

/-- Two sets under one key of ML-DSA-65, with up to 13,107 attempts a signature. -/
def stock (M : Type) : Combining Bool M Dig W1 Seed := both signer short toKey M Dig 13107

/-- **Witness.** The premises of `Late` hold with two challenge calls of the corrupt side and an error of `2^-382`, and each of
the two sets is completed except with chance `2^-53`. -/
theorem two_sets {M Γ F : Type} [Fintype M] [Fintype Γ] [Fintype F] [Nonempty Γ] [Nonempty F] (msg : Γ → M) (pick : F → M) :
    (stock M).Premises msg pick 0 26220 2 2 (1 / 2 ^ 382) ∧
    ∀ s, (Pr fun z : Coins (stock M).Ω (Bool × M) Dig W1 Seed Γ F => ¬ ∃ w, (stock M).Completed msg z s w) ≤ 1 / 2 ^ 53 := by
  have p := premises (D := Dig) (L := 13107) signer short toKey msg pick
  rw [card_Dig, card_Seed] at p
  refine ⟨⟨p.before, p.session, p.corrupt, p.joined, p.verified, fun t ht => (p.unforged t ht).trans (by norm_num)⟩,
    fun s => ?_⟩
  have h := Pr_unsigned (D := Dig) (L := 13107) (F := F) signer toKey msg (α := 1 / 82) (by norm_num)
    (Pr_mono_inst passes65_holds fun p hp => .inl hp) s
  have a : ((1 : ℝ) - 1 / 82) ^ 13107 ≤ 1 / 2 ^ 54 := by
    rw [show (1 : ℝ) - 1 / 82 = 81 / 82 by norm_num, div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast (by decide +kernel : 81 ^ 13107 * 2 ^ 54 ≤ 82 ^ 13107)
  refine Pr_mono_inst (h.trans ((add_le_add_right a _).trans (by norm_num))) fun z hz hs => hz ?_
  exact completed signer short toKey msg z short_of_respond s hs

/-- A scheme whose signatures take no secret: the key is a value `w`, and a signature is `w` with its hash value. -/
def bare (S M D W C : Type) [Fintype W] [Nonempty W] : Protocol S M D W C where
  Ω := W
  Hs := Unit
  View := W
  I := Empty
  J := Empty
  Sig := W × C
  before w := .ret ((), w)
  honest _ i := i.elim
  joined _ := []
  reads w _ σ := if σ.1 = w then some σ else none

/-- The corrupt side signs for the set `s` alone. -/
def alone {S M D W C : Type} (s : S) (w : W) (m : M) : Side (S × M) D W C Empty Empty (W × C) :=
  .digest (s, m) fun d => .hash (d, w) fun c => .ret (w, c)

/-- **Control.** The forger with guess `0` wins the game on all coins, and the set is completed with no honest call. -/
theorem control {S M D W C Γ F : Type} [Fintype W] [Nonempty W] (s : S) (msg : Γ → M) (pick : F → M)
    (z : Coins W (S × M) D W C Γ F) :
    (bare S M D W C).Wins (fun v g f => forger (fun o _ => some o) (msg g) (pick f) (alone s v (msg g)) [] 0) z ∧
    ((bare S M D W C).combining (alone s) fun o _ => some o).Completed msg z s z.ω ∧
    ¬ ((bare S M D W C).combining (alone s) fun o _ => some o).Served msg z s z.ω :=
  ⟨⟨s, pick z.f, (z.ω, z.H (z.μ (s, pick z.f), z.ω)), z.ω, by simp [bare, alone, forger, Side.play, Side.pin, Run.eval],
      if_pos rfl, List.not_mem_nil⟩, ⟨_, rfl, if_pos rfl⟩,
    by simp [Combining.Served, Combining.run, Protocol.combining, alone, Side.play, Run.calls]⟩
end LowerBounds.Aggregate.Sets.Stock
