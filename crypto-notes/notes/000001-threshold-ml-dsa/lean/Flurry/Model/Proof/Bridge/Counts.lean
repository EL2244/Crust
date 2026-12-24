import Flurry.Model.Proof.Bridge.CarriesAt
import Flurry.Proof.Base
import Flurry.Proof.Through
import Common.Tools.Calls
/-! # Counts: the calls that the wrapper sends for each request, and the rules on oracles that pass through it -/
noncomputable section
namespace Flurry.Model.Bridge
open Common Classical Function
variable {W : Scene}

section PCalls
variable {σ α β : Type} {Q : Type} {R : Q → Type} {o : Q → Bool}
/-- From each state the act makes at most n calls that o marks, on every path. -/
def PCalls (o : Q → Bool) (p : Act σ R α) (n : ℕ) : Prop := ∀ s, (p.run s).Calls o n
theorem PCalls.mono {p : Act σ R α} {a b : ℕ} (h : PCalls o p a) (l : a ≤ b) : PCalls o p b := fun s => (h s).mono l
theorem PCalls.bind {p : Act σ R α} {f : α → Act σ R β} {a b : ℕ} (hp : PCalls o p a) (hf : ∀ x, PCalls o (f x) b) :
    PCalls o (p >>= f) (a + b) := fun s => by
  rw [Flurry.act_run_bind]
  refine (hp s).bind fun r => ?_
  rcases r with ⟨_ | x, s'⟩
  · exact (Prog.Calls.pure _ _)
  · exact hf x s'
theorem PCalls.bind_le {p : Act σ R α} {f : α → Act σ R β} {a b n : ℕ} (hp : PCalls o p a) (hf : ∀ x, PCalls o (f x) b)
    (l : a + b ≤ n) : PCalls o (p >>= f) n := (hp.bind hf).mono l
theorem PCalls.pure (a : α) (n : ℕ) : PCalls (σ := σ) (R := R) o (pure a) n := fun _ => Prog.Calls.pure _ _
theorem PCalls.need (a : Option α) (n : ℕ) : PCalls (σ := σ) (R := R) o (need a) n := fun _ => Prog.Calls.pure _ _
theorem PCalls.test (c : Prop) (n : ℕ) : PCalls (σ := σ) (R := R) o (test c) n := fun _ => Prog.Calls.pure _ _
theorem PCalls.get (n : ℕ) : PCalls (σ := σ) (R := R) o get n := fun _ => Prog.Calls.pure _ _
theorem PCalls.modify (f : σ → σ) (n : ℕ) : PCalls (R := R) o (modify f : Act σ R PUnit) n := fun _ => Prog.Calls.pure _ _
theorem PCalls.up {p : Prog Q R α} {n : ℕ} (h : p.Calls o n) : PCalls (σ := σ) o (up p) n := fun _ => h.map
theorem PCalls.call (x : Q) : PCalls (σ := σ) o (Flurry.up (call x) : Act σ R (R x)) (o x).toNat := .up (Prog.Calls.call x)
theorem PCalls.ite (c : Prop) [Decidable c] {p p' : Act σ R α} {n : ℕ} (h : PCalls o p n) (h' : PCalls o p' n) :
    PCalls o (if c then p else p') n := by split_ifs <;> assumption
theorem PCalls.each {n k : ℕ} {f : Fin n → Act σ R α} (h : ∀ i, PCalls o (f i) k) : PCalls o (each n f) (n * k) := by
  induction n with
  | zero => exact PCalls.pure _ _
  | succ n ih =>
    exact ((h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => PCalls.pure _ 0).mono (by rw [Nat.succ_mul]; omega)
end PCalls

/-- Marks of the game's calls, one for each kind. -/
structure Marks where
  (g h name peek offer «open» agree finish check vouch commit reveal answer enter give take : Bool)
def Marks.fn (M : Marks) : Call W.G → Bool
  | .g _ => M.g | .h _ => M.h | .name .. => M.name | .peek => M.peek | .offer .. => M.offer | .open .. => M.open
  | .agree .. => M.agree | .finish .. => M.finish | .check .. => M.check | .vouch _ => M.vouch | .commit _ => M.commit
  | .reveal .. => M.reveal | .answer .. => M.answer | .enter .. => M.enter | .give .. => M.give | .take .. => M.take
/-- A mark of the wrapper's calls: a vouch is the game's Vouch. -/
def upMark (o : Call W.G → Bool) : Call W.G ⊕ ℕ → Bool | .inl x => o x | .inr κ => o (Call.vouch κ)
/-- The most marked calls that the wrapper makes for a request. -/
def cost (M : Marks) : Move W → ℕ
  | .g _ => M.g.toNat | .h _ => M.h.toNat | .name .. => M.name.toNat | .offer _ => M.offer.toNat
  | .open .. => M.open.toNat + W.L.n * M.agree.toNat | .finish .. => M.finish.toNat + M.check.toNat + M.vouch.toNat
  | .enter .. => M.enter.toNat | .give .. => M.give.toNat | .take .. => M.take.toNat | .commit .. => M.commit.toNat
  | .reveal .. => M.reveal.toNat | .answer .. => M.answer.toNat

theorem PCalls.core (M : Marks) (x : Call W.G) :
    PCalls (upMark (W := W) M.fn) (core x) (M.fn x).toNat := PCalls.call (Sum.inl x)
theorem PCalls.refuse (M : Marks) {α : Type} (n : ℕ) (e : Abort) (k : ℕ) :
    PCalls (upMark (W := W) M.fn) (refuse n e : Act Notes (Up W) (Except Abort α)) k :=
  (PCalls.modify _ 0).bind_le (fun _ => PCalls.pure _ 0) (Nat.zero_le _)


theorem PCalls.bind0 {σ α β Q : Type} {R : Q → Type} {o : Q → Bool} {p : Act σ R α} {f : α → Act σ R β} {n : ℕ}
    (hp : PCalls o p 0) (hf : ∀ x, PCalls o (f x) n) : PCalls o (p >>= f) n := (hp.bind hf).mono (by omega)
theorem PCalls.spend {σ α β Q : Type} {R : Q → Type} {o : Q → Bool} {p : Act σ R α} {f : α → Act σ R β} {k n : ℕ}
    (hp : PCalls o p k) (l : k ≤ n) (hf : ∀ x, PCalls o (f x) (n - k)) : PCalls o (p >>= f) n := (hp.bind hf).mono (by omega)
theorem PCalls.vouch (M : Marks) (κ : ℕ) :
    PCalls (upMark (W := W) M.fn) (Flurry.up (Common.call (Sum.inr κ)) : Act Notes (Up W) (Option (Option Bytes))) M.vouch.toNat :=
  PCalls.call (Sum.inr κ)

theorem PCalls.spendEach {σ α β Q : Type} {R : Q → Type} {o : Q → Bool} {m k n : ℕ} {p : Fin m → Act σ R α}
    {f : (Fin m → α) → Act σ R β} (l : m * k ≤ n) (hp : ∀ i, PCalls o (p i) k) (hf : ∀ x, PCalls o (f x) (n - m * k)) :
    PCalls o (Common.each m p >>= f) n := (PCalls.each hp).spend l hf

/-- The wrapper makes at most cost M x marked calls for the request x. Each turn of the proof takes a part that makes no
call, a call of the game, or a split. -/
theorem sim_calls (lh : Dig) (M : Marks) (x : Move W) : PCalls (upMark M.fn) (sim lh x) (cost M x) := by
  cases x <;> simp only [sim] <;> repeat' first
    | with_reducible exact PCalls.refuse _ _ _ _
    | with_reducible exact PCalls.need _ _
    | with_reducible exact PCalls.pure _ _
    | with_reducible refine PCalls.bind0 (PCalls.test _ 0) fun _ => ?_
    | with_reducible refine PCalls.bind0 (PCalls.get 0) fun _ => ?_
    | with_reducible refine PCalls.bind0 (PCalls.need _ 0) fun _ => ?_
    | with_reducible refine PCalls.bind0 (PCalls.pure _ 0) fun _ => ?_
    | with_reducible refine PCalls.bind0 (PCalls.modify _ 0) fun _ => ?_
    | (with_reducible refine PCalls.spend (PCalls.core _ _) ?_ fun _ => ?_)
      first | (simp only [cost, Marks.fn]; omega) | exact le_rfl
    | (with_reducible refine PCalls.spend (PCalls.vouch _ _) ?_ fun _ => ?_); (simp only [cost, Marks.fn]; omega)
    | (with_reducible refine PCalls.spendEach (k := M.agree.toNat) ?_ (fun _ => ?_) fun _ => ?_)
      (simp only [cost, Marks.fn]; omega)
    | split

/-! ## The counts of the lifted attacker -/
theorem calls_lift (lh : Dig) {w : ℕ} (ℬ : Attacker W w) (rho : Rho) (A : Mat) (M : Marks) {o : Move W → Bool} {k m : ℕ}
    (hk : ∀ x, cost M x ≤ k * (o x).toNat) (h : (ℬ rho A).Calls o m) : (lift lh ℬ rho A).Calls M.fn (k * m) := by
  rw [lift_eq]
  have up : ∀ x, (upCall (W := W) x).Calls M.fn (1 * (upMark M.fn x).toNat) := by
    rintro (x | κ)
    · exact (Prog.Calls.call x).mono (Nat.one_mul _).ge
    · exact ((Prog.Calls.call _).mono (Nat.one_mul _).ge).map
  have := Prog.Calls.via up (Prog.Calls.serve (fun x s => (sim_calls lh M x s).mono (hk x)) h ⟨0, fun _ => none⟩)
  rw [Nat.one_mul] at this
  exact this.map

def Marks.hash : Marks :=
  ⟨true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false⟩
def Marks.other : Marks :=
  ⟨false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true⟩
def Marks.draw : Marks :=
  ⟨false, false, false, false, true, false, false, false, false, false, true, false, false, true, false, false⟩
def Marks.shown : Marks :=
  ⟨false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false⟩
theorem hash_fn : (Call.isHash : Call W.G → Bool) = Marks.hash.fn := by funext x; cases x <;> rfl
theorem other_fn : (fun x : Call W.G => !x.isHash) = Marks.other.fn := by funext x; cases x <;> rfl
theorem draw_fn : (Call.isDraw : Call W.G → Bool) = Marks.draw.fn := by funext x; cases x <;> rfl
theorem shown_fn : (Call.isReveal : Call W.G → Bool) = Marks.shown.fn := by funext x; cases x <;> rfl

/-- The rules on oracles pass through a program that passes each oracle call on and makes none of its own. -/
theorem bounds_free {I Q α I' Q' α' σ : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool} {o' : Q' → Bool}
    {first : I' → Prog Q' R' (I × σ)} {host : (x : Q) → σ → Prog Q' R' (R x × σ)} {last : α → σ → Prog Q' R' α'}
    [Nonempty σ] {r : Rules} {A : I → Prog Q R α}
    (fwd : ∀ x s, o x → ∃ (y : Q') (e : R' y → R x), o' y ∧ host x s = (fun v => (e v, s)) <$> call y)
    (h1 : ∀ i, Law.Calls o' (first i) 0) (h2 : ∀ x s, ¬ o x → Law.Calls o' (host x s) 0)
    (h3 : ∀ x s, Law.Calls o' (last x s) 0) (h : r.Bounds o A) :
    (r.under id 0).Bounds o' (around' first host last A) := by
  rw [← run_layerOf]
  refine Hop.rulesPass _ _ _ _ _ _ _ _ (layerOf first host last) o o' id (fun x s hx => ?_) ‹_› A r 0 (fun i => ?_) h
  · obtain ⟨y, e, hy, E⟩ := fwd x s hx
    exact ⟨.ask (.inl y) fun v => .ret (e v), by show inLayer _ = _; rw [E]; rfl, fun k => ⟨hy, le_rfl, fun _ => trivial⟩⟩
  · have mine : ∀ (p : Prog Q R α) s n, (layerOf first host last).Mine o (onBelow o') p s n := by
      intro p
      induction p with
      | ret a => exact fun s n => Law.calls_mono (calls_inLayer (h3 a s)) (Nat.zero_le _)
      | draw q k ih => exact fun s n b _ => ih b s n
      | ask x k ih =>
        intro s n
        unfold Layer.Mine
        split_ifs with hx
        · exact fun r => ih r s n
        · exact Law.spends_of_calls (calls_inLayer (h2 x s hx)) (Nat.zero_le _) fun r m _ => ih r.1 r.2 m
    exact Law.spends_of_calls (calls_inLayer (h1 i)) le_rfl fun y m _ => mine _ _ _

/-- The wrapper passes each hash call on, and makes none of its own. -/
theorem hashes_of : Hashes W := fun lh => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ ℬ rho A q h => by
  rw [hash_fn, ← Nat.one_mul q]
  refine calls_lift lh ℬ rho A .hash (fun x => ?_) h
  cases x <;> simp [cost, Marks.hash, Move.isHash]⟩

/-- The wrapper sends at most N + 1 calls for a request, and the rules on hash calls pass through it. -/
theorem counts_of (ok : W.Ok) : Counts W := by
  intro lh w ℬ qS qD v r
  have two : 2 ≤ W.L.n := ok.1.1.trans ok.1.2.1
  refine ⟨fun hA rho A => ⟨?_, ?_, ?_⟩, fun hF => ?_⟩
  · rw [other_fn]
    refine calls_lift lh ℬ rho A .other (fun x => ?_) (hA rho A).1
    cases x <;> simp [cost, Marks.other, Move.isHash] <;> omega
  · rw [draw_fn, ← Nat.one_mul qD]
    refine calls_lift lh ℬ rho A .draw (fun x => ?_) (hA rho A).2.1
    cases x <;> simp [cost, Marks.draw, Move.isDraw]
  · rw [shown_fn, ← Nat.one_mul v]
    refine calls_lift lh ℬ rho A .shown (fun x => ?_) (hA rho A).2.2
    cases x <;> simp [cost, Marks.shown, Move.isReveal]
  · have : Nonempty Notes := ⟨⟨0, fun _ => none⟩⟩
    have up : ∀ x, (upCall (W := W) x).Calls Marks.hash.fn (1 * (upMark Marks.hash.fn x).toNat) := by
      rintro (x | κ)
      · exact (Prog.Calls.call x).mono (Nat.one_mul _).ge
      · exact ((Prog.Calls.call _).mono (Nat.one_mul _).ge).map
    have := bounds_free (first := fun i : Rho × Mat => pure (i, (⟨0, fun _ => none⟩ : Notes)))
      (host := fun x s => ((sim lh x).run s).via upCall)
      (last := fun (c : Claimed w) _ => pure (⟨toVouch W c.head, c.pk, c.msg, c.m, c.few, c.sig⟩ : Strong.Many W.G w))
      (o' := Call.isHash) (fun x s hx => ?_) (fun _ => trivial) (fun x s hx => ?_) (fun _ _ => trivial) hF
    · refine (congrArg ((r.under id 0).Bounds Call.isHash) (funext fun i => ?_)).mp this
      rw [lift_eq, liftRun, via_serve, ← bind_pure_comp]; rfl
    · cases x with
      | g x => exact ⟨.g x, id, rfl, rfl⟩
      | h y => exact ⟨.h y, id, rfl, rfl⟩
      | _ => exact absurd hx Bool.false_ne_true
    · rw [hash_fn]
      refine ((Prog.Calls.via up (sim_calls lh .hash x s)).mono ?_).law
      cases x <;> first | exact absurd rfl hx | simp [cost, Marks.hash]

end Flurry.Model.Bridge
