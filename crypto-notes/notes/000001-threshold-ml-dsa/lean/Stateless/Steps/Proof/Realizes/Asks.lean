import Stateless.Steps.Proof.Realizes.Price
import Stateless.Steps.Proof.Realizes.Code
/-! # The asks of the simulator

The simulator asks the game of sessions at steps 5 to 9 alone. Step 5 makes one ask for a session, step 7 one ask on which tags are
checked, and steps 8 and 9 at most two each. A request of `E₁` runs steps 7 and 9, and one of `E₂` runs step 8. -/
noncomputable section
namespace Stateless.Steps
open Classical Function Common Ops
open Stateless.Sessions (Named)

section Option
variable {Q α β : Type} {R : Q → Type} {o : Q → Bool} {a b m : ℕ}
theorem calls_run_bind {p : OptionT (Prog Q R) α} {f : α → OptionT (Prog Q R) β} (hp : p.run.Calls o a)
    (hf : ∀ x, (f x).run.Calls o b) (l : a + b ≤ m) : (p >>= f).run.Calls o m :=
  Prog.Calls.bind_le hp (fun x => by cases x; exacts [trivial, hf _]) l
theorem calls_run_map {p : OptionT (Prog Q R) α} {f : α → β} (hp : p.run.Calls o a) : (f <$> p).run.Calls o a := by
  rw [OptionT.run_map]; exact hp.map
theorem calls_run_lift {p : Prog Q R α} (hp : p.Calls o a) : (OptionT.lift p).run.Calls o a :=
  Prog.Calls.bind_le hp (fun _ => .pure _ 0) le_rfl
theorem calls_run_need (p : Prop) : (need p : OptionT (Prog Q R) Unit).run.Calls o 0 := by unfold need; split <;> trivial
theorem calls_foldlM {ι : Type} {f : α → ι → Prog Q R α} (h : ∀ x i, (f x i).Calls o 0) (l : List ι) (x : α) :
    (l.foldlM f x).Calls o 0 := by
  induction l generalizing x with
  | nil => trivial
  | cons i l ih => rw [List.foldlM_cons]; exact (h x i).bind ih
end Option

variable {P : Setup}
/-- The operations on oracles and keys make no marked call if the oracles and the draws make none. -/
theorem calls_core {Q : Type} {R : Q → Type} {o : Q → Bool} {ro : (x : Call P) → Prog Q R (Call.Reply P x)}
    {draw : (x : Draw P) → Prog Q R (Draw.Reply P x)} (hr : ∀ x, (ro x).Calls o 0) (hd : ∀ x, (draw x).Calls o 0) (x : Core P) :
    (x.run ro draw).Calls o 0 := by
  have w (VP h₀) : (weightsAt (bare ro draw) VP h₀).Calls o 0 := (hr _).bind fun _ => .pure _ 0
  have ch (salt VP lv) : (chain (bare ro draw) salt VP lv).Calls o 0 :=
    (hr _).bind (b := 0) fun _ => (w ..).bind (b := 0) fun _ => (calls_foldlM (fun _ _ =>
      (hr _).bind (b := 0) fun _ => (hr _).bind fun _ => .pure _ 0) _ _).bind fun _ => .pure _ 0
  have pr (k₁ k₂ salt VP T₁ T₂) : (prove (bare ro draw) k₁ k₂ salt VP T₁ T₂).Calls o 0 :=
    (hd _).bind (b := 0) fun _ => (hd _).bind (b := 0) fun _ => (ch ..).bind fun _ => .pure _ 0
  have two (k₂ salt VP ms T) : (verifyTwo (bare ro draw) k₂ salt VP ms T).Calls o 0 :=
    (hd _).bind (b := 0) fun _ => (ch ..).bind fun _ => .pure _ 0
  have mac (x : Mac P) : (x.read draw).Calls o 0 := by cases x <;> exact hd _
  cases x
  case ro => exact hr _
  case stream => exact hd _
  case issue => exact mac _
  case check => exact (mac _).map
  case «seal» | «unseal» | etaMac | etaCheck => exact (hd _).map
  case proveD => exact (hd _).bind fun _ => pr ..
  case proveE => exact (hd _).bind (b := 0) fun _ => (hr _).bind fun _ => (pr ..).map
  case first => exact (hd _).bind (b := 0) fun _ => (w ..).bind fun _ => .pure _ 0
  case secondD => exact (hd _).bind fun _ => two ..
  case secondE => exact (hd _).bind (b := 0) fun _ => (hr _).bind fun _ => (two ..).map

/-- The asks that an operation makes at most, where a session costs `u` and a check of tags costs `k`. -/
def asks {Memo : Type} (u k : ℕ) : Ops.Op P Memo → ℕ
  | .inr (.unmask ..) => u | .inr (.step7 ..) => k | .inr (.step8 ..) | .inr (.step9 ..) => 2 * k | _ => 0
theorem calls_sim {o : Sessions.Ask → Bool} {u k : ℕ} (ho : ∀ x, (o x).toNat ≤ u * x.isAttempts.toNat + k * x.checks.toNat)
    (A : Mat) (J : Party) (n : Named) (held : Held P) (x : Ops.Op P Shown) :
    (Op.run (Hook.sim A J n held) x).Calls (Sum.elim o fun _ => false) (asks u k x) := by
  have ask (x : Sessions.Ask) {m} (e : u * x.isAttempts.toNat + k * x.checks.toNat ≤ m) :
      (askIdeal (P := P) x).Calls (Sum.elim o fun _ => false) m := (Prog.Calls.call _).mono ((ho x).trans e)
  have tags (l W i) : (uniformTags (P := P) l W i).Calls (Sum.elim o fun _ => false) 0 :=
    (Prog.Calls.call_zero rfl 0).bind (b := 0) fun _ => (Prog.Calls.call_zero rfl 0).bind fun _ => .pure _ 0
  have shift (x m) : (tagShift (P := P) x m).Calls (Sum.elim o fun _ => false) 0 :=
    (Prog.Calls.each fun _ => tags ..).bind fun _ => .pure _ 0
  have one : u * false.toNat + k * true.toNat = k := by simp
  have two : u * false.toNat + k * true.toNat ≤ 2 * k := by rw [one]; omega
  rcases x with x | x
  · exact calls_core (ro := oracle) (draw := keyed J held) (fun _ => .call_zero rfl 0)
      (fun _ => .ite (.pure _ 0) (.call_zero rfl 0)) x
  cases x
  case tags => exact .ite (tags ..) (.pure _ 0)
  case unmask x V η t =>
    refine calls_run_bind (a := u) (b := 0) ?_ (fun _ => by split <;> trivial) le_rfl
    unfold passStep
    split <;> exact calls_run_bind (b := 0) (ask _ (by simp [Sessions.Ask.isAttempts, Sessions.Ask.checks])) (fun _ => trivial) le_rfl
  case step6 => exact calls_run_map (ask _ le_rfl)
  case step7 =>
    exact .ite (calls_run_bind (calls_run_map (calls_run_lift (shift ..))) (fun _ => calls_run_map (ask _ one.le)) (zero_add k).le)
      (calls_run_bind (ask _ le_rfl) (fun _ => calls_run_bind (calls_run_need _)
        (fun _ => calls_run_map (ask _ one.le)) (zero_add k).le) (zero_add k).le)
  case step8 =>
    exact .ite (calls_run_bind (calls_run_map (calls_run_lift (shift ..))) (fun _ => calls_run_map (ask _ two))
        (zero_add (2 * k)).le)
      (calls_run_bind (ask _ one.le) (fun _ => calls_run_bind (calls_run_need _)
        (fun _ => calls_run_map (ask _ one.le)) (zero_add k).le) (two_mul k).ge)
  case step9 =>
    exact .ite (calls_run_bind (calls_run_lift (shift ..)) (fun _ => ask _ two) (zero_add (2 * k)).le)
      (calls_run_bind (ask _ one.le) (fun _ => calls_run_bind (calls_run_need _) (fun _ => ask _ one.le) (zero_add k).le)
        (two_mul k).ge)
/-- The count for any class of asks. -/
theorem calls_toSessions {o : Sessions.Ask → Bool} {u k : ℕ}
    (ho : ∀ x, (o x).toNat ≤ u * x.isAttempts.toNat + k * x.checks.toNat) (H : Bytes → Out) (J : Party) {n : ℕ} {B : Forger P}
    (hB : ∀ x U, (B.rest x U).Calls Sum.isRight n) (x U) : ((toSessions H J B).rest x U).Calls o ((u + 3 * k) * n) := by
  obtain ⟨⟨a, t⟩, named, held, x⟩ := x
  let h := Hook.sim a.2 J named held
  have code := costs_play (a := 0) (u := u) (k := k) (δ := 0) (c := 0) h.pieces h.settle a.2 H (PK.of a t) J (.inl rfl) (hB x U)
  have spent := Pays.spent Op.answers (w := asks u k)
    (fun y _ => by rcases y with y | y <;> cases y <;> first | exact Nat.zero_le _ | exact le_rfl) code
  have := calls_via_spent (calls_sim ho a.2 J named held) spent
  rw [play, via_serve, funext₂ (sameCode P h H a.2 (PK.of a t) J)] at this
  have kept := Prog.Calls.serve (o' := o) (k := 1) (h := keeps (Own.law P)) (fun y T => by
    rcases y with y | y
    · simpa [keeps] using (Prog.Calls.call y).map
    · simp only [keeps]; split; exacts [.pure .., .map (.sample _ _)]) (this.map (f := Prod.fst)) fun _ => none
  exact .map (by simpa using kept)
/-- **Few asks.** -/
theorem asksFew : AsksFew := fun _ H J _ n B hB =>
  ⟨fun x U => by
    simpa using calls_toSessions (o := Sessions.Ask.checks) (u := 0) (k := 1) (by simp) H J (fun x U => (hB x U).2) x U,
  fun x U => by
    simpa using calls_toSessions (o := Sessions.Ask.isAttempts) (u := 1) (k := 0) (by simp) H J (fun x U => (hB x U).2) x U⟩
end Stateless.Steps
