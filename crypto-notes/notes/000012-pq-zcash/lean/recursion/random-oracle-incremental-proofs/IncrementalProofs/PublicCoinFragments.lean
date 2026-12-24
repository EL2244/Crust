import Mathlib
/-! Public-coin fragments and tightness as a state machine. -/
open Classical
namespace IncrementalProofs

/-- uniform measure of an event on a finite type -/
noncomputable def dens {C : Type} [Fintype C] (p : C → Prop) : ℝ :=
  ((Finset.univ.filter p).card : ℝ) / Fintype.card C

theorem dens_mono {C : Type} [Fintype C] {p q : C → Prop} (h : ∀ c, p c → q c) :
    dens p ≤ dens q := by
  unfold dens
  gcongr
  exact h _

theorem dens_false {C : Type} [Fintype C] {p : C → Prop} (h : ∀ c, ¬ p c) : dens p = 0 := by
  unfold dens; rw [Finset.filter_false_of_mem (fun c _ => h c)]; simp

theorem dens_true {C : Type} [Fintype C] [Nonempty C] {p : C → Prop} (h : ∀ c, p c) :
    dens p = 1 := by
  unfold dens; rw [Finset.filter_true_of_mem (fun c _ => h c)]
  have : (Fintype.card C : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [this]

/-- an event inside a finite set S has measure at most |S|/|C| -/
theorem dens_le_card {C : Type} [Fintype C] {p : C → Prop} (S : Finset C)
    (h : ∀ c, p c → c ∈ S) : dens p ≤ (S.card : ℝ) / Fintype.card C := by
  unfold dens
  gcongr
  intro c hc
  exact h c (Finset.mem_filter.1 hc).2

/-- The verifier's side of a public-coin fragment: it reads no table, ends with a claim or rejects. -/
inductive Frag (α : Type) : Type 1
  | ret : α → Frag α
  | rej : Frag α
  | msg (M : Type) (k : M → Frag α) : Frag α
  | coin (C : Type) [Fintype C] [Nonempty C] (k : C → Frag α) : Frag α

namespace Frag
variable {α β : Type}

def bind : Frag α → (α → Frag β) → Frag β
  | ret a, g => g a
  | rej, _ => rej
  | msg M k, g => msg M (fun m => bind (k m) g)
  | @coin _ C i j k, g => @coin _ C i j (fun c => bind (k c) g)

/-- V's own check -/
noncomputable def check (p : Prop) (f : Frag α) : Frag α := if p then f else rej

/-- DOOMED towards Q: whatever P sends, if no coin falls in its Bad set (Bad = the coins that
leave this state, measure ≤ ε), V rejects or ends with an output in Q. -/
def Dm (ε : ℝ) (Q : α → Prop) : Frag α → Prop
  | ret a => Q a
  | rej => True
  | msg _ k => ∀ m, Dm ε Q (k m)
  | @coin _ _ i _ k => @dens _ i (fun c => ¬ Dm ε Q (k c)) ≤ ε

/-- OK: there is a prescribed message at each turn; for EVERY coin the prescribed run ends in P;
any other message dooms towards Q. -/
def Ok (ε : ℝ) (P Q : α → Prop) : Frag α → Prop
  | ret a => P a
  | rej => False
  | msg _ k => ∃ m, Ok ε P Q (k m) ∧ ∀ m', m' ≠ m → Dm ε Q (k m')
  | @coin _ _ _ _ k => ∀ c, Ok ε P Q (k c)

/-- tight for one reference: Good = 'Good x', Tr = 'the claim is true of x' -/
def TightAt (ε : ℝ) (f : Frag α) (Good : Prop) (Tr : α → Prop) : Prop :=
  (Good → Ok ε Tr (fun a => ¬ Tr a) f) ∧ (¬ Good → Dm ε (fun a => ¬ Tr a) f)

variable {ε : ℝ}
@[simp] theorem dm_ret {Q : α → Prop} {a} : Dm ε Q (ret a) ↔ Q a := Iff.rfl
@[simp] theorem dm_rej {Q : α → Prop} : Dm ε Q rej ↔ True := Iff.rfl
theorem dm_msg {Q : α → Prop} {M} {k : M → Frag α} : Dm ε Q (msg M k) ↔ ∀ m, Dm ε Q (k m) := Iff.rfl
theorem dm_coin {Q : α → Prop} {C} [Fintype C] [Nonempty C] {k : C → Frag α} :
    Dm ε Q (coin C k) ↔ dens (fun c => ¬ Dm ε Q (k c)) ≤ ε := Iff.rfl
@[simp] theorem ok_ret {P Q : α → Prop} {a} : Ok ε P Q (ret a) ↔ P a := Iff.rfl
@[simp] theorem ok_rej {P Q : α → Prop} : Ok ε P Q rej ↔ False := Iff.rfl
theorem ok_msg {P Q : α → Prop} {M} {k : M → Frag α} :
    Ok ε P Q (msg M k) ↔ ∃ m, Ok ε P Q (k m) ∧ ∀ m', m' ≠ m → Dm ε Q (k m') := Iff.rfl
theorem ok_coin {P Q : α → Prop} {C} [Fintype C] [Nonempty C] {k : C → Frag α} :
    Ok ε P Q (coin C k) ↔ ∀ c, Ok ε P Q (k c) := Iff.rfl
theorem dm_check {Q : α → Prop} {p : Prop} {f : Frag α} :
    Dm ε Q (check p f) ↔ (p → Dm ε Q f) := by
  unfold check; by_cases h : p <;> simp [h]
theorem ok_check {P Q : α → Prop} {p : Prop} {f : Frag α} :
    Ok ε P Q (check p f) ↔ (p ∧ Ok ε P Q f) := by
  unfold check; by_cases h : p <;> simp [h]

/-- the coin rule in the form: name a Bad set of measure ≤ ε -/
theorem dm_coin_of_bad {Q : α → Prop} {C} [Fintype C] [Nonempty C] {k : C → Frag α}
    (Bad : C → Prop) (hb : dens Bad ≤ ε) (h : ∀ c, ¬ Bad c → Dm ε Q (k c)) :
    Dm ε Q (coin C k) :=
  (dens_mono (fun c hc => by_contra fun hn => hc (h c hn))).trans hb

/-- a coin that does not matter (empty Bad set) -/
theorem dm_coin_all (hε : 0 ≤ ε) {Q : α → Prop} {C} [Fintype C] [Nonempty C] {k : C → Frag α}
    (h : ∀ c, Dm ε Q (k c)) : Dm ε Q (coin C k) :=
  dm_coin_of_bad (fun _ => False) (by rw [dens_false (fun _ => id)]; exact hε) (fun c _ => h c)

/-- composition, doomed half; the second fragment's reference may depend on the first output -/
theorem Dm.bind {Q : α → Prop} {Q' : β → Prop} {g : α → Frag β}
    (hg : ∀ a, Q a → Dm ε Q' (g a)) : ∀ {f : Frag α}, Dm ε Q f → Dm ε Q' (f.bind g)
  | ret a, h => hg a h
  | rej, _ => trivial
  | msg _ _, h => fun m => Dm.bind hg (h m)
  | @coin _ _ _ _ _, h => dm_coin_of_bad _ h (fun _ hc => Dm.bind hg (not_not.1 hc))

/-- composition, ok half -/
theorem Ok.bind {P Q : α → Prop} {P' Q' : β → Prop} {g : α → Frag β}
    (hp : ∀ a, P a → Ok ε P' Q' (g a)) (hg : ∀ a, Q a → Dm ε Q' (g a)) :
    ∀ {f : Frag α}, Ok ε P Q f → Ok ε P' Q' (f.bind g)
  | ret a, h => hp a h
  | rej, h => h
  | msg _ _, ⟨m, h, h'⟩ => ⟨m, Ok.bind hp hg h, fun m' hm => Dm.bind hg (h' m' hm)⟩
  | @coin _ _ _ _ _, h => fun c => Ok.bind hp hg (h c)

/-- an irrelevant fragment -/
theorem dm_true (hε : 0 ≤ ε) : ∀ f : Frag α, Dm ε (fun _ => True) f
  | ret _ => trivial
  | rej => trivial
  | msg _ k => fun m => dm_true hε (k m)
  | @coin _ _ _ _ k => dm_coin_all hε (fun c => dm_true hε (k c))

theorem dm_bind_irrel (hε : 0 ≤ ε) {Q' : β → Prop} {g : α → Frag β} (f : Frag α)
    (hg : ∀ a, Dm ε Q' (g a)) : Dm ε Q' (f.bind g) :=
  Dm.bind (fun a _ => hg a) (dm_true hε f)

/-- ok and doomed exclude each other, so the prescribed message is unique -/
theorem ok_dm_false (hε : ε < 1) {P Q Q' : α → Prop} (hpq : ∀ a, P a → ¬ Q' a) :
    ∀ {f : Frag α}, Ok ε P Q f → Dm ε Q' f → False
  | ret a, h, h' => hpq a h h'
  | rej, h, _ => h
  | msg _ _, ⟨m, h, _⟩, h' => ok_dm_false hε hpq h (h' m)
  | @coin _ _ _ _ k, h, h' => by
      have := dm_coin.1 h'
      rw [dens_true (fun c hc => ok_dm_false hε hpq (h c) hc)] at this
      linarith

/-- composition lemma: the claim of f is the Good of g, same or derived reference -/
theorem TightAt.bind {f : Frag α} {g : α → Frag β} {Good : Prop} {Tr : α → Prop} {Tr' : β → Prop}
    (hf : TightAt ε f Good Tr) (hg : ∀ a, TightAt ε (g a) (Tr a) Tr') :
    TightAt ε (f.bind g) Good Tr' :=
  ⟨fun h => Ok.bind (fun a => (hg a).1) (fun a => (hg a).2) (hf.1 h),
   fun h => Dm.bind (fun a => (hg a).2) (hf.2 h)⟩

end Frag
end IncrementalProofs
