import Moulin.Proof.Signer.U.GEndDefs
open Common Moulin.Proof.Box
noncomputable section
namespace Moulin.Proof.FirmUp.End
open Classical Finset Function Shared.Games Common MoulinUnaided.Box
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {α β γ : Type} {Q Z σ : Type} {R : Q → Type} {V : Z → Type}

theorem Yields.served {P : α → Prop} {p : Prog Q R α} (hp : Yields P p) (g : (z : Z) → V z)
    (h : (x : Q) → σ → Prog Z V (R x × σ)) : ∀ s, ∀ r ∈ (fixed g (p.serve h s)).support, P r.1 := by
  induction p with
  | ret a => intro s r hr; rw [(PMF.mem_support_pure_iff ..).1 hr]; exact hp
  | draw q k ih => intro s r hr; obtain ⟨c, -, hc⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih c (hp c) s r hc
  | ask x k ih =>
    intro s r hr
    rw [Prog.serve, show (h x s).bind (fun r => (k r.1).serve h r.2) = h x s >>= (fun r => (k r.1).serve h r.2) from rfl,
      fixed_bind] at hr
    obtain ⟨c, -, hc⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ih _ (hp _) _ r hc

namespace Tells
variable {S : α → ℕ → Ent → Prop} {S' : β → ℕ → Ent → Prop}
theorem pure (a : α) : Tells S (Pure.pure a : Boxed α) := trivial
theorem bind {p : Boxed α} {f : α → Boxed β} (hp : Tells S p) (hf : ∀ a, Tells S' (f a))
    (hs : ∀ a κ E, S a κ E → Yields (S' · κ E) (f a)) : Tells S' (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw q k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun v => ⟨ih v (hp v).1, fun κ E e => ((hp v).2 κ E e).bind fun a h => hs a κ E h⟩
theorem mono {p : Boxed α} (hp : Tells S p) {S₂ : α → ℕ → Ent → Prop} (h : ∀ a κ E, S a κ E → S₂ a κ E) : Tells S₂ p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun v => ⟨ih v (hp v).1, fun κ E e => ((hp v).2 κ E e).mono fun a y => h a κ E y⟩
theorem map {p : Boxed α} {f : α → β} (hp : Tells (fun a => S' (f a)) p) : Tells S' (f <$> p) := by
  rw [map_eq_pure_bind]; exact hp.bind (fun _ => trivial) fun a κ E h => Yields.pure h
theorem draw (q : PMF α) : Tells S (sample q : Boxed α) := fun _ => trivial
theorem boxed (p : X α) : Tells S (MoulinUnaided.Box.boxed p) := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b
  | ask z k ih => exact fun v => ⟨ih v, fun κ E e => by simp [Says] at e⟩
theorem under_quiet (of : ℕ) (x : Step) (d : x.Value) {S : x.Value → ℕ → Ent → Prop} (hx : ∀ v κ E, ¬ Says (.under of x) v κ E) :
    Tells S (under of x d) := fun v => ⟨trivial, fun κ E e => absurd e (hx v κ E)⟩
theorem under_quiet_of (of : ℕ) (x : Step) (d : x.Value) {S : x.Value → ℕ → Ent → Prop} (hx : ∀ u, x = .use u → ∀ w, ¬ Loud ⟨u, w⟩) :
    Tells S (under of x d) := under_quiet of x d fun v κ E e => by
  cases x with
  | use u => cases v with
    | none => exact e
    | some w => obtain ⟨-, rfl, l⟩ := e; exact hx u rfl w l
  | _ => exact e
theorem under_first (of no : ℕ) (i : Fin 4) (m : Bytes) (aw : Fin 768 → Fp) (sh : Digits) (d : Vec 6 Fq) :
    Tells (fun w κ E => κ = of ∧ E = ⟨.commit no i m aw sh, w⟩) (under of (.use (.commit no i m aw sh)) d) := fun v =>
  ⟨trivial, fun κ E e => by
    cases v with
    | none => exact e.elim
    | some w => obtain ⟨rfl, rfl, -⟩ := e; exact ⟨rfl, rfl⟩⟩
theorem under_third (of no : ℕ) (i : Fin 4) (d : Option (Vec 5 Fq)) :
    Tells (fun _ κ E => κ = of ∧ ∃ z, E = ⟨.release no i, z⟩) (under of (.use (.release no i)) d) := fun v =>
  ⟨trivial, fun κ E e => by
    cases v with
    | none => exact e.elim
    | some w => obtain ⟨rfl, rfl, -⟩ := e; exact ⟨rfl, w, rfl⟩⟩
theorem ite {c : Prop} [Decidable c] {p q : Boxed α} (hp : c → Tells S p) (hq : ¬ c → Tells S q) :
    Tells S (if c then p else q) := by split_ifs with h; exacts [hp h, hq h]
theorem each : ∀ (n : ℕ) {f : Fin n → Boxed α} {S : Fin n → α → ℕ → Ent → Prop}, (∀ j, Tells (S j) (f j)) →
    Tells (fun ys κ E => ∃ j, S j (ys j) κ E) (Common.each n f)
  | 0, _, _, _ => trivial
  | n + 1, f, S, h => by
    refine (h 0).bind (fun a => ?_) fun a κ E y => ?_
    · refine (each n (S := fun j => S j.succ) fun j => h j.succ).bind (fun _ => trivial) fun v κ E y => ?_
      obtain ⟨j, y⟩ := y
      exact Yields.pure ⟨j.succ, by simpa using y⟩
    · exact Yields.any fun v => Yields.pure ⟨0, by simpa using y⟩
end Tells

theorem Tells.sound {S : α → ℕ → Ent → Prop} {p : Boxed α} (hp : Tells S p) (O : Table) :
    ∀ l b, ∀ r ∈ (fixed O (p.serve (boxL G) (l, b))).support, ∀ κ E, E ∈ r.2.2 κ → Loud E → E ∈ b κ ∨ S r.1 κ E := by
  induction p with
  | ret a => intro l b r hr κ E e _; rw [(PMF.mem_support_pure_iff ..).1 hr] at e; exact .inl e
  | draw q k ih =>
    intro l b r hr; obtain ⟨c, -, hc⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih c (hp c) l b r hc
  | ask x k ih =>
    intro l b r hr κ E e loud
    rw [Prog.serve, show (boxL G x (l, b)).bind (fun r => (k r.1).serve (boxL G) r.2) =
      boxL G x (l, b) >>= (fun r => (k r.1).serve (boxL G) r.2) from rfl, fixed_bind] at hr
    obtain ⟨c, hc0, hc⟩ := (PMF.mem_support_bind_iff ..).1 hr
    rw [boxL, Firm.listing, fixed_map, PMF.mem_support_map_iff] at hc0
    obtain ⟨y, -, rfl⟩ := hc0
    rcases ih y.1 (hp y.1).1 y.2 _ r hc κ E e loud with e' | e'
    · cases x with
      | under κ' st =>
        cases st with
        | use u =>
          rcases y with ⟨_ | w, l'⟩
          · exact .inl e'
          · simp only [Firm.logged] at e'
            by_cases hk : κ = κ'
            · subst hk
              rw [update_self] at e'
              rcases List.mem_cons.1 e' with rfl | e'
              · exact .inr (Yields.served ((hp _).2 κ _ (show Says (.under κ (.use u)) (some w) κ ⟨u, w⟩ from ⟨rfl, rfl, loud⟩)) O (boxL G) _ r hc)
              · exact .inl e'
            · rw [update_of_ne hk] at e'; exact .inl e'
        | _ => exact .inl e'
      | _ => exact .inl e'
    · exact .inr e'
end Moulin.Proof.FirmUp.End
