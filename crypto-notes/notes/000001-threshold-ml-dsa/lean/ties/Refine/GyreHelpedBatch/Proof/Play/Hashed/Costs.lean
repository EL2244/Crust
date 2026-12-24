import Refine.GyreHelpedBatch.Proof.Play.Hashed.Join
/-! # What the solvers cost -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open _root_.GyreHelped.Engine.Lazy (Cost)
variable {c : Scene} {α σ : Type} (key : Keys c)

theorem Short.same {k k' : Notes c} (h : Short k) (e : k'.signers = k.signers) : Short k' := fun i r z hz => h i r z (e ▸ hz)
theorem Short.put {k k' : Notes c} (h : Short k) (i r) {z} (e : k'.signers = update k.signers i (update (k.signers i) r (some z)))
    (hz : ∀ x ∈ Holder.held z, x.2.1.length ≤ 1024) : Short k' := by
  intro i' r' z' m
  rw [e] at m
  by_cases e1 : i' = i
  · subst e1
    rw [update_self] at m
    by_cases e2 : r' = r
    · subst e2; rw [update_self] at m; cases m; exact hz
    · rw [update_of_ne e2] at m; exact h _ _ _ m
  · rw [update_of_ne e1] at m; exact h _ _ _ m
theorem keeps_hashed (k : Notes c) (z) : Leaves (·.2.signers = k.signers) (hashed k z) := fun _ => rfl
theorem keeps_linked (k : Notes c) (n msg l) : Leaves (·.2.signers = k.signers) (linked k n msg l) := by
  induction l with
  | nil => exact fun _ => rfl
  | cons x l ih => exact leaves_bind (leaves_mono ih fun y hy _ => hy)
theorem keeps_round (n e) (k : Notes c) (ν b) : Leaves (·.2.signers = k.signers) (round key n e k ν b) := by
  have hr : Leaves (·.2.signers = k.signers) (hear key n e k b) := by
    unfold hear
    dsimp only
    split_ifs <;> first
      | exact leaves_bind (leaves_mono (keeps_hashed k _) fun y hy => leaves_bind_all _ fun _ => leaves_map _ (leaves_all _ fun _ => hy))
      | exact leaves_bind (p := pure _) (leaves_bind_all _ fun _ => leaves_map _ (leaves_all _ fun _ => rfl))
  unfold round
  dsimp only
  split
  · show (ite _ _ _ : _ × Notes c).2.signers = _
    split <;> rfl
  · split
    · exact Eq.refl _
    split
    · exact Eq.refl _
    exact leaves_bind (leaves_mono (keeps_hashed _ _) fun y hy => leaves_bind_all (play _) fun _ => leaves_bind_all (speak ..) fun r => by
      rcases r with _ | ⟨_, _, _⟩ <;> exact hy)
  · refine leaves_bind (leaves_mono hr fun y hy => ?_)
    split
    · exact leaves_bind_all (moves _) fun _ => leaves_bind_all (speak ..) fun r => by rcases r with _ | ⟨_, _, _⟩ <;> exact hy
    · exact hy
  · exact Eq.refl _
  · exact Eq.refl _
theorem keeps_query (k : Notes c) (x) : Leaves (·.2.signers = k.signers) (query k x) := by
  have ite {β : Type} {φ : β → Prop} {P : Prop} [Decidable P] {p p' : Steps c β} (h : Leaves φ p) (h' : Leaves φ p') :
      Leaves φ (if P then p else p') := by split <;> assumption
  have coin (x) : Leaves (·.2.signers = k.signers) (coinAt k x) := by
    unfold coinAt
    extract_lets d
    split
    swap
    · exact Eq.refl _
    split
    swap
    · exact Eq.refl _
    refine ite rfl ?_
    extract_lets k' rid K coin
    split
    swap
    · exact Eq.refl _
    refine ite (fun _ => rfl) ?_
    split
    swap
    · exact Eq.refl _
    exact ite rfl fun _ => ite (fun _ => rfl) rfl
  rcases x with x | x | x
  · exact keeps_hashed k x
  · exact fun _ => rfl
  · simp only [query]
    split
    · exact fun _ _ => rfl
    · refine leaves_bind (leaves_mono (coin x) ?_)
      rintro ⟨_ | v, k'⟩ hy s <;> exact hy
theorem short_party {γ : Type} {k : Notes c} (h : Short k) {x : Option γ} {fits room} {f : γ → Steps c _}
    (hf : ∀ y ∈ x, Leaves (Short ·.2) (f y)) : Leaves (Short ·.2) (toParty k x fits room f) := by
  unfold toParty
  split
  · split
    · exact h
    split
    exacts [hf _ rfl, h]
  · exact h
theorem short_forward {k : Notes c} (h : Short k) {i r z n S msg replies mv held out goes} (hz : ∀ x ∈ held, x.2.1.length ≤ 1024) :
    Leaves (Short ·.2) (forward key i r z k n S msg replies mv held out goes) := by
  intro v
  show Leaves _ (ite _ _ _)
  split
  · exact leaves_bind (leaves_mono (keeps_linked k ..) fun y hy => leaves_bind_all _ fun _ => (h.same hy).put i r rfl hz)
  · exact h.put i r rfl hz
theorem short_shim {k : Notes c} (h : Short k) (q : Query c) : Leaves (Short ·.2) (shim key q k) := by
  have set {i r z} (hz : z ∈ k.signers i r) {p : ℕ} {y S st} (hp : (Holder.held z)[p]? = some (y, S, st)) (p' n st') :
      ∀ x ∈ z.held.set p' (n, S, st'), x.2.1.length ≤ 1024 := fun x hx =>
    (List.mem_or_eq_of_mem_set hx).elim (h i r z hz x) fun e => e ▸ h i r z hz (y, S, st) (List.mem_of_getElem? hp)
  rcases q with ⟨a, ha⟩ | x
  swap
  · exact leaves_mono (keeps_query k x) fun _ => h.same
  cases a with
  | model mv =>
    refine leaves_map _ (leaves_mono (leaves_via (P := fun y : _ × _ × Book c => y.2.2.signers = k.signers) ?_ _) fun _ e => h.same e)
    obtain ⟨mv, free⟩ := mv
    cases mv <;> first | exact free.elim | exact fun _ => rfl | (intro v; show (ite _ _ _ : Book c).signers = _; split <;> rfl)
  | start j r t =>
    simp only [shim]
    split
    · exact h
    rintro (_ | n)
    · exact h
    · exact fun _ => h.same rfl
  | enrol i r =>
    simp only [shim]
    split
    · exact h
    refine leaves_map _ (leaves_via ?_ _)
    have last (b : Bool) : Short { k with toBook := (if b then (true, Hint.plain, k.toBook.put i r ⟨[], 0, []⟩) else (false, .skip, k.toBook) :
        Bool × Hint c × Book c).2.2 } := by
      cases b
      · exact h
      · exact h.put i r rfl fun _ m => by cases m
    simp only [Play.shim]
    split
    · exact h
    split
    · split
      · exact fun _ => last _
      · exact last _
    · exact last _
  | round n b => exact short_party h fun e _ => leaves_mono (keeps_round key n e k _ b) fun _ => h.same
  | handOff n b =>
    refine short_party h fun e _ => ?_
    unfold handOff
    dsimp only
    split
    · exact h
    · split
      · exact h
      exact leaves_bind (leaves_mono (keeps_hashed _ _) fun y hy => leaves_bind_all (fetch ..) fun _ _ => h.same hy)
    · exact h
  | nonce i r => exact short_party h fun z hz _ _ => h.put i r rfl (h i r z hz)
  | take i r b =>
    refine short_party h fun z hz => ?_
    unfold take
    dsimp only
    split
    · exact h
    rename_i q _ _ _ fits _
    split
    · exact h
    split
    · exact h
    split
    · exact h
    refine leaves_bind (leaves_mono (keeps_hashed k _) fun y hy => ?_)
    split
    · exact fun _ => (h.same hy).put i r rfl (h i r z hz)
    refine leaves_bind_all _ fun T => ?_
    split
    · exact fun _ => (h.same hy).put i r rfl (h i r z hz)
    refine fun _ => (h.same hy).put i r rfl fun x hx => ?_
    rcases List.mem_append.1 hx with hx | hx
    · exact h i r z hz x hx
    · obtain ⟨p, -, hx⟩ := List.mem_flatMap.1 (List.mem_reverse.1 hx)
      obtain ⟨s, -, rfl⟩ := List.mem_map.1 hx
      exact (List.length_filterMap_le _ _).trans fits.1.2.1
  | round1 i r msg b =>
    refine short_party h fun z hz => ?_
    unfold round1
    split <;> (try split) <;> (try split) <;> first | exact h | exact short_forward key h (set hz ‹_› _ _ _)
  | round2 i r b =>
    refine short_party h fun z hz => ?_
    unfold round2
    split <;> (try split) <;> first | exact h | exact short_forward key h (set hz ‹_› _ _ _)
  | round3 i r b =>
    refine short_party h fun z hz => ?_
    unfold round3
    split <;> (try split) <;> first | exact h | exact short_forward key h fun x hx => h i r z hz x (List.mem_of_mem_eraseIdx hx)

theorem cost_both {Q : Type} {R : Q → Type} {w : Q → ℕ} {P : α → Prop} {β : Type} {p : Prog Q R α} {f : α → Prog Q R β} {a b : ℕ}
    (h : Cost w p a) (hP : Leaves P p) (hf : ∀ x, P x → Cost w (f x) b) : Cost w (p >>= f) (a + b) := by
  induction p generalizing a with
  | ret x => exact (hf x hP).mono (Nat.le_add_left ..)
  | draw l k ih => obtain ⟨d, hd, hs, h⟩ := h; exact ⟨d, by omega, hs, fun x => (ih x (h x) (hP x)).mono (by omega)⟩
  | ask x k ih => exact ⟨by have := h.1; omega, fun r => (ih r (h.2 r) (hP r)).mono (by have := h.1; omega)⟩
theorem cost_serve {w : Query c → ℕ} {w' : Call c → ℕ} (hw : ∀ q k, Short k → Cost w' (shim key q k) (w q)) {B : Prog (Query c) Query.Reply α}
    {n : ℕ} (h : Cost w B n) {k} (hk : Short k) : Cost w' (B.serve (shim key) k) n := by
  induction B generalizing n k with
  | ret a => trivial
  | draw l f ih => obtain ⟨b, hb, hs, h⟩ := h; exact ⟨b, hb, hs, fun x => ih x (h x) hk⟩
  | ask q f ih => exact (cost_both (hw q k hk) (short_shim key hk q) fun r hr => ih r.1 (h.2 r.1) hr).mono (by have := h.1; omega)
theorem point_bits (z : Point) : z.law.support.encard ≤ 2 ^ (23 * 2 ^ 30) := by
  have small (n m : ℕ) (h : m ≤ n) (μ : PMF (Fin m → Fin 256)) : μ.support.encard ≤ 2 ^ (23 * n) :=
    Lazy.encard_le μ (le_trans (by simp [Nat.card_fun])
      ((Nat.pow_le_pow_left (show 256 ≤ q by norm_num [q]) m).trans (Nat.pow_le_pow_right (by norm_num [q]) h)))
  have wide (n : ℕ) (μ : PMF (Fin n → Fq)) : μ.support.encard ≤ 2 ^ (23 * n) :=
    Lazy.encard_le μ (le_of_eq (by rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]))
  rcases z with z | z | z
  · exact small _ 64 (by norm_num) _
  · exact small _ 32 (by norm_num) _
  · exact wide _ _
theorem lift_draws (named : Keys c) {B : Forger c} {Q Qc Qb Rk E a d : ℕ} (h : Bounds B Q Qc Qb Rk E a) (hd : Lazy.Draws B d) :
    Lazy.Draws (toModel named B) (d + 23 * 2 ^ 30 * (Q + 2 ^ 21 * a)) := by
  generalize hρ : 23 * 2 ^ 30 = ρ
  refine Cost.draws (w := fun _ => 0) (Cost.bind (m := 0) (Cost.aside (u := fun _ => ρ) (fun x => ?_) ?_) fun _ => trivial)
  · rcases x with z | z <;> exact hρ ▸ point_bits _
  refine (cost_serve _ (fun q k hk => (cost_shim (A := 0) (C := 0) (G := 0) (S := 0) _ k (fun _ _ => le_rfl) (fun _ => le_rfl)
    (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl) (.inr hk) q).mono ?_)
    (((Cost.of_draws hd).add_calls h.hash ρ).add_calls h.code (2 ^ 21 * ρ)) fun _ _ _ m => by cases m).mono (le_of_eq (by rw [Nat.mul_add, Nat.add_assoc, Nat.mul_comm _ ρ, Nat.mul_assoc]; rfl))
  rcases q with ⟨a, _⟩ | z
  · cases a <;> simp only [price, Sum.isRight, Bool.toNat_true, Bool.toNat_false] <;> omega
  · simp [price]

variable (named : Keys c) {B : Forger c} {m : ℕ}
theorem lift_acts (h : B.Calls (Sum.elim (·.1.works) fun _ => false) m) : (toModel named B).Calls Lazy.acts (5 * m) := by
  refine (count_three (A := 1) (C := 0) (G := 0) (S := 1) named (fun _ _ => Bool.toNat_le _) ?_ ?_ ?_ ?_ 5 0 0 h h h ?_).mono (by omega)
  any_goals (intros; exact Bool.toNat_le _)
  any_goals (intros; exact Nat.le_refl 0)
  rintro (⟨a, ha⟩ | z)
  · cases a with
    | model mv =>
      obtain ⟨mv, free⟩ := mv
      cases mv <;> first | exact free.elim | simp [price, Ask.works, Ask.starts, Ask.keys, Lazy.acts]
    | _ => simp [price, Ask.works, Ask.starts, Ask.keys, Lazy.acts]
  · simp [price]
theorem lift_starts (h : B.Calls (Sum.elim (·.1.starts) fun _ => false) m) : (toModel named B).Calls (fun mv => mv matches .start ..) m := by
  refine (count_three (A := 0) (C := 0) (G := 0) (S := 1) named (quiet_zero ?_) ?_ ?_ ?_ ?_ 1 0 0 h h h ?_).mono (by omega)
  · intro mv h; cases mv <;> first | rfl | cases h
  any_goals (intros; exact Bool.toNat_le _)
  any_goals (intros; exact Nat.le_refl 0)
  rintro (⟨a, ha⟩ | z)
  · cases a with
    | model mv =>
      obtain ⟨mv, free⟩ := mv
      cases mv <;> first | exact free.elim | simp [price, Ask.works, Ask.starts, Ask.keys, Lazy.acts]
    | _ => simp [price, Ask.works, Ask.starts, Ask.keys, Lazy.acts]
  · simp [price]
theorem lift_keys (h : B.Calls (Sum.elim (·.1.keys) fun _ => false) m) : (toModel named B).Calls (fun mv => mv matches .keygen ..) m := by
  refine (count_three (A := 0) (C := 0) (G := 0) (S := 0) named (quiet_zero ?_) ?_ ?_ ?_ ?_ 1 0 0 h h h ?_).mono (by omega)
  · intro mv h; cases mv <;> first | rfl | cases h
  any_goals (intros; exact Nat.le_refl 0)
  rintro (⟨a, ha⟩ | z)
  · cases a with
    | model mv =>
      obtain ⟨mv, free⟩ := mv
      cases mv <;> first | exact free.elim | simp [price, Ask.works, Ask.starts, Ask.keys, Lazy.acts]
    | _ => simp [price, Ask.works, Ask.starts, Ask.keys, Lazy.acts]
  · simp [price]

attribute [local irreducible] toModel in
theorem costs_hold : Costs := by
  unfold Costs
  intro c named B Q Qc Qb Rk E a h n g pk
  dsimp only
  refine ⟨fun d w s r hd hw hs hr => ?_, fun L =>
    cellsAsks' c.p lock slots H GyreHelped.expand (toModel named B) n _ _ _ _ L g c.ok le_rfl (bounded_lift named h) pk⟩
  have := lift_draws named h hd
  generalize d + 23 * 2 ^ 30 * (Q + 2 ^ 21 * a) = D at this ⊢
  exact cellsCounted' c.p lock slots H GyreHelped.expand (toModel named B) g n D (Qc + 2 * Q + a) (5 * w) s r le_rfl this
    (bounded_lift named h).1 (lift_acts named hw) (Prog.Calls.of_le (fun mv h => by cases mv <;> first | rfl | cases h) (lift_starts named hs))
    (Prog.Calls.of_le (fun mv h => by cases mv <;> first | rfl | cases h) (lift_keys named hr)) pk
end Refine.GyreHelpedBatch.Play.Hashed
