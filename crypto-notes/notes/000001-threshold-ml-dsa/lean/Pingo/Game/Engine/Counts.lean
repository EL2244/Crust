import Pingo.Game.Engine.Vault
import Pingo.Engine.Proof.Figure
/-! The counts of the reduction and of the environment. -/
noncomputable section
namespace Pingo.Game.Engine
open Classical Finset Function
open Common Common.Threshold
open Pingo.Engine (Setting)
open Pingo.Engine.Setting
open scoped ENNReal

section General
variable {Q Q' α β σ τ : Type} {R : Q → Type} {R' : Q' → Type} {w : Q → τ → ℕ × τ} {o : Q → Bool}
/-- On each path the weights sum to at most `c`, and the record goes from `t` to `t'`. -/
def Pays (w : Q → τ → ℕ × τ) (t' : τ) : Prog Q R α → τ → ℕ → Prop
  | .ret _, t, _ => t = t'
  | .draw p k, t, c => ∀ b ∈ p.support, Pays w t' (k b) t c
  | .ask x k, t, c => (w x t).1 ≤ c ∧ ∀ r, Pays w t' (k r) (w x t).2 (c - (w x t).1)
theorem tallies_mono {p : Prog Q R α} {t : τ} {n m : ℕ} (h : Tallies w p t n) (l : n ≤ m) : Tallies w p t m := by
  induction p generalizing t n m with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb) l
  | ask x k ih => exact ⟨h.1.trans l, fun r => ih r (h.2 r) (Nat.sub_le_sub_right l _)⟩
theorem Pays.tallies {p : Prog Q R α} {f : α → Prog Q R β} {t t' : τ} {c n : ℕ} (h : Pays w t' p t c)
    (hf : ∀ a, Tallies w (f a) t' n) : Tallies w (p >>= f) t (c + n) := by
  induction p generalizing t c with
  | ret a => cases h; exact tallies_mono (hf a) (Nat.le_add_left _ _)
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1.trans (Nat.le_add_right _ _), fun r => by rw [Nat.sub_add_comm h.1]; exact ih r (h.2 r)⟩
theorem tallies_serve {w' : Q' → τ → ℕ × τ} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (hh : ∀ x s t, Pays w' (w x t).2 (h x s) t (w x t).1) {p : Prog Q R α} {t : τ} {n : ℕ} (hp : Tallies w p t n) (s : σ) :
    Tallies w' (p.serve h s) t n := by
  induction p generalizing t n s with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (hp b hb) s
  | ask x k ih =>
    have := (hh x s t).tallies (f := fun r => (k r.1).serve h r.2) fun r => ih r.1 (hp.2 r.1) r.2
    rwa [Nat.add_sub_cancel' hp.1] at this
theorem tallies_map {p : Prog Q R α} {t : τ} {n : ℕ} (h : Tallies w p t n) (f : α → β) : Tallies w (f <$> p) t n := by
  induction p generalizing t n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem pays_only {P : Q → Prop} (hw : ∀ x t, P x → w x t = (0, t)) {p : Prog Q R α} (h : Only P p) (t : τ) (c : ℕ) :
    Pays w t p t c := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact fun b _ => ih b (h b)
  | ask x k ih => rw [Pays, hw x t h.1]; exact ⟨Nat.zero_le _, fun r => ih r (h.2 r)⟩
/-- Calls with no weight, then a program that pays. -/
theorem pays_after {P : Q → Prop} (hw : ∀ x t, P x → w x t = (0, t)) {p : Prog Q R α} (h : Only P p) {f : α → Prog Q R β}
    {t t' : τ} {c : ℕ} (hf : ∀ a, Pays w t' (f a) t c) : Pays w t' (p >>= f) t c := by
  induction p with
  | ret a => exact hf a
  | draw p k ih => exact fun b _ => ih b (h b)
  | ask x k ih => exact ⟨by rw [hw x t h.1]; exact Nat.zero_le _, fun r => by rw [hw x t h.1]; exact ih r (h.2 r)⟩
theorem weighs_iff {u : Q → ℕ} {p : Prog Q R α} {n : ℕ} : Weighs u p n ↔ Tallies (fun x (t : Unit) => (u x, t)) p () n := by
  induction p generalizing n with
  | ret a => rfl
  | draw p k ih => exact forall₂_congr fun b _ => ih b
  | ask x k ih => exact and_congr_right fun _ => forall_congr' fun r => ih r
theorem calls_iff {p : Prog Q R α} {n : ℕ} : Law.Calls o p n ↔ Tallies (fun x (t : Unit) => ((o x).toNat, t)) p () n := by
  induction p generalizing n with
  | ret a => rfl
  | draw p k ih => exact forall₂_congr fun b _ => ih b
  | ask x k ih => exact and_congr_right fun _ => forall_congr' fun r => ih r
theorem calls_mono {p : Prog Q R α} {n m : ℕ} (h : Law.Calls o p n) (l : n ≤ m) : Law.Calls o p m :=
  calls_iff.2 (tallies_mono (calls_iff.1 h) l)
theorem calls_sum {o' : Q → Bool} {p : Prog Q R α} {n m : ℕ} (h : Law.Calls o p n) (h' : Law.Calls o' p m) :
    Law.Calls (fun x => o x || o' x) p (n + m) := by
  induction p generalizing n m with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb) (h' b hb)
  | ask x k ih =>
    have a := h.1; have b := h'.1
    have c : (o x || o' x).toNat ≤ (o x).toNat + (o' x).toNat := by cases o x <;> cases o' x <;> simp
    exact ⟨by beta_reduce; omega, fun r => calls_mono (ih r (h.2 r) (h'.2 r)) (by beta_reduce; omega)⟩
theorem calls_only {p : Prog Q R α} (h : Only (o · = false) p) (n : ℕ) : Law.Calls o p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw p k ih => exact fun b _ => ih b (h b) n
  | ask x k ih => exact ⟨by rw [show o x = false from h.1]; exact Nat.zero_le _, fun r => ih r (h.2 r) _⟩
theorem calls_bind {p : Prog Q R α} {f : α → Prog Q R β} {n m : ℕ} (h : Law.Calls o p n) (hf : ∀ a, Law.Calls o (f a) m) :
    Law.Calls o (p >>= f) (n + m) := by
  induction p generalizing n with
  | ret a => exact calls_mono (hf a) (Nat.le_add_left _ _)
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1.trans (Nat.le_add_right _ _), fun r => by rw [Nat.sub_add_comm h.1]; exact ih r (h.2 r)⟩
theorem calls_then {p : Prog Q R α} {f : α → Prog Q R β} {n : ℕ} (h : Law.Calls o p n) (hf : ∀ a, Only (o · = false) (f a)) :
    Law.Calls o (p >>= f) n := calls_bind (m := 0) h fun a => calls_only (hf a) 0
theorem calls_after {p : Prog Q R α} {f : α → Prog Q R β} {n : ℕ} (h : Only (o · = false) p) (hf : ∀ a, Law.Calls o (f a) n) :
    Law.Calls o (p >>= f) n := by simpa using calls_bind (calls_only h 0) hf
theorem calls_one (x : Q) : Law.Calls o (call x : Prog Q R _) 1 := ⟨Bool.toNat_le _, fun _ => trivial⟩
theorem calls_map {p : Prog Q R α} {n : ℕ} (h : Law.Calls o p n) (f : α → β) : Law.Calls o (f <$> p) n :=
  calls_then h fun _ => trivial
theorem calls_serve {o' : Q' → Bool} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, Law.Calls o' (h x s) (o x).toNat)
    {p : Prog Q R α} {n : ℕ} (hp : Law.Calls o p n) (s : σ) : Law.Calls o' (p.serve h s) n := by
  induction p generalizing n s with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (hp b hb) s
  | ask x k ih =>
    have := calls_bind (f := fun r => (k r.1).serve h r.2) (hh x s) fun r => ih r.1 (hp.2 r.1) r.2
    rwa [Nat.add_sub_cancel' hp.1] at this
end General

variable {Γ : Family} {κ : Arith Γ} {C : Finset (Party Γ)}

/-! ## The reduction -/
section Reduction
variable {P : Move (scheme Γ) → Prop} (hP : ∀ c x, P (.ideal c x)) (S : κ.Pages)
theorem only_makes {x : Move (scheme Γ)} (h : P x) : Only P (makes x) := Within.call h
theorem only_name (h : ∀ z, P (.oracle z)) (x) : Only P (Relay.name x) := Within.call (h _)
theorem calls_makes (o) (x : Move (scheme Γ)) : Law.Calls o (makes x) 1 := calls_one x
theorem calls_name (o) (x : Layout Γ × (Place Γ → Salt)) : Law.Calls o (Relay.name x) 1 := calls_one _
theorem only_link (z) (s : Relay κ C) : Only P (s.link z) := only_elim (only_map (Within.sample _)) fun _ => only_pure _
include hP
theorem only_side (L pid d c) (s : Relay κ C) : Only P (Relay.side L pid d c s) := by
  unfold Relay.side
  split
  · exact only_link ..
  · exact only_pure _
  · exact only_pure _
  · exact only_ite (only_map (Within.call (hP _ _))) (only_pure _)
  all_goals exact only_pure _
theorem only_simulate (L pid d c) (s : Relay κ C) : Only P (Relay.simulate S L pid d c s) :=
  only_map ((Within.any _).serve (fun _ _ _ => only_side hP ..) _)
theorem only_bits (L pid) : Only P (κ.bitsOf L (Relay.known C pid)) :=
  only_map (only_every fun _ => only_map (only_below fun _ => only_below fun _ => only_every fun _ => only_every fun _ => by
    unfold Relay.known
    split_ifs
    · exact only_map (Within.call (hP _ _))
    · exact only_pure _))
end Reduction

/-- The move is no step. -/
def Aside : Move (scheme Γ) → Prop | .step .. => False | _ => True
attribute [local irreducible] Within every below

theorem pays_move {τ : Type} {w : Move (scheme Γ) → τ → ℕ × τ} (hw : ∀ x t, Aside x → w x t = (0, t))
    (hr : ∀ i n t, (w (.step i n (.inr .roots)) t).2 = t) (S : κ.Pages) (x : Move (whole κ)) (s : Relay κ C) (t : τ) :
    Pays w ((plainStep x).elim (0, t) (w · t)).2 (Relay.move S x s) t ((plainStep x).elim (0, t) (w · t)).1 := by
  have hand : ∀ {β : Type} i n y (f : _ → Moves Γ β), (∀ r, Only Aside (f r)) →
      Pays w (w (.step i n y) t).2 (Relay.hand (κ := κ) i n y >>= f) t (w (.step i n y) t).1 := fun i n y f hf =>
    ⟨le_rfl, fun r => pays_only hw (hf _) _ _⟩
  have sim := fun L pid d c (s : Relay κ C) => only_simulate (P := Aside) (fun _ _ => trivial) S L pid d c s
  rcases x with (z | z) | ⟨i, n, c | y⟩ | i | ⟨c, x | x⟩
  · exact pays_only hw (only_map (only_makes (by exact trivial))) _ _
  · exact pays_only hw (only_link ..) _ _
  · exact hand i n (.inl c) _ fun _ => only_pure _
  · simp only [Relay.move]
    split
    · refine hand i n (.inr (.coins _)) _ fun r => ?_
      split
      · exact only_bind (only_name (fun _ => trivial) _) fun _ => only_bind (only_bits (fun _ _ => trivial) _ _) fun _ =>
          only_bind (only_makes (by exact trivial)) fun _ => only_bind (sim ..) fun _ => only_pure _
      · exact only_pure _
    · refine pays_after hw (sim ..) fun a => ?_
      split_ifs
      · exact hand i n (.inr .roots) _ fun _ => only_pure _
      · exact (hr i n t).symm
    · exact pays_after hw (sim ..) fun a => hand i n (.inr .roots) _ fun _ => only_pure _
    · exact hand i n (.inr (Inbound.plain _)) _ fun _ => only_pure _
  · exact pays_only hw (only_map (only_makes (by exact trivial))) _ _
  · exact pays_only hw (only_map (only_makes (by exact trivial))) _ _
  · exact pays_only hw (only_pure _) _ _

theorem tallies_relay {α τ : Type} {w : Move (scheme Γ) → τ → ℕ × τ} (hw : ∀ x t, Aside x → w x t = (0, t))
    (hr : ∀ i n t, (w (.step i n (.inr .roots)) t).2 = t) {A : Adversary (whole κ) α} {t : τ} {n : ℕ}
    (h : ∀ v, Tallies (fun x t => (plainStep x).elim (0, t) (w · t)) (A v) t n) (v) : Tallies w (relay C A v) t n :=
  fun S _ => tallies_map (tallies_serve (pays_move hw hr S) (h _) _) _

theorem oracles_move (S : κ.Pages) (x : Move (whole κ)) (s : Relay κ C) : Law.Calls Move.isOracle (Relay.move S x s)
    (x.isOracle || match x with | .step .. => true | _ => false).toNat := by
  have hand : ∀ i n y, Only (Move.isOracle · = false) (Relay.hand (κ := κ) i n y) := fun _ _ _ => only_map (only_makes (by exact rfl))
  have sim := fun L pid d c (s : Relay κ C) => only_simulate (P := (Move.isOracle · = false)) (fun _ _ => rfl) S L pid d c s
  rcases x with (z | z) | ⟨i, n, c | y⟩ | i | ⟨c, x | x⟩
  · exact calls_map (calls_makes _ _) _
  · exact calls_only (only_link ..) _
  · exact calls_only (only_bind (hand ..) fun _ => only_pure _) _
  · simp only [Relay.move]
    split
    · refine calls_after (hand ..) fun r => ?_
      split
      · exact calls_then (calls_name _ _) fun _ => only_bind (only_bits (fun _ _ => rfl) _ _) fun _ =>
          only_bind (only_makes (by exact rfl)) fun _ => only_bind (sim ..) fun _ => only_pure _
      · trivial
    · exact calls_only (only_bind (sim ..) fun _ => only_ite (only_map (hand ..)) (only_pure _)) _
    · exact calls_only (only_bind (sim ..) fun _ => only_map (hand ..)) _
    · exact calls_only (only_map (hand ..)) _
  · exact calls_only (only_map (only_makes (by exact rfl))) _
  · exact calls_only (only_map (only_makes (by exact rfl))) _
  · trivial

theorem relayCounts : RelayCounts := by
  intro Γ κ C A N h v
  have count : ∀ {u : Move (scheme Γ) → ℕ} {u' : Move (whole κ) → ℕ} {n : ℕ}, (∀ x, Aside x → u x = 0) →
      (∀ x, u' x = (plainStep x).elim 0 u) → (∀ v, Tallies (fun x (t : Unit) => (u' x, t)) (A v) () n) →
      Tallies (fun x (t : Unit) => (u x, t)) (relay C A v) () n := fun {u u' n} h0 e k =>
    tallies_relay (fun x t a => by rw [h0 x a]) (fun _ _ _ => rfl) (fun v => by
      convert k v using 3 with x t
      rw [e]; cases plainStep x <;> rfl) v
  refine ⟨fun S _ => calls_map (calls_serve (oracles_move S) (calls_sum (h _).1 (h _).2.1) _) _,
    calls_iff.2 (count ?_ ?_ fun v => calls_iff.1 (h v).2.1), calls_iff.2 (count ?_ ?_ fun v => calls_iff.1 (h v).2.2.1),
    weighs_iff.2 (count ?_ ?_ fun v => weighs_iff.1 (h v).2.2.2.1),
    tallies_relay ?_ (fun _ _ _ => rfl) (fun v => (h v).2.2.2.2.1) v,
    calls_iff.2 (count ?_ ?_ fun v => calls_iff.1 (h v).2.2.2.2.2.1), calls_iff.2 (count ?_ ?_ fun v => calls_iff.1 (h v).2.2.2.2.2.2)⟩
  case refine_7 => rintro (_ | _ | _ | _) t a <;> first | rfl | exact a.elim
  case refine_1 | refine_3 | refine_5 | refine_8 | refine_10 => rintro (_ | _ | _ | _) a <;> first | rfl | exact a.elim
  all_goals
    rintro (_ | ⟨i, n, c | y⟩ | _ | _)
    · rfl
    · rcases c with _ | _ | _ | _ | (_ | _) <;> rfl
    · rcases y with y | _ | _
      · cases y <;> rfl
      · rfl
      · rfl
    · rfl
    · rfl

theorem engineFigure : EngineFigure := by
  intro Γ κ C N fit hn
  have := Pingo.Engine.Proof.figure (κ.setting C) (N.q + N.m) N.n fit.1 (by
    show Fintype.card (Fin 32 → Fin 256) = _
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; norm_num) (by
    show Fintype.card (Fin 64 → Fin 256) = _
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, show 256 = 2 ^ 8 from rfl, ← pow_mul]) hn
  unfold Budget.engine
  push_cast at this
  rw [mul_div_assoc]
  generalize ((N.q : ℝ) + N.m) ^ 2 / 2 ^ 512 = x at this ⊢
  generalize ((N.q : ℝ) + N.m) / 2 ^ 252 = y at this ⊢
  generalize (N.n : ℝ) ^ 2 / 2 ^ 256 = z
  linarith

/-! ## The environment -/
section Environment
theorem only_asks {P : (κ.setting C).Call → Prop} {x} (h : P x) : Only P (asks x) := Within.call h
theorem calls_asks (o) (x : (κ.setting C).Call) : Law.Calls o (asks x) 1 := calls_one x
variable {o : (κ.setting C).Call → Bool} (hb : ∀ A pid, o (.bits A pid) = false) (T : Tapes Γ)
include hb
theorem only_inner (i out x t) : Only (o · = false) (inner (κ := κ) (C := C) T i out x t) := by
  unfold inner
  split
  · exact Within.sample _
  · exact only_ite (only_map (only_asks (by exact hb _ _))) (only_pure _)
  all_goals exact only_pure _
theorem only_old (i n) (s : Front κ) (x out) : Only (o · = false) (s.old C T i n x out) :=
  only_map ((Within.any _).serve (fun _ _ _ => only_inner hb T ..) _)
end Environment

theorem hashes_move (T S) (x : Move (whole κ)) (s : Front κ) : Law.Calls Call.hashes (Front.move C T S x s)
    (x.isOracle || match x with | .step .. => true | _ => false).toNat := by
  have old := only_old (κ := κ) (C := C) (o := Call.hashes) (fun _ _ => rfl) T
  rcases x with z | ⟨i, n, x⟩ | i | ⟨c, x⟩
  · simp only [Front.move]
    unfold Front.oracle
    split
    · exact calls_map (calls_asks _ _) _
    · exact calls_only (only_map (Within.sample _)) _
    · exact calls_map (calls_asks _ _) _
  · simp only [Front.move]
    split_ifs
    · refine calls_map ?_ _
      unfold Front.step
      split
      · split_ifs
        · exact calls_map (calls_asks _ _) _
        · exact calls_only (old ..) _
      · exact calls_only (old ..) _
      · split
        · exact calls_map (calls_asks _ _) _
        · exact calls_then (calls_asks _ _) fun _ => only_ite (old ..) (only_pure _)
        · exact calls_only (only_bind (only_asks (by exact rfl)) fun _ => only_bind (only_asks (by exact rfl)) fun _ => old ..) _
        · exact calls_only (old ..) _
    · trivial
  · trivial
  · trivial

theorem draws_move (T S) (x : Move (whole κ)) (s : Front κ) : Law.Calls Call.draws (Front.move C T S x s)
    (match x with | .step _ _ (.inl (.other _)) => true | _ => false).toNat := by
  have old := only_old (κ := κ) (C := C) (o := Call.draws) (fun _ _ => rfl) T
  rcases x with z | ⟨i, n, x⟩ | i | ⟨c, x⟩
  · simp only [Front.move]
    unfold Front.oracle
    split
    · exact calls_only (only_map (only_asks (by exact rfl))) _
    · exact calls_only (only_map (Within.sample _)) _
    · exact calls_only (only_map (only_asks (by exact rfl))) _
  · simp only [Front.move]
    split_ifs
    · refine calls_map ?_ _
      unfold Front.step
      split
      · split_ifs
        · exact calls_map (calls_asks _ _) _
        · exact calls_only (old ..) _
      · exact calls_only (old ..) _
      · split
        · exact calls_only (only_map (only_asks (by exact rfl))) _
        · exact calls_only (only_bind (only_asks (by exact rfl)) fun _ => only_ite (old ..) (only_pure _)) _
        · exact calls_only (only_bind (only_asks (by exact rfl)) fun _ => only_bind (only_asks (by exact rfl)) fun _ => old ..) _
        · exact calls_only (old ..) _
    · trivial
  · trivial
  · trivial

theorem played_hashes {A : Adversary (whole κ) (Forgery (types Γ))} {N : Budget} (h : N.Covers A) (x T S) :
    Law.Calls Call.hashes (played C A x T S) (N.q + N.m) :=
  calls_then (calls_serve (hashes_move T S) (calls_sum (h _).1 (h _).2.1) _) fun _ => only_bind (Within.sample _) fun _ => only_pure _
theorem played_draws {A : Adversary (whole κ) (Forgery (types Γ))} {N : Budget} (h : N.Covers A) (x T S) :
    Law.Calls Call.draws (played C A x T S) N.n :=
  calls_then (calls_serve (draws_move T S) (h _).2.2.1 _) fun _ => only_bind (Within.sample _) fun _ => only_pure _

/-- The record adds no call. -/
theorem calls_watch {G : Setting} {α : Type} {o : G.Call → Bool} {p : Prog G.Call (Call.Ans G) α} {n : ℕ} (h : Law.Calls o p n) (w) :
    Law.Calls o (p.serve watch w) n := calls_serve (h := watch) (fun x _ => calls_map (p := call x) ⟨le_rfl, fun _ => trivial⟩ _) h w
theorem front_calls {play : Play κ C} {o : (κ.setting C).Call → Bool} {n : ℕ} (ho : ∀ k, o (.fix k) = false)
    (h : ∀ x T S, Law.Calls o (play x T S) n) : Law.Calls o (front C play) n :=
  calls_watch (calls_after (Within.sample _) fun _ => calls_after (Within.sample _) fun _ => calls_after (Within.sample _) fun _ =>
    calls_after (Within.sample _) fun _ => calls_after (only_asks (by exact ho _)) fun _ => h ..) _
end Pingo.Game.Engine
