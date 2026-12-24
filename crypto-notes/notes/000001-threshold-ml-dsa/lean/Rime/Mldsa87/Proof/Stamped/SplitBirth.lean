import Common.Hops.Proof.SolveBirth
import Rime.Mldsa87.Proof.Stamped.Base
import Rime.Mldsa87.Proof.Stamped.Split
open Common.Hop Rime.Mldsa87.Stamped
noncomputable section
namespace Rime.Mldsa87.Share.Cnt
open Classical Function Shared.Games Common
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {α β : Type} (C' : PieceSet (Gs ρ W))

def drawnOf : Pt ρ W × Dig → Option Seed | (.handle r, _) => some r | _ => none
def isHandle : Ask (Gs ρ W) (Pt ρ W) → Bool | .h (.handle _) => true | _ => false
def isOffer : Note (Gs ρ W) → Bool | .offer => true | _ => false
theorem apart_iff (K : Calls ρ W) : K.Apart ↔ (∀ a ∈ K, ∀ b ∈ K, a.2 = b.2 → a.1 = b.1) ∧ (K.filterMap drawnOf).Nodup := by
  unfold Calls.Apart
  congr! 3
theorem room_offer (s : Dealt.State (Sg ρ W)) (gid free) (h : (roomOf s gid free).offer) : s.log.countP (isOffer ·.2) < W.qOff := by
  simp only [roomOf, room, Bool.and_eq_true, decide_eq_true_eq, List.countP_map] at h
  refine lt_of_eq_of_lt ?_ h.2
  congr 1; funext ⟨_, x⟩; cases x <;> rfl
section Zero
variable {Q : Type} {R : Q → Type} {c : Q → Bool}
theorem zero_bind {p : Prog Q R α} {f : α → Prog Q R β} (h : Law.Calls c p 0) (h' : ∀ a, Law.Calls c (f a) 0) :
    Law.Calls c (p >>= f) 0 := calls_add (m := 0) h h'
theorem zero_each {k : ℕ} {f : Fin k → Prog Q R α} (h : ∀ i, Law.Calls c (f i) 0) : Law.Calls c (each k f) 0 := calls_each (n := 0) h
end Zero
theorem zero_H (x : Pt ρ W) (h : isHandle (.h x) = false) : Law.Calls isHandle (Stamped.H x) 0 := calls_call _ (by rw [h]; rfl)
theorem zero_own (u : Use) : Law.Calls isHandle (own (ρ := ρ) (W := W) u) 0 := calls_call _ le_rfl
theorem zero_fips (y : Bytes) : Law.Calls isHandle (fips (ρ := ρ) (W := W) y) 0 := calls_call _ le_rfl
theorem zero_share (a : Share (Gs ρ W)) (b : Token ρ W) (X : Dig) (k : Fin ρ.K) (u : Digits ρ) (ch : Challenge) :
    Law.Calls isHandle (Stamped.share a b X k u ch) 0 := by
  unfold Stamped.share
  refine zero_bind (calls_call _ le_rfl) fun _ => zero_bind (zero_own _) fun u => ?_
  generalize accept _ _ _ _ _ _ _ = b
  cases b
  · exact calls_pure _
  · refine zero_bind (calls_call _ le_rfl) fun _ => zero_bind ?_ fun _ => calls_pure _
    unfold masks
    exact zero_bind (zero_each fun _ => calls_ite (Law.calls_map.2 (calls_call _ le_rfl)) (calls_pure _)) fun _ => calls_pure _
theorem zero_answers (g a b total D mu ct u) : Law.Calls isHandle (Stamped.answers (ρ := ρ) (W := W) g a b total D mu ct u) 0 := by
  unfold Stamped.answers
  refine zero_bind (zero_each fun _ => zero_bind (zero_H _ rfl) fun _ => calls_pick (F := 0) zero_fips ..) fun _ =>
    zero_bind (zero_H _ rfl) fun _ => zero_bind (zero_each fun _ => calls_elim (calls_pure _) fun _ => ?_) fun _ => calls_pure _
  apply zero_share
theorem leaves_support {Z : Type} {V : Z → Type} (t : (z : Z) → V z) {P : α → Prop} {p : Prog Z V α} (h : Leaves P p) :
    ∀ a ∈ (fixed t p).support, P a := by
  induction p with
  | ret a => intro b hb; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hb; exact h
  | draw p k ih => intro a ha; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha; exact ih b (h b) a hb
  | ask z k ih => exact ih _ (h _)
theorem zero_sign (g a room u sd ctr ctx M l) :
    Law.Calls isHandle (Stamped.step (ρ := ρ) (W := W) g a room (.sign u sd ctr ctx M) l) 0 := by
  rw [Stamped.step]
  split
  · refine calls_ite (zero_bind (zero_each fun _ => calls_ite (zero_H _ rfl) (calls_pure _)) fun _ => calls_ite ?_ (calls_pure _)) (calls_pure _)
    refine zero_bind (zero_H _ rfl) fun _ => zero_bind (calls_muOf (F := 0) zero_fips ..) fun _ =>
      zero_bind (zero_H _ rfl) fun _ => calls_ite ?_ (calls_pure _)
    refine zero_bind (zero_each fun _ => zero_H _ rfl) fun _ => calls_ite ?_ (calls_pure _)
    exact zero_bind (zero_own _) fun _ => calls_ite (calls_pure _) (zero_bind (zero_answers ..) fun _ => calls_pure _)
  · exact calls_pure _
theorem plain_sign (g a room u sd ctr ctx M l) :
    Leaves (fun r => r.2.2.countP isOffer = 0) (Stamped.step (ρ := ρ) (W := W) g a room (.sign u sd ctr ctx M) l) := by
  rw [Stamped.step]
  split
  · exact leaves_ite (fun _ => leaves_any _ fun _ => leaves_ite (fun _ => leaves_any _ fun _ => leaves_any _ fun _ =>
      leaves_any _ fun _ => leaves_ite (fun _ => leaves_any _ fun _ => leaves_ite (fun _ => leaves_any _ fun _ =>
        leaves_ite (fun _ => rfl) fun _ => leaves_any _ fun _ => rfl) fun _ => rfl) fun _ => rfl) fun _ => rfl) fun _ => rfl
  · exact rfl
variable (g : (z : Dealt.Ora (Sg ρ W)) → z.Ans) (i : Fin ρ.n) (k : Fin ρ.n → Key)
def after (p : Stamped.Z ρ W α) (K : Calls ρ W) (F : α × Calls ρ W → ℝ≥0∞) : ℝ≥0∞ := avg (fixed g (p.serve (noting i k) K)) F
variable {g i k}
theorem after_bind (p : Stamped.Z ρ W α) (f : α → Stamped.Z ρ W β) (K F) :
    after g i k (p >>= f) K F = after g i k p K fun r => after g i k (f r.1) r.2 F := by
  unfold after
  erw [Law.serve_bind, fixed_bind, avg_bind]; rfl
theorem after_quiet {p : Stamped.Z ρ W α} (h : Law.Calls isHandle p 0) {P : α → Prop} (l : Leaves P p) {K F} {c : ℝ≥0∞}
    (hF : ∀ a K', P a → K'.filterMap drawnOf = K.filterMap drawnOf → F (a, K') ≤ c) : after g i k p K F ≤ c := by
  induction p generalizing K with
  | ret a => exact (avg_pure _ _).le.trans (hF a K l rfl)
  | draw q f ih => exact (avg_bind _ _ _).le.trans ((avg_le_avg q fun b hb => ih b (h b hb) (l b) hF).trans (avg_const _ _).le)
  | ask x f ih =>
    show avg (fixed g (noting i k x K >>= _)) F ≤ c
    rw [fixed_bind, avg_bind]
    refine (avg_le_avg _ fun r hr => ?_).trans (avg_const _ _).le
    have e : r.2.filterMap drawnOf = K.filterMap drawnOf := by
      cases x with
      | h x =>
        obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
        cases x <;> first | rfl | exact absurd h.1 (by simp [isHandle])
      | _ => exact congrArg _ (leaves_support g (P := fun r => r.2 = K) (leaves_map _ fun _ => rfl) r hr)
    exact ih r.1 (Law.calls_mono (h.2 _) (Nat.sub_le _ _)) (l _) fun a K' u e' => hF a K' u (e'.trans e)
theorem after_then {p : Stamped.Z ρ W α} {f : α → Stamped.Z ρ W β} (h : Law.Calls isHandle p 0) {K F} {c : ℝ≥0∞}
    (hf : ∀ a K', K'.filterMap drawnOf = K.filterMap drawnOf → after g i k (f a) K' F ≤ c) : after g i k (p >>= f) K F ≤ c := by
  rw [after_bind]; exact after_quiet h (leaves_true p) fun a K' _ => hf a K'
theorem after_ite {b : Prop} {_ : Decidable b} {p p' : Stamped.Z ρ W α} {K F} {c : ℝ≥0∞} (h : b → after g i k p K F ≤ c)
    (h' : after g i k p' K F ≤ c) : after g i k (if b then p else p') K F ≤ c := by split_ifs with e <;> [exact h e; exact h']
def owed (W : World ρ.n) (n : ℕ) (l : List Seed) : ℝ≥0∞ :=
  if l.length = n then (if l.Nodup then 0 else 1) + Made.rest W.qOff (.ofReal (1 / 2 ^ 384)) n else ⊤
theorem seed_mass (y : Seed) : unif Seed y ≤ .ofReal (1 / 2 ^ 384) := by
  rw [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, one_div,
    ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
  refine le_of_eq (congrArg _ ?_)
  rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul, Nat.cast_pow, ENNReal.ofReal_ofNat]; rfl
theorem owed_draw {n : ℕ} (h : n < W.qOff) (l : List Seed) : (avg (unif Seed) fun r => owed W (n + 1) (r :: l)) ≤ owed W n l := by
  unfold owed
  by_cases e : l.length = n
  · simp only [List.length_cons, e, if_true]
    rw [Made.rest_eq _ h, ← add_assoc]
    have one (r : Seed) : (if (r :: l).Nodup then 0 else 1 : ℝ≥0∞) ≤ (if l.Nodup then 0 else 1) + if r ∈ l then 1 else 0 := by
      by_cases a : r ∈ l <;> by_cases b : l.Nodup <;> simp [a, b]
    refine (avg_le_avg _ fun r _ => add_le_add_left (one r) _).trans ?_
    unfold avg
    simp only [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    have := Made.avg_mem _ seed_mass l
    rw [e] at this
    generalize unif Seed = p at this ⊢
    gcongr
    refine le_trans (le_of_eq (tsum_congr fun a => ?_)) this
    by_cases m : a ∈ l <;> simp [m]
  · simp [e]
theorem after_offer {n : ℕ} (h : n < W.qOff) (K : Calls ρ W) {F} (hF : ∀ r, F r ≤ owed W (n + 1) (r.2.filterMap drawnOf)) :
    after g i k Stamped.offer K F ≤ owed W n (K.filterMap drawnOf) := by
  refine le_trans ?_ (owed_draw h _)
  exact (avg_bind _ _ _).le.trans (avg_le_avg _ fun r _ => (avg_pure _ _).le.trans (hF _))
theorem after_step (G a room x l) (K : Calls ρ W) {n : ℕ} (h : room.offer → n < W.qOff) :
    (after g i k (Stamped.step G a room x l) K fun r => owed W (r.1.2.2.countP isOffer + n) (r.2.filterMap drawnOf)) ≤
      owed W n (K.filterMap drawnOf) := by
  have done {γ : Type} (y : γ) (l' : Stamped.Link ρ W) (ns : List (Note (Gs ρ W))) (e : ns.countP isOffer = 0) (K' : Calls ρ W)
      (e' : K'.filterMap drawnOf = K.filterMap drawnOf) : (after g i k (pure (y, l', ns)) K'
        fun r => owed W (r.1.2.2.countP isOffer + n) (r.2.filterMap drawnOf)) ≤ owed W n (K.filterMap drawnOf) :=
    (avg_pure _ _).le.trans (by dsimp only; rw [e, e', zero_add])
  cases x with
  | offer =>
    rw [Stamped.step]
    refine after_ite (fun o => ?_) (done _ _ _ rfl _ rfl)
    rw [after_bind]
    exact after_offer (h o) K fun r => (avg_pure _ _).le.trans (le_of_eq (congrArg (owed W · _) (Nat.add_comm 1 n)))
  | commit u salt S =>
    rw [Stamped.step]
    refine after_ite (fun o => after_then (zero_H _ rfl) fun _ K₁ e₁ => after_then (zero_each fun _ =>
      zero_bind (zero_H _ rfl) fun _ => Law.calls_map.2 (zero_own _)) fun v K₂ e₂ => ?_) (done _ _ _ rfl _ rfl)
    split
    · refine after_then (zero_own _) fun _ K₃ e₃ => after_then (zero_H _ rfl) fun _ K₄ e₄ => ?_
      rw [after_bind, ← e₁, ← e₂, ← e₃, ← e₄]
      exact after_offer (h o.2.2.1) K₄ fun r => (avg_pure _ _).le.trans (le_of_eq (congrArg (owed W · _) (Nat.add_comm 1 n)))
    · exact done _ _ _ rfl _ (e₂.trans e₁)
  | bind u cms total =>
    rw [Stamped.step]
    split
    · split_ifs <;> exact done _ _ _ rfl _ rfl
    · exact done _ _ _ rfl _ rfl
  | sign u sd ctr ctx M =>
    exact after_quiet (zero_sign ..) (plain_sign ..) fun r K' e e' => by dsimp only; rw [e, e', zero_add]
def owes (s : Dealt.State (Sg ρ W) × Calls ρ W) : ℝ≥0∞ := owed W (s.1.log.countP (isOffer ·.2)) (s.2.filterMap drawnOf)
theorem answer_log (x) (s : Dealt.State (Sg ρ W)) (e : ∀ i l free y, x ≠ .request i l free y) :
    Leaves (fun r => r.2.log = s.log) (Dealt.answer C' x s) := by
  cases x with
  | request i l free y => exact (e _ _ _ _ rfl).elim
  | tries => exact leaves_ite (fun _ => leaves_map _ fun _ => rfl) fun _ => rfl
  | s x => exact leaves_map _ fun _ => rfl
  | f x => exact leaves_map _ fun _ => rfl
  | deal img => show Dealt.State.log (Prod.snd _) = _; split <;> rfl
  | load i E k => show Dealt.State.log (Prod.snd _) = _; split <;> simp only [apply_ite Prod.snd, apply_ite Dealt.State.log, ite_self]
  | name gid vs => show Dealt.State.log _ = _; split <;> [(split_ifs <;> rfl); rfl]
theorem owes_step (g x s) : (avg (fixed g (noted C' x s)) fun r => owes r.2) ≤ owes s := by
  obtain ⟨s, K⟩ := s
  by_cases e : ∀ i l free y, x ≠ .request i l free y
  · have : noted C' x (s, K) = (fun r => (r.1, r.2, K)) <$> Dealt.answer C' x s := by
      cases x <;> first | rfl | exact (e _ _ _ _ rfl).elim
    rw [this, fixed_map, avg_map]
    refine (avg_le_avg _ fun r hr => ?_).trans (avg_const _ _).le
    simp only [comp, owes, leaves_support g (answer_log C' x s e) r hr, le_refl]
  · push Not at e
    obtain ⟨i, l, free, y, rfl⟩ := e
    rw [noted]
    split
    · next G E k _ _ =>
      rw [fixed_map, avg_map]
      refine le_trans (le_of_eq (congrArg _ (funext fun r => ?_))) (after_step G _ _ y _ K (room_offer s G.gid free))
      simp only [comp, owes, List.countP_append, List.countP_map]; rfl
    · exact (avg_pure _ _).le
instance (z : Dealt.Ora (Sg ρ W)) : Countable z.Ans := by
  rcases z with x | y | ⟨i, u⟩ | ⟨i, j, u⟩
  · cases x <;> infer_instance
  · infer_instance
  · cases u <;> infer_instance
  · cases u <;> infer_instance
theorem twice_le (B : Player ρ W) : (Game.on Dealt.Ora.law ((fun r => (r.1, r.2, [])) <$> start) (noted C') fun _ s =>
    pure (decide ¬ (s.2.filterMap drawnOf).Nodup)).chance B ≤ W.qOff ^ 2 / 2 ^ 385 := by
  rw [chance_on]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((lazy_le _ _ (pure false) (pure false) 0
    (.ofReal (W.qOff ^ 2 / 2 ^ 385)) fun g => ?_).trans (by simp [lazy_pure]))
  refine le_trans ?_ le_add_self
  rw [play, fixed_bind, bind_true, fixed_map, avg_map]
  refine (avg_le_avg _ fun y hy => ?_).trans (avg_const _ _).le
  have l : y.2.log = [] := leaves_support g (P := fun y : _ × Dealt.State (Sg ρ W) => y.2.log = []) (p := start) (fun _ _ _ => rfl) y hy
  refine (fixed_run g (noted C') (fun _ s => pure (decide ¬ (s.2.filterMap drawnOf).Nodup)) (B y.1) (y.2, [])).le.trans ?_
  refine (val_le_falls owes (fun a s => ?_) (owes_step C' g) _ _).trans ?_
  · unfold owes owed
    split_ifs with e n
    · simp [n, fixed_pure]
    · exact (PMF.coe_le_one _ _).trans le_self_add
    · exact le_top
  · simp only [owes, owed, l, List.countP_nil, List.filterMap_nil, List.length_nil, if_true, List.nodup_nil, zero_add]
    refine (Made.rest_zero _ (by positivity)).trans (le_of_eq (congrArg _ ?_))
    rw [show (2 : ℝ) ^ 385 = 2 ^ 384 * 2 from pow_succ 2 384]; generalize (2 : ℝ) ^ 384 = x; ring
theorem _root_.Rime.Mldsa87.Share.clashes (T : Tools) : Clashes := fun ρ W C' B _ v N hv hN => by
  let f : O ρ W (Dealt.Input (Gs ρ W) × Dealt.State (Sg ρ W) × Calls ρ W) := (fun r => (r.1, r.2, [])) <$> start
  have e (E : Calls ρ W → Bool) : (Game.on Dealt.Ora.law f (noted C') fun _ s => E <$> pure s.2).chance B =
    (Game.on Dealt.Ora.law f (noted C') fun _ s => pure (E s.2)).chance B := on_last _ _ _ B fun _ _ _ => rfl
  have h := on_split Dealt.Ora.law f (noted C') (fun _ s => pure s.2) B
    (fun K => decide ¬ Calls.Apart K) (fun K => decide ¬ ∀ a ∈ K, ∀ b ∈ K, a.2 = b.2 → a.1 = b.1)
    (fun K => decide ¬ (K.filterMap drawnOf).Nodup) fun K h => by
      simp only [decide_eq_true_eq, apart_iff, not_and_or] at h ⊢; exact h
  rw [e, e, e] at h
  have e' : (logged C' true).chance B = (Game.on Dealt.Ora.law f (noted C') fun _ s => pure (decide ¬ Calls.Apart s.2)).chance B :=
    on_last _ _ _ B fun _ _ _ => rfl
  beta_reduce
  rw [e']
  exact h.trans (add_le_add (clash_le C' T B v N hv hN) (twice_le C' B))
end Rime.Mldsa87.Share.Cnt
