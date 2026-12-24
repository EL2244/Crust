import Pingo.ReadsOn.Statement
import Fips204.ReadsOn.Proof.Threshold
noncomputable section
namespace Pingo.ReadsOn
open Common Common.Hop Common.Threshold _root_.ReadsOn
variable {Γ : Family} {Q X α β ι σ : Type} {R : Q → Type} {Y : X → Type} {c : Q → Bool}

/-- Calls of FIPS 204's hash, among the oracles of the scheme and beside calls of another kind. -/
def isH : Ora Γ → Bool := (· matches .other (.fips _))
abbrev left (c : Q → Bool) : Q ⊕ X → Bool := Sum.elim c fun _ => false
theorem zero_every [Fintype ι] {f : ι → Prog Q R β} (h : ∀ i, Law.Calls c (f i) 0) : Law.Calls c (every f) 0 := zero_map (zero_each fun _ => h _)
theorem calls_below {n : Serial} {z : β} {f : Serial → Prog Q R β} {k : ℕ} (h : ∀ i, Law.Calls c (f i) k) : Law.Calls c (below n z f) (2 ^ 16 * k) :=
  zero_map (Law.calls_mono (calls_each fun _ => h _) (Nat.mul_le_mul_right _ n.2.le))
theorem zero_below {n : Serial} {z : β} {f : Serial → Prog Q R β} (h : ∀ i, Law.Calls c (f i) 0) : Law.Calls c (below n z f) 0 := calls_below h
theorem either {b : Prop} {i : Decidable b} {p p' : Prog Q R β} {n : ℕ} (h : Law.Calls c p n) (h' : Law.Calls c p' n) :
    Law.Calls c (@ite _ b i p p') n := calls_ite h h'
attribute [local irreducible] every below
theorem calls_on {p : Prog Q R β} {n : ℕ} (h : Law.Calls c p n) : Law.Calls (left c) (onOracles (Ans := Y) p) n :=
  calls_through (fun _ => calls_call _ le_rfl) h
theorem unmarked (p : Prog Q R β) : Law.Calls (fun _ => false) p 0 := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨le_rfl, ih⟩
section Trees
variable {node : ℕ → Dig → Dig → Prog Q R Dig} (h : ∀ p x y, Law.Calls c (node p x y) 0)
include h
theorem zero_tree (leaf d p) : Law.Calls c (tree node leaf d p) 0 := by
  induction d generalizing p with
  | zero => trivial
  | succ d ih => exact zero_bind (ih _) fun _ => zero_bind (ih _) fun _ => h ..
theorem zero_path (leaf n d p) : Law.Calls c (path node leaf n d p) 0 := by
  induction n generalizing d p with
  | zero => trivial
  | succ n ih => exact zero_bind (zero_tree h ..) fun _ => zero_bind (ih ..) fun _ => trivial
theorem zero_climb (l p x) : Law.Calls c (climb node p x l) 0 := by
  induction l generalizing p x with
  | nil => trivial
  | cons y l ih => unfold climb; split_ifs <;> exact zero_bind (h ..) fun _ => ih ..
end Trees
theorem zero_levels (r l h v) : Law.Calls isH (Folding.levels (S := Γ.shape) r l h v) 0 := by
  induction r generalizing l h with
  | zero => trivial
  | succ r ih => exact zero_bind (zero_call rfl) fun _ => zero_bind (ih ..) fun _ => trivial
theorem zero_coins (π) : Law.Calls isH (Folding.coins (S := Γ.shape) π) 0 :=
  zero_bind (zero_call rfl) fun _ => zero_bind (zero_levels ..) fun _ => zero_bind (zero_call rfl) fun _ => trivial

/-! The vault does not call the hash. -/
section Vault
variable (L : Layout Γ) (j : Place Γ)
theorem zero_cells (x) : Law.Calls (left isH) (cells L x) 0 := zero_every fun _ => zero_call rfl
theorem zero_pieces (x) : Law.Calls (left isH) (pieces L x) 0 := zero_map (zero_cells ..)
theorem zero_pairs (x) : Law.Calls (left isH) (pairs L j x) 0 := zero_every fun _ => zero_call rfl
theorem zero_bits (pid b k p) : Law.Calls (left isH) (bits L pid b k p) 0 := zero_every fun _ => zero_cells ..
theorem zero_masks (n t p) : Law.Calls (left isH) (masksOf L n t p) 0 :=
  zero_bind (zero_every fun _ => zero_pieces ..) fun _ => zero_bind (zero_every fun _ => zero_pieces ..) fun _ =>
    zero_bind (zero_every fun _ => zero_pieces ..) fun _ => zero_bind (zero_bits ..) fun _ => trivial
theorem zero_folds (n) : Law.Calls (left isH) (foldsOf L n) 0 := zero_every fun _ => zero_cells ..
theorem zero_point (x : Item Γ) : Law.Calls (left isH) (x.point L j) 0 :=
  zero_bind (zero_masks ..) fun _ => zero_bind (zero_folds ..) fun _ => trivial
theorem zero_prove (part n P a) : Law.Calls (left isH) (prove part L j n P a) 0 :=
  zero_bind (calls_sample _) fun _ => zero_bind (zero_masks ..) fun _ => zero_elim trivial fun _ => either
    (zero_bind (calls_on (zero_call rfl)) fun _ => zero_bind (zero_folds ..) fun _ =>
      zero_bind (calls_on (calls_host (fun _ _ => zero_map (zero_call rfl)) (unmarked _) _)) fun _ => trivial) trivial
theorem zero_vault (A part) (x : Act Γ) (v : Vault Γ) : Law.Calls (left isH) (v.answer A part L j x) 0 := by
  have call {z : Ora Γ ⊕ Ask Γ} (e : left isH z = false := by rfl) : Law.Calls (left isH) (call (R := Two Ora.Ans Ask.Ans) z) 0 := zero_call e
  cases x <;> simp only [Vault.answer]
  · exact zero_map (calls_sample _)
  · exact zero_map call
  · exact zero_map call
  · exact zero_map (zero_every fun _ => zero_pieces ..)
  · exact zero_bind (zero_every fun _ => zero_pieces ..) fun _ => zero_bind (calls_sample _) fun _ => zero_bind (calls_sample _) fun _ => zero_map call
  · exact zero_map (zero_cells ..)
  · exact zero_bind (calls_sample _) fun _ => zero_map call
  · exact zero_elim trivial fun _ => zero_bind (calls_sample _) fun _ => zero_bind call fun _ => trivial
  · exact zero_map call
  · exact zero_map (zero_every fun _ => either (zero_bind call fun _ => call) trivial)
  · exact zero_elim trivial fun _ => zero_bind (calls_sample _) fun _ => zero_bind (zero_bits ..) fun _ => trivial
  · exact zero_map (zero_elim trivial fun a => zero_prove L j part _ _ a)
  · repeat' first
      | refine either ?_ ?_ | refine zero_map (zero_every fun _ => ?_) | exact calls_pure _ | refine zero_bind (calls_pure _) fun _ => ?_
      | refine zero_bind (zero_pairs ..) fun _ => ?_ | refine zero_bind (zero_cells ..) fun _ => ?_
      | refine zero_bind (zero_every fun _ => zero_point ..) fun _ => ?_ | refine zero_bind call fun _ => ?_
end Vault

/-! The public steps. -/
section Steps
variable (key : KeyOnly.Public) (L : Layout Γ) (j : Place Γ)
theorem zero_node (pid b i p x y) : Law.Calls (left isH) (nodeOf (Γ := Γ) pid b i p x y) 0 := zero_call rfl
theorem calls_fips {p : P α} {n : ℕ} (h : Law.Calls (fun _ => true) p n) : Law.Calls (left isH) (fips (Γ := Γ) p) n :=
  calls_through (fun _ => calls_one _) h
theorem calls_steer (ρ mu x) : Law.Calls (fun _ => true) (steer ρ key mu x) 128 :=
  calls_add (n := 64 * 1) (m := 64 * 1 + 0) (calls_each fun _ => calls_one _) fun _ =>
    calls_add (calls_each fun _ => zero_map (calls_one _)) fun _ => trivial
theorem zero_pooling (y z) : Law.Calls (left isH) (pooling L j y z) 0 := by
  unfold pooling roots
  split
  all_goals repeat' first
    | exact calls_pure _ | exact zero_tree (zero_node _ _ _) .. | exact zero_call rfl | refine zero_every fun _ => ?_ | refine zero_below fun _ => ?_
    | refine zero_map ?_ | refine either ?_ ?_ | refine zero_elim ?_ fun _ => ?_ | refine zero_bind ?_ fun _ => ?_
variable (x : Pool Γ) (m : Place Γ → Roots Γ) (tr : Dig) (b : Serial)
theorem zero_reveal (mu cm s z) : Law.Calls (left isH) (reveal L j x tr b mu cm s z) 0 := by
  unfold reveal
  split
  all_goals repeat' first
    | exact calls_pure _ | exact zero_call rfl | refine zero_every fun _ => ?_ | refine zero_map ?_ | refine either ?_ ?_
    | refine zero_bind ?_ fun _ => ?_
theorem calls_score (sd y ct mu cm s) : Law.Calls (left isH) (score key L j x tr b sd y ct mu cm s) (2 ^ 23) :=
  zero_bind (zero_every fun _ => zero_call rfl) fun _ => either (calls_add (m := 0) (calls_below (k := 128) fun _ =>
    zero_bind (zero_every fun _ => zero_call rfl) fun _ => calls_add (m := 0) (calls_fips (calls_steer ..)) fun _ =>
      zero_bind (zero_call rfl) fun _ => zero_elim trivial fun _ => zero_map (zero_call rfl)) fun _ => trivial) trivial
theorem zero_proving (k o y ct c own) : Law.Calls (left isH) (proving L j x tr b k o y ct c own) 0 :=
  either (zero_bind (zero_call rfl) fun _ => zero_bind (zero_call rfl) fun _ => zero_elim trivial fun _ =>
    zero_bind (zero_path (zero_node _ _ _) ..) fun _ => trivial) trivial
theorem calls_answer (k pick o π ct) : Law.Calls (left isH) (answer L j x m tr b k pick o π ct) 1 :=
  either (calls_add (m := 0) (calls_one _) fun _ => zero_bind (zero_every fun _ => zero_bind (zero_call rfl) fun _ =>
    zero_bind (zero_climb (zero_node _ _ _) ..) fun _ => zero_bind (zero_call rfl) fun _ => zero_bind (calls_on (zero_coins _)) fun _ => trivial)
    fun _ => either (zero_bind (calls_on (zero_call rfl)) fun _ => zero_map (zero_call rfl)) trivial) trivial
theorem calls_blocking (ok y z) : Law.Calls (left isH) (blocking key L j x m tr b ok y z) (2 ^ 23) := by
  unfold blocking
  split
  · exact Law.calls_mono (zero_bind (zero_call rfl) fun _ => zero_bind (zero_below fun _ => zero_bind (zero_call rfl) fun _ => zero_call rfl)
      fun _ => calls_pure _) (Nat.zero_le _)
  · exact zero_elim trivial fun _ => either (calls_le (n := 2) (calls_fips (calls_add (n := 1) (m := 1) (calls_one _) fun _ =>
      calls_add (m := 0) (calls_one _) fun _ => trivial)) (fun _ => zero_reveal ..) (by norm_num)) trivial
  · exact calls_score ..
  · exact zero_elim trivial fun _ => Law.calls_mono (zero_proving ..) (Nat.zero_le _)
  · exact zero_map (Law.calls_mono (calls_answer ..) (by norm_num))
  · exact either (zero_map (Law.calls_mono (calls_answer ..) (by norm_num))) trivial
  · trivial
end Steps
theorem calls_state (i n x) (s : State Γ) : Law.Calls (left isH) (s.step i n x) (2 ^ 23) := by
  have code {L j p} (e : s.desk.step s.pub i n x = .inr (L, j, p)) : Law.Calls (left isH) p (2 ^ 23) := by
    unfold Desk.step at e
    split at e
    · split_ifs at e; cases e; exact zero_map (zero_call rfl)
    · cases e
    · cases h : s.desk.pool n <;> rw [h] at e <;> cases e
      unfold Stage.step
      split
      exacts [Law.calls_mono (zero_pooling ..) (Nat.zero_le _), either (zero_map (calls_blocking ..)) trivial, trivial]
    · cases e
  unfold State.step
  split
  · trivial
  · refine zero_map (calls_host (fun y v => ?_) (code ‹_›) _)
    cases y
    exacts [zero_map (calls_on (calls_call _ le_rfl)), zero_vault ..]

/-! The steps with the engine, and the game. -/
variable {κ : Arith Γ}
theorem calls_old (i n) (s : Signer κ) (x out) : Law.Calls (left (left isH)) (s.old i n x out) (2 ^ 23) := by
  refine zero_map (calls_through (fun y => ?_) (calls_state ..))
  rcases y with z | (_ | _ | _ | _ | _)
  exacts [calls_call _ le_rfl, zero_call rfl, trivial, trivial, trivial, trivial]
theorem zero_streams (L j) (v : κ.own.View) : Law.Calls (left (left isH)) (streams L j v) 0 :=
  zero_bind (zero_map (zero_every fun _ => zero_call rfl)) fun _ => zero_bind (zero_map (zero_every fun _ => zero_call rfl)) fun _ =>
    zero_bind (zero_map (zero_every fun _ => zero_map (zero_below fun _ => zero_below fun _ => zero_every fun _ => zero_every fun _ =>
      zero_call rfl))) fun _ => trivial
theorem zero_sends (n) (s : Signer κ) (o L j v) : Law.Calls (left (left isH)) (s.sends n o L j v) 0 := zero_map (zero_streams ..)
theorem calls_signer (i n) (s : Signer κ) (x) : Law.Calls (left (left isH)) (s.step i n x) (2 ^ 23) := by
  unfold Signer.step
  split
  · exact calls_old ..
  · exact calls_add (m := 0) (calls_old ..) fun _ => zero_elim trivial fun _ => zero_sends ..
  · exact calls_old ..
  · refine zero_elim (calls_old ..) fun _ => either (zero_bind ?_ fun _ => zero_elim (calls_old ..) fun _ =>
      Law.calls_mono (zero_sends ..) (Nat.zero_le _)) (calls_old ..)
    unfold Engine.Setting.advance
    split
    exacts [trivial, zero_bind (zero_call rfl) fun _ => trivial]
  · exact zero_elim (calls_old ..) fun _ => zero_bind (zero_streams ..) fun _ => calls_old ..
/-- Moves of two counted kinds, where all others cost no call. -/
theorem calls_two {Z : Type} {V : Z → Type} {c' : Z → Bool} {o o' : Q → Bool} {h : (x : Q) → σ → Prog Z V (R x × σ)} {w t : ℕ}
    (hh : ∀ x s, Law.Calls c' (h x s) ((o x).toNat + w * (o' x).toNat)) {f : α × σ → Prog Z V β} (hf : ∀ y, Law.Calls c' (f y) t)
    {A : Prog Q R α} {q m : ℕ} (hq : Law.Calls o A q) (hm : Law.Calls o' A m) (s) : Law.Calls c' (A.serve h s >>= f) (q + w * m + t) := by
  induction A generalizing q m s with
  | ret a => exact Law.calls_mono (hf _) (Nat.le_add_left ..)
  | draw p k ih => exact fun b hb => ih b (hq b hb) (hm b hb) s
  | ask x k ih =>
    show Law.Calls c' ((h x s >>= fun y => (k y.1).serve h y.2) >>= f) _
    rw [LawfulMonad.bind_assoc]
    refine calls_le (hh x s) (fun y => ih y.1 (hq.2 _) (hm.2 _) y.2) ?_
    have := hq.1; have := Nat.mul_le_mul_left w hm.1
    rw [Nat.mul_sub]; omega
theorem marks : (hash κ).isH = left isH := funext fun z => by
  rcases z with (_ | _ | _ | _ | (_ | _ | _ | _ | _ | _)) | _ <;> rfl
theorem step : Step := fun Γ κ C A N h => by
  refine within_random (hash κ) ?_ (le_of_eq ?_)
  · rw [marks]
    refine zero_bind (zero_bind (calls_on (fun _ _ _ _ _ _ _ _ => trivial)) fun _ _ _ => trivial) fun y =>
      calls_two (fun x g => zero_map ?_) (fun y => ?_) (h _).1 (h _).2.1 _
    · cases x with
      | oracle x => exact zero_map (calls_one x)
      | step i n x =>
        refine either (fun r _ => calls_le (m := 0) (p := Prog.serve _ _ _) (calls_host (fun y z => ?_) (zero_map (calls_signer ..)) _)
          (fun _ => trivial) (by simp [Move.isOracle])) trivial
        cases y
        exacts [zero_map (calls_call _ le_rfl), trivial]
      | corrupt i => trivial
      | ideal i x => exact either trivial trivial
    · refine calls_add (m := 0) (calls_add (m := 0) (calls_on (zero_map (calls_add (m := 0) ?_ fun _ => trivial))) fun _ => trivial) fun _ => trivial
      exact calls_add (n := 3) (m := 1) (calls_add (n := 2) (m := 1) (calls_add (n := 1) (m := 1) (calls_one _) fun _ =>
        calls_add (m := 0) (calls_one _) fun _ => trivial) fun _ => calls_add (m := 0) (calls_one _) fun _ => trivial)
        fun ⟨_, _, _⟩ => calls_add (m := 0) (calls_one _) fun _ => trivial
  · exact congrArg (fun ν => (Env.random ν).Pr (run κ C A)) (funext fun z => by cases z <;> rfl)
theorem lead_of (h : Calls.Ranged) : Lead := fun ρ l C U s N k n a b c d κ A e f =>
  ⟨_, h ρ l C U s N k n a b c d κ A e f, step _ κ C A N f⟩
end Pingo.ReadsOn
