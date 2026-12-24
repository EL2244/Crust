import Common.Hops.Proof.SolveBirth
import Graupel.Adaptive.Whole.Proof.MirrorOuterReal
/-! # Graupel under adaptive corruption: collisions of the hash and repeated strings -/
noncomputable section
namespace Graupel.Falls.Mirror
open Classical Finset Function Common Common.Threshold Common.Hop Graupel.Adaptive Graupel.Proof
open Common (Game Layer Nothing avg avg_pure)
open Common.Hop.Made (rest rest_eq rest_zero avg_mem)
open Graupel.Proof.Text (map_twice map_then then_map then_assoc lazy_of_fixed)
open Graupel.Out (play_le)
open scoped ENNReal
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) {Z α β : Type} {V : Z → Type}

theorem leaves_fixed (g : (z : Z) → V z) {P : α → Prop} {p : Prog Z V α} (h : Leaves P p) : ∀ a ∈ (fixed g p).support, P a := by
  induction p with
  | ret a => intro b hb; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hb; exact h
  | draw q k ih => intro b hb; obtain ⟨c, -, hc⟩ := (PMF.mem_support_bind_iff ..).1 hb; exact ih c (h c) b hc
  | ask z k ih => exact ih _ (h _)
theorem leaves_fmap {P : α → Prop} {P' : β → Prop} {p : Prog Z V α} {f : α → β} (h : Leaves P p) (hf : ∀ a, P a → P' (f a)) :
    Leaves P' (f <$> p) := leaves_bind h hf
theorem leaves_served {Q σ : Type} {R : Q → Type} {P : α → Prop} (h : (x : Q) → σ → Prog Z V (R x × σ)) {p : Prog Q R α}
    (l : Leaves P p) (s : σ) : Leaves (fun r => P r.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact l
  | draw q k ih => exact fun b => ih b (l b) s
  | ask x k ih => exact leaves_bind (leaves_true _) fun r _ => ih r.1 (l _) r.2
theorem odds_run {I Q : Type} {R : Q → Type} (L : Layer I R α Unit Nothing β) (φ : β → Bool) (A : I → Prog Q R α) :
    odds (φ <$> L.run A ()) = (lazy L.ν (play (raise (L.first ())) (fun x s => raise (L.host x s))
      (fun a s => φ <$> raise (L.last a s)) A) (fun _ => none) true).toReal := by
  rw [odds, fixed_map, Layer.run, fixed_aside, ← lazy_map, play_map]
  simp only [play, raise_bind, raise_serve]
/-- An event that reads the last state alone. -/
theorem event_state (g) (P : Real F T N → Prop) (f s) (inst : ∀ r : Read F T N, Decidable (P r.1.2)) :
    fixed g ((fun r => @decide (P r.1.2) (inst r)) <$> closing F T N f s) true ≤ PMF.pure (decide (P s)) true := by
  simp only [closing, then_map, fixed_bind, bind_true]
  exact (avg_le_avg fun _ _ => (avg_le_avg fun _ _ => (avg_le_avg fun _ _ => by exact pure_le id).trans (avg_const ..).le).trans
    (avg_const ..).le).trans (avg_const ..).le

/-! ## Collisions of the hash -/
theorem collision_le (A : Adaptive.Adversary F T N) :
    (event F T N fun r => ¬ Apart F r.1.2.hashed).chance A ≤ Adaptive.advCollision F T N A := by
  have a : raise ((Falls.toCollision F T N).first ()) = first F T N (·, []) := (raise_map ..).trans (congrArg _ (raise_lower _))
  have b : (fun x s => raise ((Falls.toCollision F T N).host x s)) = hosting F T N := funext₂ fun _ _ => raise_lower _
  rw [Adaptive.advCollision, collision]
  erw [odds_run, a, b, event, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_of_fixed _ fun g => ?_)
  refine play_le g (fun (s : Real F T N) (t : Conf F T N × List (HashInput E)) => t = (s.g, s.hashed))
    (first_le F T N (begin F T N) (·, []) g _ fun _ => rfl) (fun x s t G G' e le => ?_) (fun a s t e => ?_) A
  · cases e; rw [host, fixed_map, avg_map]; exact avg_le_avg fun r _ => le _ _ _ rfl
  · cases e
    refine (event_state F T N g (fun s => ¬ Apart F s.hashed) a s _).trans (pure_le fun h => ?_)
    simp only [Apart, not_forall] at h
    obtain ⟨a, ha, b, hb, hit, ne⟩ := h
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome
      (p := fun x : HashInput E × HashInput E => decide (x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2))).2
      ⟨(a, b), List.mem_product.2 ⟨ha, hb⟩, decide_eq_true ⟨ne, hit⟩⟩)
    exact ⟨p, hp, of_decide_eq_true (List.find?_some
      (p := fun x : HashInput E × HashInput E => decide (x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2)) hp)⟩

/-! ## Repeated strings -/
/-- A step draws a string only when it starts a batch. -/
theorem step_cases (s : State E) (r : ℕ) (x : Input) :
    Leaves (fun y => s.run r = .idle → ∀ t u a b c, y.2.run r ≠ .coinCommitted t u a b c) (step s r x) ∨
    ∃ t P, x = .start t ∧ s.run r = .idle ∧ step s r x = .draw (unif Seed) P ∧
      ∀ u, Leaves (fun y => ∃ a b c, y.2.run r = .coinCommitted t u a b c) (P u) := by
  by_cases h : s.run r = .idle
  swap; · exact .inl ((bind_pure (step s r x)) ▸ leaves_bind (leaves_true _) fun _ _ e => (h e).elim)
  have same (o : Output) : Leaves (fun y => s.run r = .idle → ∀ t u a b c, y.2.run r ≠ .coinCommitted t u a b c)
      (pure (o, s) : Code E (Output × State E)) := fun e _ _ _ _ _ e' => nomatch e.symm.trans e'
  unfold step
  rw [h] at same ⊢
  cases x
  case start t =>
    dsimp only
    split_ifs
    · refine .inr ⟨t, _, rfl, rfl, rfl, fun u _ _ _ => ⟨_, _, _, update_self ..⟩⟩
    · exact .inl (same _)
  case sign S rid I msg =>
    dsimp only
    split
    · split_ifs
      · refine .inl (leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ =>
          leaves_bind (leaves_true _) fun _ _ _ _ _ _ _ _ e => ?_)
        exact nomatch (update_self ..).symm.trans e
      · exact .inl (same _)
    · exact .inl (same _)
  all_goals exact .inl (same _)
abbrev begun (s : Real F T N) : ℕ := Adaptive.blocks F T N s.g.log
theorem host_cases (x : Move (Adaptive.scheme F T N)) (s : Real F T N) :
    Leaves (fun r => r.2.strings = s.strings ∧ begun F T N s ≤ begun F T N r.2 ∧ (begun F T N s ≤ 2 ^ 64 → begun F T N r.2 ≤ 2 ^ 64))
      (host F T N x s) ∨
    ∃ P, host F T N x s = .draw (unif Seed) P ∧ ∀ u, Leaves (fun r => r.2.strings = u :: s.strings ∧
      begun F T N s < begun F T N r.2 ∧ begun F T N r.2 ≤ 2 ^ 64) (P u) := by
  rcases x with z | ⟨i, n, x⟩ | i | ⟨_, x⟩
  · exact .inl fun _ => ⟨rfl, le_rfl, id⟩
  · unfold host
    simp only [hosting]
    by_cases h : Steps F T N s.g.log i n x
    swap
    · refine .inl ?_
      rw [if_neg h]
      refine ⟨?_, le_rfl, id⟩
      simp only [drawn]
      cases (s.g.state i).1.run n <;> rfl
    rw [if_pos h]
    have cap (o l) : Adaptive.blocks F T N (s.g.log.add (.step i n x o l)) ≤ 2 ^ 64 := by
      refine le_of_eq_of_le ?_ h.2.1.1
      rcases x with (_ | _ | _ | _ | _ | _) | _ <;> rfl
    have up (o l) : begun F T N s ≤ Adaptive.blocks F T N (s.g.log.add (.step i n x o l)) := Nat.le_add_left ..
    cases e : input (s.g.state i).1.secrets x with
    | none =>
      refine .inl ⟨?_, up _ _, fun _ => cap _ _⟩
      simp only [drawn, update_self]
      cases (s.g.state i).1.run n <;> rfl
    | some y =>
      simp only [Option.elim, map_twice]
      rcases step_cases (s.g.state i).1 n y with l | ⟨t, P, rfl, idle, e', l⟩
      · refine .inl (leaves_fmap (leaves_served _ l _) fun r hr => ⟨?_, up _ _, fun _ => cap _ _⟩)
        simp only [drawn]
        erw [update_self]
        split
        · exact (hr ‹_› _ _ _ _ _ ‹_›).elim
        · rfl
      · rw [e']
        refine .inr ⟨_, rfl, fun u => leaves_fmap (leaves_served _ (l u) _) fun r ⟨a, b, c, hr⟩ => ⟨?_, ?_, cap _ _⟩⟩
        · simp only [drawn]; erw [update_self, idle, hr]; rfl
        · obtain rfl : x = .inl (.other (.inl t)) := by
            rcases x with (_ | _ | ⟨_, _, _, _ | _⟩ | _ | _ | _) | (_ | _) <;> simp only [input] at e <;>
              first | (cases e; done) | (cases e; rfl) | (split_ifs at e; cases e)
          exact Nat.lt_add_of_pos_left (Nat.succ_pos _)
  · refine .inl ?_
    simp only [host, hosting, Model.answer]
    split_ifs
    · exact ⟨rfl, (Nat.zero_add _).ge, fun h => (Nat.zero_add _).trans_le h⟩
    · exact ⟨rfl, le_rfl, id⟩
  · exact x.elim
/-- What the strings to come can still cost. -/
def owed (c : ℝ≥0∞) (s : Real F T N) : ℝ≥0∞ := if s.strings.Nodup then
  if s.strings.length ≤ begun F T N s ∧ begun F T N s ≤ 2 ^ 64 then rest (2 ^ 64) c s.strings.length else ⊤ else 1
theorem owed_step {c : ℝ≥0∞} (hc : ∀ u, unif Seed u ≤ c) (g) (x) (s : Real F T N) :
    avg (fixed g (host F T N x s)) (fun r => owed F T N c r.2) ≤ owed F T N c s := by
  by_cases top : s.strings.Nodup ∧ ¬ (s.strings.length ≤ begun F T N s ∧ begun F T N s ≤ 2 ^ 64)
  · rw [owed, if_pos top.1, if_neg top.2]; exact le_top
  rcases host_cases F T N x s with l | ⟨P, e, l⟩
  · refine (avg_le_avg fun r hr => ?_).trans (avg_const ..).le
    obtain ⟨a, b, d⟩ := leaves_fixed g l r hr
    unfold owed
    rw [a]
    by_cases n : s.strings.Nodup
    · have v := not_not.1 fun u => top ⟨n, u⟩
      rw [if_pos n, if_pos n, if_pos v, if_pos ⟨v.1.trans b, d v.2⟩]
    · rw [if_neg n, if_neg n]
  · rw [e]
    refine (avg_bind ..).trans_le ?_
    by_cases n : s.strings.Nodup
    · have inv := not_not.1 fun u => top ⟨n, u⟩
      have lt : s.strings.length < 2 ^ 64 := by
        obtain ⟨r, hr⟩ := (fixed g (P 0)).support_nonempty
        have := leaves_fixed g (l 0) r hr; omega
      rw [owed, if_pos n, if_pos inv, rest_eq c lt]
      refine (ENNReal.tsum_le_tsum fun u => mul_le_mul_right ((avg_le_avg (F' := fun _ => (if u ∈ s.strings then 1 else 0) +
        rest (2 ^ 64) c (s.strings.length + 1)) fun r hr => ?_).trans (avg_const ..).le) _).trans ?_
      · obtain ⟨a, b, d⟩ := leaves_fixed g (l u) r hr
        unfold owed
        rw [a]
        by_cases m : u ∈ s.strings
        · rw [if_neg (fun h => (List.nodup_cons.1 h).1 m), if_pos m]; exact le_self_add
        · rw [if_pos (List.nodup_cons.2 ⟨m, n⟩), if_pos ⟨by simp only [List.length_cons]; omega, d⟩]; exact le_add_self
      · simp only [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        exact add_le_add (le_of_eq_of_le (tsum_congr fun u => by by_cases m : u ∈ s.strings <;> simp only [m, if_true, if_false])
          (avg_mem (unif Seed) hc s.strings)) le_rfl
    · rw [owed, if_neg n]
      have one (u : Seed) : avg (fixed g (P u)) (fun r => owed F T N c r.2) ≤ 1 := (avg_le_avg fun r hr => by
        rw [owed, (leaves_fixed g (l u) r hr).1, if_neg fun h => n (List.nodup_cons.1 h).2]).trans (avg_const ..).le
      exact (avg_le_avg (p := unif Seed) fun u _ => one u).trans (avg_const ..).le
set_option exponentiation.threshold 400 in
theorem strings_le (A : Adaptive.Adversary F T N) : (event F T N fun r => ¬ r.1.2.strings.Nodup).chance A ≤ 1 / 2 ^ 257 := by
  have hc (u : Seed) : unif Seed u ≤ .ofReal (1 / 2 ^ 384) := by
    rw [PMF.uniformOfFintype_apply, one_div, ENNReal.ofReal_inv_of_pos (pow_pos two_pos _), ENNReal.ofReal_pow zero_le_two,
      ENNReal.ofReal_ofNat]
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    rw [show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]
  erw [event, chance_on]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((lazy_le Query.law _ (pure false) (pure false) 0 (.ofReal (1 / 2 ^ 257))
    fun g => le_add_left ?_).trans (by simp [lazy_pure]))
  refine ((fixes _ _ _ _ _ _ _ Query.law _ _ _ _).1 g).trans_le ?_
  rw [first, fixed_map, avg_map]
  refine (avg_le_avg fun d _ => ?_).trans (avg_const ..).le
  rw [comp_apply]
  refine (val_le_falls (owed F T N (.ofReal (1 / 2 ^ 384))) (fun a s => ?_) (owed_step F T N hc g) _ _).trans ?_
  · refine (event_state F T N g (fun s => ¬ s.strings.Nodup) a s _).trans ?_
    by_cases n : s.strings.Nodup
    · simp [n]
    · rw [owed, if_neg n]; exact PMF.coe_le_one ..
  · rw [owed, if_pos (by exact List.nodup_nil), if_pos (by exact ⟨Nat.zero_le _, Nat.zero_le _⟩)]
    exact (rest_zero _ (by positivity)).trans (ENNReal.ofReal_le_ofReal (by norm_num))
end Graupel.Falls.Mirror
