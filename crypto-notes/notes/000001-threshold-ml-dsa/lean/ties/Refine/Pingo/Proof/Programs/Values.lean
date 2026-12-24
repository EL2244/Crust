import Refine.Pingo.Statement.Programs
import Refine.Pingo.Proof.Draws.Joined
import JointTest.Proof.NonceRound
import Pingo.Game.Drawn.Programs
/-! # The values of the integer programs are values of the model's draws -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Refine.Glaze (firstKept draws)
open _root_.Pingo.Game (mem_bits mem_each)
namespace Pg

theorem into_given {β : Type} {p : PMF β} {test : β → Prop} {y} (h : y ∈ p.support) (t : test y) : y ∈ (Common.given p test).support := by
  unfold Common.given
  rw [dif_pos ⟨y, t, h⟩]
  exact (PMF.mem_support_filter_iff _).2 ⟨t, h⟩

/-- What the model's programs keep of a latent of the code. -/
def kept (l : glaze.latent.Latent) (h : (Fin 257 → ℤ) × ℤ × (Fin 257 → ℤ)) : Prop :=
  h.2.1 = l.rho.val ∧ h.2.2 = fun t => (l.g.val[t.val]!).val

/-- The clause radius of Agree at the model's programs. -/
theorem radius_programs (r D tw vec) (l h) (k : kept l h) : l.rho.val ∈ ((Scores.programs r D tw vec).radius h).support :=
  (PMF.mem_support_pure_iff ..).2 k.1.symm

theorem mod_bits (a n : ℕ) : (((a % 2 ^ n : ℕ) : ℤ)) ∈ (Scores.bits n).support :=
  mem_bits.2 ⟨by positivity, by exact_mod_cast Nat.mod_lt _ (by positivity)⟩

/-- The clause score of Agree at the model's programs, on any stream. -/
theorem score_programs (Γ : Family) (D tw vec) (x : Part) (l h c f i v i') (k : kept l h)
    (e : Signer.scoreOf Γ x.kappa c l f i = some (some v, i')) :
    ∃ h', (v, h') ∈ ((Scores.programs Γ.row D tw vec).score x (World.pickOf c).c h).support ∧ kept l h' := by
  refine ⟨h, ?_, k⟩
  unfold Signer.scoreOf at e
  dsimp only at e
  split_ifs at e with room
  · obtain ⟨u, hu, e⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨j, hj, -⟩ := Refine.Glaze.firstKept_mem hu
    split_ifs at hj with kp
    obtain ⟨u1, u2⟩ := u
    cases hj
    cases e
    refine (PMF.mem_support_map_iff ..).2 ⟨_, ?_, rfl⟩
    rw [k.2]
    refine (PMF.mem_support_map_iff ..).2 ⟨tried (read f j 28), into_given ?_ kp, rfl⟩
    refine (PMF.mem_support_bind_iff ..).2 ⟨_, mod_bits _ 70, (PMF.mem_support_bind_iff ..).2 ⟨_, mod_bits _ 70,
      (PMF.mem_support_bind_iff ..).2 ⟨_, mod_bits _ 80, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩⟩
  · cases e

theorem num_lt (b : Bytes) : number b < 256 ^ b.length := by
  have := Nat.ofDigits_lt_base_pow_length (b := 256) (l := b.map Fin.val) (by norm_num) fun d hd => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hd; exact x.isLt
  simpa [number] using this
theorem num_bits (b : Bytes) (n : ℕ) (h : 8 * b.length ≤ n) : ((number b : ℕ) : ℤ) ∈ (Scores.bits n).support := by
  refine mem_bits.2 ⟨by positivity, ?_⟩
  have h1 := num_lt b
  have h2 : 256 ^ b.length ≤ 2 ^ n := by
    calc 256 ^ b.length = 2 ^ (8 * b.length) := by rw [pow_mul]; rfl
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) h
  exact_mod_cast h1.trans_le h2

/-- The radius that is kept is one that the model's program can give. -/
theorem radius_at (l f i r) (h : radiusAt l f i = some r) : r.1 ∈ (Scores.radiusProgram l).support := by
  obtain ⟨j, hj, -⟩ := Refine.Glaze.firstKept_mem h
  dsimp only at hj
  split_ifs at hj with kp
  have e := Option.some.inj hj
  refine (PMF.mem_support_map_iff ..).2 ⟨(r.1, ((number ((read f j 31).drop 16) : ℕ) : ℤ)), into_given ?_ (by rw [← e]; exact kp), rfl⟩
  refine (PMF.mem_support_bind_iff ..).2 ⟨_, num_bits ((read f j 31).take 16) 128 (by simp [Mldsa.read]), (PMF.mem_support_bind_iff ..).2
    ⟨_, num_bits ((read f j 31).drop 16) 120 (by simp [Mldsa.read]), (PMF.mem_support_pure_iff ..).2 (by rw [← e])⟩⟩

theorem draws_all {α : Type} {draw : ℕ → Option (α × ℕ)} {P : α → Prop} (hP : ∀ j y, draw j = some y → P y.1) :
    ∀ {n i p}, draws draw n i = some p → ∀ a ∈ p.1, P a := by
  intro n
  induction n with
  | zero => intro i p h; cases h; simp
  | succ n ih =>
    intro i p h
    rw [draws] at h
    cases e : draws draw n i with
    | none => simp [e] at h
    | some q =>
      cases e' : draw q.2 with
      | none => simp [e, e'] at h
      | some r =>
        simp [e, e'] at h
        rw [← h]
        intro a ha
        rcases List.mem_append.1 ha with ha | ha
        · exact ih e a ha
        · rw [List.mem_singleton.1 ha]; exact hP _ _ e'

/-- The direction that is drawn is one that the model's program can give. -/
theorem direction_at (f i y) (h : directionAt f i = some y) : y.1 ∈ Scores.hatLaw.support := by
  unfold directionAt at h
  obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.1 h
  cases h
  obtain ⟨j, hj, -⟩ := Refine.Glaze.firstKept_mem hv
  split_ifs at hj with kp
  have e := Option.some.inj hj
  have len := Refine.Glaze.draws_length hp
  have all := draws_all (P := fun a => InRing a ∧ ∃ b, a = pointOf b) (fun j y e => by
    obtain ⟨k, hk, -⟩ := Refine.Glaze.firstKept_mem e
    split_ifs at hk with kq
    have := Option.some.inj hk
    exact ⟨this ▸ kq, _, this.symm⟩) hp
  rw [asPrinted.1]
  refine (PMF.mem_support_bind_iff ..).2 ⟨v.1, into_given (mem_each.2 fun t => ?_) (e ▸ kp), (PMF.mem_support_bind_iff ..).2
    ⟨fun t => p.1[t.val]!, mem_each.2 fun t => ?_, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩
  · rw [← e]; exact num_bits _ 192 (by simp only [List.length_take]; omega)
  · have m : p.1[t.val]! ∈ p.1 := by
      rw [getElem!_pos p.1 t.val (by rw [len]; exact t.2)]; exact List.getElem_mem _
    obtain ⟨ring, b, hb⟩ := all _ m
    refine into_given ?_ ring
    rw [hb]
    exact (PMF.mem_support_bind_iff ..).2 ⟨_, mod_bits _ 105, (PMF.mem_support_bind_iff ..).2 ⟨_, mod_bits _ 105,
      (PMF.mem_support_pure_iff ..).2 rfl⟩⟩

/-- The values of Fix on a stream are values of the model's program. -/
theorem fix_at (r D tw vec f i y) (h : fixAt f i = some y) :
    ((Pingo.leafOf y.1.2.1 y.1.2.2, (y.1.1, 0, 0)) : _ × (Scores.programs r D tw vec).Held) ∈ (Scores.programs r D tw vec).fix.support := by
  obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 h
  refine (PMF.mem_support_bind_iff ..).2 ⟨d.1, direction_at f i d hd, (PMF.mem_support_bind_iff ..).2
    ⟨_, (PMF.mem_support_map_iff ..).2 ⟨fun t => .ofNat _ (number (read f (d.2 + 4 * t) 4)), PMF.mem_support_uniformOfFintype _, rfl⟩,
      (PMF.mem_support_bind_iff ..).2 ⟨_, num_bits (read f (d.2 + 1028) 4) 32 (by simp [Mldsa.read]), (PMF.mem_support_pure_iff ..).2 ?_⟩⟩⟩
  refine Prod.ext (funext fun e => ?_) rfl
  cases e <;> rfl

theorem fold_keeps (P : ℕ → ℤ → Prop) (p : ℕ) : ∀ (now : List (ℕ × Option ℤ)) (o : ℕ → ℤ), (∀ x ∈ now, ∀ v, x.2 = some v → P x.1 v) →
    (P p (o p) ∨ ∃ x ∈ now, x.1 = p ∧ x.2.isSome) → P p (now.foldl (fun o x => x.2.elim o (Function.update o x.1)) o p)
  | [], o, _, h => by simpa using h
  | (a, none) :: l, o, hP, h => by
    refine fold_keeps P p l o (fun x hx => hP x (List.mem_cons_of_mem _ hx)) ?_
    rcases h with h | ⟨x, hx, e, s⟩
    · exact .inl h
    · rcases List.mem_cons.1 hx with rfl | hx
      · cases s
      · exact .inr ⟨x, hx, e, s⟩
  | (a, some v) :: l, o, hP, h => by
    refine fold_keeps P p l (Function.update o a v) (fun x hx => hP x (List.mem_cons_of_mem _ hx)) ?_
    by_cases e : p = a
    · subst e; left; rw [Function.update_self]; exact hP _ List.mem_cons_self v rfl
    · rcases h with h | ⟨x, hx, e', s⟩
      · left; rwa [Function.update_of_ne e]
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact absurd e'.symm e
        · exact .inr ⟨x, hx, e', s⟩

def Inv (P : ℕ → ℤ → Prop) (q : Queue) : Prop :=
  q.pos ≤ q.line.length ∧ ∀ p < 2816, p ∈ q.line.drop q.pos ∨ P p (q.out p)

theorem inv_step (P : ℕ → ℤ → Prop) (t : ℕ → ℕ → ℕ → Option ℤ) (ht : ∀ p a l v, t p a l = some v → P p v) (q : Queue) (h : Inv P q) :
    Inv P (q.step t) := by
  obtain ⟨h1, h2⟩ := h
  set now := ((q.line.drop q.pos).take 4).mapIdx fun l p => (p, t p q.turn l) with hnow
  have ln : now.length = min 4 (q.line.length - q.pos) := by simp [hnow]
  have good : ∀ x ∈ now, ∀ v, x.2 = some v → P x.1 v := by
    intro x hx v e
    obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hx
    exact ht _ _ _ _ e
  have le : q.pos + now.length ≤ q.line.length := by omega
  refine ⟨by show q.pos + now.length ≤ (q.line ++ _).length; rw [List.length_append]; omega, fun p hp => ?_⟩
  show p ∈ (q.line ++ (now.filter (·.2.isNone)).map (·.1)).drop (q.pos + now.length) ∨
    P p (now.foldl (fun o x => x.2.elim o (Function.update o x.1)) q.out p)
  rw [List.drop_append_of_le_length le]
  rcases h2 p hp with m | m
  · rw [← List.take_append_drop 4 (q.line.drop q.pos)] at m
    rcases List.mem_append.1 m with m | m
    · obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 m
      have mem : (p, t p q.turn i) ∈ now := List.mem_mapIdx.2 ⟨i, hi, by rw [e]⟩
      cases c : t p q.turn i with
      | none => exact .inl (List.mem_append_right _ (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨mem, by simp [c]⟩, rfl⟩))
      | some v => exact .inr (fold_keeps P p now _ good (.inr ⟨_, mem, rfl, by simp [c]⟩))
    · left
      refine List.mem_append_left _ ?_
      have : 4 < q.line.length - q.pos := by
        have := List.length_pos_of_mem m
        simp only [List.length_drop] at this; omega
      rw [List.drop_drop] at m
      rwa [show q.pos + now.length = q.pos + 4 by omega]
  · exact .inr (fold_keeps P p now _ good (.inl m))

theorem try_mem (s c a l v) (h : tryAt s c a l = some v) :
    v ∈ (JointTest.rounded ((c : ℝ) / 2 ^ 64) (Scores.keepOf c)).support := by
  unfold tryAt at h
  dsimp only at h
  obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
  split_ifs at h with k
  cases h
  have pos : 0 < Scores.keepOf c y := by
    by_contra n
    have := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℝ) ≤ 2 ^ 80 by positivity) (not_lt.1 n)
    exact absurd (k.trans_le this) (not_lt.2 (Nat.cast_nonneg _))
  refine (PMF.mem_support_map_iff ..).2 ⟨(some y, true), into_given ?_ rfl, by rw [asPrinted.2.2.1]; rfl⟩
  refine (PMF.mem_support_bind_iff ..).2 ⟨some y, (PMF.mem_support_map_iff ..).2 ⟨_, PMF.mem_support_uniformOfFintype _, hy⟩,
    (PMF.mem_support_bind_iff ..).2 ⟨true, ?_, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩
  rw [PMF.mem_support_iff, JointTest.Proof.flip_true]
  exact (ENNReal.ofReal_pos.2 (lt_min pos one_pos)).ne'

/-- Each value of the code's rounding is one that the model's rounding can give at its centre. -/
theorem rounding_mem (s c y) (h : rounding s c = some y) (i) :
    y i ∈ (JointTest.rounded ((c i : ℝ) / 2 ^ 64) (Scores.keepOf (c i))).support := by
  unfold rounding at h
  dsimp only at h
  split_ifs at h with e
  cases h
  let P (p : ℕ) (v : ℤ) : Prop := let x := if h : p < 11 * 256 then c ⟨p, h⟩ else 0
    v ∈ (JointTest.rounded ((x : ℝ) / 2 ^ 64) (Scores.keepOf x)).support
  have all (n : ℕ) : Inv P ((Queue.step fun p => tryAt s (if h : p < 11 * 256 then c ⟨p, h⟩ else 0))^[n] ⟨List.range 2816, 0, 0, 0⟩) := by
    induction n with
    | zero => exact ⟨Nat.zero_le _, fun p hp => .inl (by simp only [Function.iterate_zero, id, List.drop_zero]; exact List.mem_range.2 hp)⟩
    | succ n ih => rw [Function.iterate_succ_apply']; exact inv_step P _ (fun p a l v => try_mem _ _ _ _ _) _ ih
  have := (all (Nat.find e)).2 i.val i.2
  rw [(Nat.find_spec e).2, List.drop_length] at this
  rcases this with m | m
  · cases m
  · simpa only [P, dif_pos i.2] using m

theorem retry_mem {α : Type} (t : ℕ → Option (α × ℕ)) (k : α → Prop) (i y) (h : Refine.Glaze.retry t k i = some y) :
    k y.1 ∧ ∃ j, t j = some y := by
  unfold Refine.Glaze.retry at h
  split_ifs at h with e
  obtain ⟨x, hx, kx⟩ := Nat.find_spec e
  rw [Option.mem_def, h, Option.some.injEq] at hx
  subst hx
  obtain ⟨j, -, h⟩ := Option.bind_eq_some_iff.1 h
  exact ⟨kx, j, h⟩
theorem two_some {α β : Type} (a : Option α) (R : α → Option β) (k : α → ℕ) {x} (h : (do let n ← a; pure (← R n, k n) : Option (β × ℕ)) = some x) :
    ∃ n, a = some n ∧ R n = some x.1 := by
  obtain ⟨n, hn, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.1 h
  cases h
  exact ⟨n, hn, hz⟩

set_option linter.constructorNameAsVariable false in
/-- The nonce of the code's program is one that the model's program can give. -/
theorem nonce_at (r S A g f i y) (h : nonceAt r S A g f i = some y) :
    y.1 ∈ (JointTest.programNonce (JointTest.images A) (Scores.sampled r) (fun n i => (centreBy r S g n i : ℝ) / 2 ^ 64)
      fun n i => Scores.keepOf (centreBy r S g n i)).support := by
  obtain ⟨kx, j, h⟩ := retry_mem _ _ _ _ h
  obtain ⟨n, hn, hz⟩ := two_some (firstKept 64 (baseOf r) f j) (fun n => rounding (read f n.2 64) (centreBy r S g n.1)) (fun n => n.2 + 64) h
  beta_reduce at kx
  generalize JointTest.images A = I at kx ⊢
  unfold JointTest.programNonce
  refine into_given (test := fun y => I.image y ∈ I.good) ((PMF.mem_support_bind_iff ..).2 ⟨n.1, ?_, ?_⟩) kx
  · obtain ⟨k, hk, -⟩ := Refine.Glaze.firstKept_mem hn
    obtain ⟨p, hp, e⟩ := Option.map_eq_some_iff.1 hk
    rw [asPrinted.2.1]
    exact (PMF.mem_support_map_iff ..).2 ⟨some p, into_given ((PMF.mem_support_map_iff ..).2
      ⟨_, PMF.mem_support_uniformOfFintype _, hp⟩) rfl, e⟩
  · refine (PMF.mem_support_map_iff ..).2 ⟨fun k => y.1 ((Fintype.equivFin _).symm k), mem_each.2 fun k => rounding_mem _ _ _ hz _, ?_⟩
    funext k; simp

/-- The clause commit of Agree at the model's programs, on values: radius, latent and nonce of the code's programs, on the shape of the part. -/
theorem commit_programs (r D tw vec A) (x : Part) (w : tw.W) (a hat : Fin 257 → ℤ) (u : ℤ) (f i l y)
    (hl : latentAt hat u (tw.shift w) (vec w) f i = some l)
    (hy : nonceAt r ⟨D, Scores.scaledRest D x, Scores.inv x.kappa, Scores.phi r D (Scores.scaledRest D x) x.kappa⟩ A l.1.2.2 f l.2 = some y) :
    ((y.1, (hat, l.1.2.1, l.1.2.2)) : _ × (Scores.programs r D tw vec).Held) ∈
      ((Scores.programs r D tw vec).commit A x w (Pingo.leafOf a u) (hat, 0, 0)).support := by
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hl
  have n := nonce_at _ _ _ _ _ _ _ hy
  rw [← asPrinted.2.2.2] at n
  exact (PMF.mem_support_bind_iff ..).2 ⟨q.1, radius_at _ _ _ _ hq, (PMF.mem_support_bind_iff ..).2 ⟨y.1, n, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩

end Pg

end Refine.Pingo
