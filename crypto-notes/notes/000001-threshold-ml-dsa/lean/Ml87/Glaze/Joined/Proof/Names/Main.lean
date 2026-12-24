import Ml87.Glaze.Common.Hops.Proof.ExpandA.Exact
import Ml87.Glaze.Joined.Proof.Names.Move
-- A copy of `Glaze.Joined.Proof.Names.Main` at the constants of ML-DSA-87.
/-! # Lemma N3 of proofs/glaze-centred.md: counts, collisions and the claim -/
noncomputable section
namespace Glaze.Game.Joined.Naming
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Argument.Host
open Finset hiding image
open scoped ENNReal
open Named (served_two via_free via_one serve_one elim_calls tied_until)
variable {Γ : Setting} {P : Below Γ} {C : Finset (Party Γ.ρ)} {O σ α : Type} {RO : O → Type}

/-! ## Counts -/
section Code
variable {Q : Type} {R : Q → Type} {o : Q → Bool} {c : Bytes ⊕ Ora₇ → Bool} {k j : ℕ}
attribute [local irreducible] each in
/-- An install, where a call of the hash costs `k`, one under basis or steer-name `j`, and the others nothing. -/
theorem install_calls (hk : ∀ y, (c (.inl y)).toNat ≤ k) (hj : ∀ z, (c (.inr z)).toNat ≤ j * (marked (O := Bytes) (.inr z)).toNat) (a r f x) :
    (install Γ a r f x).Calls c (2 ^ 21 * k + 2 * j) := by
  have hash (y) : (call (R := Two (fun _ => Out) Ora₇.Ans) (.inl y)).Calls c k := (Prog.Calls.call _).mono (hk y)
  have ora (z) : (ora₇ z).Calls c (j * (marked (O := Bytes) (.inr z)).toNat) := (Prog.Calls.call _).mono (hj z)
  have try' (ρ R x) : (rateTrial ρ R a x).Calls c (2048 * k) :=
    .bind_le (b := 0) (.bind (.each fun _ => hash _) fun _ => .bind (b := 0) (.each fun _ => .map (hash _)) fun _ => trivial)
      (fun _ => by split <;> trivial) (by omega)
  have rated (ρ R bd) : (rate ρ R a bd).Calls c (2 ^ 21 * k) :=
    .bind_le (b := 0) (.each fun _ => .bind (ora _) fun _ => try' ..) (fun _ => .ite (.map (ora _)) trivial) (by simp [marked]; omega)
  refine .ite (.bind_le (b := 2 ^ 21 * k + j) (ora _) (fun _ => .bind (elim_calls (rated ..) fun _ => trivial) fun _ => elim_calls trivial fun _ => ?_) (by simp [marked]; omega)) trivial
  exact .map ((ora _).mono (by simp [marked]))
theorem wrapped_calls {a} {pub : {β : Type} → Public₇ β → Prog Q R β} {below} {same : σ} {s : Shelf} {n : ℕ}
    (hi : ∀ r f k, (pub (install Γ a r f k)).Calls o n) (hb : ∀ y, Prog.Calls o (below y) n) (x) : (wrapped (P := P) a pub below same s x).Calls o n := by
  rcases x with t | x
  · exact .map (hb _)
  cases x <;> first | exact .map (hi ..) | exact elim_calls trivial fun _ => .map (hb _)
end Code
variable {Qa Qs a b : ℕ}
theorem clerk_calls {c : Move P.scheme → Bool} (h : ∀ x, (c x).toNat ≤ if x.isOracle then a else b) (k x u) :
    (clerk C Qa Qs k x u).Calls c (if x.isOracle then a else 2 ^ 21 * a + b) := by
  obtain ⟨w, T, s⟩ := u
  rcases x with (z | z) | ⟨i, run, x⟩ | i | ⟨l, x⟩
  · exact .map ((Prog.Calls.call _).mono (h _))
  · exact .map (elim_calls (.map (.sample _ _)) fun _ => trivial)
  · refine .ite (.bind (b := 0) (serve_one (o := Sum.elim c fun _ => false) ?_ (wrapped_calls (fun r f _ => ?_) (fun y => ?_) _) _) fun _ => trivial) trivial
    · rintro (y | z) T
      exacts [.map (.call _), elim_calls (.map (.sample _ _)) fun _ => trivial]
    · refine via_one (o := Sum.elim (fun y => c (.oracle (.inl y))) fun _ => false) ?_
        ((install_calls (k := a) (j := 0) (fun y => h _) (fun _ => Nat.zero_le _) ..).mono (Nat.add_le_add_left (Nat.zero_le _) _))
      rintro (y | z) <;> exact .call _
    · exact .map ((Prog.Calls.call _).mono ((h _).trans (Nat.le_add_left ..)))
  · trivial
  · exact .map ((Prog.Calls.call _).mono ((h _).trans (Nat.le_add_left ..)))
theorem unnamed_counted {n : Numbers} {A : Adversary (scheme₇ P) α} (h : Moves n A) : Moves n.unnamed (unnamed C n.Qa n.Qs A) := fun _ =>
  ⟨Law.calls_map.2 (Law.calls_mono (served_two (clerk_calls (a := 1) (b := 0) (fun x => by cases x <;> rfl) _) (h _).1 (h _).2 _)
      (by simp [Numbers.unnamed]; omega)),
    Law.calls_map.2 (Law.calls_mono (served_two (clerk_calls (a := 0) (b := 1) (fun x => by cases x <;> rfl) _) (h _).1 (h _).2 _)
      (by simp [Numbers.unnamed]))⟩
theorem answer_marked (M : Model (scheme₇ P)) (x g) : (M.answer x g).Calls marked (if x.isOracle then 1 else 2) := by
  have free {γ : Type} (q : Prog (Bytes ⊕ P.O) (Two (fun _ => Out) P.RO) γ) (n) : (onOracles (Ask := Ora₇) (Ans := Ora₇.Ans) q).Calls marked n := via_free (fun _ => .call _) _ n
  rcases x with z | ⟨i, run, x⟩ | i | ⟨l, x⟩
  · exact .map (.call_one _)
  · refine .ite (.sample_bind fun _ => .bind (b := 0) (serve_one (o := Sum.elim marked fun _ => false) ?_
      (.map (wrapped_calls (fun r f _ => ?_) (fun y => via_free ?_ ..) _)) _) fun _ => trivial) trivial
    · rintro (y | z) T
      exacts [.map (.call _), free ..]
    · refine via_one (o := marked) ?_ (install_calls (k := 0) (j := 1) (fun y => le_rfl) (fun _ => by simp) ..)
      rintro (y | z); exact .call _; cases z <;> exact .call _
    · rintro (y | y) <;> exact .call _
  · trivial
  · rw [Model.answer]; split; exacts [.map (free ..), trivial]
theorem game_marked {n : Numbers} {A : Adversary (scheme₇ P) _} (h : Moves n A) (M : Model (scheme₇ P)) :
    Law.Calls marked (M.game C (M.unapproved 0) A) (n.q + 2 * n.qM) :=
  Hop.calls_le (Hop.calls_add (via_free (fun _ => .call _) _ 0).law fun _ => served_two (answer_marked M) (h _).1 (h _).2 _)
    (fun _ => Prog.Calls.law (.bind (b := 0) (.bind (b := 0) (via_free (fun _ => .call _) _ 0) fun _ => trivial) fun _ => trivial)) (by omega)

/-! ## Collisions -/
theorem collides_le (H : (z : O) → σ → PMF (RO z × σ)) {p : Prog (O ⊕ Ora₇) (Two RO Ora₇.Ans) α} {N : ℕ} (hp : Law.Calls marked p N) (s : σ) :
    mean (lawWith (beside H) p (fun _ => none, s)) (fun r => ind (Collides r.2.1)) ≤ N * (N * (2 ^ 512)⁻¹) := by
  have mark {z v d} (e : digestAt z v = some d) : marked (O := O) (.inr z) = true := by cases z <;> first | rfl | cases e
  have := mean_lawWith_le_calls (h := beside H) (Ψ := fun u => ind (Collides u.1)) (δ := N * (2 ^ 512)⁻¹)
    (Inv := fun m u => ∃ S : Finset Dig, #S + m ≤ N ∧ ∀ z v d, u.1 z = some v → digestAt z v = some d → d ∈ S)
    (fun x u m l ⟨S, c, i⟩ r hr => ?_) (fun x u m l ⟨S, c, i⟩ => ?_) hp hp (s := (fun _ => none, s)) ⟨∅, by simp, nofun⟩
  · rwa [ind_neg (p := Collides _) (by rintro ⟨_, _, _, _, _, _, e, _⟩; cases e), zero_add] at this
  · rcases x with x | x <;> obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    · exact ⟨S, by omega, i⟩
    have old (z v d) (e : y.2 z = some v) (k : digestAt z v = some d) : d ∈ S ∨ digestAt x y.1 = some d := by
      rw [(mem_ro _ hy).1] at e
      by_cases n : z = x
      · subst n; rw [update_self] at e; cases e; exact .inr k
      · rw [update_of_ne n] at e; exact .inl (i z v d e k)
    cases e : digestAt x y.1 with
    | none => exact ⟨S, by omega, fun z v d a b => (old z v d a b).resolve_right (e ▸ nofun)⟩
    | some d' =>
      rw [mark e] at l ⊢
      have := card_insert_le d' S
      exact ⟨insert d' S, by simp only [Bool.toNat_true] at l ⊢; omega, fun z v d a b =>
        mem_insert.2 ((old z v d a b).symm.imp_left fun k => Option.some.inj (k.symm.trans e))⟩
  · rcases x with x | x
    · simp only [beside, mean_map, mean_const]; exact le_self_add
    rw [beside, mean_map]
    cases e : u.1 x with
    | some v => rw [ro_some _ e, mean_pure]; exact le_self_add
    | none =>
      rw [ro_none _ e, mean_map]
      refine (mean_le_add_bad _ (g' := fun _ => ind (Collides u.1)) (B := fun v => ∃ d ∈ S, digestAt x v = some d) (fun _ => ind_le_one _)
        fun v _ b => ind_mono ?_).trans ?_
      · rintro ⟨z, z', w, w', d, n, e₁, e₂, k₁, k₂⟩
        dsimp only at e₁ e₂
        by_cases m : z = x
        · subst m; rw [update_self] at e₁; rw [update_of_ne n.symm] at e₂; cases e₁; exact (b ⟨d, i _ _ _ e₂ k₂, k₁⟩).elim
        rw [update_of_ne m] at e₁
        by_cases m' : z' = x
        · subst m'; rw [update_self] at e₂; cases e₂; exact (b ⟨d, i _ _ _ e₁ k₁, k₂⟩).elim
        rw [update_of_ne m'] at e₂; exact ⟨z, z', w, w', d, n, e₁, e₂, k₁, k₂⟩
      rw [mean_const]
      refine add_le_add_right ?_ _
      have hit : mean (Common.unif Dig) (fun v => ind (∃ d ∈ S, some v = some d)) ≤ 1 * (N * (2 ^ 512)⁻¹) := by
        rw [one_mul]
        refine (mean_ind_mono _ fun v _ ⟨d, m, e⟩ => ?_).trans (mean_ind_mem_le (Common.unif Dig) (ε := (2 ^ 512)⁻¹) (fun a => by rw [unif_apply, card_Dig]) S N
          (by rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast le_self_add.trans c))
        cases e; exact m
      cases x with
      | basis | name => exact hit.trans_eq (congrArg (· * _) Nat.cast_one.symm)
      | _ => exact (mean_le _ fun _ _ => (ind_neg (by rintro ⟨_, _, ⟨⟩⟩)).le).trans zero_le
/-- The laws of the oracles below. -/
def laws (P : Below Γ) : (z : Bytes ⊕ P.O) → PMF (Two (fun _ => Out) P.RO z) | .inl _ => Common.unif Out | .inr z => P.ν z
theorem env_eq : P.world.env = Env.random (laws P) := congrArg Env.random (funext fun | .inl _ => rfl | .inr _ => rfl)
/-- A game with names wins as the game below does, or it finds a collision. -/
theorem pr_le (n : Numbers) {p : Prog (Hash₇ P) (Hashes₇ P) Prop} {p' : Prog (Bytes ⊕ P.O) (Two (fun _ => Out) P.RO) Prop} (hp : Law.Calls marked p (n.q + 2 * n.qM))
    (tie : Tied (fun r r' => r.1 → Collides r.2.1 ∨ r'.1) (lawWith (beside (ro (laws P))) p (fun _ => none, fun _ => none))
      (lawWith (ro (laws P)) p' fun _ => none)) :
    (Env.random (laws₇ P)).Pr p ≤ (Env.random (laws P)).Pr p' + nameLoss n := by
  have host : under (ro (laws P)) (keeps Ora₇.law) = beside (ro (laws P)) := by
    funext x u
    rcases x with x | x
    · simp only [under, keeps, beside, lawWith_map, lawWith_call, PMF.map_comp]; rfl
    · simp only [under, keeps, beside]
      cases e : u.1 x
      · simp only [ro_none _ e, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
      · simp only [ro_some _ e, lawWith_pure, PMF.pure_map]
  have e : (Env.random (laws₇ P)).law p True = mean (lawWith (beside (ro (laws P))) p (fun _ => none, fun _ => none)) fun r => ind r.1 := by
    have : (Env.random (laws₇ P)).law p = (Env.random (laws P)).law (aside Ora₇.law p) := by
      refine (Env.law_random ..).trans (.trans ?_ ((Env.law_random ..).trans (ExpandA.Swap.lazy_aside (laws P) Ora₇.law p)).symm)
      exact congrArg (lazy · p fun _ => none) (funext fun | .inl (.inl _) => rfl | .inl (.inr _) => rfl | .inr _ => rfl)
    rw [this, Env.law_true, ← host]
    exact (mean_pure ..).trans ((mean_lawWith_map ..).trans (mean_lawWith_serve ..))
  have loss : ((n.q + 2 * n.qM : ℕ) : ℝ≥0∞) * ((n.q + 2 * n.qM : ℕ) * (2 ^ 512)⁻¹) = .ofReal (nameLoss n) := by
    rw [← ENNReal.ofReal_toReal (a := _ * _) (by finiteness), nameLoss]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
    push_cast; rw [sq, div_eq_mul_inv, mul_assoc]
  refine toReal_le_add_ofReal (PMF.apply_ne_top _ _) (by unfold nameLoss; positivity) ?_
  rw [e, ← loss, Env.law_true]
  refine (mean_le_add_bad _ (g' := fun r : Prop × Table₇ × _ => ind (r.1 ∧ ¬ Collides r.2.1)) (B := fun r => Collides r.2.1) (fun _ => ind_le_one _)
    fun r _ b => ind_mono fun h => ⟨h, b⟩).trans (add_le_add ?_ (collides_le _ hp _))
  refine (tie _ (fun r => ind r.1) (fun _ => ind_le_one _) fun r r' i => ind_mono fun h => (i h.1).resolve_left h.2).trans (le_of_eq ?_)
  rw [one_mul, add_zero]; exact (mean_pure (fun _ => none) fun s => mean (lawWith (ro (laws P)) p' s) fun r => ind r.1).symm

/-! ## The claim -/
/-- From any start and any tables, the game with names wins as the game below does, or names collide. -/
theorem run_tied (H : (z : Bytes ⊕ P.O) → σ → PMF (Two (fun _ => Out) P.RO z × σ)) {a : Rho × Mat} (p : Prog (Move (scheme₇ P)) Move.Reply (Forgery (types Γ))) {u v} (rel : Rel C a u v) :
    Tied (fun r r' => r.1 → Collides r.2.1 ∨ r'.1)
      (lawWith (beside H) (p.serve (model₇ P Qa Qs).answer u.1 >>= fun r => (model₇ P Qa Qs).unapproved 0 r.1 r.2) u.2)
      (lawWith H ((p.serve (clerk C Qa Qs a) v.1).serve (P.model Qa Qs).answer v.2.1 >>= fun r => (P.model Qa Qs).unapproved 0 r.1.1 r.2) v.2.2) := by
  rw [lawWith_seq, lawWith_seq, lawWith_serve, lawWith_serve, lawWith_serve, PMF.map_comp, PMF.bind_map, PMF.bind_map]
  refine Tied.seq (tied_until (Bad := fun u => Collides u.2.1) (move_tied H) (fun x s b r hr => ?_) p rel) fun r r' e => ?_
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact b.grow (beside_grows _ _ _ y hy)
  obtain b | ⟨e, rel⟩ := e
  · exact Tied.imp (Tied.left (Coupled.of_forall (Rel := fun _ _ => True) _ fun _ _ _ => trivial)) fun y _ m _ =>
      .inl (b.grow (beside_grows _ _ _ y m.2))
  obtain ⟨f, g₇, T, s⟩ := r
  obtain ⟨f', w, g, s'⟩ := r'
  have e' := rel.base
  dsimp only at e e'; subst e e'
  simp only [comp_def, Model.unapproved, Model.forged, Model.valid, bind_pure_comp, lawWith_map, side, PMF.map_comp]
  exact Tied.maps _ fun y _ m => .inr ⟨⟨m.1.1, (rel.logs.won ⟨m.1.2, m.2⟩).1⟩, (rel.logs.won ⟨m.1.2, m.2⟩).2⟩
theorem _root_.Glaze.Game.Joined.names : Names := fun Γ P C n A h => by
  refine ⟨?_, unnamed_counted h⟩
  have e : P.advantage n.unnamed C (unnamed C n.Qa n.Qs A) = (Env.random (laws P)).Pr ((P.model n.Qa n.Qs).game C
    ((P.model n.Qa n.Qs).unapproved 0) (unnamed C n.Qa n.Qs A)) := congrArg (Env.Pr · _) env_eq
  rw [e]
  refine pr_le n (game_marked h _) ?_
  simp only [Model.game, Model.play, LawfulMonad.bind_assoc, unnamed, serve_map, bind_map_left]
  rw [lawWith_seq, lawWith_seq, side, lawWith_map, PMF.map_comp, PMF.bind_map]
  refine Tied.both _ fun x _ => ?_
  simp only [comp_def, apply_ite (Option.map _), Option.map_some, Option.map_none]
  exact run_tied _ _ (u := (_, _, _)) (v := (_, _, _)) ⟨rfl, rfl, rfl, .start _, fun i _ => ⟨rfl, nofun⟩, rfl⟩

end Glaze.Game.Joined.Naming
