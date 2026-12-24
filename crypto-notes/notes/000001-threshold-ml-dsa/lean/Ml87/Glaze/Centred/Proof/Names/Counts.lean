import Ml87.Glaze.Common.Hops.Proof.ExpandA.Exact
import Ml87.Glaze.Common.Hops.Proof.Basic
import Ml87.Glaze.Centred.Proof.Names.Defs
import Ml87.Glaze.Centred.Common.Potential
-- A copy of `Glaze.Centred.Proof.Names.Counts` at the constants of ML-DSA-87.
/-! # Counts of calls, and the price of collisions -/
noncomputable section
namespace Glaze.Game.Named
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Argument.Host
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {D : Draws Γ.Δ Γ.R} {C : Finset (Party Γ.ρ)} {O σ τ α β : Type} {RO : O → Type}

/-! ## Code -/
section Code
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool} {o' : Q' → Bool}
/-- A host with one price for marked calls and one for the others. -/
theorem served_two {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {k k' m m' : ℕ} (hh : ∀ x s, (h x s).Calls o' (if o x then k else k'))
    {p : Prog Q R α} (hp : Law.Calls o p m) (hp' : Law.Calls (!o ·) p m') (s : σ) : Law.Calls o' (p.serve h s) (k * m + k' * m') := by
  induction p generalizing m m' s with
  | ret a => trivial
  | draw l f ih => exact fun b hb => ih b (hp b hb) (hp' b hb) s
  | ask x f ih =>
    refine Hop.calls_le (hh x s).law (fun r => ih r.1 (hp.2 _) (hp'.2 _) r.2) ?_
    have e := hp.1; have e' := hp'.1
    cases c : o x <;> simp only [c, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false, Nat.sub_zero] at e e' ⊢
    · obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' e'; simp [mul_add]; omega
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' e; simp [mul_add]; omega
theorem via_free {g : (x : Q) → Prog Q' R' (R x)} (hg : ∀ x, (g x).Calls o' 0) (p : Prog Q R α) (n : ℕ) : (p.via g).Calls o' n :=
  (Prog.Calls.via (k := 0) (by simpa using hg) (.none p 0)).mono (Nat.zero_le _)
theorem via_one {g : (x : Q) → Prog Q' R' (R x)} (hg : ∀ x, (g x).Calls o' (o x).toNat) {p : Prog Q R α} {n : ℕ} (hp : p.Calls o n) :
    (p.via g).Calls o' n := by simpa using Prog.Calls.via (k := 1) (by simpa using hg) hp
theorem serve_one {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, (h x s).Calls o' (o x).toNat) {p : Prog Q R α} {n : ℕ} (hp : p.Calls o n)
    (s : σ) : (p.serve h s).Calls o' n := by simpa using Prog.Calls.serve (k := 1) (by simpa using hh) hp s
theorem elim_calls {x : Option α} {p : Prog Q R β} {f : α → Prog Q R β} {n : ℕ} (h : p.Calls o n) (hf : ∀ a, (f a).Calls o n) :
    (x.elim p f).Calls o n := by cases x; exacts [h, hf _]
variable {c : Bytes ⊕ Ora₇ → Bool} {k j : ℕ}
attribute [local irreducible] each in
/-- An install, where a call of the hash costs `k`, one under basis or steer-name `j`, and the others nothing. -/
theorem install_calls (hk : ∀ y, (c (.inl y)).toNat ≤ k) (hj : ∀ z, (c (.inr z)).toNat ≤ j * (marked (O := Bytes) (.inr z)).toNat) (a r f x) :
    (install Γ a r f x).Calls c (2 ^ 19 * k + 2 * j) := by
  have hash (y) : (call (R := Two (fun _ => Out) Ora₇.Ans) (.inl y)).Calls c k := (Prog.Calls.call _).mono (hk y)
  have ora (z) : (ora₇ z).Calls c (j * (marked (O := Bytes) (.inr z)).toNat) := (Prog.Calls.call _).mono (hj z)
  have try' (ρ R x) : (trial ρ R a x).Calls c (128 * k) :=
    .bind_le (b := 0) (.bind (.each fun _ => hash _) fun _ => .bind (b := 0) (.each fun _ => .map (hash _)) fun _ => trivial)
      (fun _ => by split <;> trivial) (by omega)
  have rated (ρ R bd) : (rate ρ R a bd).Calls c (2 ^ 19 * k) :=
    .bind_le (b := 0) (.each fun _ => .bind (ora _) fun _ => try' ..) (fun _ => .ite (.map (ora _)) trivial) (by simp [marked]; omega)
  refine .ite (.bind_le (b := 2 ^ 19 * k + j) (ora _) (fun _ => .bind (elim_calls (rated ..) fun _ => trivial) fun _ => elim_calls trivial fun _ => ?_) (by simp [marked]; omega)) trivial
  exact .map ((ora _).mono (by simp [marked]))
theorem outward_calls (hv : ∀ ct x, c (.inr (.view ct x)) = false) (s : Shelf) (x : In₇ Γ) (y) : (s.outward x y).Calls c 0 := by
  unfold Shelf.outward
  split
  · trivial
  · exact .ite (.map (.call_zero (hv ..) 0)) trivial
  · trivial
theorem wrapped_calls {a} {pub : {β : Type} → Public₇ β → Prog Q R β} {below} {same : σ} {s : Shelf} {n : ℕ}
    (hi : ∀ r f k, (pub (install Γ a r f k)).Calls o n) (ho : ∀ (x : In₇ Γ) y, (pub (s.outward x y)).Calls o 0) (hb : ∀ y, Prog.Calls o (below y) n) (x) :
    (wrapped (Γ := Γ) a pub below same s x).Calls o n := by
  rcases x with t | x
  · exact .map (hb _)
  cases x <;> first | exact .map (hi ..) | exact elim_calls trivial fun _ => .bind (b := 0) (hb _) fun _ => .map (ho ..)
end Code

/-! ## The reduction -/
variable {Qa Qs Qr a b : ℕ}
theorem clerk_calls {c : Move D.scheme → Bool} (h : ∀ x, (c x).toNat ≤ if x.isOracle then a else b) (k x u) :
    (clerk C Qa Qs Qr k x u).Calls c (if x.isOracle then a else 2 ^ 20 * a + 2 * b) := by
  obtain ⟨w, g⟩ := u
  rcases x with (z | z) | ⟨i, run, x⟩ | i | ⟨l, x⟩
  · exact .map ((Prog.Calls.call _).mono (h _))
  · exact .map (elim_calls (.map (.sample _ _)) fun _ => trivial)
  · refine .ite (.bind_le (a := b) (b := 2 ^ 19 * a + b) ?_ (fun _ => .bind (b := 0) (serve_one (o := Sum.elim c fun _ => false) ?_
      (wrapped_calls (fun r f _ => ?_) (fun x y => ?_) (fun y => ?_) _) _) fun _ => trivial) (by simp [Move.isOracle]; omega)) trivial
    · unfold Clerk.pass
      split
      · exact elim_calls trivial fun _ => .ite (.map ((Prog.Calls.call _).mono (h _))) trivial
      · trivial
    · rintro (y | z) T
      exacts [.map (.call _), elim_calls (.map (.sample _ _)) fun _ => trivial]
    · refine via_one (o := Sum.elim (fun y => c (.oracle (.inl y))) fun _ => false) ?_
        ((install_calls (k := a) (j := 0) (fun y => h _) (fun _ => Nat.zero_le _) ..).mono (Nat.add_le_add_left (Nat.zero_le _) _))
      rintro (y | z) <;> exact .call _
    · refine via_one (o := Sum.elim (fun y => c (.oracle (.inl y))) fun _ => false) ?_ (outward_calls (fun _ _ => rfl) ..)
      rintro (y | z) <;> exact .call _
    · exact .map ((Prog.Calls.call _).mono ((h _).trans (Nat.le_add_left ..)))
  · trivial
  · exact .ite (.map (.sample _ _)) trivial
theorem unnamed_counted {n : Numbers} {A : Adversary (scheme₇ D) _} (h : Moves (P := above D) n.q n.qM A) (Qr : ℕ) :
    D.Counted n.unnamed (unnamed C n.Qa n.Qs Qr A) := fun _ =>
  ⟨Law.calls_map.2 (Law.calls_mono (served_two (clerk_calls (a := 1) (b := 0) (fun x => by cases x <;> rfl) _) (h _).1 (h _).2 _)
      (by simp [Numbers.unnamed])),
    Law.calls_map.2 (Law.calls_mono (served_two (clerk_calls (a := 0) (b := 1) (fun x => by cases x <;> rfl) _) (h _).1 (h _).2 _)
      (by simp [Numbers.unnamed]))⟩
open Generated in
theorem carry_calls {c : Late D.scheme → Bool} (h : ∀ x, (c x).toNat ≤ if Late.isOracle _ x then a else b) (up enter x u) :
    (Generated.carry (S := scheme₇ D) (fun y : Input D.scheme => clerk C Qa Qs Qr y.1.1.1) up enter x u).Calls c (if Late.isOracle _ x then a else 2 ^ 20 * a + 2 * b) := by
  have run (k y s) : ((clerk C Qa Qs Qr k y s).via fun z => call (R := Late.Reply D.scheme) (.inl z)).Calls c
      (if y.isOracle then a else 2 ^ 20 * a + 2 * b) := via_one (fun _ => .call _) (clerk_calls (fun x => h (.inl x)) ..)
  obtain ⟨i, s⟩ := u
  rcases x with y | y <;> rcases i with _ | i
  · cases y <;> first | trivial | exact .map (run ..)
  · exact .map (run ..)
  · exact .map ((Prog.Calls.call _).mono ((h _).trans (by simp [Late.isOracle]; omega)))
  · trivial
theorem unnamed'_counted {n : Numbers} {A : Generated.Shifter (Generated.signing D).scheme α} (h : A.Counted n) (Qr : ℕ) :
    (Generated.unnamed' C n Qr A).Counted n.unnamed := fun _ =>
  ⟨Law.calls_map.2 (Law.calls_mono (served_two (carry_calls (a := 1) (b := 0) (by rintro (x | x); (· cases x <;> rfl); rfl) _ _) (h _).1 (h _).2 _)
      (by simp [Numbers.unnamed])),
    Law.calls_map.2 (Law.calls_mono (served_two (carry_calls (a := 0) (b := 1) (by rintro (x | x); (· cases x <;> rfl); rfl) _ _) (h _).1 (h _).2 _)
      (by simp [Numbers.unnamed]))⟩

/-! ## Calls under basis and steer-name -/
theorem answer_marked (M : Model (scheme₇ D)) (x g) : (M.answer x g).Calls marked (if x.isOracle then 1 else 2) := by
  rcases x with z | ⟨i, run, x⟩ | i | ⟨l, x⟩
  · exact .map (.call_one _)
  · refine .ite (.sample_bind fun _ => .bind (b := 0) (serve_one (o := Sum.elim marked fun _ => false) ?_
      (.map (wrapped_calls (fun r f _ => ?_) (fun x y => ?_) (fun y => .map (via_free ?_ ..)) _)) _) fun _ => trivial) trivial
    · rintro (y | z) T
      exacts [.map (.call _), .sample _ _]
    · refine via_one (o := marked) ?_ (install_calls (k := 0) (j := 1) (fun y => le_rfl) (fun _ => by simp) ..)
      rintro (y | z); exact .call _; cases z <;> exact .call _
    · refine via_one (o := marked) ?_ (outward_calls (fun _ _ => rfl) ..)
      rintro (y | z); exact .call _; cases z <;> exact .call _
    · rintro (y | ⟨y, e⟩)
      · exact .call _
      · cases y <;> first | exact .call _ | cases e
  · trivial
  · rw [Model.answer]; split; exacts [.map (.sample _ _), trivial]
theorem goal_marked (M : Model (scheme₇ D)) (f g) : (M.unapproved 0 f g).Calls marked 0 :=
  .bind (b := 0) (.bind (b := 0) (via_free (fun _ => .call _) _ 0) fun _ => trivial) fun _ => trivial
theorem game_marked {q m : ℕ} {A : Adversary (scheme₇ D) _} (h : Moves (P := above D) q m A) (M : Model (scheme₇ D)) :
    Law.Calls marked (M.game C (M.unapproved 0) A) (q + 2 * m) :=
  Hop.calls_le (Hop.calls_add (via_free (fun _ => .call _) _ 0).law fun _ => served_two (answer_marked M) (h _).1 (h _).2 _)
    (fun _ => (goal_marked ..).law) (by omega)
theorem shifted_marked {n : Numbers} {A : Generated.Shifter (Generated.signing D).scheme (Forgery (types Γ))} (h : A.Counted n) (M : Model (scheme₇ D))
    (test start d e) : Law.Calls marked ((A e).serve (Generated.shifting M C start) none >>= fun r =>
      (Generated.signing D).verdict M test C d r.1 r.2) (n.q + 2 * n.qM) := by
  refine Hop.calls_le (served_two (k := 1) (k' := 2) (fun x g => ?_) (h _).1 (h _).2 _)
    (m := 0) (fun r => ?_) (by omega)
  swap
  · rcases r with ⟨f, _ | g⟩
    exacts [trivial, Hop.calls_add (n := 0) (m := 0) (goal_marked M f g).law fun _ => trivial]
  rcases x with y | y <;> rcases g with _ | g
  · cases y <;> first | trivial | exact .map (.call_one _)
  · exact .map (answer_marked ..)
  all_goals trivial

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
/-- A game with names wins as the game below does, or it finds a collision. -/
theorem pr_le (n : Numbers) {p : Prog (Hash₇ Γ) (Hashes₇ Γ) Prop} {p' : Prog _ (Hashes₃ Γ) Prop} (hp : Law.Calls marked p (n.q + 2 * n.qM))
    (tie : Tied (fun r r' => r.1 → Collides r.2.1 ∨ r'.1) (lawWith (beside (ro (glaze Γ).ν)) p (fun _ => none, fun _ => none))
      (lawWith (ro (glaze Γ).ν) p' fun _ => none)) :
    (Env.random laws₇).Pr p ≤ (Env.random (glaze Γ).ν).Pr p' + nameLoss n := by
  have host : under (ro (glaze Γ).ν) (keeps Ora₇.law) = beside (ro (glaze Γ).ν) := by
    funext x u
    rcases x with x | x
    · simp only [under, keeps, beside, lawWith_map, lawWith_call, PMF.map_comp]; rfl
    · simp only [under, keeps, beside]
      cases e : u.1 x
      · simp only [ro_none _ e, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
      · simp only [ro_some _ e, lawWith_pure, PMF.pure_map]
  have e : (Env.random laws₇).law p True = mean (lawWith (beside (ro (glaze Γ).ν)) p (fun _ => none, fun _ => none)) fun r => ind r.1 := by
    have : (Env.random laws₇).law p = (Env.random (glaze Γ).ν).law (aside Ora₇.law p) := by
      refine (Env.law_random ..).trans (.trans ?_ ((Env.law_random ..).trans (ExpandA.Swap.lazy_aside (glaze Γ).ν Ora₇.law p)).symm)
      exact congrArg (lazy · p fun _ => none) (funext fun | .inl _ => rfl | .inr _ => rfl)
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
  rw [one_mul, add_zero]; exact (mean_pure (fun _ => none) fun s => mean (lawWith (ro (glaze Γ).ν) p' s) fun r => ind r.1).symm

end Glaze.Game.Named
