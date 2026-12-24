import MoulinUnaided.Proof.EngineWire.JoinCalls
import MoulinUnaided.Proof.EngineWire.Names
/-! # The real engine under the scheme over the board -/
noncomputable section
namespace MoulinUnaided.JoinedReal
open Common Common.Threshold Moulin Classical Function MoulinUnaided.Joined
open Moulin.Engine (Rules Crs Face Mid Top Mode World inTop family below crs)
open EngineWire (Limits naming compile)
open EngineWire.Join (netMark)
section
variable {G : Engine.Setup} {α : Type}
/-- The engine's theorem with shared matrices and a written draw. -/
theorem sharedDrawn (K : Engine.Rest G α) (D : Engine.Draw K) (ρ : Rules G) (ν : Engine.Shared.Naming G) (A) (hG : G.Ok) (hν : ν.Ok)
    (hρ : ρ.Ok) (h : D.Right ρ.lay) : let P := D.after ρ.lay
    (Engine.Shared.game ν ρ P).chance A ≤ Engine.Shared.trapdoorTerms ν ρ P A + Engine.soundnessError ρ.nb +
      Engine.factor ρ.nb * (Engine.Shared.hidingTerms ν ρ P A + P.ideal.chance ((Engine.Shared.simulator ν ρ).run A)) := by
  refine Engine.Shared.realizes G K.face α ν (D.after ρ.lay) ρ A hG hν hρ ?_
  obtain ⟨base, coins, takes, rules, last⟩ := K.lawful ρ.lay
  refine ⟨base, coins, takes, ?_, last⟩
  have e : (D.after ρ.lay).upper.answer = (K.after ρ.lay).upper.answer :=
    funext fun x => funext fun w => congrArg (fun p => Engine.ofLaw (PMF.map _ p)) (D.law_eq h x w.1 w.2)
  exact ⟨rules.set, rules.init, e ▸ rules.outer, rules.enter, rules.fits, e ▸ rules.toss, e ▸ rules.gate, e ▸ rules.refuse,
    rules.honest⟩
attribute [local irreducible] Prog.Same Engine.crs in
theorem shared_eq {F : Face G} (K : Engine.After F α) (h : (x : F.Q) → K.σ → Prog K.Z K.V (F.R x × K.σ))
    (e : ∀ x w, (h x w).Same (K.answer x w)) (ν ρ A) :
    (Engine.Shared.game ν ρ { K with answer := h }).chance A = (Engine.Shared.game ν ρ K).chance A := by
  have a (x w) : (Engine.After.around { K with answer := h } x w).Same (K.around x w) := by cases x; exacts [e .., .refl _, .refl _]
  refine Hop.chance_congr (Prog.Same.lazy_eq ?_ K.ν fun _ => none)
  simp only [Game.play, Hop.play, Engine.Shared.game, Engine.Shared.under, (Hop.plays.1 _ _ _).1]
  exact Prog.Same.right _ fun y => (Prog.Same.serve_host _ (fun x t => (Prog.Same.serve_host _ a _).map _) _).left _
variable {F : Face G} {e : Top F → Bool} {b : F.Q → Bool} {t : Bool}
attribute [local irreducible] family Engine.elt below in
theorem cnt_trapdoors (hd : ∀ x l, e (.draw x l) = false) (ν : Engine.Shared.Naming G) : Cnt e (Engine.Shared.trapdoors ν : Mid F _) 0 := by
  unfold Engine.Shared.trapdoors
  repeat' first
    | exact .pure _ | refine Cnt.bind (n := 0) (m := 0) ?_ fun _ => ?_ | refine .family fun _ => ?_
    | exact .elt (.call (by rw [hd]; rfl))
theorem cnt_shared (hd : ∀ x l, e (.draw x l) = false) (he : ∀ v x, e (.enter v x) = false) (hb : ∀ y, e (.base y) = b y)
    (hx : ∀ v x, Cnt e (inTop F (F.box v x)) t.toNat) (ρ : Rules G) (S π i own back) (x : Engine.Move F) (w : World G) :
    Cnt e (Engine.Shared.answer ρ S (Engine.Shared.hybrid ρ S π i own back) x w) (netMark b t x).toNat := by
  have mode (s) (x : Engine.Move F) (hx' : ∀ y, x ≠ .base y) :
      Cnt e (Engine.answer ρ s (Engine.Shared.hybrid ρ S π i own back) x w) t.toNat := by
    refine cnt_mode hd (fun _ _ => hx _ _) ρ s (fun w i a v => ?_) x (fun y h => absurd h (hx' y)) w
    show Cnt e ((if _ then _ else _ : F.W → _) v) _
    split
    · unfold World.finalCall
      split
      · split
        exacts [hx _ _, trivial]
      · trivial
    · exact cnt_real he ρ _ w i a v
  cases x with
  | base y => exact .ite (.map _ (.call (by rw [hb]; exact le_rfl))) trivial
  | start j t =>
    refine .ite (Law.calls_mono ((cnt_advance hd _ _).bind (m := 0) fun r => ?_) le_rfl) trivial
    cases r
    exacts [cnt_settle hd _ _ _ _ _, trivial]
  | audit => trivial
  | look => trivial
  | coin => exact .ite trivial (mode _ _ nofun)
  | pass c v => exact mode Engine.Shared.noStr (.pass c v) nofun
  | reply c r h o => exact mode Engine.Shared.noStr (.reply c r h o) nofun
end
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {Γ : EngineWire.Suite (Z.setup C R)} {L : Limits} {n : ℕ}
attribute [local irreducible] crs Engine.Shared.trapdoors Engine.Shared.answer layout names compile in
theorem reduce_calls {c : Move (scheme Q) → Bool} {t : Bool} (h2 : ∀ sid u N, c (.ideal none (.inl (.name sid u N))) = t)
    {A : Attacker Q Γ} {k} (hA : ∀ i, Law.Calls (netMark (F := (rest Q Z C R).face) (Sum.elim c fun _ => t) t) (compile L A i) k) (i) :
    Law.Calls c (reduce L n A i) k := by
  let d : (rest Q Z C R).Call → Bool := Sum.elim c fun _ => t
  let e : Top (rest Q Z C R).face → Bool | .base y => d y | _ => false
  have ideal {β : Type} {p : Mid (rest Q Z C R).face β} {m} (h : Cnt e p m) : Law.Calls (onBelow d) (Engine.inIdeal p) m :=
    via_calls (fun | .base _ => ⟨le_rfl, fun _ => trivial⟩ | .draw .. => fun _ _ => trivial | .enter .. => trivial) h
  unfold reduce Joined.translate Layer.run aside
  refine Law.calls_map.2 (serve_calls (c := d) (fun x w => ?_) (Law.calls_map.2 (serve_calls (c := onBelow d) (fun x T => ?_) ?_ _)) _)
  · rcases x with x | ⟨_ | v, _ | _⟩
    · have : Law.Calls c ((patch Q w.1 x ·, w) <$> (call x : Prog (Move (scheme Q)) Move.Reply _)) (c x).toNat := ⟨le_rfl, fun _ => trivial⟩
      cases x <;> simp only [translator, gate] <;> (try split_ifs) <;> first | exact this | trivial
    · simp only [translator]; split_ifs; exacts [fun _ _ => trivial, trivial]
    · trivial
    · trivial
    · simp only [translator]; split_ifs; exacts [⟨(h2 ..).symm ▸ le_rfl, fun _ => trivial⟩, trivial, trivial]
  · rcases x with x | x
    exacts [⟨le_rfl, fun _ => trivial⟩, x.elim]
  · refine Hop.calls_le (n := 0) (m := k) (ideal ((cnt_crs.bind (m := 0) fun _ => (cnt_trapdoors (fun _ _ => rfl) _).bind (m := 0)
      fun _ => trivial))) (fun y => Hop.calls_le (m := 0) (serve_calls (fun x u => ideal (.map _ ?_)) (hA y.1) _)
        (fun _ => trivial) le_rfl) (by omega)
    exact cnt_shared (F := (rest Q Z C R).face) (e := e) (b := d) (t := t) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
      (fun v y => ⟨le_rfl, fun _ => trivial⟩) _ _ _ _ _ _ x _
attribute [local irreducible] reduce Law.Calls compile in
theorem counted : Counted := fun Q Z C R Γ L n A k M h1 h2 =>
  ⟨fun i => reduce_calls (t := false) (fun _ _ _ => rfl) (fun i => one_mul k ▸ EngineWire.Join.calls_compile L (k := 1) (fun x => by
      rcases x with ((_ | _ | _ | _) | _) | _ | _ | _ | _ | _ | _ <;> exact le_rfl) h1 i) i,
    fun i => reduce_calls (c := (!Move.isOracle ·)) (t := true) (fun _ _ _ => rfl) (fun i => EngineWire.Join.calls_compile L (fun x => by
      rcases x with ((_ | _ | _ | _) | _) | _ | _ | _ | _ | _ | _ <;> first | exact le_rfl | exact one_le_two | exact Nat.zero_le _) h2 i) i⟩
theorem blind : EngineWire.Blind (rest Q Z C R) := fun v e y w => by
  have key (sh) (i) : (Z.member e.t.new i).elim 0 (fun j => dealtOf e.t sh (if j ∈ e.t.new then e.given j else y j)) =
      (Z.member e.t.new i).elim 0 fun j => dealtOf e.t sh (e.given j) := by
    cases h : Z.member e.t.new i with
    | none => rfl
    | some j => exact congrArg (dealtOf e.t _) (if_pos (Finset.mem_filter.1 (Finset.mem_of_min h)).1)
  have : handed v { e with given := fun j => if j ∈ e.t.new then e.given j else y j } = handed v e := by simp only [handed, key]
  show (rest Q Z C R).enter v _ w = _
  simp only [this]
theorem total_mono {A : Attacker Q Γ} {m q} {x y : ℝ} (h : x ≤ y) : total L n A m q x ≤ total L n A m q y :=
  add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right h _) (Real.exp_pos _).le) _) _
attribute [local irreducible] Prog.Same layout handed redrawn Engine.crs compile in
theorem toScheme (hC : EngineWire.Compiles) (hG : Gives) (hT : Translates) : ToScheme := fun Q Z C R Γ L n A m q ok hA => by
  have e := drawn_same (Q := Q) (R := R) hG ok
  have := sharedDrawn _ (draw Q Z C R) (rules n) (naming L _) (compile L A) (setup_ok ok) (EngineWire.names _ L (setup_ok ok)) (rules_ok n)
    (draw_right hG ok)
  refine (hC _ _ (rest Q Z C R) (rules n) Γ L A m q (setup_ok ok) (rules_ok n) blind hA).trans (le_trans (add_le_add_left
    ((shared_eq (after Q Z C R) _ e ..).symm.trans_le this) _) ?_)
  exact total_mono ((ideal_eq (after Q Z C R) _ e _).trans_le (hT Q Z C R _ ok))
/-- Half of the names have no trapdoor. -/
theorem half_names (T : ℕ) : ((Finset.univ : Finset (Fin (T * (128 * 2)))) \ Finset.univ.filter fun x : Fin (T * (128 * 2)) =>
    x.modNat.modNat = 1).card ≤ T * 128 := by
  refine (Finset.card_le_card (t := (Finset.univ : Finset (Fin T × Fin 128)).image fun x =>
    finProdFinEquiv (x.1, finProdFinEquiv (x.2, (0 : Fin 2)))) fun y hy => ?_).trans (Finset.card_image_le.trans (by simp))
  obtain ⟨⟨a, z⟩, rfl⟩ := (finProdFinEquiv (m := T) (n := 128 * 2)).surjective y
  obtain ⟨⟨k, b⟩, rfl⟩ := (finProdFinEquiv (m := 128) (n := 2)).surjective z
  have e1 : (finProdFinEquiv (a, finProdFinEquiv (k, b))).modNat = finProdFinEquiv (k, b) :=
    congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (a, finProdFinEquiv (k, b)))
  have e2 : (finProdFinEquiv (k, b)).modNat = b := congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (k, b))
  rw [Finset.mem_sdiff, Finset.mem_filter, e1, e2] at hy
  have hb : b = 0 := by have := hy.2; fin_cases b <;> simp_all
  exact Finset.mem_image.2 ⟨(a, k), Finset.mem_univ _, by rw [hb]⟩
set_option exponentiation.threshold 600 in
theorem guesses_le {G : Engine.Setup} {Γ : EngineWire.Suite G} {m q : ℕ} (hT : Fintype.card Γ.Tag = 2 ^ 256) (hm : m ≤ 2 ^ 72) (hq : q ≤ 2 ^ 190) :
    EngineWire.guesses Γ m q ≤ 1 / 2 ^ 129 := by
  have m' : (m : ℝ) ≤ 2 ^ 72 := by exact_mod_cast hm
  have q' : (q : ℝ) ≤ 2 ^ 190 := by exact_mod_cast hq
  rw [EngineWire.guesses, hT]
  refine le_trans (b := 256 * 2 ^ 72 / ((2 ^ 256 : ℕ) : ℝ) + 6 * (2 ^ 190 + 520 * 2 ^ 72 : ℝ) ^ 2 / 2 ^ 512) (by gcongr) (by norm_num)
theorem small : Small := fun G Γ L n m q x hn hm hT h1 h2 hx => by
  obtain ⟨-, f, -⟩ := Engine.numbers n (hn.trans (by norm_num))
  refine ⟨?_, f, ?_⟩
  swap
  · have h : (Finset.univ \ (naming L G).N.C).card ≤ (L.tries + 1) * 128 := by convert half_names (L.tries + 1) <;> rfl
    exact (add_le_add (Nat.mul_le_mul_left 32 (Nat.mul_le_mul_right (128 * 2) (Nat.add_le_add_right hm 1)))
      (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hn) (Nat.add_le_add_right
        (h.trans (Nat.mul_le_mul_right 128 (Nat.add_le_add_right hm 1))) 3))).trans (by norm_num)
  have n' : (n : ℝ) ≤ 2 ^ 62 + 2 ^ 55 := by exact_mod_cast hn
  have m' : ((naming L G).cover.card : ℝ) ≤ 2 ^ 60 := by
    exact_mod_cast (Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin])).trans
      (show (L.tries + 1) * 128 ≤ 2 ^ 60 by omega)
  have r : (2 : ℝ) ^ (-0.7 : ℝ) ≤ 0.62 := le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by norm_num) (by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show (-0.7 * (10 : ℕ) : ℝ) = (-7 : ℤ) by norm_num, Real.rpow_intCast]; norm_num)
  have a : (2 : ℝ) ^ (-130.7 : ℝ) ≤ 0.62 / 2 ^ 130 := by
    rw [show (-130.7 : ℝ) = -0.7 - (130 : ℕ) by norm_num, Real.rpow_sub (by norm_num), Real.rpow_natCast]; gcongr
  have b : (2 : ℝ) ^ (-135 : ℝ) = 1 / 2 ^ 135 := by rw [show (-135 : ℝ) = (-135 : ℤ) by norm_num, Real.rpow_intCast]; norm_num
  have c : (1 : ℝ) / 2 ^ 93000 ≤ 1 / 2 ^ 200 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num))
  have d : Engine.factor n * (n * 2 ^ (-135 : ℝ) + x) ≤ 1.0003 * ((2 ^ 62 + 2 ^ 55) * (1 / 2 ^ 135) + 1 / 2 ^ 71) :=
    (mul_le_mul_of_nonneg_left (by rw [b]; gcongr) (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_right f (by positivity))
  have s : Engine.soundnessError n ≤ 1 / 2 ^ 200 + (2 ^ 62 + 2 ^ 55) * (0.62 / 2 ^ 130) := add_le_add c (by gcongr)
  have t : 128 * ((naming L G).cover.card : ℝ) / 2 ^ 294 ≤ 128 * 2 ^ 60 / 2 ^ 200 :=
    div_le_div₀ (by positivity) (by gcongr) (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num))
  exact (add_le_add_left (add_le_add (add_le_add (add_le_add t s) d) (guesses_le hT h1 h2)) _).trans (by norm_num)
set_option exponentiation.threshold 600 in
theorem added : Added := fun Q k M h1 h2 h3 h4 hk hM => by
  have a : (Q.resharings : ℝ) ≤ 2 ^ 22 := by exact_mod_cast h2
  have b : (Q.batches : ℝ) ≤ 2 ^ 55 := by exact_mod_cast h3
  have c : (Q.attempts : ℝ) ≤ 2 ^ 60 := by exact_mod_cast h4
  have k' : (k : ℝ) ≤ 2 ^ 190 := by exact_mod_cast hk
  have M' : (M : ℝ) ≤ 2 ^ 190 := by exact_mod_cast hM
  have e0 : (0 : ℝ) ≤ hashed k (10 * M) := by unfold hashed; positivity
  have e1 : hashed k (10 * M) ≤ 2 ^ 207 := by unfold hashed; push_cast; linarith
  have e2 : hashed k (10 * M) * (hashed k (10 * M) - 1) ≤ 2 ^ 207 * 2 ^ 207 := by nlinarith
  have e3 : Q.checks ≤ (2 + 3 * 2 ^ 22 + 2 * 2 ^ 55 + 2 ^ 60) / (Moulin.P : ℝ) ^ 3 := by
    rw [Caps.checks, h1]; exact div_le_div_of_nonneg_right (by push_cast; linarith) (by positivity)
  have e4 : hashed k (10 * M) * (hashed k (10 * M) - 1) / 2 / 2 ^ 512 ≤ 2 ^ 207 * 2 ^ 207 / 2 / 2 ^ 512 := by gcongr
  exact (add_le_add e4 e3).trans (by norm_num [Moulin.P])
end MoulinUnaided.JoinedReal
