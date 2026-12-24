import Flurry.Witness.SetupPlay
import Flurry.Proof.Rows
import Flurry.Proof.PathsBase
import Common.Tools.Law
/-! # With T corrupt parties the full game is lost -/
noncomputable section
open Common
namespace Flurry.Wit
open Classical Finset Function Setup Strong
namespace Over
abbrev Γ := trio {1, 2}
abbrev St := Mem Γ × Secrets Γ
abbrev Dk := Desk Γ picky openKem
abbrev Up (α : Type) := Act Dk (Below Γ picky openKem) α
def lowHost (a : Rho × Mat) : (x : Call Γ ⊕ Ext Γ openKem) → St → Prog (Bytes ⊕ GIn Γ) (Low Γ) (Below Γ picky openKem x × St)
  | .inl x, s => (step (real a.2) a.1 a.2 x).run s
  | .inr x, s => (·, s) <$> (((keyed (I := picky) (fun _ => ()) (fun _ => ()) x).via fun z => call (Sum.inl z)) >>=
      x.hashed fun s h i j => call (Sum.inr (keyAt s h i j)))
variable {g : (z : Bytes ⊕ GIn Γ) → Low Γ z} {a : Rho × Mat} {α β : Type} {d : Dk} {s : St} {S : Strings Γ openKem}
  {own : Party Γ → PairKey}
variable (g a) in
/-- The act gives a value on each path and leaves the state below, and Post holds of the value and the desk. -/
def Under (p : Up α) (d : Dk) (s : St) (Post : α → Dk → Prop) : Prop :=
  At g (fun r => ∃ x, r.1.1 = some x ∧ Post x r.1.2 ∧ r.2 = s) ((p.run d).serve (lowHost a) s)
theorem under_bind {P} {p : Up α} {f : α → Up β} (h : Under g a p d s fun x e => Under g a (f x) e s P) :
    Under g a (p >>= f) d s P := by
  rw [Under, act_run_bind, serve_bind', at_bind]
  refine At.mono h ?_
  rintro ⟨⟨_, e⟩, t⟩ ⟨x, rfl, h, rfl⟩; exact h
theorem under_pure {P} {x : α} (h : P x d) : Under g a (pure x) d s P := ⟨x, rfl, h, rfl⟩
theorem under_test {P} {p : Prop} (hp : p) (h : P () d) : Under g a (test p) d s P := by
  rw [test, if_pos hp]; exact ⟨_, rfl, h, rfl⟩
theorem under_three {f : Fin 3 → Up α} {P} (h : Under g a (f 0) d s fun x e => Under g a (f 1) e s fun y e =>
    Under g a (f 2) e s fun z e => P ![x, y, z] e) : Under g a (each 3 f) d s P :=
  under_bind (h.mono fun _ ⟨x, e, h, t⟩ => ⟨x, e, under_bind (under_bind (h.mono fun _ ⟨y, e, h, t⟩ => ⟨y, e,
    under_bind (under_bind (h.mono fun _ ⟨z, e, h, t⟩ => ⟨z, e, under_bind (under_pure (under_pure (under_pure (under_pure h)))), t⟩)),
    t⟩)), t⟩)
theorem under_get {P} (h : P d d) : Under g a get d s P := ⟨d, rfl, h, rfl⟩
/-- After the list, its name is set and the corrupt keys accept. -/
def Listed (d : Dk) : Prop := d.h = some [] ∧ d.vk 1 = true ∧ d.vk 2 = true
theorem under_list : Under g a (host S False (fun _ => ()) own (.list [] (fun _ => true) fun _ => ()))
    ⟨none, fun _ => false, fun _ _ => none, ∅, [], []⟩ s fun _ e => Listed e := by
  have no {i j : Fin 3} (h : ¬ (i ∉ Γ.C ∧ i < j)) {p : Up (Option ((openKem.CT × PairKey) × Option Unit))} {e P} (k : P none e) :
      Under g a (if i ∉ Γ.C ∧ i < j then p else pure none) e s P := by rw [if_neg h]; exact under_pure k
  have yes {j : Fin 3} (h : (0 : Fin 3) ∉ Γ.C ∧ 0 < j) {k e P} (u : ∀ y l, P y { e with signed := l }) :
      Under g a (if (0 : Fin 3) ∉ Γ.C ∧ 0 < j then do
        let c ← ext (.encaps [] 0 j k); pure (some (c, ← signs 0 (S.pair [] (0, j, c.1)))) else pure none) e s P := by
    rw [if_pos h]; exact under_bind fun c => ⟨_, rfl, under_bind ⟨_, rfl, under_pure (u _ _), rfl⟩, rfl⟩
  refine under_bind (under_get (under_bind (under_test ⟨rfl, nofun⟩ (under_bind (under_three ?_)))))
  refine under_three (no (by decide) ?_)
  refine yes (by decide) fun _ _ => yes (by decide) fun _ _ => ?_
  iterate 2
    refine under_three (no (by decide) ?_)
    refine no (by decide) ?_
    refine no (by decide) ?_
  exact under_bind ⟨_, rfl, under_pure ⟨rfl, rfl, rfl⟩, rfl⟩
theorem under_hash (y : Bytes) {P} (h : P (g (.inl y)) d) : Under g a (host S False (fun _ => ()) own (.core (.h y))) d s P :=
  under_bind (under_get (under_bind (under_test trivial ⟨_, rfl, h, rfl⟩)))
theorem under_passes {i m P} (hk : d.vk i = true) (h : P () { d with passed := (i, m, ()) :: d.passed }) :
    Under g a (passes i m ()) d s P :=
  under_bind (under_get (under_bind ⟨_, rfl, under_bind (under_test hk ⟨_, rfl, h, rfl⟩), rfl⟩))
/-- The forger's output at the function F. -/
def out (F : Bytes → Out) (a : Rho × Mat) : Output Γ picky 1 :=
  let pk : PK := ⟨a.1, a.2, 0⟩
  ⟨⟨⟨{1, 2}, 0, pk.encode, []⟩, pk, [], 1, le_rfl, fun _ => ⟨take 48 (F (muBy F pk [] ++ w1Encode 0)), 0, fun _ => false⟩⟩,
    {1, 2}, fun _ => ()⟩
theorem play_front : At g (fun r => r.1.1 = (out (fun y => g (.inl y)) a).f ∧ r.1.2.1 ∧ r.2 = s)
    ((front S False (fun _ => ()) own (fun _ => false) forger a).serve (lowHost a) s) := by
  have mv {γ} (x : Move Γ picky openKem) (k : x.Reply → Prog (Move Γ picky openKem) Move.Reply γ) (e) {P}
      (h : Under g a (host S False (fun _ => ()) own x) e s fun v e' =>
        At g P (((k (some v)).serve (fun x => (host S False (fun _ => ()) own x).run) e').serve (lowHost a) s)) :
      At g P (((Prog.ask x k).serve (fun x => (host S False (fun _ => ()) own x).run) e).serve (lowHost a) s) := by
    rw [show Prog.ask x k = call x >>= k from rfl, serve_bind', serve_bind', at_bind, serve_call]
    refine At.mono h ?_
    rintro ⟨⟨_, e⟩, t⟩ ⟨x, rfl, h, rfl⟩; exact h
  rw [front, serve_bind', at_bind]
  refine At.mono (P := fun r => r.1.1 = out (fun y => g (.inl y)) a ∧ Listed r.1.2 ∧ r.2 = s) ?_ ?_
  · exact mv _ _ _ (under_list.mono fun _ ⟨x, e, h, t⟩ => ⟨x, e, mv _ _ _ (under_hash _ (mv _ _ _ (under_hash _
      (mv _ _ _ (under_hash _ ⟨rfl, h, rfl⟩))))), t⟩)
  · rintro ⟨⟨o, e⟩, t⟩ ⟨ho, ⟨hh, v1, v2⟩, ht⟩
    dsimp only at ho hh v1 v2 ht ⊢
    subst ho
    rw [ht, serve_bind', at_bind]
    refine At.mono (P := fun r => ∃ x, r.1.1 = some x ∧ True ∧ r.2 = s) ?_ ?_
    · show Under g a (certified S _) e s fun _ _ => True
      refine under_bind (under_get (under_bind ⟨_, hh, under_bind (under_test ⟨Subset.rfl, (by decide : 2 ≤ #({1, 2} : Finset (Fin 3)))⟩ (under_bind (under_three ?_))), rfl⟩))
      have m0 : (0 : Fin 3) ∉ (out (fun y => g (.inl y)) a).V := (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3)))
      have m1 : (1 : Fin 3) ∈ (out (fun y => g (.inl y)) a).V := (by decide : (1 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)))
      have m2 : (2 : Fin 3) ∈ (out (fun y => g (.inl y)) a).V := (by decide : (2 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)))
      rw [if_neg m0, if_pos m1, if_pos m2]
      exact under_pure (under_passes v1 (under_passes v2 (under_pure trivial)))
    · rintro ⟨⟨_, e⟩, _⟩ ⟨u, rfl, -, rfl⟩; exact ⟨rfl, rfl, rfl⟩
theorem out_passes (F : Bytes → Out) (a : Rho × Mat) : allBy F a.1 a.2 (out F a).f := by
  have z : size (centred (0 : Vec 5 Fq)) < 524288 - 196 :=
    lt_of_le_of_lt (Finset.sup_le fun i _ => by simp [centred] : _ ≤ 0) (by decide)
  have w (ct o) : w1At ⟨a.1, a.2, 0⟩ ⟨ct, 0, fun _ => false⟩ o = 0 := by
    have : scaleUp 0 = 0 := funext fun i => by simp [scaleUp]
    rw [w1At_eq]; dsimp only; rw [this, app_zero, Common.scale_zero, sub_zero]
    funext i; simp [useHint_form, decompose_form, modpm, q]
  exact ⟨fun _ => ⟨z, by dsimp only [out]; rw [w]⟩, fun (i j : Fin 1) _ => Subsingleton.elim i j, rfl, fun _ => rfl⟩
theorem run_eq (p : Rho × Mat → Prog (Call Γ ⊕ Ext Γ openKem) (Below Γ picky openKem) (Many Γ 1 × Prop × Dk))
    (o : Many Γ 1 × Prop × Dk → Prop → Mem Γ → β) :
    Setup.run call (keyed (I := picky) (fun _ => ()) fun _ => ()) p o = aside GIn.law (do
      let a ← sample (unif (Rho × Mat)); let y ← (p a).serve (lowHost a) (.empty, ⟨Mem.named, 0, 0, 0⟩)
      let r ← readingAll (real a.2) a.2 (fun _ ok _ m _ => o y.1 ok m) a.1 y.1.1 y.2.2
      pure (r.1 y.2.1 r.2)) := by
  have v {γ : Type} {h : (x : Bytes ⊕ GIn Γ) → Prog (Bytes ⊕ GIn Γ) (Low Γ) (Low Γ x)} (e : ∀ x, h x = call x)
      (q : Prog (Bytes ⊕ GIn Γ) (Low Γ) γ) : q.via h = q := by rw [show h = call from funext e, via_self]
  unfold Setup.run
  refine congrArg _ (congrArg (sample _ >>= ·) (funext fun a => ?_))
  dsimp only
  congr 1
  · congr 1; funext x s; cases x
    · exact v (by rintro (_ | _) <;> rfl) _
    · rfl
  · funext y
    exact congrArg (· >>= _) (v (by rintro (_ | _) <;> rfl) _)
theorem wins : Setup.chance S forger = 1 := by
  have e : Setup.chance S forger = Pr (aside GIn.law (sample (unif (Party Γ → PairKey)) >>= fun own => do
      let a ← sample (unif (Rho × Mat))
      let y ← (front S False (fun _ => ()) own (fun _ => false) forger a).serve (lowHost a) (.empty, ⟨Mem.named, 0, 0, 0⟩)
      let r ← readingAll (real a.2) a.2 (fun _ ok _ m _ => Wins y.1 ok m) a.1 y.1.1 y.2.2
      pure (r.1 y.2.1 r.2))) :=
    (congrArg Pr (by simp only [each_pure, pure_bind]; rfl)).trans (congrArg Pr (congrArg (Prog.draw _) (funext fun _ => run_eq _ Wins)))
  rw [e]
  refine pr_one fun g => (at_bind _ _).2 ((at_sample _).2 fun own => (at_bind _ _).2 ((at_sample _).2 fun a => ?_))
  refine (at_bind _ _).2 (play_front.mono fun y ⟨e1, e2, e3⟩ => (at_bind _ _).2 ?_)
  have hY : Yields fun α (p : StateT (Secrets Γ) (Prog (Bytes ⊕ GIn Γ) (Low Γ)) α) x => ∀ s P, P (x, s) → At g P (p s) :=
    ⟨fun _ _ _ _ h => h, fun _ _ p _ _ _ hp hf s P h => (at_bind (p s) _).2 (hp s _ (hf s P h))⟩
  have hF (x) (s P) (u : P (g (.inl x), s)) : At g P ((real a.2).callH x s) := u
  have k : ∀ s P, P ((fun m _ => Wins y.1 (allBy (fun y => g (.inl y)) a.1 a.2 y.1.1) m), s) →
      At g P (readingAll (real a.2) a.2 (fun _ ok _ m _ => Wins y.1 ok m) a.1 y.1.1 s) :=
    hY.bind _ _ _ _ _ _ (hY.tests hF y.1.1) (hY.bind _ _ _ _ _ _ (hY.points hF y.1.1) (hY.pure _ _))
  refine k _ _ ⟨e2, e1 ▸ out_passes _ a, ?_⟩
  have : complete y.2.1 y.1.1.r y.1.1.msg = ∅ := Set.eq_empty_of_forall_notMem fun ct ⟨_, ⟨i, hi⟩, h⟩ => by
    replace hi := h i hi
    rw [e3] at hi; cases hi
  rw [this, e1]; simp [out]
/-- Nobody forges under an honest key. -/
theorem no_forgery (B : picky.Forger (Bytes × Unit)) : picky.euf World.rom.env B = 0 := by
  have z : World.rom.env.law (do
      let k ← picky.keygen; let ((m, s), log) ← (B k.1).serve (picky.oracle k.2) []
      pure ((← picky.verify k.1 m s) ∧ m ∉ log.map Prod.fst)) True = 0 := by
    rw [PMF.apply_eq_zero_iff]
    intro h
    obtain ⟨T, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
    obtain ⟨r, hr, e⟩ := (PMF.mem_support_map_iff _ _ _).1 h
    have l : Leaves (fun p : Prop => ¬ p) ((B false).serve (picky.oracle ()) [] >>= fun y =>
        pure (false = true ∧ y.1.1 ∉ y.2.map Prod.fst)) := Paths.leaves_any _ fun _ h => nomatch h.1
    have := lawWith_leaves l T r hr
    exact this (e ▸ trivial)
  exact (congrArg ENNReal.toReal z).trans ENNReal.toReal_zero
set_option exponentiation.threshold 600 in
theorem small_bound : bound S (1 / 2 ^ 77) 25 6 0 forger 1 0 0 (.counted 3) < 1 / 2 ^ 200 := by
  have c (x : ℝ) (h : 0 ≤ x) : (x.toNNReal : ℝ) = x := Real.coe_toNNReal x h
  have p : pairs Γ = ∅ := by decide
  simp only [bound, Setup.hashing, no_forgery, sum_const_zero, p, sum_empty, Strong.terms, lt_irrefl, if_false, Flurry.terms, keyTerms, deferred,
    range_zero, guarded, Losses.of, Rules.under, Gains.under, Rules.counted, Gains.counted, mine, Real.toNNReal_zero,
    NNReal.coe_zero, id]
  push_cast
  simp only [zero_div, ite_self, mul_zero, add_zero, zero_add, Real.toNNReal_zero, NNReal.coe_zero, zero_pow two_ne_zero]
  rw [c _ (by positivity), c _ (by positivity), c _ (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    show (2 : ℝ) ^ 512 = 2 ^ 256 * 2 ^ 256 by rw [← pow_add], show (2 : ℝ) ^ 384 = 2 ^ 256 * 2 ^ 128 by rw [← pow_add]]
  norm_num
end Over
theorem needsThreshold : NeedsThreshold := by
  refine ⟨Rows.fit true 3 2 0 {2} (by decide) (by decide) (by decide), Rows.keeps true 3 2 0 {1, 2},
    ⟨trivial, fun _ _ => trivial, fun _ _ _ => ⟨trivial, trivial⟩, trivial, fun _ _ => trivial, fun _ _ => ⟨trivial, trivial⟩⟩,
    fun _ => ⟨?_, ?_, ?_⟩, fun _ => ?_, fun S => ⟨Over.wins, Over.small_bound⟩⟩ <;>
  refine ⟨?_, fun _ => ⟨?_, fun _ => ⟨?_, fun _ => ⟨?_, fun _ => trivial⟩⟩⟩⟩ <;>
  simp [Move.isHash, Call.isHash, Call.isDraw, Call.isReveal]
end Flurry.Wit
