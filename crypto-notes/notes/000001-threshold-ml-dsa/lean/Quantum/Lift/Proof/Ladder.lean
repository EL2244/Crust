import Quantum.Lift.Statement.Ladder
import Quantum.Lift.Proof.Serve
import Quantum.Lift.Proof.TwoStep
import Quantum.Lift.Proof.OneOracleTie
import Quantum.Lift.Proof.Gains
import Common.Ladder.Main
/-! # The reductions of the ladder are quantum algorithms -/
noncomputable section
namespace Quantum.Lifting
open Classical Common Common.Ladder Finset Function
variable {I J Q G α β σ : Type} {R : Q → Type} {RG : G → Type}

theorem law_calls {o : Q → Bool} {p : Prog Q R α} {n : ℕ} (h : p.Calls o n) : Law.Calls o p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem pr_same {E : Env Q R} {o} (hE : Tabled E o) {p p' : Prog Q R Prop} (u : SameOnTables o p p') : E.Pr p = E.Pr p' := by
  rw [Env.Pr, Env.Pr, law_same hE u]
theorem same_served {o : Q → Bool} {a : G → Bool} {k} {host : (x : Q) → σ → Prog G RG (R x × σ)} (pw : Law.Pointwise o a k host)
    {p p' : Prog Q R α} (u : SameOnTables o p p') (s : σ) : SameOnTables a (p.serve host s) (p'.serve host s) := fun τ g t hs => by
  rw [Common.lawWith_serve, Common.lawWith_serve]
  exact congrArg _ (u _ _ (s, t) (still_under (E := ⟨τ, .pure t, g⟩) hs pw s))
theorem advantages : Advantages := by
  refine ⟨tabled_random _, fun _ _ _ => tabled_random _, fun _ _ => tabled_fixed _, fun W o hW =>
    ⟨fun χ D D' u => congrArg₂ (· - ·) (pr_same hW ?_) (pr_same hW ?_), fun _ _ B B' u => pr_same hW ?_,
      fun _ _ B B' u => pr_same hW ?_, fun _ _ _ B B' u => pr_same hW ?_, fun Γ B B' u => ?_,
      fun κ _ B B' u => pr_same (tabled_random _ fun _ => true) ?_⟩⟩
  · exact same_bind (same_refl _) fun a => same_bind (same_refl _) fun _ => u _ _
  · exact same_bind (same_refl _) fun a => same_bind (same_refl _) fun _ => u _ _
  · exact same_bind (same_refl _) fun a => same_bind (same_refl _) fun _ => same_bind (u _ _) fun _ => same_refl _
  · exact same_bind (same_refl _) fun a => same_bind (u _) fun _ => same_refl _
  · exact same_bind (same_refl _) fun a => same_bind (u _) fun _ => same_refl _
  · have pw (sk) : Law.Pointwise (Sum.elim o fun _ => false) o 1 (Γ.oracle sk) := by
      rintro (y | m) s hx
      · exact ⟨call y, ⟨hx, one_pos, fun _ => trivial⟩, rfl⟩
      · simp at hx
    exact ⟨pr_same hW (same_bind (same_refl _) fun k => same_bind (same_served (pw k.2) (u _) _) fun _ => same_refl _),
      pr_same hW (same_bind (same_refl _) fun k => same_bind (same_served (pw k.2) (u _) _) fun _ => same_refl _)⟩
  · exact same_bind (same_refl _) fun a => same_bind (same_refl _) fun _ => same_bind (u _ _) fun _ => same_refl _
theorem pr_eq_of_same {E : Env Q R} {p p' : Prog Q R Prop} (u : Quantum.Same p p') : E.Pr p = E.Pr p' := by
  simp only [Env.Pr, Env.law, u _ _ _]
theorem keyOnlyQuantum : KeyOnlyQuantum := by
  intro W full χ ω A o enc q d h k hW hk c key B₁ B₂
  obtain ⟨c₁, s₁⟩ := around_meets A key (fun r j => accepts W.hash ω (.of j.1 j.2) r.1 r.2) (n₁ := 0) c (fun _ => trivial)
    fun r j => law_calls (calls_accepts _ _ _ hk _)
  obtain ⟨c₂, s₂⟩ := around_meets A key (fun r j => (fun x => (x.1, x.2.1, r.2.z)) <$> recompute W.hash (.of j.1 j.2) r.1 r.2)
    (n₁ := 0) c (fun _ => trivial) fun r j => Law.calls_map.2 (law_calls (calls_recompute _ _ _ hk))
  rw [zero_add] at c₁ c₂
  refine ⟨c₁, c₂, ((keyOnlyForgery W full χ ω A.shadow).1 hW).trans_eq (congrArg₂ (· + ·)
    (congrArg₂ (· - ·) (Ladder.Same.pr ?_ _) (Ladder.Same.pr ?_ _)) (Ladder.Same.pr ?_ _))⟩
  · exact .right _ fun a => .right _ fun s => s₁ (a, _)
  · exact .right _ fun a => .right _ fun t => s₁ (a, t)
  · exact .right _ fun a => .right _ fun t => .left (s₂ (a, t)) _
/-- A reduction that passes all calls on, where the first step makes no call. -/
theorem drawn {F : (I → Prog Q R α) → J → Prog Q R β} {A : Attacker I Q R α} {o ok q d h n} (u : A.Meets o ok q d h)
    (pre : J → Prog Q R (I × σ)) (post : α → σ → Prog Q R β) (h₀ : ∀ j, Law.Calls o (pre j) 0)
    (hp : ∀ a s, Law.Calls o (post a s) n) (e : ∀ p j, F p j = pre j >>= fun y => p y.1 >>= (post · y.2)) :
    Lifts F A o ok q d (h + n) := zero_add h ▸ lifts_around u pre post h₀ hp e
theorem passingQuantum : PassingQuantum := by
  intro W o q d h k hk hm Lifted
  refine ⟨fun A _ u => ?_, fun full ω => ⟨fun A _ u => ?_, fun A _ u => ?_⟩, fun A _ u => ?_, fun A _ u => ?_,
    fun ν A _ u => ?_, fun N χ τ A _ u => ?_, fun N δ => ⟨fun A _ u => ?_, fun ok ω τ A _ u => ?_⟩⟩
  · exact drawn u (fun j : (Rho × Mat) × Vec 6 Fq => .draw (refill (high j.2)) fun t => .ret ((j.1, t), ())) (fun a _ => pure a) (fun _ _ _ => trivial)
      (fun _ _ => trivial) fun _ j => congrArg (Prog.draw _) (funext fun _ => (bind_pure _).symm)
  · exact drawn u (fun j : (Rho × Mat) × Vec 6 Fq => .ret ((j.1, shown full j.2), j))
      (fun r j => accepts W.hash ω (.of j.1 j.2) r.1 r.2) (fun _ => trivial)
      (fun _ _ => law_calls (calls_accepts _ _ _ hk _)) fun _ j => rfl
  · exact drawn u (fun j : (Rho × Mat) × Vec 6 Fq => .ret ((j.1, shown full j.2), j))
      (fun r j => (fun x => (x.1, x.2.1, r.2.z)) <$> recompute W.hash (.of j.1 j.2) r.1 r.2) (fun _ => trivial)
      (fun _ _ => Law.calls_map.2 (law_calls (calls_recompute _ _ _ hk))) fun _ j => rfl
  · exact drawn u (fun a : Rho × Mat => .ret (a, a))
      (fun r a => pure (r.2.2.1.z - r.2.2.2.z, -a.2.app (r.2.2.1.z - r.2.2.2.z))) (fun _ => trivial) (fun _ _ => trivial) fun _ j => rfl
  · have last (pk m s) : Law.Calls o (lastInput (W := W) pk m s) (4 * k) := law_calls (Ladder.calls_mono
      (calls_bind (calls_recompute (c := k) _ _ _ hk) fun _ => calls_bind (m := 0) (hk _) fun _ => trivial) (by omega))
    have := lifts_around (F := fun B (_ : Unit) => toCollision (W := W) B) u (fun _ => (fun a => (a, a)) <$> W.matrix)
      (fun r a => do pure (← lastInput ⟨a.1, a.2, r.1⟩ r.2.1 r.2.2.1, ← lastInput ⟨a.1, a.2, r.1⟩ r.2.1 r.2.2.2))
      (fun _ => Law.calls_map.2 (law_calls hm))
      (fun _ _ => calls_bind_add (last ..) fun _ => calls_bind_add (b := 0) (last ..) fun _ => trivial)
      fun p _ => by rw [bind_map_left]; rfl
    rwa [show k + h + (4 * k + (4 * k + 0)) = h + 9 * k by omega] at this
  · exact drawn u (fun j : (Rho × Mat) × Vec 6 Fq => .draw ν fun s => .ret ((j.1, j.2 + image j.1.2 s), ())) (fun a _ => pure a)
      (fun _ _ _ => trivial) (fun _ _ => trivial) fun _ j => congrArg (Prog.draw _) (funext fun _ => (bind_pure _).symm)
  · exact drawn u (fun j : (Rho × Mat) × Vec 6 Fq => .draw (each N fun i => if i < τ then Common.image j.1.2 <$> χ else
      if i = τ then pure j.2 else unif _) fun s => .ret ((j.1, s), ())) (fun a _ => pure a) (fun _ _ _ => trivial)
      (fun _ _ => trivial) fun _ j => congrArg (Prog.draw _) (funext fun _ => (bind_pure _).symm)
  · exact drawn u (fun j : (Rho × Mat) × Vec 6 Fq => .draw (each N fun _ => δ) fun s =>
      .ret ((j.1, fun i => j.2 + image j.1.2 (s i)), j, s))
      (fun r s => (fun x => (x.1, x.2.1, r.2.2.z - scale x.2.2 (modq (s.2 r.1).1))) <$>
        recompute W.hash (.of s.1.1 (s.1.2 + image s.1.1.2 (s.2 r.1))) r.2.1 r.2.2) (fun _ _ _ => trivial)
      (fun _ _ => Law.calls_map.2 (law_calls (calls_recompute _ _ _ hk))) fun _ j => rfl
  · exact drawn u (fun j : (Rho × Mat) × Vec 6 Fq => .draw (unif (Vec 6 Fq)) fun t => .draw (each N fun i =>
      if i < τ then (t + Common.image j.1.2 ·) <$> δ else if i = τ then pure (t + j.2) else unif _) fun s => .ret ((j.1, s), j.1, s))
      (fun r s => (· ∧ ok (s.2 r.1)) <$> accepts W.hash ω (.of s.1 (s.2 r.1)) r.2.1 r.2.2) (fun _ _ _ _ _ => trivial)
      (fun _ _ => Law.calls_map.2 (law_calls (calls_accepts _ _ _ hk _))) fun _ j => rfl

/-- A bound on the calls in each answer to a message, and on the messages, bounds the host's own calls. -/
theorem own_of_calls {o m : Q → Bool} {a : G → Bool} {host : (x : Q) → σ → Prog G RG (R x × σ)} {w : ℕ}
    (hm : ∀ x, ¬ o x → m x) (hw : ∀ x s, ¬ o x → Law.Calls a (host x s) w) {p : Prog Q R α} {N : ℕ} (hp : Law.Calls m p N) (s : σ) :
    Law.Own o a host p s (w * N) := by
  induction p generalizing N s with
  | ret b => trivial
  | draw q k ih => exact fun b hb => ih b (hp b hb) s
  | ask x k ih =>
    by_cases hx : o x
    · exact (if_pos hx).mpr fun r => ih r (Law.calls_mono (hp.2 r) (Nat.sub_le ..)) s
    · have h1 : 1 ≤ N := by simpa [hm x hx] using hp.1
      obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' h1
      refine (if_neg hx).mpr (Law.spends_of_calls (hw x s hx) (by rw [Nat.mul_succ]; omega) fun r n hn => ?_)
      exact (ih r.1 (by simpa [hm x hx] using hp.2 r.1) r.2).mono (by rw [Nat.mul_succ] at hn; omega)
section Stock
variable {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (L : ℕ)
theorem calls_overlay (T) (x) : (Ladder.overlay ν T x).Calls (fun _ => true) 1 := by
  unfold Ladder.overlay; cases T.lookup x
  exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
theorem calls_attempts (M t mu T) : Law.Calls (fun _ => true) (simAttempts ν M t mu T L) L := by
  induction L with
  | zero => trivial
  | succ L ih =>
    refine fun o _ => Law.calls_mono (calls_bind_add (a := 1) (b := L) (p := Ladder.overlay ν T (take 48 o))
      (law_calls (calls_overlay ν T _)) fun o' z _ => ?_) (by omega)
    show Law.Calls _ (if _ then _ else _) L
    split
    exacts [trivial, ih]
variable {q d h qs : ℕ} {A : Attacker ((Rho × Mat) × Vec 6 Fq) ((Bytes ⊕ Z) ⊕ Bytes)
  (Two (Two (fun _ => Out) V) fun _ => Option Sig) (Bytes × Sig)} {enc} (c : A.Usual Sum.isLeft enc q d h)
  (hs : Sends Sum.isLeft A.shadow qs)
include c hs
theorem stock_served {K : Type} (first : J → (World.romWith ν).Prog K) (key : K → (Rho × Mat) × Vec 6 Fq)
    (last : Bytes × Sig → K × Written → (World.romWith ν).Prog β) (n) (hf : ∀ j, Law.Calls (fun _ => true) (first j) 0)
    (hl : ∀ r s, Law.Calls (fun _ => true) (last r s) n) {F : Chosen (V := V) → J → (World.romWith ν).Prog β}
    (e : ∀ p j, F p j = first j >>= fun k => (p (key k)).serve (simHost ν L (key k)) [] >>= fun r => last r.1 (k, r.2)) :
    Lifts F A (fun _ => true) (Known (fun _ => true) fun y => enc (.inl y)) q d ((L + 2) * qs + h + n) := by
  refine lifts_served ⟨c.1, fun i => (c.2 i).mono (fun _ => .inl) le_rfl le_rfl le_rfl⟩ first key (fun k => simHost ν L (key k)) []
    last hf ?_ (fun k => own_of_calls (m := (!·.isLeft)) (fun x hx => by simpa using hx) ?_ (hs (key k)) _) hl e
  · rintro k ((x | z) | m) s hx
    · cases e : s.lookup x with
      | none => exact .inr ⟨.inl x, id, rfl, by simp only [simHost, Ladder.overlay, e]; rfl, fun _ => rfl⟩
      | some y => exact .inl ⟨y.1, by simp only [simHost, Ladder.overlay, e]; rfl⟩
    · exact .inr ⟨.inr z, id, rfl, rfl, fun _ => rfl⟩
    · simp at hx
  · rintro (x | m) s hx
    · simp at hx
    · exact Law.calls_map.2 (Nat.add_comm 2 L ▸ calls_bind_add (law_calls (calls_digest (c := 1) _ _ (calls_overlay ν s.2)))
        fun _ => calls_attempts ..)
end Stock
theorem stockQuantum : StockQuantum := by
  intro Z V _ ν L q d h qs A enc c hs Lifted
  have hk (y) : ((World.romWith ν).hash y).Calls (fun _ => true) 1 := ⟨le_rfl, fun _ => trivial⟩
  refine ⟨⟨stock_served ν L c hs pure id (fun a _ => pure a) 0 (fun _ => trivial) (fun _ _ => trivial) fun _ _ => rfl,
    stock_served ν L c hs pure id (fun r s => accepts (World.romWith ν).hash 55 (.of s.1.1 s.1.2) r.1 r.2) 4 (fun _ => trivial)
      (fun _ _ => law_calls (calls_accepts (c := 1) _ _ _ hk _)) fun _ _ => Law.map_bind ..,
    stock_served ν L c hs pure id (fun r s => (fun x : Bytes × Vec 6 (ZMod 16) × (Fin 256 → ℤ) => (x.1, x.2.1, r.2.z)) <$>
      recompute (World.romWith ν).hash (.of s.1.1 s.1.2) r.1 r.2) 3 (fun _ => trivial)
      (fun _ _ => Law.calls_map.2 (law_calls (calls_recompute (c := 1) _ _ _ hk))) fun p j => Law.map_bind Prod.fst ((p j).serve (simHost ν L j) []) _,
    fun χ => stock_served ν L c hs (fun a : Rho × Mat => .draw χ fun s => .ret (a, Common.image a.2 s)) id (fun r s =>
      recompute (Ladder.overlay ν s.2) (.of s.1.1 s.1.2) r.1 r.2 >>= fun y =>
        let x := r.2.z - ((s.2.lookup (y.1 ++ w1Encode y.2.1)).elim r.2.z fun e => e.2.z); pure (x, -s.1.1.2.app x)) 3
      (fun _ _ _ => trivial)
      (fun _ s => law_calls (calls_bind (m := 0) (calls_recompute (c := 1) _ _ _ (calls_overlay ν s.2)) fun _ => trivial))
      fun _ _ => rfl⟩,
    Main.stockFromLatticesRules Z V ν L qs A.shadow _ (sharp_bounds (usualCaps _ _ _ _ A _ enc q d h c)) hs⟩

theorem same_serve {p p' : Prog Q R α} (u : Ladder.Same p p') (host : (x : Q) → σ → Prog G RG (R x × σ)) (s : σ) :
    Ladder.Same (p.serve host s) (p'.serve host s) := fun τ g t => by rw [Common.lawWith_serve, Common.lawWith_serve, u]
theorem same_run (L : Layer I R α J RG β) {p p' : I → Prog Q R α} (u : ∀ i, Ladder.Same (p i) (p' i)) (j : J) :
    Ladder.Same (L.run p j) (L.run p' j) :=
  .left (same_serve (.right (L.first j) fun y => .left (same_serve (u y.1) _ _) _) _ _) _
theorem aside_map {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : Prog (Q ⊕ Z) (Two R V) α) (f : α → β) :
    (aside ν p >>= fun a => pure (f a)) = aside ν (p >>= fun a => pure (f a)) := by
  simp only [aside, bind_eq, Law.serve_bind, Law.map_eq, Law.bind_assoc]
  rfl
set_option exponentiation.threshold 500 in
theorem loss_le (D : ℝ) (D0 : 0 ≤ D) : 8 * D ^ 2 * (1 / 2 ^ 400) + 4 * D * (1 / 2 ^ 158) +
    Real.pi ^ 2 * D ^ 3 / (6 * Fintype.card Seed) ≤ D / 2 ^ 156 + D ^ 2 / 2 ^ 397 + D ^ 3 / 2 ^ 383 := by
  have card : (Fintype.card Seed : ℝ) = 2 ^ 384 := by simp only [Fintype.card_fun, Fintype.card_fin]; norm_num
  have : Real.pi ^ 2 ≤ 12 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have := mul_le_mul_of_nonneg_right this (pow_nonneg D0 3)
  rw [card]
  linarith
/-- Reading the oracle below through a map commutes with drawing the private oracles aside. -/
theorem aside_typed {M Z : Type} (ν : Z → PMF Out) (p : Prog (M ⊕ Z) (Two (fun _ => Fin 256 → ℤ) fun _ => Out) α) (T) :
    (Prod.fst <$> p.serve (keeps ν) T).via (fun m => Subtype.val <$> (call m : Prog M (fun _ => Challenge) _)) =
      Prod.fst <$> ((typed (I := Unit)).run (fun _ => p) ()).serve (keeps ν) T := by
  induction p generalizing T with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b T)
  | ask x k ih =>
    rcases x with m | z
    · exact congrArg (Prog.ask m) (funext fun c => ih c.1 T)
    · show (Prod.fst <$> (keeps ν (.inr z) T).bind _).via _ = Prod.fst <$> (keeps ν (.inr z) T).bind _
      simp only [keeps]
      cases T z with
      | none => exact congrArg (Prog.draw _) (funext fun v => ih v _)
      | some v => exact ih v T
attribute [local irreducible] Ball in
theorem unif_val [Nonempty Challenge] : (unif Challenge).map Subtype.val = uniformBall := by
  rw [uniformBall_eq]
  ext c
  by_cases hc : c ∈ Ball
  · rw [PMF.uniformOfFinset_apply_of_mem _ hc, PMF.map_apply]
    refine (tsum_eq_single (⟨c, hc⟩ : Challenge) fun b hb => if_neg fun e : c = b.1 => hb (Subtype.ext e.symm)).trans ?_
    simp [unif]
  · rw [PMF.uniformOfFinset_apply_of_notMem _ hc, PMF.map_apply]
    exact ENNReal.tsum_eq_zero.2 fun b => if_neg fun e : c = b.1 => hc (e ▸ b.2)
attribute [local irreducible] Ball in
theorem typed_eq [Nonempty Challenge] (ζ : ℕ) (B) : stmsisOne uniformBall ζ B =
    stmsisTyped ζ fun i => (B i.1 i.2).via fun m => Subtype.val <$> (call m : Prog _ (fun _ => Challenge) _) := by
  have m := unif_val
  simp only [stmsisOne, stmsisTyped, Env.Pr, law_random]
  rw [← relabelled _ _ _ _ (fun _ => Challenge) _ (fun _ => unif Challenge) id (fun _ => Subtype.val) _ injective_id fun _ => m]
  refine congrArg (fun p => (lazy _ p (fun _ => none) True).toReal) ?_
  have e {γ : Type} (p : Ladder.One γ) : Prod.fst <$> p.serve (fun z _ => (fun v => (v.1, ())) <$>
      (call (id z) : Prog _ (fun _ => Challenge) _)) () = p.via fun m => Subtype.val <$> call m := by
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
    | ask x k ih => exact congrArg (Prog.ask x) (funext fun c => ih c.1)
  rw [e]
  exact congrArg (Prog.draw _) (funext fun A => congrArg (Prog.draw _) (funext fun t => TwoStep.via_bind _ (B A t) _))
attribute [local irreducible] Ball in
theorem coded_inj {M Z : Type} (y : M ⊕ Z) : Injective (coded y) := by
  rcases y with m | z
  · intro c c' e
    refine Subtype.ext (funext fun i => ?_)
    have := congrFun (congrArg Prod.snd e) i
    have all (x : Challenge) : x.1 i ∈ ({-1, 0, 1} : Finset ℤ) := by
      obtain ⟨x, hx⟩ := x
      rw [Ball, mem_filter, Fintype.mem_piFinset] at hx
      exact hx.1 i
    have h := all c
    have h' := all c'
    simp only [coded, mem_insert, mem_singleton] at this h h'
    rcases h with h | h | h <;> rcases h' with h' | h' | h' <;> rw [h, h'] at this ⊢ <;> exact absurd this (by decide)
  · exact fun _ _ e => congrArg Prod.fst e
theorem same_via {p p' : Prog Q R α} (u : Ladder.Same p p') (f : (x : Q) → Prog G RG (R x)) : Ladder.Same (p.via f) (p'.via f) := by
  have e (p : Prog Q R α) (τ : Type) (g : (x : G) → τ → PMF (RG x × τ)) (s) :
      lawWith g (p.via f) s = lawWith (fun x s => lawWith g (f x) s) p s := by
    induction p generalizing s with
    | ret a => rfl
    | draw q k ih => exact congrArg q.bind (funext fun b => ih b s)
    | ask x k ih => exact (Common.lawWith_bind ..).trans (congrArg _ (funext fun r => ih r.1 r.2))
  exact fun τ g s => by rw [e, e, u]
/-- Code that answers each call by at most one call, and makes no other, keeps all counts. -/
theorem within_one {B : Attacker I Q R α} {j q d n} (u : B.Within (fun _ => true) (Law.Plain (fun _ => true) · j) q d n)
    (c : Code I R α J RG β) (pw : Law.Pointwise (fun _ => true) (fun _ => true) 1 c.host)
    (hf : ∀ i, Law.Calls (fun _ => true) (c.first i) 0) (hl : ∀ r s, Law.Calls (fun _ => true) (c.last r s) 0) :
    (B.inside c).Within (fun _ => true) (Law.Plain (fun _ => true) · j) q d n ∧
      ∀ i, Alike (c.run B.shadow i) ((B.inside c).shadow i) := by
  have live {t : Tree B.S Q R α} {q d ψ s n} (ht : t.Caps (fun _ => false) (Law.Plain (fun _ => true) · j) q d 0)
      (v : t.Live (fun _ => true) ψ n) : (t.serve c.host c.last s).Live (fun _ => true) ψ n := by
    induction t generalizing q d ψ s n with
    | ret b =>
      have : (after (c.last b s) (.ret : β → Tree B.S G RG β)).Live (fun _ => true) ψ (0 + 0) :=
        live_after ((Law.calls_iff.1 (hl b s)).imp fun _ _ _ => trivial)
      exact this.mono (by omega)
    | draw p f ih => exact fun b hb => ih b (ht b hb) (v b hb)
    | ask x f ih =>
      obtain ⟨g, hg, eq⟩ := pw x s rfl
      have h1 : 1 ≤ n := v.1
      rw [show n = 1 + (n - 1) by omega]
      refine live_after ?_
      rw [eq]
      exact Law.spends_map.2 ((Law.calls_iff.1 hg.calls).imp fun r m _ => (ih r (ht.2 r) (v.2 r)).mono (Nat.le_add_left ..))
    | act m op f ih => exact fun i hi => ih i (ht.2 i) (v i hi)
    | layer l f t ih =>
      have w := Live.serve (Live.imp v fun v hv => ih (s := s) ht.2.2.2 hv) c.host s
      rw [serve_every fun x => stays_plain pw (ht.1 x)] at w
      exact Live.imp (Live.bind_iff.1 w) fun _ y => y
  refine ⟨⟨⟨u.1.1, fun i => caps_after_none fun y => caps_serve _ (u.1.2 y.1)
    (fun f s v => (plain_served pw v s).mono (mul_one j).le) _⟩, fun i => ?_⟩, fun i => ?_⟩
  · have : (after (c.first i) fun y => (B.tree y.1).serve c.host c.last y.2).Live (fun _ => true) B.start (0 + n) :=
      live_after ((Law.calls_iff.1 (hf i)).imp fun y _ _ => (live (u.1.2 y.1) (u.2 y.1)).mono (Nat.le_add_left ..))
    exact this.mono (by omega)
  · refine (congrArg (Alike _) (shadow_after (c.first i) _ B.start)).mpr ?_
    exact Alike.bind_right _ fun y => shadow_serve c.last (u.1.2 y.1) (fun f v => stays_plain pw v) _ _
set_option exponentiation.threshold 500 in
theorem oneOracleQuantum : OneOracleQuantum := by
  intro ζ rank K _ _ _ E A q d h hζ bij c D A' B L'
  obtain ⟨c', same⟩ := around_meets A (fun i : Mat × Vec 6 Fq => (fun rho => (((rho, i.1), -i.2), ())) <$> sample (unif Rho))
    (fun a _ => pure a) (n₁ := 0) (n₂ := 0) c (fun _ _ _ => trivial) fun _ _ => trivial
  rw [zero_add, add_zero] at c'
  have seed (i) : Ladder.Same (seeded (curry A.shadow) i) (A'.shadow i) :=
    Ladder.Same.trans (.of_eq (congrArg (Prog.draw _) (funext fun _ => (bind_pure _).symm))) (same i)
  obtain ⟨bound, ⟨pw, own⟩, pw', own'⟩ :=
    TwoStep.twoSteps _ _ _ _ _ _ _ K _ (fips rank) E named A' q d h (unif _) (good ζ) uniformBall c'
  have all {Z Z' : Type} : (Sum.elim (fun _ => true) fun _ => true : Z ⊕ Z' → Bool) = fun _ => true :=
    funext fun y => by cases y <;> rfl
  obtain ⟨w₁, s₁⟩ := (lift _ _ _ _ _ _ _ _ A' ((fips rank).merge named E) _ _ q d h 4 own).1 2 c' pw
  obtain ⟨w₂, s₂⟩ := (lift _ _ _ _ _ _ _ _ A' L' _ _ q d h 6 own').1 3 c' pw'
  rw [all] at w₁ w₂
  let fin (r : World.Target × (Fin 256 → ℤ)) (i : Mat × Vec 6 Fq) :=
    (r.1.1, spread r.1.2.1 - (i.1.app r.1.2.2 + scale r.2 i.2), r.1.2.2, r.2)
  obtain ⟨w₃, s₃⟩ := within_one w₁ ⟨_, fun i => pure (i, i), fun x s => (·, s) <$> call x, fun r i => pure (fin r i)⟩
    (fun x s _ => ⟨call x, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩) (fun _ => trivial) fun _ _ => trivial
  obtain ⟨w₄, s₄⟩ := within_one w₃ typed (by
    rintro (m | z) s -
    · exact ⟨.ask (.inl m) fun c => .ret c.1, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
    · exact ⟨.ask (.inr z) .ret, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩) (fun _ => trivial) fun _ _ => trivial
  refine ⟨?_, ?_, w₄, fun b => ?_, w₂⟩
  · have b : _ ≤ _ + _ + 8 * D ^ 2 * _ + 4 * D * _ + Real.pi ^ 2 * D ^ 3 / _ := bound _ _ (fips_apart rank) (fips_near rank bij)
    have e₂ : (fips rank).two named (unif _) (good ζ) (seeded (curry A.shadow)) = (fips rank).two named (unif _) (good ζ) A'.shadow :=
      Ladder.Same.pr (.right _ fun i => .left (seed i) _) _
    have e₁ : (fips rank).one named (unif _) (good ζ) uniformBall (((fips rank).merge named E).run (seeded (curry A.shadow))) =
        (fips rank).one named (unif _) (good ζ) uniformBall (((fips rank).merge named E).run A'.shadow) :=
      Ladder.Same.pr (.right _ fun i => .left (same_run _ seed i) _) _
    have e₃ : TwoStep.sprp E (L'.run A'.shadow ()) = TwoStep.sprp E (aside L'.ν ((A'.through L').shadow ())) := by
      simp only [TwoStep.sprp, pr_eq_of_same (s₂ ())]
    refine ((tie_two rank ζ _ hζ).trans e₂).trans_le ?_
    rw [← e₁, e₃] at b
    linarith [tie_one rank ζ (curry A.shadow) E uniformBall, loss_le D (by positivity)]
  · rw [typed_eq]
    refine Ladder.Same.pr (.right _ fun M => .right _ fun t => .left ?_ _) _
    have one : Ladder.Same (toOneQ rank E (curry A.shadow) M t) (aside (fips rank).cell _) :=
      .trans (.left ((same_run _ seed (M, t)).trans (s₁ (M, t))) _) (.trans (.of_eq (aside_map _ _ (fin · (M, t))))
        (same_of_alike (Alike.aside _ (.trans (by
          show Alike _ ((_ : Prog _ _ _).serve _ (M, t) >>= _)
          rw [serve_pass, bind_map_left]) (s₃ (M, t))))))
    exact (same_via one _).trans (.trans (.of_eq (aside_typed _ _ _)) (same_of_alike (Alike.aside _ (s₄ (M, t)))))
  · obtain ⟨m, s⟩ := trims _ _ _ _ B _ _ _ _ _ b w₄
    obtain ⟨m', s'⟩ := unrolls _ _ _ _ _ _ _ _ coded 2 q d _ (fun y _ => coded_inj y) m
    exact ⟨m', fun i => same_trans (fun τ g t _ => s i τ g t) (s' i)⟩
theorem exists_rank {C : Type} [Nonempty C] (s : Finset C) : ∃ rank : ℕ → C, Set.BijOn rank (Set.Iio #s) s := by
  refine ⟨fun n => if h : n < #s then s.equivFin.symm ⟨n, h⟩ else Classical.arbitrary C,
    fun n hn => ?_, fun n hn m hm e => ?_, fun c hc => ⟨s.equivFin ⟨c, hc⟩, (s.equivFin _).2, ?_⟩⟩
  · simp only [dif_pos (show n < #s from hn)]; exact (s.equivFin.symm _).2
  · simp only [dif_pos (show n < #s from hn), dif_pos (show m < #s from hm)] at e
    exact congrArg Fin.val (s.equivFin.symm.injective (Subtype.ext e))
  · simp only [dif_pos (s.equivFin ⟨c, hc⟩).2, Fin.eta, Equiv.symm_apply_apply]
set_option exponentiation.threshold 500 in
theorem oneOracleSizes : OneOracleSizes := ⟨by norm_num, by norm_num, by norm_num, by norm_num, exists_rank Ball⟩
end Quantum.Lifting
