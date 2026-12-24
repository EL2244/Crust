import Refine.MoulinSealedBound.Moves.Fresh.Statement
import Refine.MoulinSealedBound.Moves.Careful.Main
import MoulinMajority.Sealed.OnBytes.Moves.Fresh.Walk
/-! # A sound attacker on the code with resharing breaks neither the budget nor the caps, but for a collision -/
noncomputable section
namespace Refine.MoulinSealedBound.Moves.Fresh
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof
open MoulinMajority.Sealed.OnBytes.Moves MoulinMajority.Sealed.OnBytes.Moves.Making
open MoulinMajority.Sessions (types)
open Refine.Moulin (part)
open MoulinMajority.Sealed.OnBytes.Moves.Fresh (Walk fairBid addsBid bidden relay_fair within breaks breaks_le)
open Careful (guard kept checked guard_eq guard_paced guard_gains)
variable {G : Setup} {α : Type} {T : Site} {K : MoulinMajority.Kem}

theorem Sound.less {p : Prog (Call G) Call.Reply α} : ∀ {L L'}, Sound p L → L' ⊆ L → Sound p L' := by
  induction p with
  | ret a => exact fun _ _ => trivial
  | draw q k ih => exact fun h s b m => ih b (h b m) s
  | ask x k ih => exact fun h s => ⟨h.1, fun z m v => h.2.1 z m (s v), fun y => ih y (h.2.2 y) (List.append_subset.2 ⟨List.subset_append_left .., List.subset_append_of_subset_right _ s⟩)⟩
theorem kept_sound (p : Prog (Call G) Call.Reply α) : ∀ L s, Sound p L → Sound (Prod.fst <$> p.serve kept s) L := by
  induction p with
  | ret a => exact fun _ _ _ => trivial
  | draw q k ih => exact fun L s u b m => ih b L s (u b m)
  | ask x k ih =>
    intro L s u
    cases x with
    | step i run x =>
      rcases c : checked s x with _ | x' <;> simp only [Prog.serve, Careful.kept, c, Option.elim]
      · exact ih _ _ _ ((u.2.2 none).less (List.subset_append_right ..))
      have e : named (.step i run x') = named (.step i run x) ∧ ∀ p p', x' = .inr (.copy p p') → x = x' := by
        rcases x with _ | ⟨p, task, period, v, _ | key⟩ | _ | _ | _
        case inr.open.some =>
          rw [checked] at c; split_ifs at c
          · cases c; exact ⟨rfl, fun _ _ _ => rfl⟩
          · obtain ⟨z, -, rfl⟩ := Option.map_eq_some_iff.1 c; exact ⟨rfl, nofun⟩
        all_goals cases c; exact ⟨rfl, fun _ _ _ => rfl⟩
      exact ⟨fun j r p p' q => by cases q; exact u.1 i run p p' (by rw [e.2 p p' rfl]), e.1 ▸ u.2.1, fun y => e.1 ▸ ih _ _ _ (u.2.2 _)⟩
    | _ => exact ⟨u.1, u.2.1, fun r => ih r _ _ (u.2.2 r)⟩
/-- The number of the draw. -/
def spelled (z : Party G × Fin 256 × Bool × Fin (2 ^ 64) × Dig) : Party G × Sealed.OnBytes.Source := (z.1, z.2.2.2.1 + 2 ^ 64 * z.2.1.val + 2 ^ 72 * z.2.2.1.toNat, z.2.2.2.2)
theorem spelled_inj : Injective (spelled (G := G)) := by
  rintro ⟨i, k, b, p, s⟩ ⟨i', k', b', p', s'⟩ e
  simp only [spelled, Prod.mk.injEq] at e ⊢
  have := k.2; have := k'.2; have := p.2; have := p'.2
  obtain ⟨e₁, e₂, e₃⟩ := e
  cases b <;> cases b' <;> simp only [Bool.toNat_false, Bool.toNat_true] at e₂
  exacts [⟨e₁, Fin.ext (by omega), rfl, Fin.ext (by omega), e₃⟩, by omega, by omega, ⟨e₁, Fin.ext (by omega), rfl, Fin.ext (by omega), e₃⟩]
theorem passed_fair (p : Prog (Call G) Call.Reply α) : ∀ L, Sound p L → Walk fairBid addsBid (p.via (passed T K)) (L.map spelled) fun _ _ => True := by
  induction p with
  | ret a => exact fun _ _ => trivial
  | draw q k ih => exact fun L u b m => ih b L (u b m)
  | ask x k ih =>
    intro L u
    cases x with
    | ora z => exact ⟨trivial, fun y => ih y L (u.2.2 y)⟩
    | fn z => exact ⟨trivial, fun y => ih y L (u.2.2 y)⟩
    | key j => exact ⟨trivial, fun y => ih _ L (u.2.2 _)⟩
    | step i run x =>
      by_cases c : Short x
      swap; · simp only [Prog.via, passed, if_neg c]; exact ih _ L ((u.2.2 none).less (List.subset_append_right ..))
      simp only [Prog.via, passed, if_pos c]
      have e : (bidden x).map (i, ·) = (named (.step i run x)).map spelled := by rcases x with _ | _ | _ | _ | _ <;> rfl
      refine ⟨⟨fun p p' q => u.1 i run p p' (q ▸ rfl), fun s m v => ?_⟩, fun y => ?_⟩
      · obtain ⟨z, mz, ez⟩ := List.mem_map.1 (e ▸ List.mem_map_of_mem (f := (i, ·)) m)
        obtain ⟨z', mz', ez'⟩ := List.mem_map.1 v
        exact u.2.1 z mz (spelled_inj (ez.trans ez'.symm) ▸ mz')
      · have := ih _ _ (u.2.2 (y.map (·.1)))
        rwa [List.map_append, ← e] at this
theorem fair_of {A : Adversary G α} {S} (s : Sparing A S) (i) : Walk Sealed.OnBytes.Moves.Fresh.fair Sealed.OnBytes.Moves.Fresh.adds
    ((relay T K G α).run ((lift T K G α).run ((guard G α).run A)) i) [] fun _ _ => True := by
  refine relay_fair (fun i => ?_) i
  rw [lift_eq, guard_eq]
  exact passed_fair _ [] (kept_sound _ _ _ (s.2.2 _))
/-- A win with no condition is a win within the budget and the caps behind the relay, or a break. -/
theorem free_le (r) (hT : Suits T G K) (co : T.Codes G) (p : α → Config (layered (wire G)) → Prog (Oracle G) (Oracle.Ans G) Prop) (P : α → Log (layered (wire G)) → Prop)
    (hw : Reads fun a g => p a g >>= fun v => pure (v ∧ P a g.log ∧ Trusted g.log)) (sw : Seemly K fun a g => p a g >>= fun v => pure (v ∧ P a g.log ∧ Trusted g.log))
    {A : Adversary G α} {M S} (q : Paced A M S) (s : Sparing A S) {v : Gains} (hv : v.Bounds Threshold.Move.isOracle ((lift T K G α).run ((guard G α).run A))) :
    let B := (relay T K G α).run ((lift T K G α).run ((guard G α).run A))
    Careful.chance T K r (fun a g => p a g >>= fun v => pure (v ∧ P a g.log)) A ≤
      RealKem.reach K (wire G) (fun a g => p a g >>= fun v => pure (v ∧ P a g.log ∧ Budget g.log ∧ Capped g.log)) B + breaks K (wire G) B + byteTerm K G v M := by
  intro B
  have pc := lift_paced (T := T) (K := K) (guard_paced q)
  exact (Careful.chance_le (fun a c _ t => by simp only [t, and_true]) A).trans ((chance_le wishes using_holds making_holds moving_holds r hT hw _).trans
    ((reach_le draws veils forgets swaps relayed hT.laid.ok hT.even co sw hv pc.1).trans (add_le_add (within hT.laid.ok p P (fair_of s)
      ((relays G T K α).2.2 0 M S _ pc).2.1.2 (le_min s.1 s.2.1)) le_rfl)))
theorem forged_le (r) (hT : Suits T G K) (co : T.Codes G) {A : Adversary G Claim} {M S} (q : Paced A M S) (s : Sparing A S) {v : Gains}
    (hv : v.Bounds Threshold.Move.isOracle ((lift T K G _).run ((guard G _).run A))) : let B := (relay T K G _).run ((lift T K G _).run ((guard G _).run A))
    Careful.chance T K r forgedFree A ≤ RealKem.forgeryHere K (wire G) B + breaks K (wire G) B + byteTerm K G v M := by
  refine (free_le r hT co _ (fun (f : Claim) w => Stored w f.1 ∧ ¬ ExcusedHere w f.1 f.2.1) (reads_log fun f w => (Stored w f.1 ∧ ¬ ExcusedHere w f.1 f.2.1) ∧ Trusted w)
    (seemly_of (fun f c => ⟨(fun b => b ∧ (Stored c.log f.1 ∧ ¬ ExcusedHere c.log f.1 f.2.1) ∧ Trusted c.log) <$> _, (Hop.via_map ..).symm⟩) fun f c u => ?_) q s hv).trans_eq ?_
  · have h := blank_like c u
    simp only [ExcusedHere, h.stored, h.approved, h.trusted]
  · simp only [and_assoc]; rfl
theorem found_le (r) (hT : Suits T G K) (co : T.Codes G) {A : Adversary G (Guess G)} {M S} (q : Paced A M S) (s : Sparing A S) {v : Gains}
    (hv : v.Bounds Threshold.Move.isOracle ((lift T K G _).run ((guard G _).run A))) : let B := (relay T K G _).run ((lift T K G _).run ((guard G _).run A))
    Careful.chance T K r found A ≤ RealKem.exposure K (wire G) B + breaks K (wire G) B + byteTerm K G v M := by
  have e : (found : Goal (layered (wire G)) (Guess G)) = fun a g => found a g >>= fun v => pure (v ∧ True) := by simp only [and_true, bind_pure]
  rw [e]
  refine (free_le r hT co _ (fun _ _ => True) (reads_found fun w => True ∧ Trusted w) (seemly_of (fun a c => ?_) fun a c u => ?_) q s hv).trans_eq ?_
  · cases a with
    | key k x => exact ⟨.ask (Box.Ora.a k.rho) fun A => .ret ((Stored c.log k ∧ Box.Finds A k.t x) ∧ True ∧ Trusted c.log), rfl⟩
    | modP i k x => exact ⟨.ret _, rfl⟩
    | modQ i k x => exact ⟨.ret _, rfl⟩
  · have h := blank_like c u
    have e : (RealKem.plain (blank c)).state = (RealKem.plain c).state := rfl
    cases a <;> simp only [found, Sealed.OnBytes.Moves.Keeps, h.stored, h.trusted, h.bad, e]
  · simp only [true_and]; rfl
theorem unforgeable : Unforgeable := fun G T K r n M S A hT co f a p s => by
  intro m c B
  have a' := lift_calls (T := T) (K := K) (((Careful.guarded G T K r).2.2 _ A n M S).1 a)
  have k := (relays G T K _).2.2 n M S _ (lift_paced (guard_paced p))
  have h₁ := forged_le r hT co p s ((Hop.meets _ _ _ _ Threshold.Move.isOracle).1 _ n a')
  have h₂ := RealKem.OwnKey.unforgeable G K (wire G) _ _ S _ hT.kem f (k.2.2 a') k.2.1
  have h₃ := breaks_le f.1.1 (Sealed.OnBytes.mono_counted _) ((Hop.meets _ _ _ _ Threshold.Move.isOracle).1 _ _ (k.2.2 a')) k.2.1.1
  linarith
theorem secret : Secret := fun G T K r n M S pre A hT co f a p s => by
  intro m c B
  have a' := lift_calls (T := T) (K := K) (((Careful.guarded G T K r).2.2 _ A n M S).1 a)
  have k := (relays G T K _).2.2 n M S _ (lift_paced (guard_paced p))
  have h₁ := found_le r hT co p s ((Hop.meets _ _ _ _ Threshold.Move.isOracle).1 _ n a')
  have h₂ := RealKem.Main.secret G K (wire G) _ _ S pre _ hT.kem f (k.2.2 a') k.2.1
  have h₃ := breaks_le f.1.1 (Sealed.OnBytes.mono_counted _) ((Hop.meets _ _ _ _ Threshold.Move.isOracle).1 _ _ (k.2.2 a')) k.2.1.1
  linarith
theorem quantum : UnforgeableQuantum := fun G T K r n d h M S A hT co f a p s => by
  intro m N v c B
  have p' := guard_paced p
  have g₁ := (lift_gains (T := T) (K := K) p'.1).1 ((guard_gains p.1).1 ((Hop.meets _ _ _ _ Call.isOra).2 A n d h a))
  have g := relay_gains relays g₁ ((lift_gains p'.1).2 ((guard_gains p.1).2 ((Hop.back.2.1 _ _ _ _ Call.isOra).2 A n d h a))) (lift_paced p')
  have k := ((relays G T K _).2.2 0 M S _ (lift_paced p')).2.1
  have h₂ := (Real.sqrt_le_iff.1 (RealKem.OwnKey.unforgeable_under G K (wire G) n d h (4 * M + G.n) _ S _ hT.kem (by rw [← Nat.add_assoc]; exact f) g.1 g.2 k)).2
  exact (forged_le r hT co p s g₁).trans (add_le_add (add_le_add h₂ (breaks_le f.1.1 (mono_relayed n d h _) g.1 k.1)) le_rfl)
theorem secretQuantum : SecretQuantum := fun G T K r n d h M S pre A hT co f a p s => by
  intro m N v c B
  have p' := guard_paced p
  have g₁ := (lift_gains (T := T) (K := K) p'.1).1 ((guard_gains p.1).1 ((Hop.meets _ _ _ _ Call.isOra).2 A n d h a))
  have g := relay_gains relays g₁ ((lift_gains p'.1).2 ((guard_gains p.1).2 ((Hop.back.2.1 _ _ _ _ Call.isOra).2 A n d h a))) (lift_paced p')
  have k := ((relays G T K _).2.2 0 M S _ (lift_paced p')).2.1
  have h₂ := (Real.sqrt_le_iff.1 (RealKem.Main.secret_under G K (wire G) n d h (4 * M + G.n) _ S pre _ hT.kem (by rw [← Nat.add_assoc]; exact f) g.1 g.2 k)).2
  exact (found_le r hT co p s g₁).trans (add_le_add (add_le_add h₂ (breaks_le f.1.1 (mono_relayed n d h _) g.1 k.1)) le_rfl)
end Refine.MoulinSealedBound.Moves.Fresh
