import Graupel.Adaptive.Quantum.Proof.StrongAfter.SignStages
open Common.Hop
/-! # After influenced keys, with the record of picked points: the game with the ideal signer and the game with no table -/
noncomputable section
namespace Graupel.Adaptive.After.Uniform.Kept
open Classical Function Common Graupel.Falls Graupel.Proof Graupel.Proof.Sign Graupel.Proof.Sign.Table
open Common (Layer Nothing)
open Graupel (Key)
open Graupel.Falls.Signer.Pointed.Shifted (free)
open Graupel.Proof.Two.Sign (holder)
open Graupel.Proof.Two.Sign.Table (avg_holder)
open Graupel.Proof.Whole (Pays sided costs_map costs_of_calls)
open Graupel.Release.Marks (Points via_ending)
open Graupel.Tamper (any above mm mb bm)
open Graupel.IdealKeygen (spread lazy_start lazy_core)
open scoped ENNReal
attribute [local irreducible] rowsUnderSk rowsUnderOk
variable {S : Source} (B : Caller S)
/-- The chance of a win for the holder k and the halves c1 in a, where law gives the reply to the choice. -/
def won (rho seed : Key) (A : Mat) (k : Holder) (a : Bodies) (law : Laws S) : ℝ≥0∞ :=
  value caps engine (cells ⟨rho, seed, A, a.1, a.2⟩) (B ⟨rho, k.T, seed, 0, 0⟩) law
theorem won_avg {β : Type} (rho seed A k a) (μ : PMF β) (law : β → Laws S) :
    avg μ (fun b => won B rho seed A k a (law b)) = won B rho seed A k a fun c => μ.bind (law · c) := value_avg ..
theorem won_le_one (rho seed A k a law) : won B rho seed A k a law ≤ 1 := PMF.coe_le_one _ _

/-! ## The game with the ideal signer -/
theorem sign_eq : (Strong.sign S).chance B = (spread fun rho seed A k => avg (unif rowsSk.R) fun a => avg (unif rowsOk.R) fun a' =>
    avg rowsSk.secret fun x => avg rowsOk.secret fun x' => avg (rowsSk.body a x (engine.pay x k.s k.γ)) fun b =>
      avg (rowsOk.body a' x' (engine.fed x k x')) fun b' => won B rho seed A k (a, a') fun c =>
        (S.draw c (above ⟨⟨⟨rho, k.T, seed, b, b'⟩, A, a, a'⟩, k, x, x'⟩)).map fun y =>
          settled y.1 { k with γ := y.2.1 } (seedOf (x.1, y.2.2))).toReal := by
  let law (κ : Up.Keys engine) (c : S.Choice) : Code engine (Bodies × Up.Keys engine) := (fun y => (y.1, put κ y)) <$> sample (S.draw c (above κ))
  have same {Q α : Type} {R : Q → Type} (p : Prog Q R α) : id <$> p = p := id_map p
  have run (κ : Up.Keys engine) : (Prog.serve (Strong.sign S).host (B (blank κ.table.toPublic)) (.inl (false, κ)) >>= fun y =>
      (Strong.sign S).last y.1 y.2) = (whole caps engine (law κ) (fun t d => pure (Tamper.shifted d (t.k, seedOf t.x)))
        (B (blank κ.table.toPublic))).via fun z => call (Sum.inr z) :=
    run_staged caps engine (R := Nothing) (V := Top.Ans engine.toEngine) (fun z => call (Sum.inr z)) id
      (fun x s => ((same _).trans (Hop.via_map ..)).symm) (fun _ _ => rfl) (law κ) _ κ id
      (by rintro (_ | _ | _ | _) <;> rfl) (by rintro _ (_ | _ | _ | _) <;> rfl) (fun _ => rfl) (fun _ _ => rfl) _
  have one (κ : Up.Keys engine) (p T) : lazy _ (whole caps engine (law κ) (fun t d => pure (Tamper.shifted d (t.k, seedOf t.x))) p) T true =
      value caps engine T p fun c => (S.draw c (above κ)).map fun y => settled y.1 { κ.k with γ := y.2.1 } (seedOf (κ.x.1, y.2.2)) :=
    (whole_value p (fun c => (S.draw c (above κ)).map fun y => (y.1, put κ y)) (fun t d => .pure (Tamper.shifted d (t.k, seedOf t.x)))
      (fun c f T => by rw [bm, Table.lazy_sample, avg_map]; rfl) fun _ _ _ _ => pure_now ..).trans (congrArg _ (funext fun c => PMF.map_comp ..))
  refine congrArg ENNReal.toReal ((congrArg (· true) (fixed_aside ..)).trans ?_)
  refine (congrArg (fun p => lazy _ (raise p) _ true) ((bm ..).trans ((bm ..).trans
    ((bind_congr run).trans (Hop.via_bind ..).symm)))).trans ((congrArg (lazy _ · _ true) (raise_lower _)).trans ?_)
  refine (lazy_start ..).trans (congrArg _ (funext fun rho => congrArg _ (funext fun seed => congrArg _ (funext fun A =>
    congrArg _ (funext fun k => congrArg _ (funext fun a => congrArg _ (funext fun a' => ?_)))))))
  exact congrArg _ (funext fun x => congrArg _ (funext fun x' => congrArg _ (funext fun b => congrArg _ (funext fun b' => one ..))))

/-! ## The game with no table -/
section
variable (D : Drift S)
theorem core_last (C : Sign.Caps) (E : Two.Sign.Engine) (P : Plant E) (a) (s : Now E) :
    Hop.second (ending (coring C E) (·.1.pk) a s) = (verdict C E a s).via fun z => (Sign.Table.route P z).via (swapped E) := by
  rw [Hop.second, via_ending, via_ending, coring_eq, second_eq]; rfl
abbrev coreHost (x s) := raise (((toCore D).comp (free D)).host x s)
theorem core_below (P b' s x) (h : b'.isSome ∨ Signer.Call.isOra x) :
    raise ((((Signer.toCore caps engine).host x P).via Tamper.widen).serve ((free D).inner (Fixed.Ans engine.toEngine)) (b', s)) =
      (fun y => ((y.1, P), b', y.2)) <$> (signingKept caps engine x s).via (coreRoute P) := by
  have only : b'.isSome ∨ Tamper.Only Signer.Call.isOra ((Signer.toCore caps engine).host x P) := h.imp_right fun hx => by
    rcases x with (z | z) | _ | _ | _
    · exact ⟨rfl, fun _ => trivial⟩
    · refine Tamper.Only.map _ ?_
      rcases z with z | z | z <;> unfold Sign.Plant.read <;> dsimp only <;> split_ifs <;> first | trivial | exact fun _ => trivial
    all_goals cases hx
  have under : (fun y t => raise ((Signer.Pointed.core caps engine).inner (Fixed.Ans engine.toEngine) y t)) =
      Hop.under (Fixed.Ans engine.toEngine) (coringKept caps engine) := by
    funext y t; rcases y with x | z
    exacts [raise_right _, rfl]
  refine (congrArg raise (Tamper.serve_widen _ _ _ _ _ _ b' only s)).trans ((raise_map ..).trans
    ((congrArg _ ((raise_serve ..).trans (congrArg (Prog.serve · _ s) under))).trans ?_))
  exact (mm (fun y => ((y.1, y.2.1), b', y.2.2)) ..).symm.trans ((congrArg _ (Signer.Pointed.core_kept caps engine P x s)).trans (mm ..))
theorem core_run (P k K) (b : Bodies) (p) : (Prog.serve (coreHost D) p (.inl (false, (b, none), P), none, fresh engine (k, K)) >>= fun y =>
      raise (((toCore D).comp (free D)).last y.1 y.2)) = (whole caps engine (fun c : S.Choice => pure (b, c))
        (fun c (d : Shift) => (·, K) <$> sample (D.move (D.down c d.2) k)) p).via (coreRoute P) := by
  have ora (u t s z) : coreHost D (.inl (.inl (.ora z))) (.inl (u, t, P), none, s) = (·, .inl (u, t, P), none, s) <$>
      (call z).via (coreRoute P) := by
    refine (raise_map ..).trans ((congrArg (fun q => _ <$> raise (Prog.serve _ q _)) (mm ..)).trans ?_)
    refine (congrArg (fun q => _ <$> raise q) (Common.serve_map ..)).trans ((congrArg _ (raise_map ..)).trans ((mm ..).trans ?_))
    exact (congrArg _ ((core_below D P none s _ (.inr rfl)).trans (congrArg _ (signing_ora ..)))).trans ((mm ..).trans (mm ..))
  refine run_whole caps engine (coreRoute P) (l := fun a s => raise (((toCore D).comp (free D)).last a s)) _ _ _
    (fun c => (.inl (true, (b, some c), P), none, fresh engine (k, K))) (fun s => (.inr (true, P), some true, s))
    (by rintro ((z | _ | _ | _) | _); exacts [ora .., rfl, rfl, rfl, rfl]) (by rintro _ (z | _ | _ | _); exacts [ora .., rfl, rfl, rfl])
    (fun x s => ?_) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun a s => (congrArg (fun q => raise (right q)) (id_map _)).trans
      ((raise_right _).trans (core_last caps engine P a s))) p
  refine (raise_map ..).trans ((congrArg (fun q => _ <$> raise q) (Common.serve_map ..)).trans ((congrArg _ (raise_map ..)).trans ((mm ..).trans ?_)))
  exact (congrArg _ (core_below D P (some true) s x (.inl rfl))).trans (mm ..)
theorem core_won (rho seed A k K) (a b : Bodies) : lazy (laws (Fixed.dist engine.toEngine) Mid.dist)
    (Prog.serve (coreHost D) (B ⟨rho, k.T, seed, 0, 0⟩) (.inl (false, (b, none), ⟨rho, seed, A, a.1, a.2⟩), none, fresh engine (k, K)) >>=
      fun y => raise (((toCore D).comp (free D)).last y.1 y.2)) (fun _ => none) true =
    won B rho seed A k a fun c => .pure (b, fun d => (D.move (D.down c d.2) k).map (·, K)) := by
  refine (congrArg (lazy _ · _ true) ((core_run ..).trans (Table.via_via ..).symm)).trans
    ((congrArg (· true) ((lazy_swapped ..).trans (lazy_cells ..).symm)).trans ?_)
  refine (whole_value _ (fun c => .pure (b, c)) (fun c d => (D.move (D.down c d.2) k).map (·, K))
    (fun c f T => pure_now ..) fun c d f T => ?_).trans ?_
  · rw [bm, Table.lazy_sample, avg_map]; rfl
  · simp only [PMF.pure_map, won]
theorem core_eq : Game.chance (free D) (tableless D B) = (spread fun rho seed A k => avg (unif GeneratorSeed) fun K =>
    avg (unif (rowsSk.R × rowsSk.R)) fun r => avg (unif (rowsOk.R × rowsOk.R)) fun r' => won B rho seed A k (r.1, r'.1) fun c =>
      .pure ((r.2, r'.2), fun d => (D.move (D.down c d.2) k).map (·, K))).toReal := by
  rw [tableless, ← chance_comp, chance_eq]
  refine congrArg _ (Eq.trans (b := avg (Two.Sign.holders engine) fun k => avg (unif GeneratorSeed) fun K =>
    avg (unif (Key × (rowsSk.R × rowsSk.R) × rowsOk.R × rowsOk.R)) fun x => won B k.pk.rho x.1 k.pk.A k (x.2.1.1, x.2.2.1) fun c =>
      .pure ((x.2.1.2, x.2.2.2), fun d => (D.move (D.down c d.2) k).map (·, K))) ?_ ?_)
  · exact (bind_true ..).trans (congrArg _ (funext fun k => (bind_true ..).trans (congrArg _ (funext fun K => (bind_true ..).trans
      (congrArg _ (funext fun x => core_won B D _ _ _ k K (x.2.1.1, x.2.2.1) (x.2.1.2, x.2.2.2)))))))
  refine (lazy_core engine _).trans (congrArg _ (funext fun rho => congrArg _ (funext fun seed => congrArg _ (funext fun A => ?_))))
  exact avg_holder engine rho A fun rho A k => avg (unif GeneratorSeed) fun K =>
    avg (unif (rowsSk.R × rowsSk.R)) fun r => avg (unif (rowsOk.R × rowsOk.R)) fun r' => won B rho seed A k (r.1, r'.1) fun c =>
      .pure ((r.2, r'.2), fun d => (D.move (D.down c d.2) k).map (·, K))
end

/-! ## Layers on a written table -/
section
variable {Q τ : Type} {R : Q → Type}
abbrev Planted := Signer.State (Plant engine.toEngine × Holder × GeneratorSeed) engine.Block Unit × Points
/-- A layer in three stages on the rules for a written table, with a value in τ beside its state until the change. -/
abbrev planting (first : Unit → Prog (Q ⊕ Top) (Two R (Top.Ans engine.toEngine)) (Public engine × τ × Planted))
    (choose : S.Choice → τ × Planted → Prog (Q ⊕ Top) (Two R (Top.Ans engine.toEngine)) (Bodies × τ × Planted)) :=
  staged (Top.dist engine.toEngine) (plantedKept caps engine R) (ending (planted caps engine) (·.2.1.pk)) false
    first (oracles (plantedKept caps engine R)) choose fun (d : Shift) s => pure (true, ((s.2.1.1.1, Tamper.shifted d s.2.1.1.2), s.2.1.2), s.2.2)
theorem planting_run (first choose) (P : Plant engine.toEngine) (t : τ) (k) (law : S.Choice → Code engine (Bodies × Holder × GeneratorSeed))
    (chosen : ∀ c, choose c (t, ((P, k), (.start, ()), .start), .start) = (fun y => (y.1, t, ((P, y.2), (.start, ()), .start), .start)) <$> (law c).via (inside engine P))
    (a : (x : Q) → PMF (R x)) (p) :
    (Prog.serve (planting (R := R) first choose).host p (.inl (false, t, ((P, k), (.start, ()), .start), .start)) >>= fun y =>
      (planting first choose).last y.1 y.2).via (Table.tell a) =
      (whole caps engine law (fun k d => pure (Tamper.shifted d k)) p).via (Sign.Table.route P) := by
  have pre (k x) : oracles (plantedKept caps engine R) x (t, ((P, k), (.start, ()), .start), .start) =
      (·, t, ((P, k), (.start, ()), .start), .start) <$> (waiting caps engine x).via (inside engine P) := by
    rcases x with z | _ | _ | _
    · exact (congrArg _ ((planted_step caps engine P _ (fresh engine k)).trans (congrArg _ (signing_ora ..)))).trans ((mm ..).trans (mm ..))
    all_goals rfl
  exact (congrArg _ (run_staged caps engine (inside engine P) (fun s => (((P, s.1.1), s.1.2), s.2)) (planted_step caps engine P)
    (planted_last caps engine P) law (fun k d => Tamper.shifted d k) _ (fun k => (t, ((P, k), (.start, ()), .start), .start)) (pre k) pre chosen
    (fun _ _ => rfl) p)).trans (told ..)
/-- Such a layer calls the problem below in its first step alone. -/
theorem planting_asks {first choose} (one : Law.Calls (onBelow fun _ => true) (first ()) 1)
    (none : ∀ c s, Law.Calls (onBelow fun _ => true) (choose c s) 0) : Asks ((planting (τ := τ) (R := R) first choose).run B ()) 1 := by
  have cost {α : Type} {p : Prog (Q ⊕ Top) (Two R (Top.Ans engine.toEngine)) α} {n} (h : Law.Calls (onBelow fun _ => true) p n) :
      Whole.Costs (sided (fun _ => 1) 0) p n := (costs_of_calls (d := 1) h (by rintro (_ | _) <;> rfl)).mono (one_mul n).le
  have side {α : Type} (P) (p : Code engine α) : Whole.Costs (sided (fun _ => 1) 0) (p.via (inside (R := R) engine P)) 0 :=
    cost (Lock.calls_none (fun z => Lock.calls_none (r := fun z => call (Sum.inr z)) (fun _ => calls_call _ le_rfl) _) _)
  have host (x) (s : Planted) : Whole.Costs (sided (fun _ => 1) 0) (plantedKept caps engine R x s) 0 :=
    planted_step caps engine s.1.1.1 x ((s.1.1.2, s.1.2), s.2) ▸ costs_map (side ..)
  have pre (x) (s : τ × Planted) : Whole.Costs (sided (fun _ => 1) 0) (oracles (plantedKept caps engine R) x s) 0 := by
    unfold oracles; split_ifs; exacts [costs_map (host ..), trivial]
  have free {Z α : Type} {V : Z → Type} (p : Prog Z V α) : Whole.Costs (fun _ => 0) p 0 := by
    induction p with
    | ret a => trivial
    | draw q f ih => exact fun b _ => ih b
    | ask x f ih => exact ⟨le_rfl, ih⟩
  have pays : Pays (planting (R := R) first choose) (fun _ => 1) 0 (fun _ => 0) 1 0 := by
    refine ⟨fun _ => costs_map (cost one), ?_, ?_⟩
    · rintro ((x | d) | c) (⟨_ | _, t⟩ | s)
      exacts [costs_map (pre ..), costs_map (pre ..), costs_map (host ..), trivial, trivial, trivial, costs_map (cost (none ..)),
        trivial, trivial]
    · rintro o (_ | ⟨_ | _, s⟩)
      exacts [trivial, trivial, (congrArg (Whole.Costs _ · 0) (planted_last caps engine s.1.1.1 o ((s.1.1.2, s.1.2), s.2))).mpr (side ..)]
  exact (Signer.costs_run pays (fun _ => free _) ()).calls fun _ => le_rfl
end
end Graupel.Adaptive.After.Uniform.Kept
