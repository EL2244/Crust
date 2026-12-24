import Graupel.Flat.Tamper.Proof.RowTable
open Common.Hop
/-! # Flat Graupel after a choice and a change: the game with no table, as a law at the choice -/
noncomputable section
namespace Graupel.Flat.Tamper.Stages
open Classical Function Common
open Graupel.Proof.Sign (Caps)
open Graupel.Tamper (Named any late mm mb bm Only)
open Graupel.IdealKeygen (Coset drawn)
open Graupel.Flat.Signer hiding late drawn Named early
open Graupel.Flat.Signer.Routes hiding route cells route_eq lazy_cells won table coring_eq core_step
open scoped ENNReal
attribute [local irreducible] rowsUnderSk rowsUnderOk
variable {G : Drawing} (K : Caps) (B : Published → Both G.X)

/-- The layer inside toCore. -/
abbrev uniform : Layer Published TopReply Signer.Output Signer.Given MidReply Signer.Output :=
  { σ := Table × Option Coset, Z := Fixed, V := Fixed.Ans, ν := Fixed.dist
    first y := (fun x : Key × Rowed => let t := y.table x.1 x.2; (t.toPublished, t, none)) <$> sample (unif _)
    host
      | .ora (.inr z), s => (·, s) <$> kept s.1 (fun z => call (Sum.inr z)) z
      | x, s => (fun r => (r.1, s)) <$> (Signer.toCore fun _ => 0).host x s.1
    last o _ := pure o }
abbrev coreRoute (t : Table) (z : Top) := (route t z).via swapped
theorem coring_eq (t : Table) (k : Held) : routed (coreRoute t) (signing K k) =
    real K k.1 (fun z => call (Sum.inr (Sum.inl z))) (fun z s => (·, s) <$> coreRoute t z)
      (batch K (fun z => call (Sum.inr (Sum.inr z))) k.2) := by
  rw [signing, routed_real]
  simp only [via_batch, Routes.via_call, coreRoute, route, swapped, Hop.via_map]
theorem core_step (t : Table) (c) (x : Signer.Call Top Signer.Batch) (s : Now) : Law.nest uniform.host (below K) x ((t, c), s) =
    (fun y => (y.1, (t, c), y.2)) <$> (serving K x s).via (coreRoute t) := by
  have pass (x : Signer.Call Mid Signer.Batch) : (fun r => (r.1.1, r.1.2, r.2)) <$> (Prog.ask (R := Two MidReply Fixed.Ans) (.inl x)
      fun v => .ret (v, t, c)).serve (below K) s =
      (fun r => (r.1, (t, c), s.1, r.2)) <$> (routed (fun z => call (Sum.inr z)) (coring K s.1)).serve K s.1.1.pk x s.2 := by
    show _ <$> (second (Signer.hosting K (coring K) (·.1.pk) x s) >>= fun r => pure ((r.1, t, c), r.2)) = _
    rw [second, Signer.hosting, Hop.via_map, via_code, bind_map_left, _root_.map_bind]
    rfl
  obtain ⟨k, u, s⟩ := s
  refine Eq.trans ?_ (Eq.symm ((congrArg _ ((Hop.via_map ..).trans (congrArg _ ((via_code ..).trans
    (congrArg (Code.serve · K _ x _) (coring_eq K t k)))))).trans (mm ..)))
  rcases x with (z | z) | x | x | ⟨_, _, _⟩ | ⟨_, _⟩ | x
  · rfl
  · rcases z with z | z | z | z | z <;> simp only [Law.nest, Code.serve, real, coreRoute, route, kept, written] <;>
      first | rfl | (split_ifs <;> rfl)
  all_goals exact (pass _).trans (by rw [second_eq]; rfl)
theorem core_last (t : Table) (a) (s : Now) : second ((coring K s.1).forges s.1.1.pk a s.2) = (verdict K a s).via (coreRoute t) := by
  rw [second, via_forges, verdict, via_forges, coring_eq, second_eq]; rfl
variable (G) in
abbrev coreHost (x s) := raise (((toCore G).comp (core K)).host x s)
theorem core_live (t u b b' c s x) (h : u.isNone ∧ b.isSome ∧ b'.isSome ∨ Signer.Call.isOra x) :
    coreHost G K (.inl (.inl x)) ((u, b, t, c), b', s) =
      (fun y => (y.1, (u, b, t, c), b', y.2)) <$> (serving K x s).via (coreRoute t) := by
  have only : b'.isSome ∨ Only Signer.Call.isOra (uniform.host x (t, c)) := h.imp (·.2.2) fun hx => by
    rcases x with (z | z) | _ | _ <;> try cases hx
    · exact ⟨rfl, fun _ => trivial⟩
    · refine Only.map _ ?_
      rcases z with z | z | z | z | z <;> simp only [kept, written] <;> first | exact fun _ => trivial | (split_ifs; exacts [trivial, fun _ => trivial])
  have e : (toCore G).host (.inl (.inl x)) (u, b, t, c) =
      (fun r => (r.1, u, b, r.2)) <$> (uniform.host x (t, c)).via Graupel.Tamper.widen :=
    (if_pos (h.imp_left (·.1))).trans ((congrArg _ (if_pos (h.imp_left (·.2.1)))).trans (mm ..))
  have under : (fun y t => raise ((Signer.core K).inner Fixed.Ans y t)) = below K := by
    funext y t; rcases y with x | z
    exacts [raise_right _, rfl]
  refine (congrArg (fun q => raise (_ <$> Prog.serve _ q _)) e).trans ((congrArg (fun q => raise (_ <$> q)) ((Common.serve_map ..).trans
    (congrArg _ (Graupel.Tamper.serve_widen _ _ _ _ _ _ b' only s)))).trans ((congrArg raise ((mm ..).trans (mm ..))).trans
      ((raise_map ..).trans ((congrArg _ ((raise_serve ..).trans (congrArg (Prog.serve · _ s) under))).trans ?_))))
  exact (mm (fun y => (y.1, (u, b, y.2.1), b', y.2.2)) ..).symm.trans ((congrArg _ (core_step K t c x s)).trans (mm ..))
def turning (k : Holder) (S : GeneratorSeed) (c : Option Coset) (d : Shift) : Run Held :=
  call (Sum.inr (Fixed.wMatrix d.place)) >>= fun W => (·, S) <$> sample (Turn.move ⟨c, d.gamma, W⟩ k)
theorem core_run (t k S) (b : Bodies) (p) : (Prog.serve (coreHost G K) p ((some b, none, t, none), none, fresh (k, S)) >>= fun y =>
      raise (((toCore G).comp (core K)).last y.1 y.2)) =
    (whole K (fun c : G.X => pure (b, G.coset c)) (turning k S) p).via (coreRoute t) := by
  have ora (u b b' c s z) : coreHost G K (.inl (.inl (.ora z))) ((u, b, t, c), b', s) = (·, (u, b, t, c), b', s) <$>
      (call z).via (coreRoute t) := (core_live K t u b b' c s _ (.inr rfl)).trans ((congrArg _ (serving_ora ..)).trans (mm ..))
  exact run_whole K (coreRoute t) (l := fun a s => raise (((toCore G).comp (core K)).last a s)) _ _ _
    (fun c => ((none, none, t, c), none, fresh (k, S))) (fun c s => ((none, some true, t, c), some true, s))
    (by rintro ((z | _ | _) | _); exacts [ora .., rfl, rfl, rfl]) (by rintro _ (z | _ | _); exacts [ora .., rfl, rfl])
    (fun _ _ _ => core_live K _ _ _ _ _ _ _ (.inl ⟨rfl, rfl, rfl⟩)) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ a s => (congrArg (fun q => raise (right q)) (id_map _)).trans
      ((raise_right _).trans (core_last K t a s))) p
/-- The reply and the law at the change in the game with no table. -/
def turned (k : Holder) (S : GeneratorSeed) (b : Bodies) : Law G.X := fun c =>
  .pure (b, fun d W => (Turn.move ⟨G.coset c, d.gamma, W⟩ k).map (·, S))
theorem core_won (k : Holder) (seed S) (r : Rowed) : lazy (laws Fixed.dist Mid.dist)
    (Prog.serve (coreHost G K) (B ⟨k.ρ, k.t, seed, 0, 0⟩) ((some (r.1.2, r.2.2), none, k.table seed r, none), none, fresh (k, S)) >>=
      fun y => raise (((toCore G).comp (core K)).last y.1 y.2)) (fun _ => none) true =
    won K B k seed (r.1.1, r.2.1) (turned k S (r.1.2, r.2.2)) := by
  have e : cells (k.table seed r) = cells (plant k seed (r.1.1, r.2.1)) := by unfold cells; rfl
  refine (congrArg (lazy _ · _ true) ((core_run ..).trans (Routes.via_via ..).symm)).trans
    ((congrArg (· true) ((lazy_swapped ..).trans (lazy_cells ..).symm)).trans ?_)
  rw [e]
  refine (whole_value _ (fun c : G.X => .pure ((r.1.2, r.2.2), G.coset c)) (fun c d W => (Turn.move ⟨c, d.gamma, W⟩ k).map (·, S))
    (fun c f T => (avg_pure _ fun r => lazy _ (f r) T true).symm) fun c d f T => ?_).trans ?_
  · rw [lazy_reading, turning, LawfulMonad.bind_assoc, lazy_read]
    refine congrArg _ (funext fun r => ?_)
    rw [bm, Routes.lazy_sample, avg_map]; rfl
  · simp only [PMF.pure_map, won]; rfl
theorem core_eq : (core K).chance ((toCore G).run B) = (spread fun k seed => avg (unif GeneratorSeed) fun S =>
    avg (unif Rowed) fun r => won K B k seed (r.1.1, r.2.1) (turned k S (r.1.2, r.2.2))).toReal := by
  rw [← chance_comp, chance_eq]
  refine congrArg _ (Eq.trans (b := avg Signer.holders fun k => avg (unif GeneratorSeed) fun S =>
    avg (unif (Key × Rowed)) fun x => won K B k x.1 (x.2.1.1, x.2.2.1) (turned k S (x.2.1.2, x.2.2.2))) ?_ ?_)
  · exact (bind_true ..).trans (congrArg _ (funext fun k => (bind_true ..).trans (congrArg _ (funext fun S => (bind_true ..).trans
      (congrArg _ (funext fun x => core_won K B k x.1 S x.2))))))
  simp only [spread, avg_prod (α := Key)]
  exact congrArg _ (funext fun k => avg_comm ..)
variable (G) in
/-- Uniform rows, beside a seed from μ. -/
def blind (μ : G.X → PMF GeneratorSeed) (k : Holder) (_ : Bodies) : Law G.X := fun c => (unif rowsSk.R).bind fun u =>
  (unif rowsOk.R).bind fun b' => (gammas (G.coset c) k.s).bind fun γ => (μ c).map (settled (u, b') k γ)
/-- With uniform rows and a uniform seed, Γ and the seed may be drawn at the change. -/
theorem blind_core : (table K B (blind G fun _ => unif _)).toReal = (core K).chance ((toCore G).run B) := by
  rw [core_eq, table]
  refine congrArg _ (congrArg _ (funext₂ fun k seed => Eq.symm ?_))
  simp only [avg_prod (α := rowsSk.R × rowsSk.R), avg_prod (α := rowsSk.R), avg_prod (α := rowsOk.R),
    avg_comm (unif GeneratorSeed), won_avg]
  refine congrArg _ (funext fun a => (avg_comm ..).trans (congrArg _ (funext fun a' => ?_)))
  rw [won_avg]
  refine value_congr _ fun c T q => ?_
  simp only [blind, turned, avg_then, avg_map, avg_pure, comp_def, settled, after_avg]
  refine congrArg _ (funext fun u => (avg_comm ..).trans (congrArg _ (funext fun b' => (after_avg ..).trans ?_)))
  refine congrArg _ (funext₂ fun d W => ext_mean fun g => ?_)
  simp only [Turn.move, mean_bind, mean_map, mean_pure]
  refine (mean_comm ..).trans (congrArg _ (funext fun γ => Eq.symm ?_))
  exact mean_unif_congr (Equiv.addRight d.seed) fun S => g ({ k with Γ := γ + d.gamma, wMatrix := W }, S)
end Graupel.Flat.Tamper.Stages
