import Graupel.Proof.Layer.Box.Spec
import Graupel.Proof.SignSetStep
import Graupel.Proof.TwoSignSetLayer
open Common.Hop Graupel.Proof.Hops Graupel.Proof.Sign
namespace Graupel.Proof.Two.Sign
export Graupel.Proof.Sign (Caps Cover Holder Inner code eCell hosting)
export Graupel (firstGood)
end Graupel.Proof.Two.Sign
namespace Graupel.Proof.Two.Sign.SetAt
export Graupel.Proof.Sign.SetAt (Both Good Table back back_law box down fixed_route fixed_under forges_eq merged mode on_live place place_injective proj serve_eq setting)
end Graupel.Proof.Two.Sign.SetAt
noncomputable section
namespace Graupel.Proof.Two.Sign.SetAt
open Classical Function Graupel.Proof.Games Common
open Graupel.Proof.Hops.Core.Anew (fixed_sample)
open Graupel.Lock (with_bind with_map with_pure)
variable (C : Caps) (E : Engine) (new : Bool)
attribute [local irreducible] Signer.least offsetPoint firstGood

variable (g : Table)

theorem chance_eq (T : Tools) (B) : (Redraw.game Out new C.tries eCell).chance ((toRedraw C E).run B) =
    (tried C E (mode new) Good).chance B := by
  rw [Core.Anew.game_eq, comp_on, tried, ← on_via (ν := Inner.dist) (ν' := laws Inner.dist fun _ : Bytes => unif Out)
    (fun z => back z <$> call (place z)) fun p => T.tables.1 _ _ _ _ Sign.SetAt.Both.Ans _ _ place back p place_injective back_law]
  have host (g : Table) (x s) : fixed g (Law.nest (toRedraw C E).host (under Sign.Inner.Ans (box C new)) x s) =
      (down C g new s.2 ((setting C E s.1.1).serve C s.1.1.pk x s.1.2)).map fun r => (r.1.1, (s.1.1, r.1.2), r.2) :=
    (fixed_map ..).trans ((congrArg _ ((fixed_under ..).trans (with_map ..))).trans (PMF.map_comp ..))
  have host' (g : Table) (x s) : fixed g ((hosting C (code C E (mode new)) (·.pk) x s).via fun z => back z <$> call (place z)) =
      (fixed (merged g) ((code C E (mode new) s.1).serve C s.1.pk x s.2)).map fun r => (r.1, s.1, r.2) :=
    (fixed_route ..).trans (fixed_map ..)
  have last (g : Table) (o) (s : (toRedraw C E).σ × ℕ × Cover) :
      fixed g (((toRedraw C E).last o s.1).serve (under Sign.Inner.Ans (box C new)) s.2 >>= fun r => second (pure r.1)) =
        (down C g new s.2 ((setting C E s.1.1).forges s.1.1.pk o s.1.2)).map fun r => r.1 && decide (Good s.1.1.pk.A) :=
    (fixed_bind ..).trans ((congrArg (PMF.bind · _) ((fixed_under ..).trans (with_map ..))).trans (PMF.bind_map ..))
  refine on_live (Z := Both) (V := Sign.SetAt.Both.Ans) _ (proj E new) (fun s => Good s.1.1.pk.A) (fun g => ?_) (fun g x t good => ?_)
    (fun g o t => ?_) (fun g x s bad r hr => ?_) (fun g x t bad r hr => ?_) (fun g o s bad => ?_) B
  · rw [fixed_route, fixed_map, fixed_sample, PMF.map_comp]; cases new <;> rfl
  · refine (host g x _).trans ((congrArg _ (serve_eq C E new g good x t.2.1 t.2.2)).trans ?_)
    rw [host', PMF.map_comp, PMF.map_comp]; rfl
  · refine (last g o _).trans ((congrArg _ (forges_eq C E new g t.1 o t.2.1 t.2.2 _)).trans ?_)
    rw [fixed_route, fixed_map, PMF.map_comp]; rfl
  · obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (host g x s ▸ hr :); exact bad
  · obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (host' g x t ▸ hr :); exact bad
  · refine (congrArg (· true) (last g o s)).trans ((map_true ..).trans ?_)
    simp only [bad, decide_false, Bool.and_false, indB, Bool.false_eq_true, if_false, avg_const]
end Graupel.Proof.Two.Sign.SetAt
