import Sylvanite.Proof.Impl.ReduceForgerSteps
import Sylvanite.Proof.Impl.ReduceDummySizes
import Sylvanite.Proof.Leak.Bounds.P192T.Forger
import Sylvanite.Proof.Leak.Bounds.V192.Forger
import Sylvanite.Proof.Leak.Bounds.V192T.Forger
import Sylvanite.Proof.Leak.Bounds.B192.Forger
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce Sylvanite.Leak Sylvanite.Leak.Bound Sylvanite.Cost Sylvanite.Final
set_option maxRecDepth 100000
namespace Sylvanite.Impl.Forger
variable {cx : params_ctx.Ctx}
theorem heavy_P192T (e : params_ctx.Ctx.new suites.P192T = .ok cx) : Heavy (sizes_P192T e) where
  evaluated u O s m op x w l a := .of (@Bounds.P192T.Forger.evaluated Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx u s m op x w l (ctx_P192T e O) a) (by dsimp only; omega)
  tested u O s m op x w l a b c := .of (@Bounds.P192T.Forger.tested Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx u s m op x w l (ctx_P192T e O) a b c) (by dsimp only; omega)
  ready5 u O s x w l a b c := .of (@Bounds.P192T.Forger.ready5 Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx u s  0#u8 x w l (ctx_P192T e O) a b c) (by dsimp only; omega)
  ready6 u O s x w l a := .of (@Bounds.P192T.Forger.ready6 Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx u s  0#u8 x w l (ctx_P192T e O) a) (by dsimp only; omega)
  ready8 u O s x w l a := .of (@Bounds.P192T.Forger.ready8 Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx u s  0#u8 x w l (ctx_P192T e O) a) (by dsimp only; omega)
  ready9 u O s x w l a := .of (@Bounds.P192T.Forger.ready9 Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx u s  0#u8 x w l (ctx_P192T e O) a) (by dsimp only; omega)
  made u O s m whole key a r y op x w l h k h' := fun ⟨req, d⟩ => .of (@Bounds.P192T.Forger.made Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx u s m whole key a r req y op x w l (ctx_P192T e O) h k h' d) (by dsimp only; omega)
  picking u O s m ans y op x w := .of (@Bounds.P192T.Forger.picking Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx u s m ans y op x w 0 (ctx_P192T e O) ) (by dsimp only; omega)
  opening u O s m op x w := .of (@Bounds.P192T.Forger.opening Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx u s m op x w 0 (ctx_P192T e O) ) (by dsimp only; omega)
  closing u O s m ans y src op x w a := fun ⟨req, d⟩ p => .of (@Bounds.P192T.Forger.closing Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx u s m ans req y src op x w 0 (ctx_P192T e O) a d p) (by dsimp only; omega)
  finishing u O s m src op x w l a b p := .of (@Bounds.P192T.Forger.finishing Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx u s m src op x w l (ctx_P192T e O) a (b.mono fun
    | none, _ => trivial
    | some y, h => (h y rfl).elim fun req d => (@Bounds.P192T.Forger.kept Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) true req y d _ rfl).1) p) (by dsimp only; omega)
  blind O key info tw a b c := @B.mono Wt.steps _ _ _ _ _ _ (@Bounds.P192T.Round.dummy_blind Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx key info tw (ctx_P192T e O) a b c) fun _ _ => trivial
theorem heavy_V192 (e : params_ctx.Ctx.new suites.V192 = .ok cx) : Heavy (sizes_V192 e) where
  evaluated u O s m op x w l a := .of (@Bounds.V192.Forger.evaluated Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx u s m op x w l (ctx_V192 e O) a) (by dsimp only; omega)
  tested u O s m op x w l a b c := .of (@Bounds.V192.Forger.tested Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx u s m op x w l (ctx_V192 e O) a b c) (by dsimp only; omega)
  ready5 u O s x w l a b c := .of (@Bounds.V192.Forger.ready5 Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx u s  0#u8 x w l (ctx_V192 e O) a b c) (by dsimp only; omega)
  ready6 u O s x w l a := .of (@Bounds.V192.Forger.ready6 Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx u s  0#u8 x w l (ctx_V192 e O) a) (by dsimp only; omega)
  ready8 u O s x w l a := .of (@Bounds.V192.Forger.ready8 Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx u s  0#u8 x w l (ctx_V192 e O) a) (by dsimp only; omega)
  ready9 u O s x w l a := .of (@Bounds.V192.Forger.ready9 Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx u s  0#u8 x w l (ctx_V192 e O) a) (by dsimp only; omega)
  made u O s m whole key a r y op x w l h k h' := fun ⟨req, d⟩ => .of (@Bounds.V192.Forger.made Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx u s m whole key a r req y op x w l (ctx_V192 e O) h k h' d) (by dsimp only; omega)
  picking u O s m ans y op x w := .of (@Bounds.V192.Forger.picking Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx u s m ans y op x w 0 (ctx_V192 e O) ) (by dsimp only; omega)
  opening u O s m op x w := .of (@Bounds.V192.Forger.opening Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx u s m op x w 0 (ctx_V192 e O) ) (by dsimp only; omega)
  closing u O s m ans y src op x w a := fun ⟨req, d⟩ p => .of (@Bounds.V192.Forger.closing Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx u s m ans req y src op x w 0 (ctx_V192 e O) a d p) (by dsimp only; omega)
  finishing u O s m src op x w l a b p := .of (@Bounds.V192.Forger.finishing Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx u s m src op x w l (ctx_V192 e O) a (b.mono fun
    | none, _ => trivial
    | some y, h => (h y rfl).elim fun req d => (@Bounds.V192.Forger.kept Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) true req y d _ rfl).1) p) (by dsimp only; omega)
  blind O key info tw a b c := @B.mono Wt.steps _ _ _ _ _ _ (@Bounds.V192.Round.dummy_blind Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx key info tw (ctx_V192 e O) a b c) fun _ _ => trivial
theorem heavy_V192T (e : params_ctx.Ctx.new suites.V192T = .ok cx) : Heavy (sizes_V192T e) where
  evaluated u O s m op x w l a := .of (@Bounds.V192T.Forger.evaluated Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx u s m op x w l (ctx_V192T e O) a) (by dsimp only; omega)
  tested u O s m op x w l a b c := .of (@Bounds.V192T.Forger.tested Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx u s m op x w l (ctx_V192T e O) a b c) (by dsimp only; omega)
  ready5 u O s x w l a b c := .of (@Bounds.V192T.Forger.ready5 Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx u s  0#u8 x w l (ctx_V192T e O) a b c) (by dsimp only; omega)
  ready6 u O s x w l a := .of (@Bounds.V192T.Forger.ready6 Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx u s  0#u8 x w l (ctx_V192T e O) a) (by dsimp only; omega)
  ready8 u O s x w l a := .of (@Bounds.V192T.Forger.ready8 Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx u s  0#u8 x w l (ctx_V192T e O) a) (by dsimp only; omega)
  ready9 u O s x w l a := .of (@Bounds.V192T.Forger.ready9 Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx u s  0#u8 x w l (ctx_V192T e O) a) (by dsimp only; omega)
  made u O s m whole key a r y op x w l h k h' := fun ⟨req, d⟩ => .of (@Bounds.V192T.Forger.made Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx u s m whole key a r req y op x w l (ctx_V192T e O) h k h' d) (by dsimp only; omega)
  picking u O s m ans y op x w := .of (@Bounds.V192T.Forger.picking Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx u s m ans y op x w 0 (ctx_V192T e O) ) (by dsimp only; omega)
  opening u O s m op x w := .of (@Bounds.V192T.Forger.opening Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx u s m op x w 0 (ctx_V192T e O) ) (by dsimp only; omega)
  closing u O s m ans y src op x w a := fun ⟨req, d⟩ p => .of (@Bounds.V192T.Forger.closing Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx u s m ans req y src op x w 0 (ctx_V192T e O) a d p) (by dsimp only; omega)
  finishing u O s m src op x w l a b p := .of (@Bounds.V192T.Forger.finishing Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx u s m src op x w l (ctx_V192T e O) a (b.mono fun
    | none, _ => trivial
    | some y, h => (h y rfl).elim fun req d => (@Bounds.V192T.Forger.kept Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) true req y d _ rfl).1) p) (by dsimp only; omega)
  blind O key info tw a b c := @B.mono Wt.steps _ _ _ _ _ _ (@Bounds.V192T.Round.dummy_blind Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx key info tw (ctx_V192T e O) a b c) fun _ _ => trivial
theorem heavy_B192 (e : params_ctx.Ctx.new suites.B192 = .ok cx) : Heavy (sizes_B192 e) where
  evaluated u O s m op x w l a := .of (@Bounds.B192.Forger.evaluated Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx u s m op x w l (ctx_B192 e O) a) (by dsimp only; omega)
  tested u O s m op x w l a b c := .of (@Bounds.B192.Forger.tested Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx u s m op x w l (ctx_B192 e O) a b c) (by dsimp only; omega)
  ready5 u O s x w l a b c := .of (@Bounds.B192.Forger.ready5 Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx u s  0#u8 x w l (ctx_B192 e O) a b c) (by dsimp only; omega)
  ready6 u O s x w l a := .of (@Bounds.B192.Forger.ready6 Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx u s  0#u8 x w l (ctx_B192 e O) a) (by dsimp only; omega)
  ready8 u O s x w l a := .of (@Bounds.B192.Forger.ready8 Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx u s  0#u8 x w l (ctx_B192 e O) a) (by dsimp only; omega)
  ready9 u O s x w l a := .of (@Bounds.B192.Forger.ready9 Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx u s  0#u8 x w l (ctx_B192 e O) a) (by dsimp only; omega)
  made u O s m whole key a r y op x w l h k h' := fun ⟨req, d⟩ => .of (@Bounds.B192.Forger.made Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx u s m whole key a r req y op x w l (ctx_B192 e O) h k h' d) (by dsimp only; omega)
  picking u O s m ans y op x w := .of (@Bounds.B192.Forger.picking Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx u s m ans y op x w 0 (ctx_B192 e O) ) (by dsimp only; omega)
  opening u O s m op x w := .of (@Bounds.B192.Forger.opening Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx u s m op x w 0 (ctx_B192 e O) ) (by dsimp only; omega)
  closing u O s m ans y src op x w a := fun ⟨req, d⟩ p => .of (@Bounds.B192.Forger.closing Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx u s m ans req y src op x w 0 (ctx_B192 e O) a d p) (by dsimp only; omega)
  finishing u O s m src op x w l a b p := .of (@Bounds.B192.Forger.finishing Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx u s m src op x w l (ctx_B192 e O) a (b.mono fun
    | none, _ => trivial
    | some y, h => (h y rfl).elim fun req d => (@Bounds.B192.Forger.kept Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) true req y d _ rfl).1) p) (by dsimp only; omega)
  blind O key info tw a b c := @B.mono Wt.steps _ _ _ _ _ _ (@Bounds.B192.Round.dummy_blind Wt.steps (Hasher.oracle O) oracleTr (HB.oracle O) cx key info tw (ctx_B192 e O) a b c) fun _ _ => trivial
end Sylvanite.Impl.Forger
