import Graupel.Proof.Top.MirSignClose
import Graupel.Proof.Top.MirSignTell
/-! # Graupel: the signing steps keep the relation -/
noncomputable section
namespace Graupel.Mirror
open Classical Finset Function Common
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (Pads seals handle position hashOf val_yields val_call)
open Graupel.Proof.Whole (setAt setAt_ne setAt_same)
open Graupel.Proof.Sign (Yields)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party}
namespace Ground
variable (G : Ground F T N C) {s : State E} {r : ℕ}
theorem keeps_sign (h : s.run r = .idle) (signers rid I msg) : G.Keeps s r (.sign signers rid I msg) :=
  G.sign_keeps h signers rid I msg
theorem keeps_opened {t rid view μ x kept} (h : s.run r = .opened t rid view μ x kept) (o) : G.Keeps s r (.openers o) :=
  G.opened_keeps h o
theorem keeps_told {t rid view live} (h : s.run r = .told t rid view live) (v) : G.Keeps s r (.values v) :=
  G.told_keeps h v
end Ground
end Graupel.Mirror
