import Graupel.Keygen.Quantum.Proof.Claim.Top
import Graupel.Keygen.Quantum.Proof.Claim.Figure
import Graupel.Keygen.Quantum.Proof.Claim.Engine
import Graupel.Keygen.Quantum.Proof.Claim.Lowers
import Graupel.Keygen.Quantum.Proof.Claim.Coded
import Graupel.Keygen.Quantum.Proof.Game.Top
import Graupel.Keygen.Quantum.Ideal.Main
import Graupel.Keygen.Quantum.Late.Main
import Graupel.Keygen.Quantum.Early.Main
/-! # Graupel with no dealer, against quantum adversaries: top theorems -/
namespace Graupel.Keygen.Quantum.Main
open Claim

theorem ties : Game.Ties := Game.ties
theorem to_engine : ToEngine := toEngine (fun _ _ _ _ _ _ _ _ _ L n _ _ _ _ _ _ party G _ A => Game.apart_eq L n party G A) Early.Main.compiles
theorem secure : Secure := Claim.secure to_engine Early.Main.named Late.Main.many_sessions Ideal.Main.unforgeable
theorem from_standard : FromStandard := fromStandard to_engine Early.Main.named Late.Main.many_sessions Ideal.Main.from_standard
theorem played : Played := Claim.played
theorem covers : Covers := Claim.covers
theorem key_solvers : KeySolvers := keySolvers
theorem engine_solvers : EngineSolvers := engineSolvers Early.Main.named
theorem lowers : Lowers := Claim.lowers Early.Main.named
theorem signing_solvers : SigningSolvers := signingSolvers Early.Main.named Ideal.Main.named Ideal.Main.behind
theorem coded : Coded := Claim.coded
theorem keys_coded : KeysCoded := keysCoded
theorem figure : Figure := Claim.figure Early.Main.figure Late.Main.figure
end Graupel.Keygen.Quantum.Main
