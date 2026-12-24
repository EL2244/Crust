import OutsideTables.Proof.Use.Order
import OutsideTables.Statement.Wire.Translator

/-! # On messages a signer masks under one pick and answers in order, but for the error of the layer -/
namespace OutsideTables.Wire
open Common

theorem rarelyLate (r : Realizes) : RarelyLate := fun p R C C' Cs cap α P' h g m u ε ε' fine calls => by
  refine (r p R C C' Cs cap α _ P' h g m u ε ε' fine calls).trans_eq ?_
  rw [Sure.pr, zero_add]
  exact fun H => Sure.bind fun key _ => Sure.bind (c := (around C Cs cap (translate C C' Cs cap P')).serve (keeper key) {}) ((sure_end H key _).mono fun e a => not_late a.1 a.2)
theorem rarelyEarly (r : Realizes) : RarelyEarly := fun p R C C' Cs cap α P' h g m u ε ε' fine calls => by
  refine (r p R C C' Cs cap α _ P' h g m u ε ε' fine calls).trans_eq ?_
  rw [Sure.pr, zero_add]
  exact fun H => Sure.bind fun key _ => Sure.bind (c := (around C Cs cap (translate C C' Cs cap P')).serve (keeper key) {}) ((sure_end H key _).mono fun e a => not_early a.1 a.2)

end OutsideTables.Wire
