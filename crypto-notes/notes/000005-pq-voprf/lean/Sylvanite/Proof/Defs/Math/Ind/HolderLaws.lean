import Sylvanite.Proof.Defs.Lemmas.Math.Ind.HolderLaws
/-! The abstract holder and its simulator satisfy the laws of Spec/Ind/Machine.lean. -/
namespace Sylvanite.Ind.Holder
open Final Final.Model Function

variable (lim : ℕ) (shows : Bool)

def abstract (Leak : Type) : Abstract (leakage Leak) where
  A := A
  blank := (fun _ => [], {})
  tell := tell
  get := get lim shows
  Upd := Mode.Upd
  Rest _ := A
  put := put
  rest := rest
  ext m _ := law_ext lim shows m
  get_put m _ := law_get_put lim shows m
  rest_put m _ := law_rest_put m
  apart_get := law_apart_get lim shows
  apart_put := law_apart_put lim shows

variable {Q : Type} {R : Q → Type} {Leak D : Type} {M : Model Q R}

def simulator (one : D) : Simulator M (Core D) (Core.Ans Leak) (abstract lim shows Leak) where
  σ := ℕ
  init := 0
  step m i l j := (fun o => (⟨o.1, fun _ => not_false⟩, o.2)) <$> sim lim shows one m i l j
  ask _ j := pure ((), j)

end Sylvanite.Ind.Holder
