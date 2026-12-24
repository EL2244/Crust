import Sylvanite.Proof.Math.Final.Strings.Basic
import Sylvanite.Proof.Math.Final.ClientVerif
import Sylvanite.Proof.Math.Final.ClientSym
import Sylvanite.Proof.Math.Final.PlayedExact
import Sylvanite.Proof.Math.Final.ClientClosed
import Sylvanite.Proof.Math.Final.TransferFamily
import Sylvanite.Proof.Math.Final.LazySame
import Sylvanite.Proof.Math.Final.Popriv1
/-! A scheme on typed queries, read from strings in any way that gives the same results. -/
open ENNReal
namespace Sylvanite.Final
open Model Scheme
open Sylvanite.Comp hiding pure
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {Leak α : Type}

/-- Read through `ι` under `O`, each program of `T` and `X`, and `good`, has the results that it has under `H`. -/
structure Tracks (T : Scheme Q' R' Leak) (X : T.ClientSim) (good : Bytes → Bytes → Comp Q' R' Bool)
    (ι : ∀ q, Comp Q R (R' q)) (O : ∀ q, R q) (H : ∀ q, R' q) : Prop where
  derive : ∀ m l, ((T.derive m l).subst ι).eval O = (T.derive m l).eval H
  keyGen : ∀ s, ((T.keyGen s).subst ι).eval O = (T.keyGen s).eval H
  blindEval : ∀ k t r, ((T.blindEval k t r).subst ι).eval O = (T.blindEval k t r).eval H
  evaluate : ∀ k t x, ((T.evaluate k t x).subst ι).eval O = (T.evaluate k t x).eval H
  verify : ∀ k t x y, ((T.verify k t x y).subst ι).eval O = (T.verify k t x y).eval H
  upkeep : ∀ k, ((T.upkeep k).subst ι).eval O = (T.upkeep k).eval H
  validate : ∀ pk r, ((T.validate pk r).subst ι).eval O = (T.validate pk r).eval H
  shorten : ∀ pk, ((T.shorten pk).subst ι).eval O = (T.shorten pk).eval H
  stored : ∀ sh r, ((T.stored sh r).subst ι).eval O = (T.stored sh r).eval H
  blind : ∀ k t xs, ((T.blind k t xs).subst ι).eval O = (T.blind k t xs).eval H
  finalize : ∀ st r, ((T.finalize st r).subst ι).eval O = (T.finalize st r).eval H
  fn : ∀ pk r t x, ((T.fn pk r t x).subst ι).eval O = (T.fn pk r t x).eval H
  start : ∀ k t l, ((X.start k t l).subst ι).eval O = (X.start k t l).eval H
  finish : ∀ st r, ((X.finish st r).subst ι).eval O = (X.finish st r).eval H
  xfn : ∀ k d t x, ((X.fn k d t x).subst ι).eval O = (X.fn k d t x).eval H
  good : ∀ pk r, ((good pk r).subst ι).eval O = (good pk r).eval H

namespace Tracks
variable {T : Scheme Q' R' Leak} {X : T.ClientSim} {good} {ι ι' : ∀ q, Comp Q R (R' q)} {O : ∀ q, R q}
  {H H' : ∀ q, R' q}

theorem of (hι : ∀ q, (ι q).eval O = PMF.pure (H' q)) (s : T.Stable H' H) (x : X.Stable H' H)
    (g : ∀ pk r, SameLaw H' H (good pk r)) : Tracks T X good ι O H :=
  have e {α} {c : Comp Q' R' α} (h : SameLaw H' H c) : (c.subst ι).eval O = c.eval H :=
    (eval_subst_of _ _ _ hι c).trans h
  ⟨fun _ _ => e (s.derive ..), fun _ => e (s.keyGen ..), fun _ _ _ => e (s.blindEval ..),
    fun _ _ _ => e (s.evaluate ..), fun _ _ _ _ => e (s.verify ..), fun _ => e (s.upkeep ..),
    fun _ _ => e (s.validate ..), fun _ => e (s.shorten ..), fun _ _ => e (s.stored ..),
    fun _ _ _ => e (s.blind ..), fun _ _ => e (s.finalize ..), fun _ _ _ _ => e (s.fn ..),
    fun _ _ _ => e (x.start ..), fun _ _ => e (x.finish ..), fun _ _ _ _ => e (x.fn ..),
    fun _ _ => e (g ..)⟩

theorem exact (hι : ∀ q, (ι q).eval O = PMF.pure (H q)) : Tracks T X good ι O H := by
  constructor <;> intros <;> exact eval_subst_of _ _ _ hι _

private theorem may {c : Comp Q R α} {c' : Comp Q' R' α} (e : c.eval O = c'.eval H) {a}
    (m : May O c a) : May H c' a := by rw [May, ← e]; exact m

variable (h : Tracks T X good ι O H)
include h

theorem keyLaws (k : T.KeyLaws H) : (T.lower ι).KeyLaws O where
  validate pk r := (k.validate pk r).imp fun _ => (h.validate ..).trans
  shorten pk := (k.shorten pk).imp fun _ => (h.shorten ..).trans
  stored a r := (k.stored a r).imp fun _ => (h.stored ..).trans
  fn a r t x := (k.fn a r t x).imp fun _ => (h.fn ..).trans
  same _ _ _ _ _ _ _ a b := k.same _ _ _ _ _ _ _ ((h.validate ..).symm.trans a) ((h.validate ..).symm.trans b)
  short _ _ _ _ _ _ _ a b c := k.short _ _ _ _ _ _ _ ((h.validate ..).symm.trans a)
    ((h.shorten ..).symm.trans b) ((h.stored ..).symm.trans c)
  outs _ _ _ _ _ _ a _ _ _ _ b := k.outs _ _ _ _ _ _ (may (h.blind ..) a) _ _ _ _ (may (h.finalize ..) b)
  once _ _ _ _ a _ _ _ b := k.once _ _ _ _ (may (h.finalize ..) a) _ _ _ (may (h.finalize ..) b)

theorem simLaws (k : SimLaws X H) : SimLaws (X.lower ι) O where
  det a d t x := (k.det a d t x).imp fun _ => (h.xfn ..).trans
  devs _ _ _ _ _ _ a _ _ _ _ b := k.devs _ _ _ _ _ _ (may (h.start ..) a) _ _ _ _ (may (h.finish ..) b)
  once _ _ _ _ a _ _ _ b := k.once _ _ _ _ (may (h.finish ..) a) _ _ _ (may (h.finish ..) b)

end Tracks

end Sylvanite.Final
