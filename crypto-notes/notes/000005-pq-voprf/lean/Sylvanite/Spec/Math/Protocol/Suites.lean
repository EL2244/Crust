import Sylvanite.Spec.Lemmas.Math.Ring.CertMore
import Sylvanite.Spec.Lemmas.Math.Ring.Params
import Sylvanite.Spec.Math.Primes.Cat3
/-! The suites of params/suites.json. Written by tools/gen/suites.py; do not edit. -/
namespace Sylvanite.Suites
open PrimeCert

theorem nsq_t256 : Neg.nsq (Neg.ofList 256 Cat3.t256) = 41 := by
  rw [Neg.nsq_ofList (by decide +kernel)]; decide +kernel

theorem nsq_t64 : Neg.nsq (Neg.ofList 64 Cat3.t64) = 1672029 := by
  rw [Neg.nsq_ofList (by decide +kernel)]; decide +kernel

theorem prime_2146959361 : Nat.Prime 2146959361 :=
  prime_of_check _ [(2, 19, 11)] 0 (cons_prime Nat.prime_two nil_prime) (by decide +kernel)

theorem prime_281255933378561 : Nat.Prime 281255933378561 :=
  prime_of_check _ [(2, 32, 3)] 0 (cons_prime Nat.prime_two nil_prime) (by decide +kernel)

noncomputable def P192T : Params where
  N := 256
  d := 256
  s := 1
  n := 9
  m := 1
  G := 1
  e := 1
  q := 2146959361
  p := Cat3.p
  l := Cat3.l
  g := Cat3.g
  nMain := 1
  nChk := 0
  f := 1
  nGrp := 0
  du := 18
  dv := 15
  L := 73
  B := 1769100
  W := 163090000
  CL := 34770
  Fh2 := 975
  blindTries := 32
  keyTries := 256
  primeq := ⟨prime_2146959361⟩
  primep := ⟨Cat3.p_prime⟩
  t := Neg.ofList 256 Cat3.t256
  t' := Neg.ofList 256 Cat3.tPrime256
  y0 := ((5607268380398603563692998728682827187689449042171585206362771577282639829668190420105123846467229022911606127167240307415523270585641896730387363898812489274114541262577569343495421411535977055650005 : ℤ) : ZMod Cat3.p)
  hN := rfl
  hslots := rfl
  hf := by decide
  hgrp := by decide
  hqp := by decide +kernel
  hlg := Cat3.l_mul_g
  hy0 := Neg.cert_root Cat3.ring256
  htt := Neg.cert_mul Cat3.ring256
  hker := Neg.cert_ker Cat3.ring256 Cat3.p_prime.ne_zero

noncomputable def V192 : Params where
  N := 512
  d := 64
  s := 8
  n := 7
  m := 5
  G := 1
  e := 0
  q := 281255933378561
  p := Cat3.p
  l := Cat3.l
  g := Cat3.g
  nMain := 1
  nChk := 39
  f := 20
  nGrp := 2
  du := 26
  dv := 21
  L := 134
  B := 799910000
  W := 40709000000000
  CL := 16310000
  Fh2 := 0
  blindTries := 32
  keyTries := 256
  primeq := ⟨prime_281255933378561⟩
  primep := ⟨Cat3.p_prime⟩
  t := Neg.ofList 64 Cat3.t64
  t' := Neg.ofList 64 Cat3.tPrime64
  y0 := ((10659212151706503668214415022238445936819059707585691151958619658280036058891885244232009509827972212132478883399665277127952121518646029745832203819749440250167914081487837834165896537325725854218711 : ℤ) : ZMod Cat3.p)
  hN := rfl
  hslots := rfl
  hf := by decide
  hgrp := by decide
  hqp := by decide +kernel
  hlg := Cat3.l_mul_g
  hy0 := Neg.cert_root Cat3.ring64
  htt := Neg.cert_mul Cat3.ring64
  hker := Neg.cert_ker Cat3.ring64 Cat3.p_prime.ne_zero

noncomputable def V192T : Params where
  N := 512
  d := 64
  s := 8
  n := 7
  m := 5
  G := 1
  e := 1
  q := 281255933378561
  p := Cat3.p
  l := Cat3.l
  g := Cat3.g
  nMain := 1
  nChk := 39
  f := 20
  nGrp := 2
  du := 26
  dv := 21
  L := 152
  B := 785130000
  W := 37209000000000
  CL := 19210000
  Fh2 := 30181480
  blindTries := 32
  keyTries := 256
  primeq := ⟨prime_281255933378561⟩
  primep := ⟨Cat3.p_prime⟩
  t := Neg.ofList 64 Cat3.t64
  t' := Neg.ofList 64 Cat3.tPrime64
  y0 := ((10659212151706503668214415022238445936819059707585691151958619658280036058891885244232009509827972212132478883399665277127952121518646029745832203819749440250167914081487837834165896537325725854218711 : ℤ) : ZMod Cat3.p)
  hN := rfl
  hslots := rfl
  hf := by decide
  hgrp := by decide
  hqp := by decide +kernel
  hlg := Cat3.l_mul_g
  hy0 := Neg.cert_root Cat3.ring64
  htt := Neg.cert_mul Cat3.ring64
  hker := Neg.cert_ker Cat3.ring64 Cat3.p_prime.ne_zero

noncomputable def B192 : Params where
  N := 512
  d := 64
  s := 8
  n := 7
  m := 8
  G := 4
  e := 0
  q := 281255933378561
  p := Cat3.p
  l := Cat3.l
  g := Cat3.g
  nMain := 31
  nChk := 225
  f := 1
  nGrp := 225
  du := 27
  dv := 21
  L := 127
  B := 748750000
  W := 42048000000000
  CL := 16350000
  Fh2 := 0
  blindTries := 32
  keyTries := 256
  primeq := ⟨prime_281255933378561⟩
  primep := ⟨Cat3.p_prime⟩
  t := Neg.ofList 64 Cat3.t64
  t' := Neg.ofList 64 Cat3.tPrime64
  y0 := ((10659212151706503668214415022238445936819059707585691151958619658280036058891885244232009509827972212132478883399665277127952121518646029745832203819749440250167914081487837834165896537325725854218711 : ℤ) : ZMod Cat3.p)
  hN := rfl
  hslots := rfl
  hf := by decide
  hgrp := by decide
  hqp := by decide +kernel
  hlg := Cat3.l_mul_g
  hy0 := Neg.cert_root Cat3.ring64
  htt := Neg.cert_mul Cat3.ring64
  hker := Neg.cert_ker Cat3.ring64 Cat3.p_prime.ne_zero

end Sylvanite.Suites
