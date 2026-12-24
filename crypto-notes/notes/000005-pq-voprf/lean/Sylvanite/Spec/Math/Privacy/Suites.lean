import Sylvanite.Spec.Math.Privacy.Numeric
import Sylvanite.Spec.Lemmas.Math.PkCert.Suites
import Sylvanite.Spec.Lemmas.Math.PkCert.Privacy
import Sylvanite.Spec.Lemmas.Math.Protocol.Suites
/-! The privacy constants of each suite. Written by tools/gen/privacy.py; do not edit. -/
namespace Sylvanite.Privacy
open Math.PkCert
set_option maxRecDepth 4096

def cP192T : Consts where
  t2 := 41
  τn := 89567584
  τd := 1048576
  F0 := 9576
  F1 := 585
  F2 := 1957
  a1 := 1171211
  σv := 23375
  Wβ := 2325929724006094385543734337387
  κ := 52
  Wr := 26825
  Ww := 113357762
  Wy := 54495107
  Wy' := 37576827449
  J := 264
  J' := 208
  σk := 4626
  v := 2066
  u := 409
  Φ1 := 817966
  s2 := 1751292
  FM := 321536512
  u1 := 34090
  u2 := 467300
  k1 := 412
  k2 := 174
  kε := 112
  b1 := 100
  b2 := 100
  err := 769
  bβ := 11086 / 1000
  br := 5361374 / 1000
  bw := 348523328 / 1000
  τr := 9243 / 1000

/-- The certified key condition is the one that the privacy proof uses. -/
theorem good_P192T {P : Params} : Suites.p192t.Good (P := P) = cP192T.Good := by
  funext w; simp [KeyCert.Good, Consts.Good, Suites.p192t, cP192T]

def cV192 : Consts where
  t2 := 1672029
  τn := 1977971471617
  τd := 1048576
  F0 := 36547
  F1 := 13154
  F2 := 30181480
  a1 := 98325141439
  σv := 3461537267
  Wβ := 1933336473015182422052175539147
  κ := 52
  Wr := 2363811926
  Ww := 1148826143988474329
  Wy := 9290586633794
  Wy' := 1715490760268627291879
  J := 272
  J' := 224
  σk := 42683037
  v := 216346080
  u := 16871952
  Φ1 := 68940089582
  s2 := 132198159433
  FM := 112160365233664
  u1 := 13590000
  u2 := 59910000000
  k1 := 763
  k2 := 180
  kε := 114
  b1 := 101
  b2 := 100
  err := 705
  bβ := 10107 / 1000
  br := 1591522124 / 1000
  bw := 35085960932984 / 1000
  τr := 1373442 / 1000

/-- The certified key condition is the one that the privacy proof uses. -/
theorem good_V192 {P : Params} : Suites.v192.Good (P := P) = cV192.Good := by
  funext w; simp [KeyCert.Good, Consts.Good, Suites.v192, cV192]

def cV192T : Consts where
  t2 := 1672029
  τn := 1977971471617
  τd := 1048576
  F0 := 72679
  F1 := 26100
  F2 := 60362960
  a1 := 177875937594
  σv := 4875962384
  Wβ := 1639064005722001451670907767851
  κ := 52
  Wr := 4713743686
  Ww := 2408473164279951437
  Wy := 18625593289699
  Wy' := 3138924886008266664362
  J := 312
  J' := 232
  σk := 60362930
  v := 304747649
  u := 23860543
  Φ1 := 137097347819
  s2 := 222425644312
  FM := 268068124505088
  u1 := 19990000
  u2 := 85290000000
  k1 := 939
  k2 := 182
  kε := 115
  b1 := 101
  b2 := 100
  err := 705
  bβ := 9306 / 1000
  br := 2247445672 / 1000
  bw := 50801569062227 / 1000
  τr := 1373442 / 1000

/-- The certified key condition is the one that the privacy proof uses. -/
theorem good_V192T {P : Params} : Suites.v192t.Good (P := P) = cV192T.Good := by
  funext w; simp [KeyCert.Good, Consts.Good, Suites.v192t, cV192T]

def cB192 : Consts where
  t2 := 1672029
  τn := 1977971471617
  τd := 1048576
  F0 := 58238
  F1 := 33333
  F2 := 30181480
  a1 := 146392629179
  σv := 5510326011
  Wβ := 1713432403230139187897582112490
  κ := 52
  Wr := 3683802065
  Ww := 2925641509750879769
  Wy := 39241568175548
  Wy' := 10802610135823042785967
  J := 496
  J' := 352
  σk := 42683037
  v := 344395376
  u := 21341519
  Φ1 := 109856703343
  s2 := 176819302913
  FM := 666860186630144
  u1 := 27640000
  u2 := 113300000000
  k1 := 1948
  k2 := 234
  kε := 117
  b1 := 101
  b2 := 100
  err := 641
  bβ := 9515 / 1000
  br := 1986800973 / 1000
  bw := 55990813172998 / 1000
  τr := 1373442 / 1000

/-- The certified key condition is the one that the privacy proof uses. -/
theorem good_B192 {P : Params} : Suites.b192.Good (P := P) = cB192.Good := by
  funext w; simp [KeyCert.Good, Consts.Good, Suites.b192, cB192]

end Sylvanite.Privacy
