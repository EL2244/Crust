import Sylvanite.Witness.RefineKat
/-! The known answers of the tagged suites; the tag hash succeeds at its first try. -/
open sylvanite_core

namespace Sylvanite.Witness
open Impl Suites PrimeCert
attribute [local instance] Hashing.shake

/-- `hpN` in the form that kernels evaluate. -/
def hpL (id kind i : ℕ) (f : List (List Byte)) : ℕ :=
  Spec.Sample.wide (List.ofFn fun j : Fin 12 => Hash.wordAt (Fips202.sponge 136 0x1f#8 (Hash.frame (tg id kind i) f) 136) j)

theorem hpN_eq : hpN = hpL := by
  funext id kind i f; simp only [hpN, hpL, Hash.shakeBlock_lanes, Fin.val_castLE]

theorem toH_hp {P : Params} (C : Consts P) (f : List (List Byte)) (h : Neg.nsq (P.short (hpL C.id 3 0 f : ℕ)) ≤ P.Fh2) :
    Consts.toH P (fun _ i => C.hp Hash.shakeBlock 3 i.val f) = some fun _ => ((hpL C.id 3 0 f : ℕ) : P.F) := by
  rw [← hpN_eq] at h ⊢; exact toH_first _ h

set_option maxRecDepth 20000 in
theorem kat_P192T : Kat suites.P192T
    (Fips202.hex 224 0x0102ecc1ac85158f426c987269df99824302eb0217fc8d0ff7f22e6b5560e160ed455828ae5bdd7aa68b3419242534c68887723bf496267b6567a841e999e45f808be058f19871e7f4581807100077a8837bdb8e4db911cc94ad46c347592cca08ec3e36bb7c7b5e871decab19890801b39ee9a42c1a88153fe9ab082cd5aa49ba5ec0f9664f80f54c21477706d0bf96770f1511ad303397a5dd3987325af23cc6072cbbed0fb97b752a4f313f2e8926b32e2566eb7f76151f6e2044929f0cd02696d5b959bda02351e6496e498ea409a63a21976215f6eab930cd816bf46800)
    (Fips202.hex 3 0x746167) (Fips202.hex 7 0x696e7075742030)
    (Fips202.hex 56 0x224f723e3f711bb75c9aaf0890119abd928993d13ec2be0e3c50616db6912871fed34f1b03345162032dcbb5a14c294e4095ccae1cdbaca0) :=
  let kid : Digest := ![7800954827158897132#64, 163117608905306776#64, 17507479178920264427#64, 5038790079197571886#64, 10062865508550453336#64, 9766273719216642356#64, 7450496564225915762#64]
  let key : Fin 2 → ℕ := ![1933339367642812205661906412547811111192283912223961743759123018530361491806299719567803294502468626542621018161496661481847387015247686218122821301828536245873338085483429842441357980101308882436520,
    122585570508309192641424394234171995806751316736484786361287699933720596963770521298874854062534308703661994514479784032903155226554636221274403478148321851946088828819052624607247464080440995266512]
  let h : ℕ := hpL 2 3 0 [encD kid, (Fips202.hex 3 0x746167)]
  have hs : Neg.nsq (P192T.short (h : ℕ)) ≤ P192T.Fh2 :=
    (nsq_short (P := P192T) (t := Cat3.t256) (t' := Cat3.tPrime256) rfl rfl (by decide +kernel)
      (by decide +kernel) _).trans_le (by rw [ZMod.val_natCast]; decide +kernel)
  kat_of SuiteId.P192T.verified kid key ⟨⟨_, by decide⟩, fun e => absurd e (by decide)⟩ ⟨_, by decide⟩
    (fun _ => (h : ℕ)) (key 0 + h * key 1) (toH_hp _ _ hs) (tagKey_two P192T rfl key h)
    (by decide +kernel) (by rw [hpN_eq]; decide +kernel) (by rw [hpN_eq]; decide +kernel)
    (by rw [hpN_eq, outN, Hash.shakeBlock_lanes]; decide +kernel)

set_option maxRecDepth 20000 in
theorem kat_V192T : Kat suites.V192T
    (Fips202.hex 224 0x0104cb4cb71fed8ce87f24319caad3912efea6203b93870aab623a6f3242fdeeec8e7a30b0f8615eb4d334ff3c51aaa3cd476bed3b241d506db8e28be214e48355514129569dfa257e5f9ef334fc057830a13f21add3e1f987a3f71940f00adbe337d63ca5ccc6e44dcc36dc161a465653f579d4316262e0b1485cace46591e53ebb3b879d18c7d6b274880524395bc773da0ef62adeb0a3898936edb2d402c4e05f95d5655ca926a3742929d3005fafdb651c0923003745bfda3dce76fe825beaca5757a960a5f200763722bf0ee9870d049f0f17580495619806f0f741210d)
    (Fips202.hex 3 0x746167) (Fips202.hex 7 0x696e7075742030)
    (Fips202.hex 56 0xd04a887d9196002507a923aae8ff6f5a671c756292a4ba3748a49f1e4f527fb2875930c58ef98d03f91f266fa90484aa9347b0176b13b71a) :=
  let kid : Digest := ![9216771587480964299#64, 18315737072848875812#64, 7109788014141448358#64, 10298869219394219834#64, 15254921612687847546#64, 5173971498821287732#64, 13289366161532382571#64]
  let key : Fin 2 → ℕ := ![10770610395114322582723205715766676831308898425850298422611714200945198739615105051466224565674926399437801569078389488712701739688739283681797347772238521646066363883254524475515548194281594925779938,
    3925897883844428908303705662846759077344136546825348034376544421219207192873380056616368708714102090631298855051556254575836267064478607718127933130825121044340627422625785560182606832693974678330169]
  let h : ℕ := hpL 4 3 0 [encD kid, (Fips202.hex 3 0x746167)]
  have hs : Neg.nsq (V192T.short (h : ℕ)) ≤ V192T.Fh2 :=
    (nsq_short (P := V192T) (t := Cat3.t64) (t' := Cat3.tPrime64) rfl rfl (by decide +kernel)
      (by decide +kernel) _).trans_le (by rw [ZMod.val_natCast]; decide +kernel)
  kat_of SuiteId.V192T.verified kid key ⟨⟨_, by decide⟩, fun e => absurd e (by decide)⟩ ⟨_, by decide⟩
    (fun _ => (h : ℕ)) (key 0 + h * key 1) (toH_hp _ _ hs) (tagKey_two V192T rfl key h)
    (by decide +kernel) (by rw [hpN_eq]; decide +kernel) (by rw [hpN_eq]; decide +kernel)
    (by rw [hpN_eq, outN, Hash.shakeBlock_lanes]; decide +kernel)

end Sylvanite.Witness
