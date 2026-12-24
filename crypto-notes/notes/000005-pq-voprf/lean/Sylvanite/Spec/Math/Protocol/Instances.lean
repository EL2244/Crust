import Sylvanite.Spec.Lemmas.Math.Protocol.Instances
/-! The complete suites. Written by tools/gen/instances.py from params/suites.json. -/
open ENNReal
namespace Sylvanite.Suites
open Nizk

noncomputable def consts_P192T : Consts P192T where
  id := 2
  B := 2 ^ 20
  qb := 31
  logN := 8
  ψ := (876356853 : ℕ)
  ladR := [(9, 1), (9, 8), (2, 1)]
  ladW := [(9, 1), (9, 8), (9, 80), (9, 740), (1, 8264)]
  ladβ := [(9, 1), (9, 8), (9, 80), (9, 740), (9, 6712), (9, 60788), (9, 550463), (9, 4984655), (9, 45137975), (9, 408741752), (9, 3701313991), (9, 33516823708), (9, 303507747290), (9, 2748379544128), (9, 24887635277860), (1, 1508356517554369)]
  ladY0 := [(9, 1), (9, 8), (9, 80), (9, 740), (1, 3071)]
  ladY1 := [(9, 1), (9, 8), (9, 80), (9, 740), (9, 6712), (2, 150983)]
  ladG := [(9, 1), (9, 8), (9, 80), (1, 292)]
  κβ := 52
  J0 := 264
  J1 := 208
  Jg := 432
  reps := 0
  pd := ![5545831969173694508#64, 15258532098899486288#64, 4771319869944278445#64, 14829939672871923770#64, 11968187176344512354#64, 821095373959936591#64, 16751704084236846098#64]
  hN := rfl
  hψ := zmod_root (by decide +kernel)
  h2 := neg_one_ne_one (by decide +kernel)
  hmain := by decide

noncomputable abbrev suite_P192T : Suite := consts_P192T.full cl_P192T keyCfg_P192T
noncomputable abbrev seeded_P192T : Seeding suite_P192T := consts_P192T.seeded cl_P192T keyCfg_P192T

theorem P192T_fits : consts_P192T.Fits := by constructor <;> decide +kernel

/-- All hash queries of the suite as strings. -/
noncomputable def bridge_P192T : Bridge (List Byte) Block seeded_P192T.Q seeded_P192T.R :=
  Consts.bridge P192T_fits (Consts.proofBytes P192T_fits P192T_proofFits)

noncomputable def consts_V192 : Consts V192 where
  id := 3
  B := 2 ^ 20
  qb := 48
  logN := 9
  ψ := (89340769306292 : ℕ)
  ladR := [(9, 1), (9, 8), (9, 80), (9, 740), (5, 35174)]
  ladW := [(9, 1), (9, 8), (9, 80), (9, 740), (9, 6712), (9, 60788), (9, 550463), (9, 4984655), (9, 45137975), (1, 990836174)]
  ladβ := [(9, 1), (9, 8), (9, 80), (9, 740), (9, 6712), (9, 60788), (9, 550463), (9, 4984655), (9, 45137975), (9, 408741752), (9, 3701313991), (9, 33516823708), (9, 303507747290), (9, 2748379544128), (9, 24887635277860), (1, 1372059085119089)]
  ladY0 := [(9, 1), (9, 8), (9, 80), (9, 740), (9, 6712), (9, 60788), (5, 1309712)]
  ladY1 := [(9, 1), (9, 8), (9, 80), (9, 740), (9, 6712), (9, 60788), (9, 550463), (9, 4984655), (9, 45137975), (9, 408741752), (9, 3701313991), (1, 24333378079)]
  ladG := [(9, 1), (9, 8), (9, 80), (9, 740), (9, 6712), (1, 212068)]
  κβ := 52
  J0 := 272
  J1 := 224
  Jg := 320
  reps := 0
  pd := ![15393239758035119212#64, 12340628285823331774#64, 13425220210731584569#64, 10795030665490809556#64, 4122391837492855081#64, 3836099266359451555#64, 12276883454903953951#64]
  hN := rfl
  hψ := zmod_root (by decide +kernel)
  h2 := neg_one_ne_one (by decide +kernel)
  hmain := by decide

noncomputable abbrev suite_V192 : Suite := consts_V192.full cl_V192 keyCfg_V192
noncomputable abbrev seeded_V192 : Seeding suite_V192 := consts_V192.seeded cl_V192 keyCfg_V192

theorem V192_fits : consts_V192.Fits := by constructor <;> decide +kernel

/-- All hash queries of the suite as strings. -/
noncomputable def bridge_V192 : Bridge (List Byte) Block seeded_V192.Q seeded_V192.R :=
  Consts.bridge V192_fits (Consts.proofBytes V192_fits V192_proofFits)

noncomputable def consts_V192T : Consts V192T where
  id := 4
  B := 2 ^ 20
  qb := 48
  logN := 9
  ψ := (89340769306292 : ℕ)
  ladR := [(9, 1), (9, 8), (9, 80), (9, 740), (9, 6712), (1, 31914)]
  ladW := [(9, 1), (9, 8), (9, 80), (9, 740), (9, 6712), (9, 60788), (9, 550463), (9, 4984655), (9, 45137975), (2, 1319164085)]
  ladβ := [(9, 1), (9, 8), (9, 80), (9, 740), (9, 6712), (9, 60788), (9, 550463), (9, 4984655), (9, 45137975), (9, 408741752), (9, 3701313991), (9, 33516823708), (9, 303507747290), (9, 2748379544128), (9, 24887635277860), (5, 607705114992649)]
  ladY0 := [(9, 1), (9, 8), (9, 80), (9, 740), (9, 6712), (9, 60788), (5, 3324207)]
  ladY1 := [(9, 1), (9, 8), (9, 80), (9, 740), (9, 6712), (9, 60788), (9, 550463), (9, 4984655), (9, 45137975), (9, 408741752), (9, 3701313991), (1, 44894848418)]
  ladG := [(9, 1), (9, 8), (9, 80), (9, 740), (9, 6712), (1, 212068)]
  κβ := 52
  J0 := 312
  J1 := 232
  Jg := 320
  reps := 0
  pd := ![4288137688520302622#64, 6199282319496167450#64, 17999277806435736511#64, 5915566686598272546#64, 11336031249843905258#64, 1134168460961772284#64, 4470162300187284294#64]
  hN := rfl
  hψ := zmod_root (by decide +kernel)
  h2 := neg_one_ne_one (by decide +kernel)
  hmain := by decide

noncomputable abbrev suite_V192T : Suite := consts_V192T.full cl_V192T keyCfg_V192T
noncomputable abbrev seeded_V192T : Seeding suite_V192T := consts_V192T.seeded cl_V192T keyCfg_V192T

theorem V192T_fits : consts_V192T.Fits := by constructor <;> decide +kernel

/-- All hash queries of the suite as strings. -/
noncomputable def bridge_V192T : Bridge (List Byte) Block seeded_V192T.Q seeded_V192T.R :=
  Consts.bridge V192T_fits (Consts.proofBytes V192T_fits V192T_proofFits)

noncomputable def consts_B192 : Consts B192 where
  id := 5
  B := 2 ^ 20
  qb := 48
  logN := 9
  ψ := (89340769306292 : ℕ)
  ladR := [(9, 1), (9, 8), (9, 80), (9, 740), (8, 28279)]
  ladW := [(9, 1), (9, 8), (9, 80), (9, 740), (9, 6712), (9, 60788), (9, 550463), (9, 4984655), (9, 45137975), (1, 1660894846)]
  ladβ := [(9, 1), (9, 8), (9, 80), (9, 740), (9, 6712), (9, 60788), (9, 550463), (9, 4984655), (9, 45137975), (9, 408741752), (9, 3701313991), (9, 33516823708), (9, 303507747290), (9, 2748379544128), (9, 24887635277860), (1, 1289434784420208)]
  ladY0 := [(9, 1), (9, 8), (9, 80), (9, 740), (9, 6712), (9, 60788), (9, 550463), (1, 3794045)]
  ladY1 := [(9, 1), (9, 8), (9, 80), (9, 740), (9, 6712), (9, 60788), (9, 550463), (9, 4984655), (9, 45137975), (9, 408741752), (9, 3701313991), (3, 26309939035)]
  ladG := [(9, 1), (9, 8), (9, 80), (9, 740), (9, 6712), (1, 212068)]
  κβ := 52
  J0 := 496
  J1 := 352
  Jg := 320
  reps := 7
  pd := ![4504767220731928577#64, 649877950056403782#64, 5115228943109878589#64, 13061225686073507620#64, 15299724297137851558#64, 15694144099943248979#64, 2178627148148734933#64]
  hN := rfl
  hψ := zmod_root (by decide +kernel)
  h2 := neg_one_ne_one (by decide +kernel)
  hmain := by decide

noncomputable abbrev suite_B192 : Suite := consts_B192.full cl_B192 keyCfg_B192
noncomputable abbrev seeded_B192 : Seeding suite_B192 := consts_B192.seeded cl_B192 keyCfg_B192

theorem B192_fits : consts_B192.Fits := by constructor <;> decide +kernel

/-- All hash queries of the suite as strings. -/
noncomputable def bridge_B192 : Bridge (List Byte) Block seeded_B192.Q seeded_B192.R :=
  Consts.bridge B192_fits (Consts.proofBytes B192_fits B192_proofFits)

end Sylvanite.Suites
