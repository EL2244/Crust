import NistP.Models.Link.ReplaySound
import NistP.Models.P521Ifma256.MulDefs
import NistP.Models.Specs.JacJacN
import NistP.Models.Specs.ScaledTables
/-! # P-521, IFMA on 256-bit registers: rules for [k]P with P in Jacobian coordinates, whose Z the method keeps aside -/
namespace NistP.Models.P521Ifma256
open NistP.Sched NistP.Link NistP.Arith.Net

def scaledRules (S : Stages) (flip odd : Bool) : List Rule :=
  [.real S.digits (digitSpec S (mulSel flip odd)),                                              -- 0
    .real S.pick (pickStage 1), .real S.pick (pickStage 2), .real S.pick (pickStage 5),         -- 1 2 3
    lem (rawPick 4), lem rawSigns, lem (rawSign1 false), lem rawSign2,                   -- 4 5 6 7
    lem (pickConst [.zero] 2 0), lem (pickConst [.one] 2 1),                                    -- 8 9
    lem (pickConst [selOf odd, selOf flip] 4 (odd.toNat + 2 * flip.toNat)),                     -- 10
    lem (pickConst [selOf flip, selOf odd] 4 (flip.toNat + 2 * odd.toNat)),                     -- 11
    Specs.jac_jacN.rule, Specs.jacN_jacUVF.rule, Specs.dbl_uvf_frame.rule, Specs.madd_uvf_frame.rule,  -- 12 13 14 15
    Specs.p521_ifma256_scaled_tables.rule, Specs.difference_on_frame_signed.rule,        -- 16 17
    lem (mkTab 11 odd16 Id.jac), lem (mkTab 12 odd16 Id.jac),                                   -- 18 19
    lem (lookBy 11 odd16 Id.jac), lem (lookBy 12 odd16 Id.jac),                                 -- 20 21
    lem (resign' Id.jac 2 [.bit 1] [.bit 0, .bit 1, .one] [.bit 0]),                            -- 22
    lem (resign' Id.jac 2 [.bit 1] [.bit 1, .bit 0, .one] [.bit 0]),                            -- 23
    lem (scaleBy 11 4 false 1 5 none), lem (scaleBy 12 4 false (-1) 5 none),                    -- 24 25
    lem (scaleBy 11 4 true 1 6 (some [.bit 5, .bit 0, .one])),                                  -- 26
    lem (scaleBy 11 4 true 1 6 (some [.bit 0, .bit 5, .one])),                                  -- 27
    lem (resignBy Id.jacN 1 [.bit 0] [.bit 0] [.one]),                                          -- 28
    lem (resignBy Id.jacN 1 [.bit 0] [.bit 0, .one] [.zero]),                                   -- 29
    lem (ofTw Id.jacN 3 true), lem (ofTw Id.jacN 3 false),                                      -- 30 31
    Specs.jacN_neg.rule, Specs.jacN_jac.rule, Specs.jac_diff_signed.rule,                       -- 32 33 34
    .virt ⟨5, [.sub (.var 0) (.var 3)], [0, 1, 3, 4, 5]⟩ (values Specs.jac_diff_signed.spec 5),  -- 35
    .virt (others 52) (values { nArg := 52, post := [] } 53), Specs.lift_on_frame.rule]         -- 36 37

def scaledCfg (S : Stages) (flip odd : Bool) : Cfg where
  m := params521.p
  n := params521.n
  rules := scaledRules S flip odd
  progs := S.progs
  fin := [Id.jac, Id.jacN, Id.jacUVF]
  tables := [⟨1, []⟩, odd16, tblScale (-32) odd16]

/-- The tables start from the point as it was given. -/
def scaledScript (S : Stages) (odd : Bool) (first last : Nat) : Script := fun i f => (mulScript S odd first last i f).map (·.map fun
  | .use u => if u.rule = 16 then .use { u with glob := true, vars := List.replicate 23 none ++ [some (.var 3)] } else .use u
  | a => a)

def scaledJob (flip odd : Bool) (res : List Arith.Net.Lin) : Job :=
  let r := fun (i : Nat) => linE (res.getD i default)
  { nIn := 4
    init := [{ rep := 10, args := [.var 0] }, { rep := Id.jac, pt := [(1, 0)], args := [.var 1, .var 2, .var 3] }]
    first := [.use { rule := 12 }]
    last := (if flip = odd then [] else
        [.use { rule := 32, glob := true, vars := [some (r 0), some (.smul 2 (r 1)), some (r 2)] }]) ++
      [.use { rule := 33, glob := true, vars := [some (r 0), some (r 1), some (r 2)] }]
    rep := Id.jac }

/-- The check of one case. -/
def scaledCase (S : Stages) (fs : List FStep) (res : List Arith.Net.Lin) (flip odd : Bool) : Bool :=
  (scaledJob flip odd res).passes (scaledCfg S flip odd) (scaledScript S odd (fs.findIdx (S.start.contains ·.id)) (lastAdd S fs)) fs res
    (if odd then 0 else 1) (2 ^ 519 - 1) [⟨if odd then 0 else 1, 2 ^ 519 - 1, 519⟩]
    (sgn flip * 2) (sgn flip * odd.toNat) []

def scaledCheck (S : Stages) (fs : List FStep) (res : List Arith.Net.Lin) : Bool :=
  S.index.all (·.all selOk) && scaledCase S fs res false false && scaledCase S fs res false true &&
    scaledCase S fs res true false && scaledCase S fs res true true

end NistP.Models.P521Ifma256
