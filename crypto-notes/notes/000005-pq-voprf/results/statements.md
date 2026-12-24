# Statements

The claims as Lean reads them (tools/Print.lean). ⋯ is a proof.

## Sylvanite.Claim.fips

```
(∃ (H : Sylvanite.Hashing Sylvanite.Hash.shakeBlock),
    @Sylvanite.Hashing.toHasher Sylvanite.Hash.shakeBlock H = @sylvanite_core.Hasher.sponge_rs sylvanite_core.Perm.keccak_rs) ∧
  ∀ (m : List Sylvanite.Byte),
    Standards.bitsOfBytesLsb (Sylvanite.Hash.bytes (List.ofFn (Sylvanite.Hash.shakeBlock m))) =
      Vector.toList (Standards.Fips202.SHAKE256 (Standards.bitsOfBytesLsb m) (1088 : ℕ))
```

## Sylvanite.Claim.correct

```
∀ (s : Sylvanite.SuiteId),
  let S : Sylvanite.Claim.Row := Sylvanite.SuiteId.row s;
  (∀ (O : List Sylvanite.Byte → Sylvanite.Block) [inst : Sylvanite.Hashing O],
      (∃ (cx : sylvanite_core.params_ctx.Ctx), Sylvanite.Claim.Row.Loads S cx) ∧
        (∃ (h : Sylvanite.Consts.Fits (Sylvanite.Claim.Row.C S)) (f :
            @Sylvanite.Consts.ProofFits (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.F S) (Sylvanite.Claim.Row.field S) (Sylvanite.Claim.Row.algebra S)
              (Sylvanite.Claim.Row.cl S) (Sylvanite.Claim.Row.key S)),
            @Sylvanite.Impl.Verified O inst (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.F S) (Sylvanite.Claim.Row.field S) (Sylvanite.SuiteId.instFintypeF s)
              (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S) (Sylvanite.Claim.Row.key S) (Sylvanite.Claim.Row.rust S) (Sylvanite.Claim.Row.C S) h
              f) ∧
          @Sylvanite.Impl.Api.Common O inst ∧
            @Sylvanite.Impl.Api.Verdict O inst (Sylvanite.Claim.Row.rust S) (Sylvanite.Claim.Column.size (Sylvanite.SuiteId.column s)) ∧
              (@Sylvanite.Impl.Scheme.PlainMethods O inst ∧ Sylvanite.Impl.Scheme.Naming ∧ @Sylvanite.Impl.Scheme.Plain O inst) ∧
                (∀ {S K St Sk E R : Type} (I : sylvanite_core.scheme.Scheme S K St Sk E) (J : sylvanite_core.error.Rand R) (X : Type),
                    Sylvanite.Impl.Bridge.Codec ∧
                      Sylvanite.Impl.Bridge.Handles X ∧
                        Sylvanite.Impl.Bridge.Fresh I J ∧
                          Sylvanite.Impl.Bridge.ClientOps I J X ∧
                            Sylvanite.Impl.Bridge.ServerOps I J X ∧
                              Sylvanite.Impl.Bridge.System I J X ∧ (Sylvanite.Impl.Bridge.SchemeEnds I → Sylvanite.Impl.Bridge.ModuleEnds I J X)) ∧
                  (∀ {R : Type} (J : sylvanite_core.error.Rand R) (X : Type), Sylvanite.Impl.Bridge.ModuleEnds (@Sylvanite.Impl.Scheme.plain O inst) J X) ∧
                    (∀ {η K St SK α : Type} {I : sylvanite_pw.host.Host η K St SK} (H : @Sylvanite.Impl.Pw.HostSpec O inst η K St SK I)
                        (p : Sylvanite.Pw.Hon K St SK α) (x : Sylvanite.Impl.Pw.Job η α),
                        @Sylvanite.Impl.Pw.HardenCall O inst η K St SK I H α p x → @Sylvanite.Impl.Pw.HostSpec.Runs O inst η K St SK α I H x p) ∧
                      ∀ {η K St SK T : Type} {I : sylvanite_pw.host.Host η K St SK} (H : @Sylvanite.Impl.Pw.HostSpec O inst η K St SK I)
                        {J : sylvanite_pw.limit.Ledger T} (S : Sylvanite.Impl.Pw.LedgerSpec J) (h : η) (l : sylvanite_pw.limit.Limit T)
                        (p : sylvanite_pw.harden.Waiting St) (resp : Sylvanite.Impl.Pw.Str),
                        Sylvanite.Impl.Pw.WaitingWf p →
                          (∀ (secret : Sylvanite.Impl.Pw.Str),
                              Sylvanite.Impl.Pw.Small (↑secret : List Aeneas.Std.U8) →
                                @Sylvanite.Impl.Pw.Guards O inst η K St SK Sylvanite.Final.Bytes T I H J S (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)
                                  (sylvanite_pw.harden.Waiting St)
                                  (@sylvanite_pw.limit.enrolled (@Sylvanite.Hashing.toHasher O inst) η T K St SK I J h l p secret resp) h l (0 : ℕ) p
                                  (Sylvanite.Pw.Harden.enrolled (Sylvanite.Impl.Pw.waitingV p) (Sylvanite.Impl.Pw.sV secret) (Sylvanite.Impl.Pw.sV resp))
                                  Sylvanite.Impl.Pw.bV fun (x : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) =>
                                  Aeneas.Std.alloc.vec.Vec.length x ≤ (389 : ℕ) + Aeneas.Std.Slice.length secret) ∧
                            ∀ (stale : Bool),
                              @Sylvanite.Impl.Pw.Guards O inst η K St SK Sylvanite.Pw.Harden.Opened T I H J S sylvanite_pw.harden.Opened
                                (sylvanite_pw.harden.Waiting St)
                                (@sylvanite_pw.limit.verified (@Sylvanite.Hashing.toHasher O inst) η T K St SK I J h l p stale resp) h l (0 : ℕ) p
                                (Sylvanite.Pw.Harden.verified (Sylvanite.Impl.Pw.waitingV p) stale (Sylvanite.Impl.Pw.sV resp)) Sylvanite.Impl.Pw.openedV
                                Sylvanite.Impl.Pw.OpenedWf) ∧
    (s = Sylvanite.SuiteId.P192T ∨ s = Sylvanite.SuiteId.V192T →
        ∀ (g : Sylvanite.Impl.Pw.Given),
          ∃ (X : Sylvanite.Impl.Pw.Setting),
            Sylvanite.Impl.Pw.Setting.id X = sylvanite_core.params.Suite.id (Sylvanite.Claim.Row.rust S) ∧
              Sylvanite.Impl.Pw.Setting.S X = Sylvanite.Final.Data.spec (Sylvanite.Claim.Row.D S) ∧
                Sylvanite.Impl.Pw.Setting.hs X = Sylvanite.Impl.Pw.Given.hs g ∧
                  Sylvanite.Impl.Pw.Setting.twice X = Sylvanite.Impl.Pw.Given.twice g ∧
                    Sylvanite.Impl.Pw.Setting.hard X = Sylvanite.Impl.Pw.Given.hard g ∧
                      Sylvanite.Impl.Pw.Setting.shape X = Sylvanite.Impl.Pw.Given.shape g ∧
                        ∀ (O : List Sylvanite.Byte → Sylvanite.Block),
                          ∃ (H :
                            @Sylvanite.Impl.Pw.HostSpec O (Sylvanite.Impl.Pw.Setting.hs X O) (Sylvanite.Impl.Pw.Bytes × List (Option Bool))
                              (Sylvanite.Final.Scheme.CK
                                (Sylvanite.Impl.Pw.clip
                                  (Sylvanite.Impl.Code.Calls.scheme
                                    (@Sylvanite.Impl.Code.apiCalls O (Sylvanite.Impl.Pw.Setting.hs X O) (Sylvanite.Impl.Pw.Setting.id X)
                                      (Sylvanite.Impl.Pw.Setting.twice X))
                                    (Sylvanite.Impl.Pw.Setting.S X))))
                              (Sylvanite.Final.Scheme.St
                                (Sylvanite.Impl.Pw.clip
                                  (Sylvanite.Impl.Code.Calls.scheme
                                    (@Sylvanite.Impl.Code.apiCalls O (Sylvanite.Impl.Pw.Setting.hs X O) (Sylvanite.Impl.Pw.Setting.id X)
                                      (Sylvanite.Impl.Pw.Setting.twice X))
                                    (Sylvanite.Impl.Pw.Setting.S X))))
                              (Sylvanite.Final.Scheme.SK
                                (Sylvanite.Impl.Pw.clip
                                  (Sylvanite.Impl.Code.Calls.scheme
                                    (@Sylvanite.Impl.Code.apiCalls O (Sylvanite.Impl.Pw.Setting.hs X O) (Sylvanite.Impl.Pw.Setting.id X)
                                      (Sylvanite.Impl.Pw.Setting.twice X))
                                    (Sylvanite.Impl.Pw.Setting.S X))))
                              (Sylvanite.Impl.Pw.Setting.host X O)),
                            @Sylvanite.Impl.Pw.HostSpec.ans O (Sylvanite.Impl.Pw.Setting.hs X O) (Sylvanite.Impl.Pw.Bytes × List (Option Bool))
                                  (Sylvanite.Final.Scheme.CK
                                    (Sylvanite.Impl.Pw.clip
                                      (Sylvanite.Impl.Code.Calls.scheme
                                        (@Sylvanite.Impl.Code.apiCalls O (Sylvanite.Impl.Pw.Setting.hs X O) (Sylvanite.Impl.Pw.Setting.id X)
                                          (Sylvanite.Impl.Pw.Setting.twice X))
                                        (Sylvanite.Impl.Pw.Setting.S X))))
                                  (Sylvanite.Final.Scheme.St
                                    (Sylvanite.Impl.Pw.clip
                                      (Sylvanite.Impl.Code.Calls.scheme
                                        (@Sylvanite.Impl.Code.apiCalls O (Sylvanite.Impl.Pw.Setting.hs X O) (Sylvanite.Impl.Pw.Setting.id X)
                                          (Sylvanite.Impl.Pw.Setting.twice X))
                                        (Sylvanite.Impl.Pw.Setting.S X))))
                                  (Sylvanite.Final.Scheme.SK
                                    (Sylvanite.Impl.Pw.clip
                                      (Sylvanite.Impl.Code.Calls.scheme
                                        (@Sylvanite.Impl.Code.apiCalls O (Sylvanite.Impl.Pw.Setting.hs X O) (Sylvanite.Impl.Pw.Setting.id X)
                                          (Sylvanite.Impl.Pw.Setting.twice X))
                                        (Sylvanite.Impl.Pw.Setting.S X))))
                                  (Sylvanite.Impl.Pw.Setting.host X O) H =
                                Sylvanite.Impl.Pw.Coins.ans (Sylvanite.Impl.Pw.Setting.coins X O) (Sylvanite.Impl.Pw.Setting.hard X) ∧
                              @Sylvanite.Impl.Pw.HostSpec.shape O (Sylvanite.Impl.Pw.Setting.hs X O) (Sylvanite.Impl.Pw.Bytes × List (Option Bool))
                                  (Sylvanite.Final.Scheme.CK
                                    (Sylvanite.Impl.Pw.clip
                                      (Sylvanite.Impl.Code.Calls.scheme
                                        (@Sylvanite.Impl.Code.apiCalls O (Sylvanite.Impl.Pw.Setting.hs X O) (Sylvanite.Impl.Pw.Setting.id X)
                                          (Sylvanite.Impl.Pw.Setting.twice X))
                                        (Sylvanite.Impl.Pw.Setting.S X))))
                                  (Sylvanite.Final.Scheme.St
                                    (Sylvanite.Impl.Pw.clip
                                      (Sylvanite.Impl.Code.Calls.scheme
                                        (@Sylvanite.Impl.Code.apiCalls O (Sylvanite.Impl.Pw.Setting.hs X O) (Sylvanite.Impl.Pw.Setting.id X)
                                          (Sylvanite.Impl.Pw.Setting.twice X))
                                        (Sylvanite.Impl.Pw.Setting.S X))))
                                  (Sylvanite.Final.Scheme.SK
                                    (Sylvanite.Impl.Pw.clip
                                      (Sylvanite.Impl.Code.Calls.scheme
                                        (@Sylvanite.Impl.Code.apiCalls O (Sylvanite.Impl.Pw.Setting.hs X O) (Sylvanite.Impl.Pw.Setting.id X)
                                          (Sylvanite.Impl.Pw.Setting.twice X))
                                        (Sylvanite.Impl.Pw.Setting.S X))))
                                  (Sylvanite.Impl.Pw.Setting.host X O) H =
                                Sylvanite.Impl.Pw.Setting.shapes X) ∧
      (∀ (O : List Sylvanite.Byte → Sylvanite.Block) (h : Sylvanite.Hashing O) (Good : Sylvanite.Params.PkWit (Sylvanite.Claim.Row.P S) → Prop),
          @Sylvanite.Impl.Code.ApiRefines O h (sylvanite_core.params.Suite.id (Sylvanite.Claim.Row.rust S))
            (Sylvanite.Impl.Code.spec (Sylvanite.Final.Data.W (Sylvanite.Claim.Row.D S)) Good (Sylvanite.Final.Data.β (Sylvanite.Claim.Row.D S)))) ∧
        Sylvanite.Impl.Code.Plays (Sylvanite.Claim.Row.D S) (sylvanite_core.params.Suite.id (Sylvanite.Claim.Row.rust S)) ∧
          Sylvanite.Impl.Code.AllOptions (Sylvanite.Claim.Row.D S) (sylvanite_core.params.Suite.id (Sylvanite.Claim.Row.rust S)) ∧
            (∀ (twice : Bool),
                Sylvanite.Final.Scheme.play
                    (Sylvanite.Impl.Code.api (Sylvanite.Claim.Row.D S) (sylvanite_core.params.Suite.id (Sylvanite.Claim.Row.rust S)) twice
                      Sylvanite.Hashing.shake)
                    (Sylvanite.Final.Data.good (Sylvanite.Claim.Row.D S)) (Sylvanite.Final.fixed Sylvanite.Hash.shakeBlock) =
                  Sylvanite.Final.Scheme.play
                    (Sylvanite.Final.Scheme.mapLeak (Sylvanite.Final.Data.spec (Sylvanite.Claim.Row.D S)) Sylvanite.Impl.Code.noAttempt)
                    (Sylvanite.Final.Data.good (Sylvanite.Claim.Row.D S)) (Sylvanite.Final.fixed Sylvanite.Hash.shakeBlock)) ∧
              (∀ (cx : sylvanite_core.params_ctx.Ctx),
                  Sylvanite.Claim.Row.Loads S cx →
                    sylvanite_core.params_ctx.Ctx.s cx = Sylvanite.Claim.Row.rust S ∧
                      (∀ [inst : Sylvanite.Leak.Dict],
                          @Sylvanite.Impl.Code.TracedRefines inst (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.C S) (Sylvanite.Claim.Row.F S)
                            (Sylvanite.Claim.Row.field S) (Sylvanite.Claim.Row.finite S) (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S)
                            (Sylvanite.Claim.Row.key S) (Sylvanite.Claim.Row.D S) cx (Sylvanite.Claim.Row.lo S) (Sylvanite.Claim.Row.hi S)
                            ((2 : ℕ) ^ (20 : ℕ))) ∧
                        ∀ (m : Sylvanite.Impl.Code.Mode),
                          @Sylvanite.Impl.Code.RefinesTraced (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.C S) (Sylvanite.Claim.Row.F S)
                              (Sylvanite.Claim.Row.field S) (Sylvanite.Claim.Row.finite S) (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S)
                              (Sylvanite.Claim.Row.key S) (Sylvanite.Claim.Row.D S) m cx (Sylvanite.Claim.Row.lo S) (Sylvanite.Claim.Row.hi S)
                              ((2 : ℕ) ^ (20 : ℕ)) ∧
                            @Sylvanite.Impl.Code.ShipsTraced (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.C S) (Sylvanite.Claim.Row.F S)
                              (Sylvanite.Claim.Row.field S) (Sylvanite.Claim.Row.finite S) (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S)
                              (Sylvanite.Claim.Row.key S) (Sylvanite.Claim.Row.D S) (sylvanite_core.params.Suite.id (sylvanite_core.params_ctx.Ctx.s cx)) m) ∧
                Sylvanite.SuiteId.Same s ∧
                  (Sylvanite.Claim.Row.tagged S = Bool.true ↔ Sylvanite.Params.e (Sylvanite.Claim.Row.P S) ≠ (0 : ℕ)) ∧
                    (Sylvanite.Claim.Row.verifiable S = Bool.true ↔ Sylvanite.Params.nChk (Sylvanite.Claim.Row.P S) ≠ (0 : ℕ)) ∧
                      Sylvanite.Impl.Numbers.Shape (Sylvanite.Claim.Row.rust S) ∧
                        Sylvanite.Impl.Numbers.PdOk (Sylvanite.Claim.Row.rust S) ∧
                          @Sylvanite.Numbers.Holds (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.C S) (Sylvanite.Claim.Row.F S) (Sylvanite.Claim.Row.field S)
                              (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S) (Sylvanite.Claim.Row.key S)
                              (Sylvanite.Claim.Column.privacy (Sylvanite.SuiteId.column s)) (Sylvanite.Claim.Column.inputs (Sylvanite.SuiteId.column s))
                              (Sylvanite.Claim.Column.shown (Sylvanite.SuiteId.column s)) ∧
                            ∃ (ok :
                              @Sylvanite.Nizk.ClientCfg.Ok (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.F S) (Sylvanite.Claim.Row.field S)
                                (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S)),
                              let Z : Sylvanite.Suite :=
                                @Sylvanite.Consts.full (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.C S) (Sylvanite.Claim.Row.F S)
                                  (Sylvanite.Claim.Row.field S) (Sylvanite.SuiteId.instFintypeF s) (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S)
                                  (Sylvanite.Claim.Row.key S);
                              (∃ (ε₁ : ENNReal) (ε₂ : ENNReal),
                                  ε₁ + ε₂ ≤
                                      (1 : ENNReal) /
                                        (2 : ENNReal) ^ Sylvanite.Numbers.Shown.leanAtt (Sylvanite.Claim.Column.shown (Sylvanite.SuiteId.column s)) ∧
                                    Sylvanite.Suite.ViewHides Z
                                        (@Sylvanite.Nizk.ClientCfg.Ok.sim (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.F S) (Sylvanite.Claim.Row.field S)
                                          (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S) (Sylvanite.Consts.hashes (Sylvanite.Claim.Row.C S))
                                          (Sylvanite.SuiteId.instFintypeF s) ok)
                                        (Sylvanite.Final.Data.Good (Sylvanite.Claim.Row.D S)) ε₁ ∧
                                      Sylvanite.Suite.ShortWhp Z ε₂) ∧
                                Sylvanite.Numbers.Simulated Z
                                  (@Sylvanite.Nizk.ClientCfg.Ok.sim (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.F S) (Sylvanite.Claim.Row.field S)
                                    (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S) (Sylvanite.Consts.hashes (Sylvanite.Claim.Row.C S))
                                    (Sylvanite.SuiteId.instFintypeF s) ok)
                                  (Sylvanite.Final.Data.Good (Sylvanite.Claim.Row.D S))
                                  (Sylvanite.Numbers.Shown.leanSes (Sylvanite.Claim.Column.shown (Sylvanite.SuiteId.column s)))
```

## Sylvanite.Claim.ct

```
(∀ c ∈ Sylvanite.Claim.secretCalls, Sylvanite.Claim.Calls.ConstantTime c) ∧
  ∀ (s : Sylvanite.SuiteId),
    let S : Sylvanite.Claim.Row := Sylvanite.SuiteId.row s;
    ∃ (h : Sylvanite.Consts.Fits (Sylvanite.Claim.Row.C S)) (f :
      @Sylvanite.Consts.ProofFits (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.F S) (Sylvanite.Claim.Row.field S) (Sylvanite.Claim.Row.algebra S)
        (Sylvanite.Claim.Row.cl S) (Sylvanite.Claim.Row.key S)),
      (∀ (O : List Sylvanite.Byte → Sylvanite.Block) [inst : Sylvanite.Hashing O]
          (d : Sylvanite.Leak.HashTr (@sylvanite_core.Hasher.toHashState (@Sylvanite.Hashing.toHasher O inst))),
          Sylvanite.LeakCode.Quiet d →
            @Sylvanite.LeakCode.Marked O inst (Sylvanite.Claim.Row.rust S) (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.C S) (Sylvanite.Claim.Row.F S)
              (Sylvanite.Claim.Row.field S) (Sylvanite.SuiteId.instFintypeF s) (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S)
              (Sylvanite.Claim.Row.key S) h f d) ∧
        @Sylvanite.LeakCode.Marked Sylvanite.Hash.shakeBlock Sylvanite.Hashing.shake (Sylvanite.Claim.Row.rust S) (Sylvanite.Claim.Row.P S)
            (Sylvanite.Claim.Row.C S) (Sylvanite.Claim.Row.F S) (Sylvanite.Claim.Row.field S) (Sylvanite.SuiteId.instFintypeF s) (Sylvanite.Claim.Row.algebra S)
            (Sylvanite.Claim.Row.cl S) (Sylvanite.Claim.Row.key S) h f Sylvanite.Leak.Of.shake.tr ∧
          @Sylvanite.LeakCode.MarkedAll Sylvanite.Hash.shakeBlock Sylvanite.Hashing.shake (Sylvanite.Claim.Row.rust S) (Sylvanite.Claim.Row.P S)
            (Sylvanite.Claim.Row.C S) (Sylvanite.Claim.Row.F S) (Sylvanite.Claim.Row.field S) (Sylvanite.SuiteId.instFintypeF s) (Sylvanite.Claim.Row.algebra S)
            (Sylvanite.Claim.Row.cl S) (Sylvanite.Claim.Row.key S) h f Sylvanite.Leak.Of.shake.tr
```

## Sylvanite.Claim.fault

```
∀ (s : Sylvanite.SuiteId) {O : Sylvanite.Bytes → Sylvanite.Block} [inst : Sylvanite.Hashing O],
  have S : sylvanite_core.params.Suite := Sylvanite.Claim.Row.rust (Sylvanite.SuiteId.row s);
  (@Sylvanite.Impl.Api.Tolerates O inst S (Sylvanite.Impl.Api.sizesN S) ∧ @Sylvanite.Impl.Sum.Joined O inst S) ∧
    (@Sylvanite.Impl.Sum.Sums O inst ∧ Sylvanite.Impl.Sum.Examples) ∧ Sylvanite.Fault.OneNumber ∧ Sylvanite.Fault.Replayed ∧ Sylvanite.Fault.Price
```

## Sylvanite.Claim.live

```
∀ (s : Sylvanite.SuiteId),
  let S : Sylvanite.Claim.Row := Sylvanite.SuiteId.row s;
  (∀ (H : (q : Sylvanite.Seeding.Q (Sylvanite.Claim.Row.seeded S)) → Sylvanite.Seeding.R (Sylvanite.Claim.Row.seeded S) q)
      (seed : Sylvanite.Seeding.Sd (Sylvanite.Claim.Row.seeded S))
      (i :
        Fin
          (Sylvanite.Params.keyTries
            (Sylvanite.Suite.P
              (@Sylvanite.Consts.full (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.C S) (Sylvanite.Claim.Row.F S) (Sylvanite.Claim.Row.field S)
                (Sylvanite.Claim.Row.finite S) (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S) (Sylvanite.Claim.Row.key S)))))
      (sk :
        Sylvanite.Suite.ServerKey
          (@Sylvanite.Consts.full (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.C S) (Sylvanite.Claim.Row.F S) (Sylvanite.Claim.Row.field S)
            (Sylvanite.Claim.Row.finite S) (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S) (Sylvanite.Claim.Row.key S))),
      Sylvanite.Comp.val H (Sylvanite.Seeding.keyGen (Sylvanite.Claim.Row.seeded S) seed) = Option.some (Option.some (i, sk)) →
        ∀
          (tag :
            Sylvanite.Hashes.Tag
              (Sylvanite.Suite.H
                (@Sylvanite.Consts.full (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.C S) (Sylvanite.Claim.Row.F S) (Sylvanite.Claim.Row.field S)
                  (Sylvanite.Claim.Row.finite S) (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S) (Sylvanite.Claim.Row.key S))))
          (inputs :
            Sylvanite.Suite.Inputs
              (@Sylvanite.Consts.full (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.C S) (Sylvanite.Claim.Row.F S) (Sylvanite.Claim.Row.field S)
                (Sylvanite.Claim.Row.finite S) (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S) (Sylvanite.Claim.Row.key S)))
          (rnd : Sylvanite.Seeding.Sd (Sylvanite.Claim.Row.seeded S))
          (req :
            Sylvanite.Suite.Request
              (@Sylvanite.Consts.full (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.C S) (Sylvanite.Claim.Row.F S) (Sylvanite.Claim.Row.field S)
                (Sylvanite.Claim.Row.finite S) (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S) (Sylvanite.Claim.Row.key S)))
          (st :
            Sylvanite.Suite.ClientState
              (@Sylvanite.Consts.full (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.C S) (Sylvanite.Claim.Row.F S) (Sylvanite.Claim.Row.field S)
                (Sylvanite.Claim.Row.finite S) (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S) (Sylvanite.Claim.Row.key S))),
          Sylvanite.Comp.val H
                (Sylvanite.Seeding.blind (Sylvanite.Claim.Row.seeded S) { kid := Sylvanite.Suite.ServerKey.kid sk, K := Sylvanite.Suite.ServerKey.full sk } tag
                  inputs rnd) =
              Option.some (Option.some (req, st)) →
            (∀
                (j :
                  Fin
                    (Sylvanite.Params.nMain
                      (Sylvanite.Suite.P
                        (@Sylvanite.Consts.full (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.C S) (Sylvanite.Claim.Row.F S) (Sylvanite.Claim.Row.field S)
                          (Sylvanite.Claim.Row.finite S) (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S) (Sylvanite.Claim.Row.key S))))),
                Sylvanite.Comp.val H
                    (Sylvanite.Seeding.lift (Sylvanite.Claim.Row.seeded S) (Sylvanite.Suite.direct (Sylvanite.Claim.Row.typed S) sk tag (inputs j))) ≠
                  Option.some Option.none) →
              Sylvanite.Comp.val H
                    (Sylvanite.Seeding.lift (Sylvanite.Claim.Row.seeded S)
                      (Sylvanite.Suite.checkKey (Sylvanite.Claim.Row.typed S) (Sylvanite.Suite.ServerKey.pk sk) (Sylvanite.Suite.ServerKey.π sk))) =
                  Option.some (Option.some { kid := Sylvanite.Suite.ServerKey.kid sk, K := Sylvanite.Suite.ServerKey.full sk }) ∧
                ∃ (resp : Sylvanite.Suite.Response (Sylvanite.Claim.Row.typed S)) (out :
                  Fin (Sylvanite.Params.nMain (Sylvanite.Suite.P (Sylvanite.Claim.Row.typed S))) →
                    Sylvanite.Hashes.Out (Sylvanite.Suite.H (Sylvanite.Claim.Row.typed S))),
                  Sylvanite.Comp.val H
                        (Sylvanite.Seeding.lift (Sylvanite.Claim.Row.seeded S) (Sylvanite.Suite.evaluate (Sylvanite.Claim.Row.typed S) sk tag req)) =
                      Option.some (Option.some resp) ∧
                    Sylvanite.Comp.val H
                          (Sylvanite.Seeding.lift (Sylvanite.Claim.Row.seeded S) (Sylvanite.Suite.finalize (Sylvanite.Claim.Row.typed S) st resp)) =
                        Option.some (Option.some out) ∧
                      ∀
                        (j :
                          Fin
                            (Sylvanite.Params.nMain
                              (Sylvanite.Suite.P
                                (@Sylvanite.Consts.full (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.C S) (Sylvanite.Claim.Row.F S)
                                  (Sylvanite.Claim.Row.field S) (Sylvanite.Claim.Row.finite S) (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S)
                                  (Sylvanite.Claim.Row.key S))))),
                        Sylvanite.Comp.val H
                            (Sylvanite.Seeding.lift (Sylvanite.Claim.Row.seeded S) (Sylvanite.Suite.direct (Sylvanite.Claim.Row.typed S) sk tag (inputs j))) =
                          Option.some (Option.some (out j))) ∧
    (∀ (twice : Bool) (h : (O : List Sylvanite.Byte → Sylvanite.Block) → Sylvanite.Hashing O)
        (A :
          Sylvanite.Final.Bytes →
            Sylvanite.Final.Bytes →
              Sylvanite.Comp Sylvanite.Bytes (Sylvanite.Bridge.RB Sylvanite.Bytes Sylvanite.Block) (Sylvanite.Final.Bytes × List Sylvanite.Final.Bytes))
        (q T : ℕ),
        (∀ (seed pk : Sylvanite.Final.Bytes), Sylvanite.Comp.QBound (A seed pk) q) →
          q + (2 : ℕ) ^ (42 : ℕ) ≤ T →
            (Sylvanite.Final.mean fun (O : List Sylvanite.Byte → Sylvanite.Block) =>
                (Sylvanite.Comp.eval O (Sylvanite.Final.Scheme.honest (Sylvanite.Claim.Row.api S twice (h O)) (Sylvanite.Claim.Row.Allowed S) A) :
                    Bool → ENNReal)
                  Bool.false) ≤
              Sylvanite.SuiteId.runFails s q T) ∧
      (∀ (twice : Bool) (h : (O : List Sylvanite.Byte → Sylvanite.Block) → Sylvanite.Hashing O)
          (A :
            Sylvanite.Comp Sylvanite.Bytes (Sylvanite.Bridge.RB Sylvanite.Bytes Sylvanite.Block)
              (Sylvanite.Final.Load × Sylvanite.Final.Bytes × List Sylvanite.Final.Bytes))
          (q T : ℕ),
          Sylvanite.Comp.QBound A q →
            q + (2 : ℕ) ^ (40 : ℕ) ≤ T →
              (Sylvanite.Final.mean fun (O : List Sylvanite.Byte → Sylvanite.Block) =>
                  (Sylvanite.Comp.eval O (Sylvanite.Final.Scheme.blinds (Sylvanite.Claim.Row.api S twice (h O)) (Sylvanite.Claim.Row.Allowed S) A) :
                      Bool → ENNReal)
                    Bool.false) ≤
                Sylvanite.SuiteId.blindFails s q T) ∧
        @Sylvanite.Impl.Code.Defined (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.C S)
            (@Sylvanite.proofs (Sylvanite.Claim.Row.P S) (Sylvanite.Consts.hashes (Sylvanite.Claim.Row.C S)) (Sylvanite.Claim.Row.F S)
              (Sylvanite.Claim.Row.field S) (Sylvanite.Claim.Row.finite S) (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S)
              (Sylvanite.Claim.Row.key S))
            (Sylvanite.Claim.Row.D S) (sylvanite_core.params.Suite.id (Sylvanite.Claim.Row.rust S)) ⋯ (Sylvanite.Claim.Row.plain S)
            (Sylvanite.Claim.Row.blindBits S) (Sylvanite.Claim.Row.tagBits S) ∧
          (∀ [inst : Sylvanite.Leak.Dict] (cx : sylvanite_core.params_ctx.Ctx),
              Sylvanite.Claim.Row.Loads S cx →
                @Sylvanite.Impl.Code.DefinedT (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.C S) (Sylvanite.Claim.Row.F S) (Sylvanite.Claim.Row.field S)
                  (Sylvanite.Claim.Row.finite S) (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S) (Sylvanite.Claim.Row.key S)
                  (Sylvanite.Claim.Row.D S) cx (Sylvanite.Claim.Row.lo S) (Sylvanite.Claim.Row.hi S) ((2 : ℕ) ^ (20 : ℕ)) (Sylvanite.Claim.Row.traced S)
                  (Sylvanite.Claim.Row.blindBits S) (Sylvanite.Claim.Row.tagBits S) inst) ∧
            ∀ (M : Sylvanite.Quantum.Reg Sylvanite.Bytes),
              have ok : Sylvanite.Final.Bytes → List Sylvanite.Final.Bytes → Prop := Sylvanite.Claim.Row.Allowed S;
              (∀ (twice : Bool) (h : (O : List Sylvanite.Byte → Sylvanite.Block) → Sylvanite.Hashing O),
                  have api :
                    (List Sylvanite.Byte → Sylvanite.Block) →
                      Sylvanite.Final.Scheme Sylvanite.Bytes (Sylvanite.Bridge.RB Sylvanite.Bytes Sylvanite.Block) (Option Bool) :=
                    fun (O : List Sylvanite.Byte → Sylvanite.Block) =>
                    Sylvanite.Impl.Code.api (Sylvanite.Claim.Row.D S) (sylvanite_core.params.Suite.id (Sylvanite.Claim.Row.rust S)) twice (h O);
                  (∀
                      (A :
                        Sylvanite.Final.Bytes →
                          Sylvanite.Final.Bytes → Sylvanite.Final.Model.Prog (Sylvanite.Final.Qrom M) (Sylvanite.Final.Bytes × List Sylvanite.Final.Bytes))
                      (q T : ℕ),
                      (∀ (seed key : Sylvanite.Final.Bytes), Sylvanite.Final.Model.Asks (A seed key) q) →
                        q + (2 : ℕ) ^ (42 : ℕ) ≤ T →
                          (Sylvanite.Final.mean fun (O : (q : Sylvanite.Final.Bytes) → Sylvanite.Bridge.RB Sylvanite.Final.Bytes Sylvanite.Block q) =>
                              (Sylvanite.Final.Model.run (Sylvanite.Final.qfixed O M) (Sylvanite.Final.Scheme.honestIn (api O) ok A) : Bool → ENNReal)
                                Bool.false) ≤
                            (1 : ENNReal) / (2 : ENNReal) ^ Sylvanite.Claim.QRow.wrongBits (Sylvanite.SuiteId.q s) +
                                    (1 : ENNReal) / (2 : ENNReal) ^ Sylvanite.Claim.Row.blindBits S +
                                  (9 : ENNReal) * (↑(q + (2 : ℕ) ^ (11 : ℕ)) : ENNReal) ^ (2 : ℕ) / (2 : ENNReal) ^ Sylvanite.Claim.Row.tagBits S +
                                (↑T : ENNReal) / (2 : ENNReal) ^ (215 : ℕ) +
                              (↑T : ENNReal) ^ (3 : ℕ) / (2 : ENNReal) ^ (444 : ℕ)) ∧
                    (∀ (A : Sylvanite.Final.Model.Prog (Sylvanite.Final.Qrom M) (Sylvanite.Final.Load × Sylvanite.Final.Bytes × List Sylvanite.Final.Bytes))
                        (q T : ℕ),
                        Sylvanite.Final.Model.Asks A q →
                          q + (2 : ℕ) ^ (41 : ℕ) ≤ T →
                            (Sylvanite.Final.mean fun (O : (q : Sylvanite.Final.Bytes) → Sylvanite.Bridge.RB Sylvanite.Final.Bytes Sylvanite.Block q) =>
                                (Sylvanite.Final.Model.run (Sylvanite.Final.qfixed O M) (Sylvanite.Final.Scheme.blindsIn (api O) ok A) : Bool → ENNReal)
                                  Bool.false) ≤
                              (1 : ENNReal) / (2 : ENNReal) ^ Sylvanite.Claim.Row.blindBits S +
                                  (9 : ENNReal) * (↑(q + (2 : ℕ) ^ (11 : ℕ)) : ENNReal) ^ (2 : ℕ) / (2 : ENNReal) ^ Sylvanite.Claim.Row.tagBits S +
                                (↑T : ENNReal) / (2 : ENNReal) ^ (215 : ℕ)) ∧
                      Sylvanite.Final.Data.QDefined (Sylvanite.Claim.Row.qgame S twice h M) (Sylvanite.Claim.Row.D S) Sylvanite.Impl.Code.noAttempt
                        (Sylvanite.Claim.Row.plain S) (12 : ℕ) (Sylvanite.Claim.Row.blindBits S) (Sylvanite.Claim.Row.tagBits S)) ∧
                (∀ [inst : Sylvanite.Leak.Dict] (cx : sylvanite_core.params_ctx.Ctx),
                    Sylvanite.Claim.Row.Loads S cx →
                      @Sylvanite.Impl.Code.QDefinedT (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.C S) (Sylvanite.Claim.Row.F S) (Sylvanite.Claim.Row.field S)
                        (Sylvanite.Claim.Row.finite S) (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S) (Sylvanite.Claim.Row.key S)
                        (Sylvanite.Claim.Row.D S) cx (Sylvanite.Claim.Row.lo S) (Sylvanite.Claim.Row.hi S) ((2 : ℕ) ^ (20 : ℕ)) (Sylvanite.Claim.Row.qtraced S)
                        (Sylvanite.Claim.Row.blindBits S) (Sylvanite.Claim.Row.tagBits S) (12 : ℕ) inst M) ∧
                  ∃ (tags : Sylvanite.Final.QPrf.TS.Tags (Sylvanite.Claim.QRow.T (Sylvanite.SuiteId.q s))),
                    ∀
                      (pk :
                        @Sylvanite.Nizk.ClientCfg.Picks (Sylvanite.Claim.Row.P (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.F (Sylvanite.SuiteId.row s))
                          (Sylvanite.Claim.Row.field (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.algebra (Sylvanite.SuiteId.row s))
                          (Sylvanite.Claim.Row.cl (Sylvanite.SuiteId.row s)))
                      (p :
                        (u : ℕ) →
                          Sylvanite.Nizk.Pick
                            (Sylvanite.Suite.QPrf.Tri
                              (Sylvanite.Consts.suite (Sylvanite.Claim.Row.C (Sylvanite.SuiteId.row s))
                                (@Sylvanite.proofs (Sylvanite.Claim.Row.P (Sylvanite.SuiteId.row s))
                                  (Sylvanite.Consts.hashes (Sylvanite.Claim.Row.C (Sylvanite.SuiteId.row s))) (Sylvanite.Claim.Row.F (Sylvanite.SuiteId.row s))
                                  (Sylvanite.Claim.Row.field (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.finite (Sylvanite.SuiteId.row s))
                                  (Sylvanite.Claim.Row.algebra (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.cl (Sylvanite.SuiteId.row s))
                                  (Sylvanite.Claim.Row.key (Sylvanite.SuiteId.row s))))
                              u))
                      (π :
                        Sylvanite.ProofSys.Proof
                          (Sylvanite.Suite.pk
                            (Sylvanite.Consts.suite (Sylvanite.Claim.Row.C (Sylvanite.SuiteId.row s))
                              (@Sylvanite.proofs (Sylvanite.Claim.Row.P (Sylvanite.SuiteId.row s))
                                (Sylvanite.Consts.hashes (Sylvanite.Claim.Row.C (Sylvanite.SuiteId.row s))) (Sylvanite.Claim.Row.F (Sylvanite.SuiteId.row s))
                                (Sylvanite.Claim.Row.field (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.finite (Sylvanite.SuiteId.row s))
                                (Sylvanite.Claim.Row.algebra (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.cl (Sylvanite.SuiteId.row s))
                                (Sylvanite.Claim.Row.key (Sylvanite.SuiteId.row s))))))
                      (κ₁ :
                        (u : ℕ) →
                          ↥(Sylvanite.Quantum.Reg.D
                                (Sylvanite.Final.QPrf.regE (Sylvanite.Claim.QRow.T (Sylvanite.SuiteId.q s))
                                  (Sylvanite.Final.Thin.E (Sylvanite.Claim.QRow.thin (Sylvanite.SuiteId.q s) pk)) (u + (1 : ℕ)) M)) ↪
                            ℕ)
                      (κ₂ :
                        (u : ℕ) →
                          ↥(Sylvanite.Final.QPrf.domO (Sylvanite.Claim.Row.C (Sylvanite.SuiteId.row s))
                                (@Sylvanite.proofs (Sylvanite.Claim.Row.P (Sylvanite.SuiteId.row s))
                                  (Sylvanite.Consts.hashes (Sylvanite.Claim.Row.C (Sylvanite.SuiteId.row s))) (Sylvanite.Claim.Row.F (Sylvanite.SuiteId.row s))
                                  (Sylvanite.Claim.Row.field (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.finite (Sylvanite.SuiteId.row s))
                                  (Sylvanite.Claim.Row.algebra (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.cl (Sylvanite.SuiteId.row s))
                                  (Sylvanite.Claim.Row.key (Sylvanite.SuiteId.row s)))
                                (u + (1 : ℕ)) M) ↪
                            ℕ)
                      (κ₃ :
                        (u : ℕ) →
                          ↥(Sylvanite.Quantum.Reg.D
                                (Sylvanite.Quantum.Reg.on M
                                  (Sylvanite.Final.QPrf.TS.inD (Sylvanite.Claim.QRow.T (Sylvanite.SuiteId.q s)) (u + (1 : ℕ))
                                    (Sylvanite.Final.Thin.E (Sylvanite.Claim.QRow.thin (Sylvanite.SuiteId.q s) pk)) M))) ↪
                            ℕ),
                      let U :
                        Sylvanite.Final.Thin (Sylvanite.Claim.Row.C (Sylvanite.SuiteId.row s))
                          (@Sylvanite.proofs (Sylvanite.Claim.Row.P (Sylvanite.SuiteId.row s))
                            (Sylvanite.Consts.hashes (Sylvanite.Claim.Row.C (Sylvanite.SuiteId.row s))) (Sylvanite.Claim.Row.F (Sylvanite.SuiteId.row s))
                            (Sylvanite.Claim.Row.field (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.finite (Sylvanite.SuiteId.row s))
                            (Sylvanite.Claim.Row.algebra (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.cl (Sylvanite.SuiteId.row s))
                            (Sylvanite.Claim.Row.key (Sylvanite.SuiteId.row s))) :=
                        Sylvanite.Claim.QRow.thin (Sylvanite.SuiteId.q s) pk;
                      let G :
                        Sylvanite.Final.Setting (Sylvanite.Claim.Row.C (Sylvanite.SuiteId.row s))
                          (@Sylvanite.proofs (Sylvanite.Claim.Row.P (Sylvanite.SuiteId.row s))
                            (Sylvanite.Consts.hashes (Sylvanite.Claim.Row.C (Sylvanite.SuiteId.row s))) (Sylvanite.Claim.Row.F (Sylvanite.SuiteId.row s))
                            (Sylvanite.Claim.Row.field (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.finite (Sylvanite.SuiteId.row s))
                            (Sylvanite.Claim.Row.algebra (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.cl (Sylvanite.SuiteId.row s))
                            (Sylvanite.Claim.Row.key (Sylvanite.SuiteId.row s))) :=
                        Sylvanite.Claim.QRow.T (Sylvanite.SuiteId.q s);
                      (Sylvanite.Final.Thin.Refuses U G π κ₁ κ₂ (Sylvanite.Final.QPrf.Maker.plain G) (Sylvanite.Claim.Row.qspec S) (Sylvanite.Claim.Row.plain S)
                          id Sylvanite.Final.Count.heard id
                          (fun (A : Sylvanite.Final.Model.Adv (Sylvanite.Final.Qrom M) Sylvanite.Final.Srv (Sylvanite.Final.Srv.Ans (Option Bool)) Bool) =>
                            Sylvanite.Final.Setting.restS G
                              (Sylvanite.Final.Model.upA (Sylvanite.Bridge.lower (Sylvanite.Final.Setting.β G)) Sylvanite.Final.askStr
                                (Sylvanite.Final.Model.seeing (Sylvanite.Final.Srv.relabel Sylvanite.Impl.Code.noAttempt) A)))
                          (Sylvanite.Final.Thin.simulator U G π Sylvanite.Impl.Code.noAttempt tags p κ₃) fun (n : Sylvanite.Final.Count) =>
                          Sylvanite.Final.qfailBound (Sylvanite.Claim.Row.blindBits S) (Sylvanite.Claim.Row.tagBits S) n
                            (Sylvanite.Final.Count.tags n (Sylvanite.Params.nMain (Sylvanite.Claim.Row.P S)))) ∧
                        ∀ [inst : Sylvanite.Leak.Dict] (cx : sylvanite_core.params_ctx.Ctx),
                          Sylvanite.Claim.Row.Loads S cx →
                            ∀ (m : Sylvanite.Impl.Code.Mode),
                              have c : ℕ := (2 : ℕ) ^ (20 : ℕ);
                              have E :
                                Sylvanite.Final.View →
                                  Sylvanite.Comp Sylvanite.Bytes (Sylvanite.Bridge.RB Sylvanite.Bytes Sylvanite.Block)
                                    (Sylvanite.Leak.Shown → Sylvanite.Impl.Code.Seen) :=
                                @Sylvanite.Impl.Code.completeIn inst cx (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.lo S) (Sylvanite.Claim.Row.hi S) c m;
                              Sylvanite.Final.Thin.Refuses U G π κ₁ κ₂ (Sylvanite.Claim.QRow.makerL (Sylvanite.SuiteId.q s))
                                (Sylvanite.Final.Scheme.addLeak E
                                  (@Sylvanite.Final.Data.specL (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.C S) (Sylvanite.Claim.Row.F S)
                                    (Sylvanite.Claim.Row.field S) (Sylvanite.Claim.Row.finite S) (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S)
                                    (Sylvanite.Claim.Row.key S) (Sylvanite.Claim.Row.D S)))
                                (Sylvanite.Claim.Row.qtraced S) (fun (x : Sylvanite.Final.Count) => Sylvanite.Final.Count.told x c)
                                (Sylvanite.Final.Count.heardAt c) (Sylvanite.Final.toldFirst E) (Sylvanite.Final.QPrfL.prfOn (Sylvanite.Claim.Row.shows S) G)
                                (fun (u a : ℕ) =>
                                  Sylvanite.Final.QSim.addLeak E (Sylvanite.Final.QPrfL.simulatorT (Sylvanite.Claim.Row.shows S) G U π tags p κ₃ u a))
                                (Sylvanite.Final.qfailShown (Sylvanite.Claim.Row.blindBits S) (Sylvanite.Claim.Row.tagBits S)
                                  (Sylvanite.Params.nMain (Sylvanite.Claim.Row.P S)))
```

## Sylvanite.Claim.omu

```
∀ (s : Sylvanite.SuiteId) (twice : Bool) (h : (O : List Sylvanite.Byte → Sylvanite.Block) → Sylvanite.Hashing O),
  have S : Sylvanite.Claim.Row := Sylvanite.SuiteId.row s;
  ∀ (A : Sylvanite.Final.Model.Adv Sylvanite.Final.Rom Sylvanite.Final.Srv (Sylvanite.Final.Srv.Ans (Option Bool)) Sylvanite.Final.Scheme.Forgery)
    (n : Sylvanite.Final.Count) (T : ℕ),
    Sylvanite.Final.AtServers A n →
      (0 : ℕ) < Sylvanite.Final.Count.key n →
        Sylvanite.Final.Count.value n = (0 : ℕ) →
          Sylvanite.Final.Count.session n = (0 : ℕ) →
            Sylvanite.Final.Count.close n = (0 : ℕ) →
              Sylvanite.Final.Count.work n ≤ T →
                Sylvanite.Final.Play.servers (Sylvanite.Claim.Row.game S twice h) (Sylvanite.Final.Scheme.omu (Sylvanite.Claim.Row.spec S) A) ≤
                    Sylvanite.Claim.Row.server S (Sylvanite.Final.Reductions.omu (Sylvanite.Claim.Row.forger S) (Sylvanite.Final.Count.key n) A)
                      (Sylvanite.Final.Count.key n) T ∧
                  Sylvanite.Claim.Row.Uses S (Sylvanite.Final.Reductions.omu (Sylvanite.Claim.Row.forger S) (Sylvanite.Final.Count.key n) A) T
                    (Sylvanite.Final.Count.eval n) (Sylvanite.Final.Count.check n)
```

## Sylvanite.Claim.prf

```
∀ (s : Sylvanite.SuiteId) (twice : Bool) (h : (O : List Sylvanite.Byte → Sylvanite.Block) → Sylvanite.Hashing O),
  have S : Sylvanite.Claim.Row := Sylvanite.SuiteId.row s;
  have Γ : Sylvanite.Final.Play Sylvanite.Final.Rom (Option Bool) := Sylvanite.Claim.Row.game S twice h;
  (∀ (A : Sylvanite.Final.Model.Adv Sylvanite.Final.Rom Sylvanite.Final.Srv (Sylvanite.Final.Srv.Ans (Option Bool)) Sylvanite.Final.Scheme.Forgery)
      (n : Sylvanite.Final.Count) (T : ℕ),
      Sylvanite.Final.AtServers A n →
        (0 : ℕ) < Sylvanite.Final.Count.key n →
          Sylvanite.Final.Count.work n + (6 : ℕ) * Sylvanite.Final.Count.hash n ≤ T →
            Sylvanite.Final.Play.servers Γ (Sylvanite.Final.Scheme.omu (Sylvanite.Claim.Row.spec S) A) ≤
                Sylvanite.Claim.Row.server S
                    (Sylvanite.Final.Reductions.prf (Sylvanite.Claim.Row.forger S) (Sylvanite.Final.Count.key n)
                      (Sylvanite.Final.Scheme.omu (Sylvanite.Claim.Row.spec S) A))
                    (Sylvanite.Final.Count.key n) T +
                  Sylvanite.Claim.Row.client S (Sylvanite.Final.Count.session n) T ∧
              Sylvanite.Claim.Row.Uses S
                (Sylvanite.Final.Reductions.prf (Sylvanite.Claim.Row.forger S) (Sylvanite.Final.Count.key n)
                  (Sylvanite.Final.Scheme.omu (Sylvanite.Claim.Row.spec S) A))
                T (Sylvanite.Final.Count.eval n) (Sylvanite.Final.Count.hash n)) ∧
    (∀ (A : Sylvanite.Final.Model.Adv Sylvanite.Final.Rom Sylvanite.Final.Srv (Sylvanite.Final.Srv.Ans (Option Bool)) Bool) (n : Sylvanite.Final.Count) (T : ℕ),
        Sylvanite.Final.AtServers A n →
          (0 : ℕ) < Sylvanite.Final.Count.key n →
            Sylvanite.Final.Count.work n + (6 : ℕ) * Sylvanite.Final.Count.hash n ≤ T →
              Sylvanite.Final.gap (Sylvanite.Final.Play.servers Γ A)
                    ((Sylvanite.Final.Scheme.ideal (Sylvanite.Claim.Row.spec S) (Sylvanite.Claim.Row.prfSim S) A : Bool → ENNReal) Bool.true) ≤
                  Sylvanite.Claim.Row.server S (Sylvanite.Final.Reductions.prf (Sylvanite.Claim.Row.forger S) (Sylvanite.Final.Count.key n) A)
                      (Sylvanite.Final.Count.key n) T +
                    Sylvanite.Claim.Row.client S (Sylvanite.Final.Count.session n) T ∧
                Sylvanite.Claim.Row.Uses S (Sylvanite.Final.Reductions.prf (Sylvanite.Claim.Row.forger S) (Sylvanite.Final.Count.key n) A) T
                  (Sylvanite.Final.Count.eval n) (Sylvanite.Final.Count.hash n)) ∧
      Sylvanite.Headline.Cheap (Sylvanite.Claim.Row.D S) ∧
        ∀ (g : ℕ) (p : ENNReal)
          (A : Sylvanite.Final.Model.Adv Sylvanite.Final.Rom Sylvanite.Final.Pw (Sylvanite.Final.Pw.Ans (Option Bool)) Sylvanite.Final.Bytes)
          (n : Sylvanite.Final.Count) (T : ℕ),
          Sylvanite.Final.Within A Sylvanite.Final.Pw.srvCalls Sylvanite.Final.Pw.cliCalls n →
            (0 : ℕ) < Sylvanite.Final.Count.key n →
              Sylvanite.Final.Count.work n + (6 : ℕ) * Sylvanite.Final.Count.hash n ≤ T →
                Sylvanite.Final.Play.pw Γ g p A ≤
                    p +
                          Sylvanite.Claim.Row.server S (Sylvanite.Final.Reductions.pw (Sylvanite.Claim.Row.forger S) (Sylvanite.Final.Count.key n) g p A)
                            (Sylvanite.Final.Count.key n) T +
                        Sylvanite.Claim.Row.client S (Sylvanite.Final.Count.session n) T +
                      Sylvanite.Claim.Row.client S (Sylvanite.Final.Count.start n) T ∧
                  Sylvanite.Claim.Row.Uses S (Sylvanite.Final.Reductions.pw (Sylvanite.Claim.Row.forger S) (Sylvanite.Final.Count.key n) g p A) T
                    (Sylvanite.Final.Count.eval n) (Sylvanite.Final.Count.hash n)
```

## Sylvanite.Claim.priv

```
∀ (s : Sylvanite.SuiteId) (twice : Bool) (h : (O : List Sylvanite.Byte → Sylvanite.Block) → Sylvanite.Hashing O),
  have S : Sylvanite.Claim.Row := Sylvanite.SuiteId.row s;
  have Γ : Sylvanite.Final.Play Sylvanite.Final.Rom (Option Bool) := Sylvanite.Claim.Row.game S twice h;
  (∀ (H : (q : Sylvanite.Final.Bytes) → Sylvanite.Bridge.RB Sylvanite.Final.Bytes Sylvanite.Block q),
      Sylvanite.Final.Scheme.Consistent (Sylvanite.Claim.Row.spec S) H ∧
        Sylvanite.Final.Scheme.Verifies (Sylvanite.Claim.Row.spec S) H ∧
          Sylvanite.Final.Scheme.ClientSim.Names (Sylvanite.Claim.Row.sim S) H ∧
            Sylvanite.Final.Scheme.ClientSim.NamesShort (Sylvanite.Claim.Row.sim S) H ∧ Sylvanite.Final.Scheme.LoadsAlike (Sylvanite.Claim.Row.spec S) H) ∧
    (∀ (lim : ℕ∞)
        (A : Sylvanite.Final.Model.Adv Sylvanite.Final.Rom (Sylvanite.Final.Cli (List Sylvanite.Final.Bytes)) (Sylvanite.Final.Cli.Ans (Option Bool)) Bool)
        (n : Sylvanite.Final.Count) (T : ℕ),
        Sylvanite.Final.AtClients A n →
          Sylvanite.Final.Count.work n ≤ T →
            Sylvanite.Final.gap (Sylvanite.Final.Play.clients Γ lim A)
                ((Sylvanite.Final.Scheme.withClients (Sylvanite.Final.Scheme.simulated (Sylvanite.Claim.Row.spec S) (Sylvanite.Claim.Row.sim S) Bool.false) lim
                      A :
                    Bool → ENNReal)
                  Bool.true) ≤
              Sylvanite.Claim.Row.client S (Sylvanite.Final.Count.start n) T) ∧
      (∀ (A : Sylvanite.Final.Model.Adv Sylvanite.Final.Rom (Sylvanite.Final.Cli Sylvanite.Final.Scheme.Sides) (Sylvanite.Final.Cli.Ans (Option Bool)) Bool)
          (n : Sylvanite.Final.Count) (T : ℕ),
          Sylvanite.Final.AtClients A n →
            Sylvanite.Final.Count.work n ≤ T →
              Sylvanite.Final.gap
                  (Sylvanite.Final.Play.clients Γ ⊤ (Prod.fst <$> Sylvanite.Final.Model.wrap (Sylvanite.Final.Scheme.leftRight Bool.false) A []))
                  (Sylvanite.Final.Play.clients Γ ⊤ (Prod.fst <$> Sylvanite.Final.Model.wrap (Sylvanite.Final.Scheme.leftRight Bool.true) A [])) ≤
                (2 : ENNReal) * Sylvanite.Claim.Row.client S (Sylvanite.Final.Count.start n) T) ∧
        (∀ (A : Sylvanite.Final.Model.Adv Sylvanite.Final.Rom Sylvanite.Final.Scheme.Pop1 (Sylvanite.Final.Scheme.Pop1.Ans (Option Bool)) Bool)
            (n : Sylvanite.Final.Count) (T : ℕ),
            Sylvanite.Final.Within A Sylvanite.Final.Pop1.calls (fun (x : Sylvanite.Final.Scheme.Pop1) => []) n →
              Sylvanite.Final.Count.work n ≤ T →
                Sylvanite.Final.gap (Sylvanite.Final.Play.servers Γ (Prod.fst <$> Sylvanite.Final.Model.wrap (Sylvanite.Final.Scheme.trans Bool.false) A ()))
                    (Sylvanite.Final.Play.servers Γ (Prod.fst <$> Sylvanite.Final.Model.wrap (Sylvanite.Final.Scheme.trans Bool.true) A ())) ≤
                  (2 : ENNReal) * Sylvanite.Claim.Row.client S (Sylvanite.Final.Count.session n) T) ∧
          (∀ (A : Sylvanite.Final.Model.Adv Sylvanite.Final.Rom (Sylvanite.Final.Cli (List Sylvanite.Final.Bytes)) (Sylvanite.Final.Cli.Ans (Option Bool)) Unit)
              (n : Sylvanite.Final.Count) (T : ℕ),
              Sylvanite.Final.AtClients A n → Sylvanite.Final.Count.work n ≤ T → Sylvanite.Final.Play.key Γ A ≤ Sylvanite.Claim.Row.client S (0 : ℕ) T) ∧
            ∀ [inst : Sylvanite.Leak.Dict] (cx : sylvanite_core.params_ctx.Ctx),
              Sylvanite.Claim.Row.Loads S cx →
                @Sylvanite.Impl.Code.CrowdT (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.C S) (Sylvanite.Claim.Row.F S) (Sylvanite.Claim.Row.field S)
                  (Sylvanite.Claim.Row.finite S) (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S) (Sylvanite.Claim.Row.key S)
                  (Sylvanite.Claim.Row.D S) cx (Sylvanite.Claim.Row.lo S) (Sylvanite.Claim.Row.hi S) ((2 : ℕ) ^ (20 : ℕ)) (Sylvanite.Claim.Row.traced S) False
                  inst
```

## Sylvanite.Claim.ver

```
∀ (s : Sylvanite.SuiteId),
  Sylvanite.Claim.Row.verifiable (Sylvanite.SuiteId.row s) = Bool.true →
    ∀ (twice : Bool) (h : (O : List Sylvanite.Byte → Sylvanite.Block) → Sylvanite.Hashing O) (R : ℕ),
      have S : Sylvanite.Claim.Row := Sylvanite.SuiteId.row s;
      have Γ : Sylvanite.Final.Play Sylvanite.Final.Rom (Option Bool) := Sylvanite.Claim.Row.game S twice h;
      (∀ (A : Sylvanite.Final.Model.Adv Sylvanite.Final.Rom (Sylvanite.Final.Cli (List Sylvanite.Final.Bytes)) (Sylvanite.Final.Cli.Ans (Option Bool)) Unit)
          (n : Sylvanite.Final.Count) (T : ℕ),
          Sylvanite.Final.AtClients A n →
            Sylvanite.Final.Count.work n + (2 : ℕ) ^ (14 : ℕ) * Sylvanite.Final.Count.finish n + R ≤ T →
              Sylvanite.Final.Play.verif Γ (↑R : ℕ∞) A ≤
                (↑R : ENNReal) / (2 : ENNReal) ^ Sylvanite.Claim.Row.e S + Sylvanite.Claim.Row.client S (Sylvanite.Final.Count.start n) T) ∧
        (∀ (A : Sylvanite.Final.Model.Adv Sylvanite.Final.Rom (Sylvanite.Final.Cli (List Sylvanite.Final.Bytes)) (Sylvanite.Final.Cli.Ans (Option Bool)) Unit)
            (n : Sylvanite.Final.Count) (T : ℕ),
            Sylvanite.Final.AtClients A n →
              Sylvanite.Final.Count.work n + (2 : ℕ) ^ (14 : ℕ) * Sylvanite.Final.Count.finish n + R ≤ T →
                Sylvanite.Final.Play.uniq Γ (↑R : ℕ∞) A ≤
                  (↑R : ENNReal) / (2 : ENNReal) ^ Sylvanite.Claim.Row.e S + Sylvanite.Claim.Row.client S (Sylvanite.Final.Count.start n) T) ∧
          (∀ (A : Sylvanite.Final.Model.Adv Sylvanite.Final.Rom (Sylvanite.Final.Cli (List Sylvanite.Final.Bytes)) (Sylvanite.Final.Cli.Ans (Option Bool)) Bool)
              (n : Sylvanite.Final.Count) (T : ℕ),
              Sylvanite.Final.AtClients A n →
                Sylvanite.Final.Count.work n + R ≤ T →
                  Sylvanite.Final.gap (Sylvanite.Final.Play.clients Γ (↑R : ℕ∞) A)
                      ((Sylvanite.Final.Scheme.withClients (Sylvanite.Final.Scheme.simulated (Sylvanite.Claim.Row.spec S) (Sylvanite.Claim.Row.sim S) Bool.true)
                            (↑R : ℕ∞) A :
                          Bool → ENNReal)
                        Bool.true) ≤
                    (↑R : ENNReal) / (2 : ENNReal) ^ Sylvanite.Claim.Row.e S + Sylvanite.Claim.Row.client S (Sylvanite.Final.Count.start n) T) ∧
            (∀ (A : Sylvanite.Final.Model.Adv Sylvanite.Final.Rom Sylvanite.Final.Scheme.Pop2 (Sylvanite.Final.Scheme.Pop2.Ans (Option Bool)) Bool)
                (n : Sylvanite.Final.Count) (T : ℕ),
                Sylvanite.Final.Within A (fun (x : Sylvanite.Final.Scheme.Pop2) => []) Sylvanite.Final.Pop2.calls n →
                  Sylvanite.Final.Count.work n + R ≤ T →
                    Sylvanite.Final.gap
                        (Sylvanite.Final.Play.clients Γ (↑R : ℕ∞)
                          (Prod.fst <$> Sylvanite.Final.Model.wrap (Sylvanite.Final.Scheme.pairs Bool.false) A ([], fun (x : ℕ) => Option.none)))
                        (Sylvanite.Final.Play.clients Γ (↑R : ℕ∞)
                          (Prod.fst <$> Sylvanite.Final.Model.wrap (Sylvanite.Final.Scheme.pairs Bool.true) A ([], fun (x : ℕ) => Option.none))) ≤
                      (↑R : ENNReal) / (2 : ENNReal) ^ Sylvanite.Claim.Row.e S +
                        (2 : ENNReal) * Sylvanite.Claim.Row.client S (Sylvanite.Final.Count.start n) T) ∧
              (∀ (m b b' : ℕ) (A : Sylvanite.Final.Model.Adv Sylvanite.Final.Rom Sylvanite.Final.Batch (Sylvanite.Final.Batch.Ans (Option Bool)) Bool)
                  (n : Sylvanite.Final.Count) (T : ℕ),
                  b < m →
                    b' < m →
                      Sylvanite.Final.Within A (fun (x : Sylvanite.Final.Batch) => []) Sylvanite.Final.Batch.calls n →
                        Sylvanite.Final.Count.work n + R ≤ T →
                          Sylvanite.Final.gap
                              (Sylvanite.Final.Play.clients Γ (↑R : ℕ∞) (Prod.fst <$> Sylvanite.Final.Model.wrap (Sylvanite.Final.Scheme.batch m b) A { }))
                              (Sylvanite.Final.Play.clients Γ (↑R : ℕ∞) (Prod.fst <$> Sylvanite.Final.Model.wrap (Sylvanite.Final.Scheme.batch m b') A { })) ≤
                            (↑R : ENNReal) / (2 : ENNReal) ^ Sylvanite.Claim.Row.e S +
                              (2 : ENNReal) * Sylvanite.Claim.Row.client S (Sylvanite.Final.Count.start n) T) ∧
                (∀ (m : ℕ) (D : Sylvanite.Final.Head → PMF Sylvanite.Bytes) (len : Sylvanite.Final.Head → ℕ)
                    (A : Sylvanite.Final.Model.Adv Sylvanite.Final.Rom Sylvanite.Final.Unlink (Sylvanite.Final.Unlink.Ans (Option Bool)) ℕ)
                    (n : Sylvanite.Final.Count) (T : ℕ),
                    (∀ (x : Sylvanite.Final.Head), ∀ y ∈ PMF.support (D x), List.length y = len x) →
                      Sylvanite.Final.Within A (fun (x : Sylvanite.Final.Unlink) => []) Sylvanite.Final.Unlink.calls n →
                        have wins : ENNReal :=
                          Sylvanite.Final.Play.clients Γ (↑R : ℕ∞)
                            ((fun (o : ℕ × Sylvanite.Final.Issued) =>
                                Decidable.decide (Sylvanite.Final.Issued.hidden (Prod.snd o) = Option.some (Prod.fst o))) <$>
                              Sylvanite.Final.Model.wrap (Sylvanite.Final.Scheme.unlink D (Sylvanite.Params.nMain (Sylvanite.Claim.Row.P S)) m) A { });
                        (Sylvanite.Final.Count.work n + R ≤ T →
                            wins ≤
                              (↑m : ENNReal)⁻¹ +
                                ((↑R : ENNReal) / (2 : ENNReal) ^ Sylvanite.Claim.Row.e S + Sylvanite.Claim.Row.client S (Sylvanite.Final.Count.start n) T)) ∧
                          (Sylvanite.Final.Count.work n ≤ T →
                            wins ≤
                              ((1 : ENNReal) +
                                    (↑(Sylvanite.Params.nMain (Sylvanite.Claim.Row.P S)) : ENNReal) *
                                      ((↑R : ENNReal) * ((257 / 256 : ENNReal) / (2 : ENNReal) ^ Sylvanite.Claim.Row.e S))) /
                                  (↑m : ENNReal) +
                                Sylvanite.Claim.Row.client S (Sylvanite.Final.Count.start n) T)) ∧
                  ∀ [inst : Sylvanite.Leak.Dict] (cx : sylvanite_core.params_ctx.Ctx),
                    Sylvanite.Claim.Row.Loads S cx →
                      @Sylvanite.Impl.Code.CrowdT (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.C S) (Sylvanite.Claim.Row.F S) (Sylvanite.Claim.Row.field S)
                          (Sylvanite.Claim.Row.finite S) (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S) (Sylvanite.Claim.Row.key S)
                          (Sylvanite.Claim.Row.D S) cx (Sylvanite.Claim.Row.lo S) (Sylvanite.Claim.Row.hi S) ((2 : ℕ) ^ (20 : ℕ)) (Sylvanite.Claim.Row.traced S)
                          (Sylvanite.Claim.Row.verifiable S = Bool.true) inst ∧
                        @Sylvanite.Impl.Code.CrowdUnlinkT (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.C S) (Sylvanite.Claim.Row.F S)
                          (Sylvanite.Claim.Row.field S) (Sylvanite.Claim.Row.finite S) (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S)
                          (Sylvanite.Claim.Row.key S) (Sylvanite.Claim.Row.D S) cx (Sylvanite.Claim.Row.lo S) (Sylvanite.Claim.Row.hi S) ((2 : ℕ) ^ (20 : ℕ))
                          (Sylvanite.Claim.Row.traced S) inst
```

## Sylvanite.Claim.qomu

```
∀ {K₁ K₂ : Type} [inst : LinearOrder K₁] [inst_1 : LinearOrder K₂] (s : Sylvanite.SuiteId) (twice : Bool)
  (h : (O : List Sylvanite.Byte → Sylvanite.Block) → Sylvanite.Hashing O) (M : Sylvanite.Quantum.Reg Sylvanite.Bytes)
  (pk :
    @Sylvanite.Nizk.ClientCfg.Picks (Sylvanite.Claim.Row.P (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.F (Sylvanite.SuiteId.row s))
      (Sylvanite.Claim.Row.field (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.algebra (Sylvanite.SuiteId.row s))
      (Sylvanite.Claim.Row.cl (Sylvanite.SuiteId.row s)))
  (π :
    Sylvanite.ProofSys.Proof
      (Sylvanite.Suite.pk
        (Sylvanite.Consts.suite (Sylvanite.Claim.Row.C (Sylvanite.SuiteId.row s))
          (@Sylvanite.proofs (Sylvanite.Claim.Row.P (Sylvanite.SuiteId.row s)) (Sylvanite.Consts.hashes (Sylvanite.Claim.Row.C (Sylvanite.SuiteId.row s)))
            (Sylvanite.Claim.Row.F (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.field (Sylvanite.SuiteId.row s))
            (Sylvanite.Claim.Row.finite (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.algebra (Sylvanite.SuiteId.row s))
            (Sylvanite.Claim.Row.cl (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.key (Sylvanite.SuiteId.row s))))))
  (κ₁ :
    ↥(@Sylvanite.Quantum.Carve.dom Sylvanite.Final.Bytes
          (Sylvanite.ProofSys.Thin.T (Sylvanite.Final.Thin.E (Sylvanite.Claim.QRow.thin (Sylvanite.SuiteId.q s) pk)))
          (Sylvanite.ProofSys.Thin.D (Sylvanite.Final.Thin.E (Sylvanite.Claim.QRow.thin (Sylvanite.SuiteId.q s) pk)))
          (Sylvanite.Bridge.RB Sylvanite.Final.Bytes Sylvanite.Block)
          (Sylvanite.ProofSys.Thin.decT (Sylvanite.Final.Thin.E (Sylvanite.Claim.QRow.thin (Sylvanite.SuiteId.q s) pk)))
          (Sylvanite.Seeding.carve (Sylvanite.Final.Thin.β (Sylvanite.Claim.QRow.thin (Sylvanite.SuiteId.q s) pk))
            (Sylvanite.Final.Thin.E (Sylvanite.Claim.QRow.thin (Sylvanite.SuiteId.q s) pk)))
          M) ↪
      K₁)
  (κ₂ : ↥(Sylvanite.Quantum.Reg.D M) ↪ K₂),
  let S : Sylvanite.Claim.Row := Sylvanite.SuiteId.row s;
  have k : Sylvanite.Final.Numbers := Sylvanite.Claim.Row.plain S;
  have Γ : Sylvanite.Final.Play (Sylvanite.Final.Qrom M) (Option Bool) := Sylvanite.Claim.Row.qgame S twice h M;
  let U :
    Sylvanite.Final.Thin (Sylvanite.Claim.Row.C (Sylvanite.SuiteId.row s))
      (@Sylvanite.proofs (Sylvanite.Claim.Row.P (Sylvanite.SuiteId.row s)) (Sylvanite.Consts.hashes (Sylvanite.Claim.Row.C (Sylvanite.SuiteId.row s)))
        (Sylvanite.Claim.Row.F (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.field (Sylvanite.SuiteId.row s))
        (Sylvanite.Claim.Row.finite (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.algebra (Sylvanite.SuiteId.row s))
        (Sylvanite.Claim.Row.cl (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.key (Sylvanite.SuiteId.row s))) :=
    Sylvanite.Claim.QRow.thin (Sylvanite.SuiteId.q s) pk;
  (∀ (A : Sylvanite.Final.Model.Adv (Sylvanite.Final.Qrom M) Sylvanite.Final.Srv (Sylvanite.Final.Srv.Ans (Option Bool)) Sylvanite.Final.Scheme.Forgery)
      (n : Sylvanite.Final.Count) (T : ℕ),
      Sylvanite.Final.AtServers A n →
        (0 : ℕ) < Sylvanite.Final.Count.key n →
          Sylvanite.Final.Count.value n = (0 : ℕ) →
            Sylvanite.Final.Count.session n = (0 : ℕ) →
              Sylvanite.Final.Count.close n = (0 : ℕ) →
                Sylvanite.Final.Count.hash n + (2 : ℕ) ^ (43 : ℕ) * (Sylvanite.Final.Count.key n + Sylvanite.Final.Count.upkeep n) +
                          (2 : ℕ) ^ (11 : ℕ) * Sylvanite.Final.Count.eval n +
                        (2 : ℕ) ^ (3 : ℕ) * Sylvanite.Final.Count.check n +
                      (2 : ℕ) ^ (10 : ℕ) ≤
                    T →
                  have B :
                    Sylvanite.Final.TypedForger
                      (Sylvanite.Final.Model.via (Sylvanite.Final.Qrom M) (Sylvanite.Bridge.lower (Sylvanite.Final.Data.β (Sylvanite.Claim.Row.D S)))) :=
                    Sylvanite.Final.Data.forger (Sylvanite.Claim.Row.D S) Sylvanite.Impl.Code.noAttempt (Sylvanite.Final.Count.key n) A;
                  Sylvanite.Final.Play.servers Γ (Sylvanite.Final.Scheme.omu (Sylvanite.Claim.Row.qspec S) A) ≤
                      Sylvanite.Final.Numbers.qserver k (Sylvanite.Claim.QRow.g (Sylvanite.SuiteId.q s))
                        (Sylvanite.Cost.hardSum (Sylvanite.Claim.Row.P S)
                          (@Sylvanite.Final.Thin.play (Sylvanite.Claim.Row.P (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.C (Sylvanite.SuiteId.row s))
                            (@Sylvanite.proofs (Sylvanite.Claim.Row.P (Sylvanite.SuiteId.row s))
                              (Sylvanite.Consts.hashes (Sylvanite.Claim.Row.C (Sylvanite.SuiteId.row s))) (Sylvanite.Claim.Row.F (Sylvanite.SuiteId.row s))
                              (Sylvanite.Claim.Row.field (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.finite (Sylvanite.SuiteId.row s))
                              (Sylvanite.Claim.Row.algebra (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.cl (Sylvanite.SuiteId.row s))
                              (Sylvanite.Claim.Row.key (Sylvanite.SuiteId.row s)))
                            U M K₁ K₂ inst inst_1 κ₁ κ₂ T B))
                        (Sylvanite.Final.Count.key n) (Sylvanite.Final.Count.eval n) (Sylvanite.Final.Count.sharp n) T ∧
                    Sylvanite.Final.Thin.Uses U B ((2 : ℕ) ^ (42 : ℕ)) T ((2 : ℕ) ^ (32 : ℕ) * T) (Sylvanite.Final.Count.eval n)
                        (((2 : ℕ) * Sylvanite.Params.nMain (Sylvanite.Claim.Row.P S) + Sylvanite.Params.nChk (Sylvanite.Claim.Row.P S)) *
                              Sylvanite.Final.Count.eval n +
                            Sylvanite.Final.Count.check n +
                          (1 : ℕ)) ∧
                      Sylvanite.Final.Thin.Plain U B A) ∧
    ∀ (A : Sylvanite.Final.Model.Adv (Sylvanite.Final.Qrom M) Sylvanite.Final.Srv (Sylvanite.Final.Srv.Ans (Option Bool)) Sylvanite.Final.Scheme.Forgery)
      (n : Sylvanite.Final.Count) (u T : ℕ),
      Sylvanite.Final.AtServers A n →
        Sylvanite.Final.Count.key n = u + (1 : ℕ) →
          Sylvanite.Final.Count.work n + (2 : ℕ) ^ (11 : ℕ) * Sylvanite.Final.Count.session n ≤ T →
            have B : Sylvanite.Final.Thin.Body U M :=
              Sylvanite.Final.Thin.seekOmu U (Sylvanite.Claim.QRow.T (Sylvanite.SuiteId.q s)) π Sylvanite.Impl.Code.noAttempt u A;
            Sylvanite.Final.Play.servers Γ (Sylvanite.Final.Scheme.omu (Sylvanite.Claim.Row.qspec S) A) ≤
                Sylvanite.Final.Numbers.qfind k
                      (@Sylvanite.Final.Thin.assumed (Sylvanite.Claim.Row.P (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.C (Sylvanite.SuiteId.row s))
                        (@Sylvanite.proofs (Sylvanite.Claim.Row.P (Sylvanite.SuiteId.row s))
                          (Sylvanite.Consts.hashes (Sylvanite.Claim.Row.C (Sylvanite.SuiteId.row s))) (Sylvanite.Claim.Row.F (Sylvanite.SuiteId.row s))
                          (Sylvanite.Claim.Row.field (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.finite (Sylvanite.SuiteId.row s))
                          (Sylvanite.Claim.Row.algebra (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.cl (Sylvanite.SuiteId.row s))
                          (Sylvanite.Claim.Row.key (Sylvanite.SuiteId.row s)))
                        U M K₁ K₂ inst inst_1 κ₁ κ₂ (Sylvanite.Final.Count.hash n) B)
                      (((↑(Sylvanite.Final.Count.check n) : ENNReal) + (1 : ENNReal)) / (2 : ENNReal) ^ (448 : ℕ)) (Sylvanite.Final.Count.key n)
                      (Sylvanite.Final.Count.few n) (Sylvanite.Final.Count.heard n) T +
                    (↑(Sylvanite.Final.Count.key n) : ENNReal) *
                      (Sylvanite.Final.Numbers.qseen k n T + Sylvanite.Final.derived (Sylvanite.Final.Count.key n) T) +
                  Sylvanite.Final.derived (Sylvanite.Final.Count.key n) T ∧
              Sylvanite.Final.Thin.Frugal U B A T (Sylvanite.Final.Count.ops n) (Sylvanite.Final.Count.eval n)
                (Sylvanite.Final.Count.symbols n (Sylvanite.Claim.Row.Z S) +
                  (Sylvanite.Final.Count.eval n * Sylvanite.Params.nMain (Sylvanite.Claim.Row.P S) + (1 : ℕ)))
```

## Sylvanite.Claim.qprf

```
∀ {K₁ K₂ K₃ : Type} [inst : LinearOrder K₁] [inst_1 : LinearOrder K₂] [inst_2 : LinearOrder K₃] (s : Sylvanite.SuiteId),
  ∃ (tags : Sylvanite.Final.QPrf.TS.Tags (Sylvanite.Claim.QRow.T (Sylvanite.SuiteId.q s))),
    ∀ (twice : Bool) (h : (O : List Sylvanite.Byte → Sylvanite.Block) → Sylvanite.Hashing O) (M : Sylvanite.Quantum.Reg Sylvanite.Bytes)
      (pk :
        @Sylvanite.Nizk.ClientCfg.Picks (Sylvanite.Claim.Row.P (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.F (Sylvanite.SuiteId.row s))
          (Sylvanite.Claim.Row.field (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.algebra (Sylvanite.SuiteId.row s))
          (Sylvanite.Claim.Row.cl (Sylvanite.SuiteId.row s)))
      (π :
        Sylvanite.ProofSys.Proof
          (Sylvanite.Suite.pk
            (Sylvanite.Consts.suite (Sylvanite.Claim.Row.C (Sylvanite.SuiteId.row s))
              (@Sylvanite.proofs (Sylvanite.Claim.Row.P (Sylvanite.SuiteId.row s)) (Sylvanite.Consts.hashes (Sylvanite.Claim.Row.C (Sylvanite.SuiteId.row s)))
                (Sylvanite.Claim.Row.F (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.field (Sylvanite.SuiteId.row s))
                (Sylvanite.Claim.Row.finite (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.algebra (Sylvanite.SuiteId.row s))
                (Sylvanite.Claim.Row.cl (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.key (Sylvanite.SuiteId.row s)))))),
      have S : Sylvanite.Claim.Row := Sylvanite.SuiteId.row s;
      have k : Sylvanite.Final.Numbers := Sylvanite.Claim.Row.plain S;
      have Γ : Sylvanite.Final.Play (Sylvanite.Final.Qrom M) (Option Bool) := Sylvanite.Claim.Row.qgame S twice h M;
      let U :
        Sylvanite.Final.Thin (Sylvanite.Claim.Row.C (Sylvanite.SuiteId.row s))
          (@Sylvanite.proofs (Sylvanite.Claim.Row.P (Sylvanite.SuiteId.row s)) (Sylvanite.Consts.hashes (Sylvanite.Claim.Row.C (Sylvanite.SuiteId.row s)))
            (Sylvanite.Claim.Row.F (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.field (Sylvanite.SuiteId.row s))
            (Sylvanite.Claim.Row.finite (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.algebra (Sylvanite.SuiteId.row s))
            (Sylvanite.Claim.Row.cl (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.key (Sylvanite.SuiteId.row s))) :=
        Sylvanite.Claim.QRow.thin (Sylvanite.SuiteId.q s) pk;
      let G :
        Sylvanite.Final.Setting (Sylvanite.Claim.Row.C (Sylvanite.SuiteId.row s))
          (@Sylvanite.proofs (Sylvanite.Claim.Row.P (Sylvanite.SuiteId.row s)) (Sylvanite.Consts.hashes (Sylvanite.Claim.Row.C (Sylvanite.SuiteId.row s)))
            (Sylvanite.Claim.Row.F (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.field (Sylvanite.SuiteId.row s))
            (Sylvanite.Claim.Row.finite (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.algebra (Sylvanite.SuiteId.row s))
            (Sylvanite.Claim.Row.cl (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.key (Sylvanite.SuiteId.row s))) :=
        Sylvanite.Claim.QRow.T (Sylvanite.SuiteId.q s);
      (∀
          (pick :
            (u : ℕ) →
              Sylvanite.Nizk.Pick
                (Sylvanite.Suite.QPrf.Tri
                  (Sylvanite.Consts.suite (Sylvanite.Claim.Row.C (Sylvanite.SuiteId.row s))
                    (@Sylvanite.proofs (Sylvanite.Claim.Row.P (Sylvanite.SuiteId.row s))
                      (Sylvanite.Consts.hashes (Sylvanite.Claim.Row.C (Sylvanite.SuiteId.row s))) (Sylvanite.Claim.Row.F (Sylvanite.SuiteId.row s))
                      (Sylvanite.Claim.Row.field (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.finite (Sylvanite.SuiteId.row s))
                      (Sylvanite.Claim.Row.algebra (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.cl (Sylvanite.SuiteId.row s))
                      (Sylvanite.Claim.Row.key (Sylvanite.SuiteId.row s))))
                  u))
          (κ₁ : (u : ℕ) → ↥(Sylvanite.Quantum.Reg.D (Sylvanite.Final.QPrf.regE G (Sylvanite.Final.Thin.E U) (u + (1 : ℕ)) M)) ↪ K₁)
          (κ₂ :
            (u : ℕ) →
              ↥(Sylvanite.Final.QPrf.domO (Sylvanite.Claim.Row.C (Sylvanite.SuiteId.row s))
                    (@Sylvanite.proofs (Sylvanite.Claim.Row.P (Sylvanite.SuiteId.row s))
                      (Sylvanite.Consts.hashes (Sylvanite.Claim.Row.C (Sylvanite.SuiteId.row s))) (Sylvanite.Claim.Row.F (Sylvanite.SuiteId.row s))
                      (Sylvanite.Claim.Row.field (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.finite (Sylvanite.SuiteId.row s))
                      (Sylvanite.Claim.Row.algebra (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.cl (Sylvanite.SuiteId.row s))
                      (Sylvanite.Claim.Row.key (Sylvanite.SuiteId.row s)))
                    (u + (1 : ℕ)) M) ↪
                K₂)
          (κ₃ :
            (u : ℕ) → ↥(Sylvanite.Quantum.Reg.D (Sylvanite.Quantum.Reg.on M (Sylvanite.Final.QPrf.TS.inD G (u + (1 : ℕ)) (Sylvanite.Final.Thin.E U) M))) ↪ K₃),
          have Y :
            ℕ →
              ℕ →
                Sylvanite.Final.QSim (Sylvanite.Bridge.RB Sylvanite.Final.Bytes Sylvanite.Block) (Sylvanite.Bridge.RB Sylvanite.Final.Bytes Sylvanite.Block) M
                  (Option Bool) :=
            @Sylvanite.Final.Thin.simulator (Sylvanite.Claim.Row.P (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.C (Sylvanite.SuiteId.row s))
              (@Sylvanite.proofs (Sylvanite.Claim.Row.P (Sylvanite.SuiteId.row s)) (Sylvanite.Consts.hashes (Sylvanite.Claim.Row.C (Sylvanite.SuiteId.row s)))
                (Sylvanite.Claim.Row.F (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.field (Sylvanite.SuiteId.row s))
                (Sylvanite.Claim.Row.finite (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.algebra (Sylvanite.SuiteId.row s))
                (Sylvanite.Claim.Row.cl (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.key (Sylvanite.SuiteId.row s)))
              U G π M (Option Bool) Sylvanite.Impl.Code.noAttempt tags pick K₃ inst_2 κ₃;
          have dist : ℕ → Sylvanite.Final.QPrf.RestS G M Bool → ℕ+ → ℕ+ → ℕ → ℕ → ℕ → ENNReal :=
            @Sylvanite.Final.Thin.dist (Sylvanite.Claim.Row.P (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.C (Sylvanite.SuiteId.row s))
              (@Sylvanite.proofs (Sylvanite.Claim.Row.P (Sylvanite.SuiteId.row s)) (Sylvanite.Consts.hashes (Sylvanite.Claim.Row.C (Sylvanite.SuiteId.row s)))
                (Sylvanite.Claim.Row.F (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.field (Sylvanite.SuiteId.row s))
                (Sylvanite.Claim.Row.finite (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.algebra (Sylvanite.SuiteId.row s))
                (Sylvanite.Claim.Row.cl (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.key (Sylvanite.SuiteId.row s)))
              U G π M Bool K₁ K₂ inst inst_1 κ₁ κ₂ (Sylvanite.Final.QPrf.Maker.plain G) k;
          ((∀ (u V : ℕ), Sylvanite.Final.QSim.Cheap (Y u V) (u + (1 : ℕ))) ∧
              ∀ (A : Sylvanite.Final.Model.Adv (Sylvanite.Final.Qrom M) Sylvanite.Final.Srv (Sylvanite.Final.Srv.Ans (Option Bool)) Bool)
                (n : Sylvanite.Final.Count) (q u : ℕ) (e a : ℕ+) (V : ℕ),
                Sylvanite.Final.AtServers A n →
                  Sylvanite.Final.Aims A q →
                    Sylvanite.Final.Count.key n = u + (1 : ℕ) →
                      Sylvanite.Final.Count.eval n ≤ (↑e : ℕ) →
                        Sylvanite.Final.Count.aim n q ≤ (↑a : ℕ) →
                          Sylvanite.Final.Count.work n + (2 : ℕ) ^ (11 : ℕ) * Sylvanite.Final.Count.session n ≤ V →
                            have B : Sylvanite.Final.QPrf.RestS G M Bool :=
                              Sylvanite.Final.Setting.restS G
                                (Sylvanite.Final.Model.upA (Sylvanite.Bridge.lower (Sylvanite.Final.Setting.β G)) Sylvanite.Final.askStr
                                  (Sylvanite.Final.Model.seeing (Sylvanite.Final.Srv.relabel Sylvanite.Impl.Code.noAttempt) A));
                            have d : ENNReal :=
                              dist u B e a (Sylvanite.Final.Count.few n) (Sylvanite.Final.Count.heard n) V +
                                Sylvanite.Quantum.rt (↑(Sylvanite.Final.Count.key n) : ENNReal) / (2 : ENNReal) ^ (115 : ℕ);
                            Sylvanite.Final.Play.servers Γ A ≤
                                (Sylvanite.Quantum.rt
                                        ((Sylvanite.Final.Scheme.ideal (Sylvanite.Claim.Row.qspec S) (Sylvanite.Final.QSim.simulator (Y u (↑a : ℕ))) A :
                                            Bool → ENNReal)
                                          Bool.true) +
                                      d) ^
                                    (2 : ℕ) +
                                  Sylvanite.Final.Numbers.qseen k n V ∧
                              Sylvanite.Final.gap (Sylvanite.Final.Play.servers Γ A)
                                    ((Sylvanite.Final.Scheme.ideal (Sylvanite.Claim.Row.qspec S) (Sylvanite.Final.QSim.simulator (Y u (↑a : ℕ))) A :
                                        Bool → ENNReal)
                                      Bool.true) ≤
                                  (2 : ENNReal) * d + Sylvanite.Final.Numbers.qseen k n V ∧
                                Sylvanite.Final.Thin.FrugalM U G π (Sylvanite.Final.QPrf.Maker.plain G) u B A V (Sylvanite.Final.Count.ops n)
                                  (Sylvanite.Final.Count.eval n)) ∧
            ∀ (g : ℕ) (p : ENNReal)
              (A : Sylvanite.Final.Model.Adv (Sylvanite.Final.Qrom M) Sylvanite.Final.Pw (Sylvanite.Final.Pw.Ans (Option Bool)) Sylvanite.Final.Bytes)
              (n : Sylvanite.Final.Count) (q u : ℕ) (e a : ℕ+) (V : ℕ),
              Sylvanite.Final.Within A Sylvanite.Final.Pw.srvCalls Sylvanite.Final.Pw.cliCalls n →
                Sylvanite.Final.Aims A q →
                  Sylvanite.Final.Count.key n = u + (1 : ℕ) →
                    Sylvanite.Final.Count.eval n ≤ (↑e : ℕ) →
                      Sylvanite.Final.Count.aim n q ≤ (↑a : ℕ) →
                        Sylvanite.Final.Model.Calls A (Sylvanite.Final.Pw.wLoose g p) (0 : ℕ) →
                          Sylvanite.Final.Count.work n + (2 : ℕ) ^ (11 : ℕ) * Sylvanite.Final.Count.session n ≤ V →
                            have B : Sylvanite.Final.QPrf.RestS G M Bool :=
                              Sylvanite.Final.Setting.restS G
                                (Sylvanite.Final.Scheme.pwPlain (Sylvanite.Final.Setting.sim G) g
                                  (Sylvanite.Final.Model.upA (Sylvanite.Bridge.lower (Sylvanite.Final.Setting.β G)) Sylvanite.Final.askStr
                                    (Sylvanite.Final.Model.seeing (Sylvanite.Final.Pw.relabel Sylvanite.Impl.Code.noAttempt) A)));
                            Sylvanite.Final.Play.pw Γ g p A ≤
                                (Sylvanite.Quantum.rt p + dist u B e a (Sylvanite.Final.Count.few n) (Sylvanite.Final.Count.heard n) V) ^ (2 : ℕ) +
                                    Sylvanite.Final.Numbers.qseen k n V +
                                  Sylvanite.Final.Numbers.qvictim k n V ∧
                              Sylvanite.Final.Thin.FrugalM U G π (Sylvanite.Final.QPrf.Maker.plain G) u B A V (Sylvanite.Final.Count.ops n)
                                (Sylvanite.Final.Count.eval n)) ∧
        ∀
          (κ₁ :
            ↥(@Sylvanite.Quantum.Carve.dom Sylvanite.Final.Bytes (Sylvanite.ProofSys.Thin.T (Sylvanite.Final.Thin.E U))
                  (Sylvanite.ProofSys.Thin.D (Sylvanite.Final.Thin.E U)) (Sylvanite.Bridge.RB Sylvanite.Final.Bytes Sylvanite.Block)
                  (Sylvanite.ProofSys.Thin.decT (Sylvanite.Final.Thin.E U)) (Sylvanite.Seeding.carve (Sylvanite.Final.Thin.β U) (Sylvanite.Final.Thin.E U)) M) ↪
              K₁)
          (κ₂ : ↥(Sylvanite.Quantum.Reg.D M) ↪ K₂),
          @Sylvanite.Final.Thin.GuessingOne (Sylvanite.Claim.Row.P (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.C (Sylvanite.SuiteId.row s))
            (@Sylvanite.proofs (Sylvanite.Claim.Row.P (Sylvanite.SuiteId.row s)) (Sylvanite.Consts.hashes (Sylvanite.Claim.Row.C (Sylvanite.SuiteId.row s)))
              (Sylvanite.Claim.Row.F (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.field (Sylvanite.SuiteId.row s))
              (Sylvanite.Claim.Row.finite (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.algebra (Sylvanite.SuiteId.row s))
              (Sylvanite.Claim.Row.cl (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.key (Sylvanite.SuiteId.row s)))
            U M K₁ K₂ inst inst_1 κ₁ κ₂ (Option Bool) Γ k (Sylvanite.Final.Thin.seekPw U G π Sylvanite.Impl.Code.noAttempt)
```

## Sylvanite.Claim.qpriv

```
∀ (s : Sylvanite.SuiteId) (twice : Bool) (h : (O : List Sylvanite.Byte → Sylvanite.Block) → Sylvanite.Hashing O) (M : Sylvanite.Quantum.Reg Sylvanite.Bytes),
  have S : Sylvanite.Claim.Row := Sylvanite.SuiteId.row s;
  have k : Sylvanite.Final.Numbers := Sylvanite.Claim.Row.plain S;
  have Γ : Sylvanite.Final.Play (Sylvanite.Final.Qrom M) (Option Bool) := Sylvanite.Claim.Row.qgame S twice h M;
  have X :
    Sylvanite.Final.Scheme.ClientSim
      (Sylvanite.Final.Scheme.mapLeak
        (Sylvanite.Final.Scheme.lower
          (Sylvanite.Final.typed (Sylvanite.Final.Data.W (Sylvanite.Claim.Row.D S))
            (Sylvanite.Final.attempts (Sylvanite.Final.Data.W (Sylvanite.Claim.Row.D S))) (Sylvanite.Final.Data.Good (Sylvanite.Claim.Row.D S)))
          (Sylvanite.Bridge.lower (Sylvanite.Final.Data.β (Sylvanite.Claim.Row.D S))))
        Sylvanite.Impl.Code.noAttempt) :=
    Sylvanite.Claim.Row.qclients S;
  (∀ (H : (q : Sylvanite.Final.Bytes) → Sylvanite.Bridge.RB Sylvanite.Final.Bytes Sylvanite.Block q),
      Sylvanite.Final.Scheme.Consistent (Sylvanite.Claim.Row.qspec S) H ∧
        Sylvanite.Final.Scheme.Verifies (Sylvanite.Claim.Row.qspec S) H ∧
          Sylvanite.Final.Scheme.ClientSim.Names X H ∧
            Sylvanite.Final.Scheme.ClientSim.NamesShort X H ∧ Sylvanite.Final.Scheme.LoadsAlike (Sylvanite.Claim.Row.qspec S) H) ∧
    (∀ (A : Sylvanite.Final.Model.Adv (Sylvanite.Final.Qrom M) Sylvanite.Final.Scheme.Pop1 (Sylvanite.Final.Scheme.Pop1.Ans (Option Bool)) Bool)
        (n : Sylvanite.Final.Count) (T : ℕ),
        Sylvanite.Final.Within A Sylvanite.Final.Pop1.calls (fun (x : Sylvanite.Final.Scheme.Pop1) => []) n →
          Sylvanite.Final.Count.work n + (2 : ℕ) ^ (11 : ℕ) * Sylvanite.Final.Count.session n ≤ T →
            Sylvanite.Final.gap (Sylvanite.Final.Play.servers Γ (Prod.fst <$> Sylvanite.Final.Model.wrap (Sylvanite.Final.Scheme.trans Bool.false) A ()))
                (Sylvanite.Final.Play.servers Γ (Prod.fst <$> Sylvanite.Final.Model.wrap (Sylvanite.Final.Scheme.trans Bool.true) A ())) ≤
              (2 : ENNReal) * Sylvanite.Final.Numbers.qmade k (Sylvanite.Final.Count.session n) (Sylvanite.Final.Count.light n (12 : ℕ)) T) ∧
      (∀
          (A :
            Sylvanite.Final.Model.Adv (Sylvanite.Final.Qrom M) (Sylvanite.Final.Cli Sylvanite.Final.Scheme.Sides) (Sylvanite.Final.Cli.Ans (Option Bool)) Bool)
          (n : Sylvanite.Final.Count) (T : ℕ),
          Sylvanite.Final.AtClients A n →
            Sylvanite.Final.Count.work n ≤ T →
              Sylvanite.Final.gap
                  (Sylvanite.Final.Play.clients Γ ⊤ (Prod.fst <$> Sylvanite.Final.Model.wrap (Sylvanite.Final.Scheme.leftRight Bool.false) A []))
                  (Sylvanite.Final.Play.clients Γ ⊤ (Prod.fst <$> Sylvanite.Final.Model.wrap (Sylvanite.Final.Scheme.leftRight Bool.true) A [])) ≤
                (2 : ENNReal) * Sylvanite.Final.Numbers.qsessions k (Sylvanite.Final.Count.start n) (Sylvanite.Final.Count.light n (12 : ℕ)) T) ∧
        (∀ (lim : ℕ∞)
            (A :
              Sylvanite.Final.Model.Adv (Sylvanite.Final.Qrom M) (Sylvanite.Final.Cli (List Sylvanite.Final.Bytes)) (Sylvanite.Final.Cli.Ans (Option Bool))
                Bool)
            (n : Sylvanite.Final.Count) (T : ℕ),
            Sylvanite.Final.AtClients A n →
              Sylvanite.Final.Count.work n ≤ T →
                Sylvanite.Final.gap (Sylvanite.Final.Play.clients Γ lim A)
                    ((Sylvanite.Final.Scheme.withClients (Sylvanite.Final.Scheme.simulated (Sylvanite.Claim.Row.qspec S) X Bool.false) lim A : Bool → ENNReal)
                      Bool.true) ≤
                  Sylvanite.Final.Numbers.qsessions k (Sylvanite.Final.Count.start n) (Sylvanite.Final.Count.light n (12 : ℕ)) T) ∧
          (∀
              (A :
                Sylvanite.Final.Model.Adv (Sylvanite.Final.Qrom M) (Sylvanite.Final.Cli (List Sylvanite.Final.Bytes)) (Sylvanite.Final.Cli.Ans (Option Bool))
                  Unit)
              (n : Sylvanite.Final.Count) (T : ℕ),
              Sylvanite.Final.AtClients A n →
                Sylvanite.Final.Count.work n ≤ T →
                  Sylvanite.Final.Play.key Γ A ≤ Sylvanite.Final.Numbers.qsessions k (0 : ℕ) (Sylvanite.Final.Count.light n (12 : ℕ)) T) ∧
            (Sylvanite.Claim.Row.verifiable S = Bool.true →
                Sylvanite.Final.QVerifiable Γ (Sylvanite.Claim.Row.qspec S) X k (12 : ℕ) ∧
                  Sylvanite.Final.UnlinkQrom Γ (Sylvanite.Params.nMain (Sylvanite.Claim.Row.P S)) (0 : ℕ) (12 : ℕ) k) ∧
              ∀ [inst : Sylvanite.Leak.Dict] (cx : sylvanite_core.params_ctx.Ctx),
                Sylvanite.Claim.Row.Loads S cx →
                  @Sylvanite.Impl.Code.QCrowdT (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.C S) (Sylvanite.Claim.Row.F S) (Sylvanite.Claim.Row.field S)
                      (Sylvanite.Claim.Row.finite S) (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S) (Sylvanite.Claim.Row.key S)
                      (Sylvanite.Claim.Row.D S) cx (Sylvanite.Claim.Row.lo S) (Sylvanite.Claim.Row.hi S) ((2 : ℕ) ^ (20 : ℕ)) (Sylvanite.Claim.Row.qtraced S)
                      (Sylvanite.Claim.Row.verifiable S = Bool.true) inst (12 : ℕ) M ∧
                    (Sylvanite.Claim.Row.verifiable S = Bool.true →
                      @Sylvanite.Impl.Code.CrowdUnlinkQ (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.C S) (Sylvanite.Claim.Row.F S)
                        (Sylvanite.Claim.Row.field S) (Sylvanite.Claim.Row.finite S) (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S)
                        (Sylvanite.Claim.Row.key S) (Sylvanite.Claim.Row.D S) cx (Sylvanite.Claim.Row.lo S) (Sylvanite.Claim.Row.hi S) ((2 : ℕ) ^ (20 : ℕ))
                        (Sylvanite.Claim.Row.qtraced S) inst (12 : ℕ) M)
```

## Sylvanite.Claim.traced

```
∀ (s : Sylvanite.SuiteId),
  ∃ (tags : Sylvanite.Final.QPrf.TS.Tags (Sylvanite.Claim.QRow.T (Sylvanite.SuiteId.q s))),
    ∀ [inst : Sylvanite.Leak.Dict] (cx : sylvanite_core.params_ctx.Ctx),
      Sylvanite.Claim.Row.Loads (Sylvanite.SuiteId.row s) cx →
        let S : Sylvanite.Claim.Row := Sylvanite.SuiteId.row s;
        have c : ℕ := (2 : ℕ) ^ (20 : ℕ);
        @Sylvanite.Impl.Code.TracedRefines inst (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.C S) (Sylvanite.Claim.Row.F S) (Sylvanite.Claim.Row.field S)
            (Sylvanite.Claim.Row.finite S) (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S) (Sylvanite.Claim.Row.key S) (Sylvanite.Claim.Row.D S) cx
            (Sylvanite.Claim.Row.lo S) (Sylvanite.Claim.Row.hi S) c ∧
          @Sylvanite.Impl.Code.SecureT inst (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.C S) (Sylvanite.Claim.Row.F S) (Sylvanite.Claim.Row.field S)
              (Sylvanite.Claim.Row.finite S) (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S) (Sylvanite.Claim.Row.key S) (Sylvanite.Claim.Row.D S) cx
              (Sylvanite.Claim.Row.lo S) (Sylvanite.Claim.Row.hi S) c ⋯ (Sylvanite.Claim.Row.traced S) ∧
            @Sylvanite.Headline.CheapL (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.C S) (Sylvanite.Claim.Row.F S) (Sylvanite.Claim.Row.field S)
                (Sylvanite.Claim.Row.finite S) (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S) (Sylvanite.Claim.Row.key S)
                (Sylvanite.Claim.Row.D S) ∧
              (Sylvanite.Claim.Row.verifiable S = Bool.true →
                  @Sylvanite.Impl.Code.VerifiableT inst (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.C S) (Sylvanite.Claim.Row.F S)
                      (Sylvanite.Claim.Row.field S) (Sylvanite.Claim.Row.finite S) (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S)
                      (Sylvanite.Claim.Row.key S) (Sylvanite.Claim.Row.D S) cx (Sylvanite.Claim.Row.lo S) (Sylvanite.Claim.Row.hi S) c
                      (Sylvanite.Claim.Row.traced S) ∧
                    ∀ (m : Sylvanite.Impl.Code.Mode),
                      Sylvanite.Final.UnlinkRom
                        (@Sylvanite.Impl.Code.tracedPlay inst (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.C S) (Sylvanite.Claim.Row.F S)
                          (Sylvanite.Claim.Row.field S) (Sylvanite.Claim.Row.finite S) (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S)
                          (Sylvanite.Claim.Row.key S) (Sylvanite.Claim.Row.D S) cx m)
                        (Sylvanite.Params.nMain (Sylvanite.Claim.Row.P S)) c (Sylvanite.Claim.Row.traced S)) ∧
                ∀ (M : Sylvanite.Quantum.Reg Sylvanite.Final.Bytes),
                  have k : Sylvanite.Final.Numbers := Sylvanite.Claim.Row.qtraced S;
                  let Q : Sylvanite.Claim.QRow (Sylvanite.SuiteId.row s) := Sylvanite.SuiteId.q s;
                  (∀
                      (pk :
                        @Sylvanite.Nizk.ClientCfg.Picks (Sylvanite.Claim.Row.P (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.F (Sylvanite.SuiteId.row s))
                          (Sylvanite.Claim.Row.field (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.algebra (Sylvanite.SuiteId.row s))
                          (Sylvanite.Claim.Row.cl (Sylvanite.SuiteId.row s))),
                      let U :
                        Sylvanite.Final.Thin (Sylvanite.Claim.Row.C (Sylvanite.SuiteId.row s))
                          (@Sylvanite.proofs (Sylvanite.Claim.Row.P (Sylvanite.SuiteId.row s))
                            (Sylvanite.Consts.hashes (Sylvanite.Claim.Row.C (Sylvanite.SuiteId.row s))) (Sylvanite.Claim.Row.F (Sylvanite.SuiteId.row s))
                            (Sylvanite.Claim.Row.field (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.finite (Sylvanite.SuiteId.row s))
                            (Sylvanite.Claim.Row.algebra (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.cl (Sylvanite.SuiteId.row s))
                            (Sylvanite.Claim.Row.key (Sylvanite.SuiteId.row s))) :=
                        Sylvanite.Claim.QRow.thin Q pk;
                      (∀
                          (κ₁ :
                            ↥(@Sylvanite.Quantum.Carve.dom Sylvanite.Final.Bytes (Sylvanite.ProofSys.Thin.T (Sylvanite.Final.Thin.E U))
                                  (Sylvanite.ProofSys.Thin.D (Sylvanite.Final.Thin.E U)) (Sylvanite.Bridge.RB Sylvanite.Final.Bytes Sylvanite.Block)
                                  (Sylvanite.ProofSys.Thin.decT (Sylvanite.Final.Thin.E U))
                                  (Sylvanite.Seeding.carve (Sylvanite.Final.Thin.β U) (Sylvanite.Final.Thin.E U)) M) ↪
                              ℕ)
                          (κ₂ : ↥(Sylvanite.Quantum.Reg.D M) ↪ ℕ),
                          @Sylvanite.Impl.Code.QSecureT inst (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.C S) (Sylvanite.Claim.Row.F S)
                            (Sylvanite.Claim.Row.field S) (Sylvanite.Claim.Row.finite S) (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S)
                            (Sylvanite.Claim.Row.key S) (Sylvanite.Claim.Row.D S) cx (Sylvanite.Claim.Row.lo S) (Sylvanite.Claim.Row.hi S) c k (12 : ℕ)
                            (Sylvanite.Claim.QRow.g Q) M (Sylvanite.Final.Thin.Red U κ₁ κ₂ Sylvanite.Leak.Shown) (Sylvanite.Final.Thin.Red.qred U κ₁ κ₂)
                            (Sylvanite.Final.Thin.reds U κ₁ κ₂
                              (@Sylvanite.Final.Data.forgerL (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.C S) (Sylvanite.Claim.Row.F S)
                                (Sylvanite.Claim.Row.field S) (Sylvanite.Claim.Row.finite S) (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S)
                                (Sylvanite.Claim.Row.key S) (Sylvanite.Claim.Row.D S) M))) ∧
                        (∀ (π : Sylvanite.ProofSys.Proof (Sylvanite.Suite.pk (Sylvanite.Claim.Row.Z (Sylvanite.SuiteId.row s))))
                            (κ₁ :
                              ↥(@Sylvanite.Quantum.Carve.dom Sylvanite.Final.Bytes (Sylvanite.ProofSys.Thin.T (Sylvanite.Final.Thin.E U))
                                    (Sylvanite.ProofSys.Thin.D (Sylvanite.Final.Thin.E U)) (Sylvanite.Bridge.RB Sylvanite.Final.Bytes Sylvanite.Block)
                                    (Sylvanite.ProofSys.Thin.decT (Sylvanite.Final.Thin.E U))
                                    (Sylvanite.Seeding.carve (Sylvanite.Final.Thin.β U) (Sylvanite.Final.Thin.E U)) M) ↪
                                ℕ)
                            (κ₂ : ↥(Sylvanite.Quantum.Reg.D M) ↪ ℕ),
                            @Sylvanite.Impl.Code.QSeekT inst (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.C S) (Sylvanite.Claim.Row.F S)
                              (Sylvanite.Claim.Row.field S) (Sylvanite.Claim.Row.finite S) (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S)
                              (Sylvanite.Claim.Row.key S) (Sylvanite.Claim.Row.D S) cx (Sylvanite.Claim.Row.lo S) (Sylvanite.Claim.Row.hi S) c k M
                              (Sylvanite.Final.Count.heardAt c) U κ₁ κ₂ (Sylvanite.Claim.QRow.seekOmuT Q pk π) (Sylvanite.Claim.QRow.seekPwT Q pk π)) ∧
                          ∀
                            (p :
                              (u : ℕ) →
                                Sylvanite.Nizk.Pick
                                  (Sylvanite.Suite.QPrf.Tri
                                    (Sylvanite.Consts.suite (Sylvanite.Claim.Row.C S)
                                      (@Sylvanite.proofs (Sylvanite.Claim.Row.P S) (Sylvanite.Consts.hashes (Sylvanite.Claim.Row.C S)) (Sylvanite.Claim.Row.F S)
                                        (Sylvanite.Claim.Row.field S) (Sylvanite.Claim.Row.finite S) (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S)
                                        (Sylvanite.Claim.Row.key S)))
                                    u))
                            (π :
                              Sylvanite.ProofSys.Proof
                                (Sylvanite.Suite.pk
                                  (Sylvanite.Consts.suite (Sylvanite.Claim.Row.C S)
                                    (@Sylvanite.proofs (Sylvanite.Claim.Row.P S) (Sylvanite.Consts.hashes (Sylvanite.Claim.Row.C S)) (Sylvanite.Claim.Row.F S)
                                      (Sylvanite.Claim.Row.field S) (Sylvanite.Claim.Row.finite S) (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S)
                                      (Sylvanite.Claim.Row.key S)))))
                            (κ₁ :
                              (u : ℕ) →
                                ↥(Sylvanite.Quantum.Reg.D (Sylvanite.Final.QPrf.regE (Sylvanite.Claim.QRow.T Q) (Sylvanite.Final.Thin.E U) (u + (1 : ℕ)) M)) ↪
                                  ℕ)
                            (κ₂ :
                              (u : ℕ) →
                                ↥(Sylvanite.Final.QPrf.domO (Sylvanite.Claim.Row.C S)
                                      (@Sylvanite.proofs (Sylvanite.Claim.Row.P S) (Sylvanite.Consts.hashes (Sylvanite.Claim.Row.C S)) (Sylvanite.Claim.Row.F S)
                                        (Sylvanite.Claim.Row.field S) (Sylvanite.Claim.Row.finite S) (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S)
                                        (Sylvanite.Claim.Row.key S))
                                      (u + (1 : ℕ)) M) ↪
                                  ℕ)
                            (κ₃ :
                              (u : ℕ) →
                                ↥(Sylvanite.Quantum.Reg.D
                                      (Sylvanite.Quantum.Reg.on M
                                        (Sylvanite.Final.QPrf.TS.inD (Sylvanite.Claim.QRow.T Q) (u + (1 : ℕ)) (Sylvanite.Final.Thin.E U) M))) ↪
                                  ℕ),
                            @Sylvanite.Impl.Code.QStopT inst (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.C S) (Sylvanite.Claim.Row.F S)
                              (Sylvanite.Claim.Row.field S) (Sylvanite.Claim.Row.finite S) (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S)
                              (Sylvanite.Claim.Row.key S) (Sylvanite.Claim.Row.D S) cx (Sylvanite.Claim.Row.lo S) (Sylvanite.Claim.Row.hi S) c k M
                              (Sylvanite.Final.Count.heardAt c) U (Sylvanite.Claim.QRow.T Q) π κ₁ κ₂ (Sylvanite.Claim.QRow.makerL Q)
                              (Sylvanite.Final.QPrfL.prfOn (Sylvanite.Claim.Row.shows S) (Sylvanite.Claim.QRow.T Q))
                              (Sylvanite.Final.QPrfL.guessOn (Sylvanite.Claim.Row.shows S) (Sylvanite.Claim.QRow.T Q))
                              (Sylvanite.Final.QPrfL.simulatorT (Sylvanite.Claim.Row.shows S) (Sylvanite.Claim.QRow.T Q) U π tags p κ₃)) ∧
                    (Sylvanite.Claim.Row.verifiable S = Bool.true →
                      @Sylvanite.Impl.Code.QVerifiableT inst (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.C S) (Sylvanite.Claim.Row.F S)
                          (Sylvanite.Claim.Row.field S) (Sylvanite.Claim.Row.finite S) (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S)
                          (Sylvanite.Claim.Row.key S) (Sylvanite.Claim.Row.D S) cx (Sylvanite.Claim.Row.lo S) (Sylvanite.Claim.Row.hi S) c k (12 : ℕ) M ∧
                        ∀ (m : Sylvanite.Impl.Code.Mode),
                          Sylvanite.Final.UnlinkQrom
                            (@Sylvanite.Impl.Code.qtracedPlay inst (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.C S) (Sylvanite.Claim.Row.F S)
                              (Sylvanite.Claim.Row.field S) (Sylvanite.Claim.Row.finite S) (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S)
                              (Sylvanite.Claim.Row.key S) (Sylvanite.Claim.Row.D S) cx M m)
                            (Sylvanite.Params.nMain (Sylvanite.Claim.Row.P S)) c (12 : ℕ) k)
```

## Sylvanite.Claim.perm

```
∀ (s : Sylvanite.SuiteId) (l : ℕ),
  let S : Sylvanite.Claim.Row := Sylvanite.SuiteId.row s;
  (Sylvanite.Sponge.hash Sylvanite.Shake.sponge (⇑Sylvanite.Shake.keccakPerm : Sylvanite.Shake.State → Sylvanite.Shake.State) = Sylvanite.Hash.shakeBlock ∧
      Sylvanite.Sponge.Indiff Sylvanite.Shake.sponge l Sylvanite.Final.slack) ∧
    (∀ (twice : Bool),
        (2 : ℕ) ^ (15 : ℕ) ≤ l →
          have Γ : Sylvanite.Final.Play Sylvanite.Final.Rpm (Option Bool) :=
            Sylvanite.Impl.Code.permPlay (Sylvanite.Claim.Row.D S) (sylvanite_core.params.Suite.id (Sylvanite.Claim.Row.rust S)) twice;
          Sylvanite.Impl.Code.ShipsKeccak (Sylvanite.Claim.Row.D S) (sylvanite_core.params.Suite.id (Sylvanite.Claim.Row.rust S)) twice ∧
            @Sylvanite.Final.Data.SecureP (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.C S)
                (@Sylvanite.proofs (Sylvanite.Claim.Row.P S) (Sylvanite.Consts.hashes (Sylvanite.Claim.Row.C S)) (Sylvanite.Claim.Row.F S)
                  (Sylvanite.Claim.Row.field S) (Sylvanite.Claim.Row.finite S) (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S)
                  (Sylvanite.Claim.Row.key S))
                (Sylvanite.Claim.Row.D S) ⋯ (Option Bool) l Sylvanite.Impl.Code.noAttempt Γ (Sylvanite.Claim.Row.plain S) ∧
              (Sylvanite.Claim.Row.verifiable S = Bool.true →
                  Sylvanite.Final.Data.VerifiableP (Sylvanite.Claim.Row.D S) l Sylvanite.Impl.Code.noAttempt Γ (Sylvanite.Claim.Row.plain S)) ∧
                Sylvanite.Final.DefinedP l Γ (Sylvanite.Claim.Row.spec S) (Sylvanite.Claim.Row.plain S) (Sylvanite.Claim.Row.Allowed S)
                    (Sylvanite.Claim.Row.blindBits S) (Sylvanite.Claim.Row.tagBits S) ∧
                  ∀ (q T : ℕ),
                    q + (2 : ℕ) ^ (42 : ℕ) ≤ T →
                      (∀
                          (A :
                            Sylvanite.Final.Bytes →
                              Sylvanite.Final.Bytes →
                                Sylvanite.Sponge.Prog (List Sylvanite.Byte) Sylvanite.Block Sylvanite.Shake.Cap
                                  (Sylvanite.Final.Bytes × List Sylvanite.Final.Bytes)),
                          (∀ (seed pk : Sylvanite.Final.Bytes), Sylvanite.Sponge.Bounded Sylvanite.Shake.sponge l (A seed pk) q) →
                            Sylvanite.Sponge.honestFails Sylvanite.Shake.sponge
                                (fun (π : Equiv.Perm (Sylvanite.Block × Sylvanite.Shake.Cap)) =>
                                  Sylvanite.Claim.Row.api S twice
                                    (Sylvanite.Hashing.perm (⇑π : Sylvanite.Block × Sylvanite.Shake.Cap → Sylvanite.Block × Sylvanite.Shake.Cap)))
                                (Sylvanite.Claim.Row.Allowed S) A ≤
                              Sylvanite.SuiteId.runFails s q T + Sylvanite.Final.slack (q + (2 : ℕ) ^ (57 : ℕ))) ∧
                        ∀
                          (A :
                            Sylvanite.Sponge.Prog (List Sylvanite.Byte) Sylvanite.Block Sylvanite.Shake.Cap
                              (Sylvanite.Final.Load × Sylvanite.Final.Bytes × List Sylvanite.Final.Bytes)),
                          Sylvanite.Sponge.Bounded Sylvanite.Shake.sponge l A q →
                            Sylvanite.Sponge.blindFails Sylvanite.Shake.sponge
                                (fun (π : Equiv.Perm (Sylvanite.Block × Sylvanite.Shake.Cap)) =>
                                  Sylvanite.Claim.Row.api S twice
                                    (Sylvanite.Hashing.perm (⇑π : Sylvanite.Block × Sylvanite.Shake.Cap → Sylvanite.Block × Sylvanite.Shake.Cap)))
                                (Sylvanite.Claim.Row.Allowed S) A ≤
                              Sylvanite.SuiteId.blindFails s q T + Sylvanite.Final.slack (q + (2 : ℕ) ^ (57 : ℕ))) ∧
      ∀ (cx : sylvanite_core.params_ctx.Ctx),
        Sylvanite.Claim.Row.Loads S cx →
          (2 : ℕ) ^ (17 : ℕ) ≤ l →
            (∀ (o : Sylvanite.Impl.Code.Mode),
                have E :
                  Sylvanite.Final.View →
                    Sylvanite.Comp Sylvanite.Bytes (Sylvanite.Bridge.RB Sylvanite.Bytes Sylvanite.Block) (Sylvanite.Leak.Shown → Sylvanite.Impl.Code.Seen) :=
                  Sylvanite.Impl.Code.completeP cx (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.lo S) (Sylvanite.Claim.Row.hi S) ((2 : ℕ) ^ (20 : ℕ)) o;
                have Γ : Sylvanite.Final.Play Sylvanite.Final.Rpm Sylvanite.Impl.Code.Seen :=
                  @Sylvanite.Impl.Code.tracedPermPlay (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.C S) (Sylvanite.Claim.Row.F S)
                    (Sylvanite.Claim.Row.field S) (Sylvanite.Claim.Row.finite S) (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S)
                    (Sylvanite.Claim.Row.key S) (Sylvanite.Claim.Row.D S) (sylvanite_core.params.Suite.id (sylvanite_core.params_ctx.Ctx.s cx)) o;
                @Sylvanite.Impl.Code.RefinesTraced (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.C S) (Sylvanite.Claim.Row.F S) (Sylvanite.Claim.Row.field S)
                    (Sylvanite.Claim.Row.finite S) (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S) (Sylvanite.Claim.Row.key S)
                    (Sylvanite.Claim.Row.D S) o cx (Sylvanite.Claim.Row.lo S) (Sylvanite.Claim.Row.hi S) ((2 : ℕ) ^ (20 : ℕ)) ∧
                  @Sylvanite.Impl.Code.ShipsTraced (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.C S) (Sylvanite.Claim.Row.F S) (Sylvanite.Claim.Row.field S)
                      (Sylvanite.Claim.Row.finite S) (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S) (Sylvanite.Claim.Row.key S)
                      (Sylvanite.Claim.Row.D S) (sylvanite_core.params.Suite.id (sylvanite_core.params_ctx.Ctx.s cx)) o ∧
                    @Sylvanite.Final.Data.SecurePT (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.C S) (Sylvanite.Claim.Row.F S) (Sylvanite.Claim.Row.field S)
                        (Sylvanite.Claim.Row.finite S) (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S) (Sylvanite.Claim.Row.key S)
                        (Sylvanite.Claim.Row.D S) Sylvanite.Impl.Code.Seen E ((2 : ℕ) ^ (20 : ℕ)) l Γ (Sylvanite.Claim.Row.traced S) ⋯ ∧
                      (Sylvanite.Claim.Row.verifiable S = Bool.true →
                        @Sylvanite.Final.Data.VerifiablePT (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.C S) (Sylvanite.Claim.Row.F S)
                            (Sylvanite.Claim.Row.field S) (Sylvanite.Claim.Row.finite S) (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S)
                            (Sylvanite.Claim.Row.key S) (Sylvanite.Claim.Row.D S) Sylvanite.Impl.Code.Seen E ((2 : ℕ) ^ (20 : ℕ)) l Γ
                            (Sylvanite.Claim.Row.traced S) ∧
                          Sylvanite.Final.UnlinkTight Γ
                            (fun
                                (A :
                                  Sylvanite.Final.Model.Adv Sylvanite.Final.Rpm Sylvanite.Final.Unlink (Sylvanite.Final.Unlink.Ans Sylvanite.Impl.Code.Seen) ℕ)
                                (n : Sylvanite.Final.Count) (N : ℕ) =>
                              Sylvanite.Final.WithinP l A (fun (x : Sylvanite.Final.Unlink) => []) Sylvanite.Final.Unlink.calls n N)
                            (Sylvanite.Params.nMain (Sylvanite.Claim.Row.P S)) ((2 : ℕ) ^ (20 : ℕ)) (Sylvanite.Claim.Row.traced S) Sylvanite.Final.slack)) ∧
              @Sylvanite.Impl.Code.DefinedPT (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.C S) (Sylvanite.Claim.Row.F S) (Sylvanite.Claim.Row.field S)
                (Sylvanite.Claim.Row.finite S) (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S) (Sylvanite.Claim.Row.key S) (Sylvanite.Claim.Row.D S)
                cx (Sylvanite.Claim.Row.lo S) (Sylvanite.Claim.Row.hi S) ((2 : ℕ) ^ (20 : ℕ)) (Sylvanite.Claim.Row.traced S) (Sylvanite.Claim.Row.blindBits S)
                (Sylvanite.Claim.Row.tagBits S) l
```

## Sylvanite.Claim.time

```
∀ (s : Sylvanite.SuiteId),
  let S : Sylvanite.Claim.Row := Sylvanite.SuiteId.row s;
  have id : Aeneas.Std.U8 := sylvanite_core.params.Suite.id (Sylvanite.Claim.Row.rust S);
  (∀ (twice : Bool) (h : (O : List Sylvanite.Byte → Sylvanite.Block) → Sylvanite.Hashing O) (r : Sylvanite.Cost.Rates),
      r = Sylvanite.Claim.Row.rates S ∨ r = Sylvanite.Cost.Rates.long (Sylvanite.Claim.Row.rates S) →
        Sylvanite.Final.Data.Sharp (Sylvanite.Claim.Row.D S) r id (Sylvanite.SuiteId.conf s) Sylvanite.Impl.Code.noAttempt (Sylvanite.Claim.Row.game S twice h)
          (Sylvanite.Claim.Row.plain S)) ∧
    (∀ (twice : Bool) (d : Aeneas.Std.Usize),
        (2 : ℕ) ^ (15 : ℕ) ≤ (↑d : ℕ) →
          (136 : ℕ) * (↑d : ℕ) < (2 : ℕ) ^ (30 : ℕ) →
            Sylvanite.Final.Data.SharpP (Sylvanite.Cost.Rates.long (Sylvanite.Claim.Row.rates S)) d (Sylvanite.Claim.Row.D S) id (Sylvanite.SuiteId.conf s)
              Sylvanite.Impl.Code.noAttempt (Sylvanite.Impl.Code.permPlay (Sylvanite.Claim.Row.D S) id twice) (Sylvanite.Claim.Row.plain S)) ∧
      ∀ (M : Sylvanite.Quantum.Reg Sylvanite.Bytes)
        (pk :
          @Sylvanite.Nizk.ClientCfg.Picks (Sylvanite.Claim.Row.P (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.F (Sylvanite.SuiteId.row s))
            (Sylvanite.Claim.Row.field (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.algebra (Sylvanite.SuiteId.row s))
            (Sylvanite.Claim.Row.cl (Sylvanite.SuiteId.row s))),
        (∀ (K₁ K₂ : Type) [inst : LinearOrder K₁] [inst_1 : LinearOrder K₂],
            @Sylvanite.Claim.OnLists (Sylvanite.Claim.Row.P (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.C (Sylvanite.SuiteId.row s))
              (@Sylvanite.proofs (Sylvanite.Claim.Row.P (Sylvanite.SuiteId.row s)) (Sylvanite.Consts.hashes (Sylvanite.Claim.Row.C (Sylvanite.SuiteId.row s)))
                (Sylvanite.Claim.Row.F (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.field (Sylvanite.SuiteId.row s))
                (Sylvanite.Claim.Row.finite (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.algebra (Sylvanite.SuiteId.row s))
                (Sylvanite.Claim.Row.cl (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.key (Sylvanite.SuiteId.row s)))
              (Sylvanite.Claim.QRow.thin (Sylvanite.SuiteId.q s) pk) (Sylvanite.Claim.QRow.T (Sylvanite.SuiteId.q s)) M K₁ K₂ inst inst_1) ∧
          ∀ [inst : Sylvanite.Leak.Dict] (cx : sylvanite_core.params_ctx.Ctx),
            Sylvanite.Claim.Row.Loads S cx →
              @Sylvanite.Impl.Code.QBriskT inst (Sylvanite.Claim.Row.P (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.C (Sylvanite.SuiteId.row s))
                  (Sylvanite.Claim.Row.F (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.field (Sylvanite.SuiteId.row s))
                  (Sylvanite.Claim.Row.finite (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.algebra (Sylvanite.SuiteId.row s))
                  (Sylvanite.Claim.Row.cl (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.key (Sylvanite.SuiteId.row s)) cx (Sylvanite.Claim.Row.lo S)
                  (Sylvanite.Claim.Row.hi S) ((2 : ℕ) ^ (20 : ℕ)) M (Sylvanite.Claim.QRow.thin (Sylvanite.SuiteId.q s) pk) (Sylvanite.Claim.Row.P S)
                  (@Sylvanite.Final.Data.forgerL (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.C S) (Sylvanite.Claim.Row.F S) (Sylvanite.Claim.Row.field S)
                    (Sylvanite.Claim.Row.finite S) (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S) (Sylvanite.Claim.Row.key S)
                    (Sylvanite.Claim.Row.D S) M) ∧
                @Sylvanite.Impl.Code.QAddsT inst cx (Sylvanite.Claim.Row.lo S) (Sylvanite.Claim.Row.hi S) ((2 : ℕ) ^ (20 : ℕ)) M (Sylvanite.Claim.Row.P S)
```

## Sylvanite.Claim.ind

```
∀ (s : Sylvanite.SuiteId) {cx : sylvanite_core.params_ctx.Ctx},
  Sylvanite.Claim.Row.Loads (Sylvanite.SuiteId.row s) cx →
    have S : Sylvanite.Claim.Row := Sylvanite.SuiteId.row s;
    have c : ℕ := (2 : ℕ) ^ (20 : ℕ);
    (∀ [inst : Sylvanite.Leak.Dict],
        @Sylvanite.Impl.Code.IndT (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.C S)
          (fun {Leak : Type} {M : Sylvanite.Final.Model Sylvanite.Final.Bytes (Sylvanite.Bridge.RB Sylvanite.Final.Bytes Sylvanite.Block)}
              {S : Sylvanite.Final.Scheme Sylvanite.Final.Bytes (Sylvanite.Bridge.RB Sylvanite.Final.Bytes Sylvanite.Block) Leak} =>
            Sylvanite.Ind.Blinding)
          (Sylvanite.Claim.Row.traced S) (Sylvanite.Claim.Row.verifiable S = Bool.true) (Sylvanite.Claim.Row.F S) (Sylvanite.Claim.Row.field S)
          (Sylvanite.Claim.Row.finite S) (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S) (Sylvanite.Claim.Row.key S) (Sylvanite.Claim.Row.D S) cx
          (Sylvanite.Claim.Row.lo S) (Sylvanite.Claim.Row.hi S) c inst) ∧
      (∀ [inst : Sylvanite.Leak.Dict] (M : Sylvanite.Quantum.Reg Sylvanite.Final.Bytes),
          @Sylvanite.Impl.Code.QIndT (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.C S)
            (fun {Leak : Type} {M : Sylvanite.Final.Model Sylvanite.Final.Bytes (Sylvanite.Bridge.RB Sylvanite.Final.Bytes Sylvanite.Block)}
                {S : Sylvanite.Final.Scheme Sylvanite.Final.Bytes (Sylvanite.Bridge.RB Sylvanite.Final.Bytes Sylvanite.Block) Leak} =>
              Sylvanite.Ind.Blinding)
            (Sylvanite.Claim.Row.qtraced S) (Sylvanite.Claim.Row.verifiable S = Bool.true) (Sylvanite.Claim.Row.F S) (Sylvanite.Claim.Row.field S)
            (Sylvanite.Claim.Row.finite S) (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S) (Sylvanite.Claim.Row.key S) (Sylvanite.Claim.Row.D S) cx
            (Sylvanite.Claim.Row.lo S) (Sylvanite.Claim.Row.hi S) c inst (12 : ℕ) M) ∧
        ∀ (l : ℕ),
          (2 : ℕ) ^ (17 : ℕ) ≤ l →
            @Sylvanite.Impl.Code.IndP (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.C S)
              (fun {Leak : Type} {M : Sylvanite.Final.Model Sylvanite.Final.Bytes (Sylvanite.Bridge.RB Sylvanite.Final.Bytes Sylvanite.Block)}
                  {S : Sylvanite.Final.Scheme Sylvanite.Final.Bytes (Sylvanite.Bridge.RB Sylvanite.Final.Bytes Sylvanite.Block) Leak} =>
                Sylvanite.Ind.Blinding)
              (Sylvanite.Claim.Row.traced S) (Sylvanite.Claim.Row.verifiable S = Bool.true) (Sylvanite.Claim.Row.F S) (Sylvanite.Claim.Row.field S)
              (Sylvanite.Claim.Row.finite S) (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S) (Sylvanite.Claim.Row.key S) (Sylvanite.Claim.Row.D S) cx
              (Sylvanite.Claim.Row.lo S) (Sylvanite.Claim.Row.hi S) c l
```

## Sylvanite.Claim.client

```
∀ (s : Sylvanite.SuiteId),
  have S : Sylvanite.Claim.Row := Sylvanite.SuiteId.row s;
  @Sylvanite.Ind.Shipped.ShipsRom (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.C S) (Sylvanite.Claim.Row.F S) (Sylvanite.Claim.Row.field S)
      (Sylvanite.Claim.Row.finite S) (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S) (Sylvanite.Claim.Row.key S) (Sylvanite.Claim.Row.D S)
      (sylvanite_core.params.Suite.id (Sylvanite.Claim.Row.rust S)) (Sylvanite.Claim.Row.verifiable S = Bool.true) (Sylvanite.Claim.Row.plain S) ∧
    ∀ (M : Sylvanite.Quantum.Reg Sylvanite.Bytes),
      @Sylvanite.Ind.Shipped.ShipsQrom (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.C S) (Sylvanite.Claim.Row.F S) (Sylvanite.Claim.Row.field S)
        (Sylvanite.Claim.Row.finite S) (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S) (Sylvanite.Claim.Row.key S) (Sylvanite.Claim.Row.D S)
        (sylvanite_core.params.Suite.id (Sylvanite.Claim.Row.rust S)) (Sylvanite.Claim.Row.verifiable S = Bool.true) (Sylvanite.Claim.Row.plain S) (12 : ℕ) M
```

## Sylvanite.Claim.tok

```
(∀ (s : Sylvanite.SuiteId),
    let S : Sylvanite.Claim.Row := Sylvanite.SuiteId.row s;
    have Q : Sylvanite.Claim.QRow (Sylvanite.SuiteId.row s) := Sylvanite.SuiteId.q s;
    have id : Aeneas.Std.U8 := sylvanite_core.params.Suite.id (Sylvanite.Claim.Row.rust S);
    (Sylvanite.Claim.Row.verifiable S = Bool.true → ∃ (k : Sylvanite.Tok.Kind), Sylvanite.Claim.IsType (Sylvanite.Consts.id (Sylvanite.Claim.Row.C S)) k) ∧
      ∀ (k : Sylvanite.Tok.Kind),
        Sylvanite.Claim.IsType (Sylvanite.Consts.id (Sylvanite.Claim.Row.C S)) k →
          @Sylvanite.Impl.Tok.Ships (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.C S) (Sylvanite.Claim.Row.F S) (Sylvanite.Claim.Row.field S)
              (Sylvanite.Claim.Row.finite S) (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S) (Sylvanite.Claim.Row.key S) (Sylvanite.Claim.Row.D S) id
              k (Sylvanite.Claim.Row.plain S) ⋯ ∧
            Sylvanite.Impl.Tok.Visits (Sylvanite.Claim.Row.D S) id k ((1 : ENNReal) / (2 : ENNReal) ^ (Sylvanite.Claim.Row.blindBits S - (1 : ℕ))) ∧
              (∀ (M : Sylvanite.Quantum.Reg Sylvanite.Bytes),
                  @Sylvanite.Impl.Tok.QShips (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.C S) (Sylvanite.Claim.Row.F S) (Sylvanite.Claim.Row.field S)
                      (Sylvanite.Claim.Row.finite S) (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S) (Sylvanite.Claim.Row.key S)
                      (Sylvanite.Claim.Row.D S) id k (Sylvanite.Claim.Row.plain S) M (12 : ℕ) ∧
                    ∀
                      (pk :
                        @Sylvanite.Nizk.ClientCfg.Picks (Sylvanite.Claim.Row.P (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.F (Sylvanite.SuiteId.row s))
                          (Sylvanite.Claim.Row.field (Sylvanite.SuiteId.row s)) (Sylvanite.Claim.Row.algebra (Sylvanite.SuiteId.row s))
                          (Sylvanite.Claim.Row.cl (Sylvanite.SuiteId.row s)))
                      (π : Sylvanite.ProofSys.Proof (Sylvanite.Suite.pk (Sylvanite.Claim.Row.Z (Sylvanite.SuiteId.row s)))),
                      @Sylvanite.Tok.QListsShip (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.C S) k (Sylvanite.Claim.Row.plain S) (Sylvanite.Claim.QRow.g Q) M
                        (Sylvanite.Claim.Row.F S) (Sylvanite.Claim.Row.field S) (Sylvanite.Claim.Row.finite S) (Sylvanite.Claim.Row.algebra S)
                        (Sylvanite.Claim.Row.cl S) (Sylvanite.Claim.Row.key S) (Sylvanite.Claim.Row.D S) id (Sylvanite.Claim.QRow.thin Q pk)
                        (Sylvanite.Claim.QRow.pair Q pk π Sylvanite.Impl.Code.noAttempt)) ∧
                @Sylvanite.Impl.Tok.OnceAlways (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.C S) (Sylvanite.Claim.Row.F S) (Sylvanite.Claim.Row.field S)
                  (Sylvanite.Claim.Row.finite S) (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S) (Sylvanite.Claim.Row.key S)
                  (Sylvanite.Claim.Row.D S) id k) ∧
  (Sylvanite.Impl.Tok.Challenges ∧
      Sylvanite.Impl.Tok.InForce ∧ Sylvanite.Impl.Tok.Admission ∧ Sylvanite.Impl.Tok.TestsReturn ∧ Sylvanite.Impl.Tok.MirrorReturns) ∧
    (Sylvanite.Tok.Keys.Selection ∧
        Sylvanite.Impl.Tok.Listed ∧
          Sylvanite.Tok.Keys.MirrorRules ∧
            Sylvanite.Tok.Keys.NoRefusal ∧ (∀ (s g : ℕ), s + g ≤ (86400 : ℕ) → Sylvanite.Tok.Keys.OneKey s g) ∧ Sylvanite.Tok.Keys.UpdatedSound) ∧
      Sylvanite.Tok.Runs.BlindOk ∧
        Sylvanite.Tok.Runs.PostOk ∧
          Sylvanite.Tok.Runs.OneTry ∧ Sylvanite.Tok.Runs.Silent ∧ Sylvanite.Tok.Runs.UrlOk ∧ Sylvanite.Tok.Runs.ShowOk ∧ Sylvanite.Tok.Runs.SiteRule
```

## Sylvanite.Claim.desk

```
(∀ (s : Sylvanite.SuiteId) (k : Sylvanite.Tok.Kind),
    have S : Sylvanite.Claim.Row := Sylvanite.SuiteId.row s;
    Sylvanite.Claim.IsType (Sylvanite.Consts.id (Sylvanite.Claim.Row.C S)) k →
      @Sylvanite.Impl.Tok.TokensInd (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.C S) (Sylvanite.Claim.Row.F S) (Sylvanite.Claim.Row.field S)
          (Sylvanite.Claim.Row.finite S) (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S) (Sylvanite.Claim.Row.key S) (Sylvanite.Claim.Row.D S)
          (sylvanite_core.params.Suite.id (Sylvanite.Claim.Row.rust S)) k (Sylvanite.Claim.Row.plain S) ∧
        ∀ (M : Sylvanite.Quantum.Reg Sylvanite.Bytes),
          @Sylvanite.Impl.Tok.TokensQInd (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.C S) (Sylvanite.Claim.Row.F S) (Sylvanite.Claim.Row.field S)
            (Sylvanite.Claim.Row.finite S) (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S) (Sylvanite.Claim.Row.key S) (Sylvanite.Claim.Row.D S)
            (sylvanite_core.params.Suite.id (Sylvanite.Claim.Row.rust S)) k (Sylvanite.Claim.Row.plain S) M (12 : ℕ)) ∧
  (∀ {Q : Type} {R : Q → Type} {M : Sylvanite.Final.Model Q R} {G : Type} {RG : G → Type} {Λ : Sylvanite.Tok.Keys.Lists} (F : Sylvanite.Tok.Desk.Feed Λ)
      (l : Sylvanite.Tok.Gate.Limits) (D P : ℕ) (k : Sylvanite.Tok.Kind) (Y : Sylvanite.Tok.Desk.Simulation M G RG) (w o : ℕ),
      (86400 : ℕ) ≤ P →
        (Sylvanite.Tok.Desk.OneKey F l D P k Y w o ∧
            Sylvanite.Tok.Desk.Anonymous F l D P k Y ∧
              Sylvanite.Tok.Desk.Crowds F l D P k Y ∧
                Sylvanite.Tok.Desk.Counted F l D P k Y ∧
                  Sylvanite.Tok.Desk.Lasts F l D P k Y ∧
                    Sylvanite.Tok.Desk.OneTry F l D P k Y ∧ Sylvanite.Tok.Desk.Forgets F l D P k Y ∧ Sylvanite.Tok.Desk.Expires F l D P k Y) ∧
          Finite Sylvanite.Tok.Desk.Mem ∧
            Sylvanite.Tok.Desk.StartReads P ∧
              Sylvanite.Tok.Desk.StartBlind D P ∧ Sylvanite.Tok.Desk.OpensBlind D P ∧ Sylvanite.Tok.Desk.GoBlind F l D P k ∧ Sylvanite.Tok.Desk.LeadShows P) ∧
    (∀ {Q : Type} {R : Q → Type} {M : Sylvanite.Final.Model Q R} {Leak Dev : Type} {Λ : Sylvanite.Tok.Keys.Lists} (F : Sylvanite.Tok.Desk.Feed Λ)
        (l : Sylvanite.Tok.Gate.Limits) (D P : ℕ) (k : Sylvanite.Tok.Kind) (ok : sylvanite_tokens.accept.Config → Prop) (code : Aeneas.Std.U8) (one : Dev)
        (short : Sylvanite.Tok.Bytes → Sylvanite.Comp Q R (Option Sylvanite.Tok.Bytes)),
        have Y : Sylvanite.Tok.Desk.Simulation M (Sylvanite.Ind.Core Dev) (Sylvanite.Ind.Core.Ans Leak) :=
          Sylvanite.Tok.Desk.simulation l D P k ok code one short M Leak;
        Sylvanite.Tok.Desk.Reports F l D P k Y ∧ Sylvanite.Tok.Desk.Posts F l D P k Y) ∧
      Sylvanite.Tok.Desk.OneListSound ∧
        Sylvanite.Tok.Desk.PublishedSound ∧
          Sylvanite.Tok.Desk.LawfulAlike ∧
            Sylvanite.Tok.Desk.Dates ∧
              (∀ {T K St Sk E : Type} (I : sylvanite_core.scheme.Scheme T K St Sk E) (code : Aeneas.Std.U8) (k : Sylvanite.Tok.Kind)
                  [inst : sylvanite_core.Hasher] [inst_1 : Sylvanite.Tok.Ind.Secrets], @Sylvanite.Tok.Desk.Rounds k T K St Sk E I code inst inst_1) ∧
                ∀ (O : List Sylvanite.Byte → Sylvanite.Block) [inst : Sylvanite.Hashing O] (code : Aeneas.Std.U8) (k : Sylvanite.Tok.Kind)
                  [inst_1 : Sylvanite.Tok.Ind.Secrets],
                  @Sylvanite.Tok.Desk.Returns k sylvanite_core.scheme.Plain sylvanite_core.api.PublicKey sylvanite_core.api.Session sylvanite_core.api.Server
                    sylvanite_core.api.Evaluator (@Sylvanite.Impl.Scheme.plain O inst) code (@Sylvanite.Hashing.toHasher O inst) inst_1
```

## Sylvanite.Claim.harden

```
∀ (s : Sylvanite.Claim.PwId),
  have S : Sylvanite.Claim.Row := Sylvanite.Claim.PwId.row s;
  ∃ (f : Sylvanite.Claim.Row.Follows S),
    (∃ (g : Sylvanite.Impl.Pw.Given), Sylvanite.Impl.Pw.Given.Shipped (sylvanite_core.params.Suite.id (Sylvanite.Claim.Row.rust S)) g) ∧
      ∀ (g : Sylvanite.Impl.Pw.Given),
        have X : Sylvanite.Impl.Pw.Setting := Sylvanite.Claim.Row.pw S f g;
        have T : Sylvanite.Final.Scheme Sylvanite.Final.Bytes (Sylvanite.Bridge.RB Sylvanite.Final.Bytes Sylvanite.Block) (Option Bool) :=
          Sylvanite.Final.Scheme.mapLeak
            (@Sylvanite.Final.Data.lazySpec (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.C S) (Sylvanite.Claim.Row.F S) (Sylvanite.Claim.Row.field S)
              (Sylvanite.Claim.Row.finite S) (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S) (Sylvanite.Claim.Row.key S) (Sylvanite.Claim.Row.D S))
            Sylvanite.Impl.Code.noAttempt;
        have o : Sylvanite.Pw.Oprf Sylvanite.Final.Rom (Option Bool) := Sylvanite.Claim.Row.plainTerm S (Sylvanite.Impl.Pw.Given.hard g);
        have v : Sylvanite.Pw.Oprf Sylvanite.Final.Rom (Option Bool) := Sylvanite.Claim.Row.verTerm S (Sylvanite.Impl.Pw.Given.hard g);
        have work : Sylvanite.Pw.Budget → ℕ := Sylvanite.Pw.Raid.raidWork ((2 : ℕ) ^ (31 : ℕ)) ((2 : ℕ) ^ (42 : ℕ));
        have slip : Sylvanite.Pw.Budget → ENNReal := Sylvanite.Headline.slipErr Sylvanite.Pw.romErr ((2 : ℕ) ^ (31 : ℕ)) ((2 : ℕ) ^ (42 : ℕ));
        have P : [Sylvanite.Pw.Raid.Channel] → Sylvanite.Pw.Oprf (Sylvanite.Final.rom Sylvanite.Impl.Pw.Bytes Sylvanite.Pw.H) (Option Bool) → Prop :=
          fun [inst : Sylvanite.Pw.Raid.Channel] (o : Sylvanite.Pw.Oprf (Sylvanite.Final.rom Sylvanite.Impl.Pw.Bytes Sylvanite.Pw.H) (Option Bool)) =>
          (@Sylvanite.Impl.Pw.YardPlay.RaidedOnCode inst X (Sylvanite.Final.rom Sylvanite.Impl.Pw.Bytes Sylvanite.Pw.H) Sylvanite.Final.Model.Slices.rom o work
              Sylvanite.Pw.romTwin Sylvanite.Pw.romErr slip fun {α : Type} =>
              @Sylvanite.Pw.Yard.thief inst (Sylvanite.Impl.Pw.Setting.shapes X) (Option Bool) (Sylvanite.Final.rom Sylvanite.Impl.Pw.Bytes Sylvanite.Pw.H) T
                (Sylvanite.Impl.Pw.Given.hard g) α) ∧
            @Sylvanite.Impl.Pw.YardPlay.GuardedOnCode inst X (Sylvanite.Final.rom Sylvanite.Impl.Pw.Bytes Sylvanite.Pw.H) Sylvanite.Final.Model.Slices.rom o
                work Sylvanite.Pw.romTwin Sylvanite.Pw.romErr slip
                (@Sylvanite.Headline.swap (Option Bool) (Sylvanite.Impl.Pw.Given.hard g) (Sylvanite.Impl.Pw.Setting.shapes X) inst
                  (Sylvanite.Final.rom Sylvanite.Impl.Pw.Bytes Sylvanite.Pw.H) T) ∧
              @Sylvanite.Impl.Pw.YardPlay.RaidedOffOnCode inst X (Sylvanite.Final.rom Sylvanite.Impl.Pw.Bytes Sylvanite.Pw.H) Sylvanite.Final.Model.Slices.rom o
                  work Sylvanite.Pw.romTwin Sylvanite.Pw.romErr ∧
                @Sylvanite.Impl.Pw.YardPlay.SealedOffOnCode inst X (Sylvanite.Final.rom Sylvanite.Impl.Pw.Bytes Sylvanite.Pw.H) Sylvanite.Final.Model.Slices.rom
                    o work Sylvanite.Pw.romTwin Sylvanite.Pw.romErr ∧
                  @Sylvanite.Impl.Pw.YardPlay.StretchedOnCode inst X (Sylvanite.Final.rom Sylvanite.Impl.Pw.Bytes Sylvanite.Pw.H)
                    Sylvanite.Final.Model.Slices.rom o (Sylvanite.Pw.Raid.Argon.argWork ((2 : ℕ) ^ (31 : ℕ)) ((2 : ℕ) ^ (42 : ℕ))) Sylvanite.Pw.romTwin
                    Sylvanite.Pw.Raid.Argon.argErr slip fun {α : Type} =>
                    @Sylvanite.Pw.Yard.thiefA inst (Option Bool) (Sylvanite.Final.rom Sylvanite.Impl.Pw.Bytes Sylvanite.Pw.H)
                      (Sylvanite.Impl.Pw.Setting.shapes X) T (Sylvanite.Impl.Pw.Given.hard g) α;
        (@P Sylvanite.Pw.Raid.Channel.closed o ∧
            (Sylvanite.Claim.Row.verifiable S = Bool.true →
              @P Sylvanite.Pw.Raid.Channel.opened v ∧
                ∀ (r : Sylvanite.Pw.Rate) (u t₀ t₁ : ℕ),
                  Sylvanite.Pw.Window (r, r) t₀ t₁ →
                    @Sylvanite.Impl.Pw.YardPlay.KeptOnCode Sylvanite.Pw.Raid.Channel.opened X (Sylvanite.Final.rom Sylvanite.Impl.Pw.Bytes Sylvanite.Pw.H)
                      Sylvanite.Final.Model.Slices.rom (Sylvanite.Pw.Oprf.cap v (Sylvanite.Pw.units (1 : ℕ) r u t₀ t₁)) work Sylvanite.Pw.romTwin
                      Sylvanite.Pw.romErr r u t₀ t₁)) ∧
          (∀ [inst : Sylvanite.Pw.Raid.Channel],
              (∀ (rates : Aeneas.Std.Array sylvanite_pw.quota.Rate (2 : ℕ)#usize) (t : Sylvanite.Final.Bytes) (n : ℕ) (p : ENNReal),
                  List.length t < (2 : ℕ) ^ (20 : ℕ) →
                    have r : Sylvanite.Pw.Rate × Sylvanite.Pw.Rate := Sylvanite.Impl.Pw.ratesV rates;
                    Sylvanite.Impl.Pw.Setting.Same X Sylvanite.Final.Model.Slices.rom (@Sylvanite.Impl.Pw.YardPlay.onGuessing inst X rates t n p)
                        (@Sylvanite.Pw.Yard.guessing inst (Sylvanite.Impl.Pw.Setting.shapes X) r t n p) ∧
                      Sylvanite.Impl.Pw.Setting.Same X Sylvanite.Final.Model.Slices.rom (@Sylvanite.Impl.Pw.YardPlay.onForging inst X rates t n p)
                          (@Sylvanite.Pw.Yard.forging inst (Sylvanite.Impl.Pw.Setting.shapes X) r t n p) ∧
                        (∀ (who : Sylvanite.Impl.Pw.Bytes → Bool) (b : Bool),
                            Sylvanite.Impl.Pw.Setting.Same X Sylvanite.Final.Model.Slices.rom (@Sylvanite.Impl.Pw.YardPlay.onSealed inst X rates t who n p b)
                              (@Sylvanite.Pw.Yard.sealed inst (Sylvanite.Impl.Pw.Setting.shapes X) r t who n p b)) ∧
                          ∀ (off : Bool),
                            Sylvanite.Impl.Pw.Setting.Same X Sylvanite.Final.Model.Slices.rom (@Sylvanite.Impl.Pw.YardPlay.onGuessingOff inst X rates t off n p)
                                (@Sylvanite.Pw.Yard.guessingOff inst (Sylvanite.Impl.Pw.Setting.shapes X) r t off n p) ∧
                              Sylvanite.Impl.Pw.Setting.Same X Sylvanite.Final.Model.Slices.rom
                                  (@Sylvanite.Impl.Pw.YardPlay.onForgingOff inst X rates t off n p)
                                  (@Sylvanite.Pw.Yard.forgingOff inst (Sylvanite.Impl.Pw.Setting.shapes X) r t off n p) ∧
                                ∀ (who : Sylvanite.Impl.Pw.Bytes → Bool) (b : Bool),
                                  Sylvanite.Impl.Pw.Setting.Same X Sylvanite.Final.Model.Slices.rom
                                    (@Sylvanite.Impl.Pw.YardPlay.onSealedOff inst X rates t who off n p b)
                                    (@Sylvanite.Pw.Yard.sealedOff inst (Sylvanite.Impl.Pw.Setting.shapes X) r t who off n p b)) ∧
                (∀ (rate : sylvanite_pw.quota.Rate) (u t₀ t₁ : ℕ),
                    Sylvanite.Pw.Window (Sylvanite.Impl.Pw.rateV rate, Sylvanite.Impl.Pw.rateV rate) t₀ t₁ →
                      have δ : Sylvanite.Pw.Budget → ENNReal := fun (b : Sylvanite.Pw.Budget) => Sylvanite.Pw.romErr (Sylvanite.Pw.Budget.calls b) (work b);
                      @Sylvanite.Impl.Pw.YardPlay.SureOnCode inst X (Sylvanite.Final.rom Sylvanite.Impl.Pw.Bytes Sylvanite.Pw.H)
                          Sylvanite.Final.Model.Slices.rom Bool.false rate u t₀ t₁ o δ o ∧
                        (Sylvanite.Claim.Row.verifiable S = Bool.true →
                          @Sylvanite.Impl.Pw.YardPlay.SureOnCode inst X (Sylvanite.Final.rom Sylvanite.Impl.Pw.Bytes Sylvanite.Pw.H)
                            Sylvanite.Final.Model.Slices.rom Bool.true rate u t₀ t₁ v δ
                            (Sylvanite.Pw.Oprf.cap v (Sylvanite.Pw.units (1 : ℕ) (Sylvanite.Impl.Pw.rateV rate) u t₀ t₁)))) ∧
                  Sylvanite.Impl.Pw.Setting.Same X Sylvanite.Final.Model.Slices.rom (Sylvanite.Impl.Pw.RulesPlay.onCurrent X)
                      (Sylvanite.Pw.Rules.current (Sylvanite.Impl.Pw.Setting.shapes X) Sylvanite.Pw.Rules.shipped) ∧
                    (∀
                        (A :
                          Sylvanite.Pw.Adv (Sylvanite.Final.rom Sylvanite.Impl.Pw.Bytes Sylvanite.Pw.H) (Option Bool) Sylvanite.Pw.Rules.Op
                            Sylvanite.Pw.Rules.Op.Ans Unit),
                        Sylvanite.Impl.Pw.Never Sylvanite.Final.Model.Slices.rom (Sylvanite.Impl.Pw.RulesPlay.onCurrent X) A) ∧
                      @Sylvanite.Impl.Pw.YardPlay.Thrifty inst X (Sylvanite.Final.rom Sylvanite.Impl.Pw.Bytes Sylvanite.Pw.H) Sylvanite.Final.Model.Slices.rom ∧
                        @Sylvanite.Impl.Pw.YardPlay.Drained inst X (Sylvanite.Final.rom Sylvanite.Impl.Pw.Bytes Sylvanite.Pw.H)
                            Sylvanite.Final.Model.Slices.rom ∧
                          (∀ (l : Sylvanite.Claim.Limit),
                              @Sylvanite.Impl.Pw.LimitPlay.Rationed inst X (Sylvanite.Final.rom Sylvanite.Impl.Pw.Bytes Sylvanite.Pw.H)
                                Sylvanite.Final.Model.Slices.rom (Sylvanite.Claim.Limit.T l) (Sylvanite.Claim.Limit.J l) (Sylvanite.Claim.Limit.rate l)
                                (Sylvanite.Claim.Limit.zero l) (Sylvanite.Claim.Limit.n l) (Sylvanite.Claim.Limit.t₀ l) (Sylvanite.Claim.Limit.t₁ l)) ∧
                            (∀ (r : Sylvanite.Pw.Rate × Sylvanite.Pw.Rate) (n : ℕ) (p : ENNReal),
                                Sylvanite.Claim.Row.Spares S (Sylvanite.Impl.Pw.Given.hard g)
                                    (@Sylvanite.Pw.Raid.guessing (Sylvanite.Impl.Pw.Setting.shapes X) inst r Bool.false n p) Sylvanite.Pw.Raid.Op.weights ∧
                                  Sylvanite.Claim.Row.Spares S (Sylvanite.Impl.Pw.Given.hard g)
                                      (@Sylvanite.Pw.Raid.forging (Sylvanite.Impl.Pw.Setting.shapes X) inst r Bool.false n p) Sylvanite.Pw.Raid.Op.weights ∧
                                    (∀ (b : Bool),
                                        Sylvanite.Claim.Row.Spares S (Sylvanite.Impl.Pw.Given.hard g)
                                          (@Sylvanite.Pw.Raid.sealed (Sylvanite.Impl.Pw.Setting.shapes X) inst r Bool.false n p b)
                                          Sylvanite.Pw.Raid.Op.weights) ∧
                                      Sylvanite.Claim.Row.Spares S (Sylvanite.Impl.Pw.Given.hard g)
                                          (Sylvanite.Pw.Game.stretched (@Sylvanite.Pw.Raid.guessing (Sylvanite.Impl.Pw.Setting.shapes X) inst r Bool.true n p))
                                          (Sylvanite.Pw.Weights.stretched Sylvanite.Pw.Raid.Op.weights) ∧
                                        Sylvanite.Claim.Row.Spares S (Sylvanite.Impl.Pw.Given.hard g)
                                            (Sylvanite.Pw.Game.stretched (@Sylvanite.Pw.Raid.forging (Sylvanite.Impl.Pw.Setting.shapes X) inst r Bool.true n p))
                                            (Sylvanite.Pw.Weights.stretched Sylvanite.Pw.Raid.Op.weights) ∧
                                          ∀ (t : Sylvanite.Final.Bytes),
                                            (∀ (off : Bool),
                                                Sylvanite.Claim.Row.Spares S (Sylvanite.Impl.Pw.Given.hard g)
                                                    (@Sylvanite.Pw.Yard.guessingOff inst (Sylvanite.Impl.Pw.Setting.shapes X) r t off n p)
                                                    Sylvanite.Pw.Yard.Op.weights ∧
                                                  Sylvanite.Claim.Row.Spares S (Sylvanite.Impl.Pw.Given.hard g)
                                                      (@Sylvanite.Pw.Yard.forgingOff inst (Sylvanite.Impl.Pw.Setting.shapes X) r t off n p)
                                                      Sylvanite.Pw.Yard.Op.weights ∧
                                                    ∀ (who : Sylvanite.Final.Bytes → Bool) (b : Bool),
                                                      Sylvanite.Claim.Row.Spares S (Sylvanite.Impl.Pw.Given.hard g)
                                                        (@Sylvanite.Pw.Yard.sealedOff inst (Sylvanite.Impl.Pw.Setting.shapes X) r t who off n p b)
                                                        Sylvanite.Pw.Yard.Op.weights) ∧
                                              ∀ (firm : Bool),
                                                Sylvanite.Claim.Row.Spares S (Sylvanite.Impl.Pw.Given.hard g)
                                                  (Sylvanite.Pw.Eye.heeded (@Sylvanite.Pw.Yard.eye inst (Sylvanite.Impl.Pw.Setting.shapes X) r t firm))
                                                  Sylvanite.Pw.Yard.Op.weights) ∧
                              ∀ (α : Type) (o : Sylvanite.Pw.Oprf Sylvanite.Final.Rom (Option Bool)) (b : Sylvanite.Pw.Budget) (T : ℕ),
                                (∀ (η G : Type) (RG : G → Type) (c : Sylvanite.Impl.Pw.CodeGame η G RG α) (w : Sylvanite.Pw.Weights G)
                                    (A : Sylvanite.Pw.Adv Sylvanite.Final.Rom (Option Bool) G RG α),
                                    Sylvanite.Pw.Oprf.Covers o w b T A → Sylvanite.Pw.Oprf.Covers o w b T (Sylvanite.Impl.Pw.CodeGame.clip c A)) ∧
                                  ∀ (r : Sylvanite.Pw.Rate) (u t₀ t₁ : ℕ)
                                    (A :
                                      Sylvanite.Pw.Adv Sylvanite.Final.Rom (Option Bool) (Sylvanite.Pw.Timed Sylvanite.Pw.Yard.Op u t₀ t₁)
                                        (fun (x : Sylvanite.Pw.Timed Sylvanite.Pw.Yard.Op u t₀ t₁) => Sylvanite.Pw.Yard.Op.Ans (Prod.fst x)) α),
                                    Sylvanite.Pw.Oprf.Covers o (Sylvanite.Pw.Weights.timed Sylvanite.Pw.Yard.Op.weights u t₀ t₁) b T A →
                                      Sylvanite.Pw.Oprf.Covers o Sylvanite.Pw.Yard.Op.weights b T
                                        (Sylvanite.Pw.Front.adv (Sylvanite.Pw.Yard.keeper r u t₀ t₁) A)) ∧
            (Sylvanite.Impl.Pw.Given.Shipped (sylvanite_core.params.Suite.id (Sylvanite.Claim.Row.rust S)) g →
              (∀ (sk : Sylvanite.Final.Scheme.SK (Sylvanite.Impl.Pw.Setting.S X)),
                  ∃ (x : Sylvanite.Pw.Shape),
                    Sylvanite.Impl.Pw.Setting.shapes X (Sylvanite.Final.Scheme.ref (Sylvanite.Impl.Pw.Setting.S X) sk) = Option.some x ∧
                      Sylvanite.Pw.Shape.verifiable x = Sylvanite.Claim.Row.verifiable S) ∧
                Sylvanite.Claim.Carries X)
```

## Sylvanite.Claim.hidden

```
∀ (s : Sylvanite.Claim.PwId),
  have S : Sylvanite.Claim.Row := Sylvanite.Claim.PwId.row s;
  ∃ (f : Sylvanite.Claim.Row.Follows S),
    ∀ (g : Sylvanite.Impl.Pw.Given),
      have X : Sylvanite.Impl.Pw.Setting := Sylvanite.Claim.Row.pw S f g;
      (∀ (l : Sylvanite.Claim.Limit),
          Sylvanite.Claim.Limit.Blinds l X Sylvanite.Final.Model.Slices.rom (Sylvanite.Headline.freePlain (Sylvanite.Claim.Row.plain S) (0 : ℕ))
              (Sylvanite.Pw.Harden.rogueWork ((2 : ℕ) ^ (31 : ℕ)) ((2 : ℕ) ^ (42 : ℕ))) (Sylvanite.Pw.romErr (0 : ℕ)) ∧
            (Sylvanite.Claim.Row.verifiable S = Bool.true →
                Sylvanite.Claim.Limit.Undenied l X Sylvanite.Final.Model.Slices.rom (Sylvanite.Headline.freeVer (Sylvanite.Claim.Row.plain S) (0 : ℕ))) ∧
              ∀ (M : Sylvanite.Quantum.Reg Sylvanite.Final.Bytes),
                Sylvanite.Claim.Limit.Blinds l X (Sylvanite.Headline.slicesQ M) (Sylvanite.Pw.qfreeOprf M (Sylvanite.Claim.Row.plain S) Bool.false)
                    (Sylvanite.Pw.Harden.rogueWork (57 : ℕ) ((2 : ℕ) ^ (47 : ℕ))) (Sylvanite.Pw.qromErr (0 : ℕ)) ∧
                  (Sylvanite.Claim.Row.verifiable S = Bool.true →
                    Sylvanite.Claim.Limit.Undenied l X (Sylvanite.Headline.slicesQ M) (Sylvanite.Pw.qfreeOprf M (Sylvanite.Claim.Row.plain S) Bool.true))) ∧
        (∀ (n t : ℕ) (r : sylvanite_pw.quota.Rate),
            Sylvanite.Pw.Window (Sylvanite.Impl.Pw.rateV r, Sylvanite.Impl.Pw.rateV r) (0 : ℕ) t →
              ∃ (l : Sylvanite.Claim.Limit),
                Sylvanite.Claim.Limit.n l = n ∧ Sylvanite.Claim.Limit.rate l = r ∧ Sylvanite.Claim.Limit.t₀ l = (0 : ℕ) ∧ Sylvanite.Claim.Limit.t₁ l = t) ∧
          Sylvanite.Impl.Pw.AccountPlay.OnCode X Sylvanite.Final.Model.Slices.rom (Sylvanite.Headline.freePlain (Sylvanite.Claim.Row.plain S) (0 : ℕ))
              (Sylvanite.Pw.Harden.rogueWork ((2 : ℕ) ^ (31 : ℕ)) ((2 : ℕ) ^ (42 : ℕ))) (Sylvanite.Headline.accountErr Sylvanite.Pw.romErr) ∧
            (∀ (M : Sylvanite.Quantum.Reg Sylvanite.Final.Bytes),
                Sylvanite.Impl.Pw.AccountPlay.OnCode X (Sylvanite.Headline.slicesQ M) (Sylvanite.Pw.qfreeOprf M (Sylvanite.Claim.Row.plain S) Bool.false)
                  (Sylvanite.Pw.Harden.rogueWork (57 : ℕ) ((2 : ℕ) ^ (47 : ℕ))) (Sylvanite.Headline.accountErr Sylvanite.Pw.qromErr)) ∧
              Sylvanite.Impl.Pw.ProbePlay.OnCode X Sylvanite.Final.Model.Slices.rom Sylvanite.Headline.probeWork Sylvanite.Headline.probeRom ∧
                (∀ (M : Sylvanite.Quantum.Reg Sylvanite.Final.Bytes),
                    Sylvanite.Impl.Pw.ProbePlay.OnCode X (Sylvanite.Headline.slicesQ M) Sylvanite.Headline.probeWork Sylvanite.Headline.probeQrom) ∧
                  Sylvanite.Impl.Pw.ProbePlay.Refilled X Sylvanite.Final.Model.Slices.rom Sylvanite.Headline.probeWork Sylvanite.Headline.probeRom ∧
                    (∀ (M : Sylvanite.Quantum.Reg Sylvanite.Final.Bytes),
                        Sylvanite.Impl.Pw.ProbePlay.Refilled X (Sylvanite.Headline.slicesQ M) Sylvanite.Headline.probeWork Sylvanite.Headline.probeQrom) ∧
                      Sylvanite.Pw.Account.Told ∧
                        Sylvanite.Pw.Probe.Drawn ∧
                          ∀ (M : Sylvanite.Final.Model Sylvanite.Final.Bytes Sylvanite.Pw.H) (N : Sylvanite.Final.Model.Slices M),
                            (∀ (r : Option Sylvanite.Pw.Account.Ref), Sylvanite.Pw.Account.Unsplit (Sylvanite.Impl.Pw.Setting.shapes X) r) ∧
                              Sylvanite.Pw.Account.Unmarked (Sylvanite.Impl.Pw.Setting.shapes X) ∧
                                (∀ (l : Sylvanite.Claim.Limit), Sylvanite.Claim.Limit.Plays l X N) ∧
                                  Sylvanite.Impl.Pw.Setting.Same X N (Sylvanite.Impl.Pw.AccountPlay.onPorter X)
                                      (Sylvanite.Pw.Clients.game (Sylvanite.Pw.Account.clients (Sylvanite.Impl.Pw.Setting.shapes X))) ∧
                                    ∀ (b : Bool) (j : Bool → Sylvanite.Pw.Probe.Watch → Bool),
                                      Sylvanite.Impl.Pw.Setting.Same X N (Sylvanite.Impl.Pw.ProbePlay.onProbe X b j)
                                        (Sylvanite.Pw.Probe.probing (Sylvanite.Impl.Pw.Setting.shapes X) b j)
```

## Sylvanite.Claim.uc

```
∀ (s : Sylvanite.SuiteId),
  let S : Sylvanite.Claim.Row := Sylvanite.SuiteId.row s;
  have id : Aeneas.Std.U8 := sylvanite_core.params.Suite.id (Sylvanite.Claim.Row.rust S);
  @Sylvanite.Impl.Code.Frugal (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.C S) (Sylvanite.Claim.Row.F S) (Sylvanite.Claim.Row.field S)
      (Sylvanite.Claim.Row.finite S) (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S) (Sylvanite.Claim.Row.key S) (Sylvanite.Claim.Row.D S) id ∧
    (∀ (free : Sylvanite.Final.Bytes → Prop) (Leak : Type) (E : Sylvanite.Final.Uc.Env Sylvanite.Final.Rom free Leak Bool),
        (∀ (m : ℕ), Sylvanite.Final.Uc.sealed m (Sylvanite.Final.Uc.pinned E) = Sylvanite.Final.Uc.pinned (Sylvanite.Final.Uc.sealed m E)) ∧
          (∀ (n : Sylvanite.Final.Count),
              Sylvanite.Final.Within E Sylvanite.Final.Uc.Call.srvCalls Sylvanite.Final.Uc.Call.cliCalls n →
                Sylvanite.Final.Within (Sylvanite.Final.Uc.pinned E) Sylvanite.Final.Uc.Call.srvCalls Sylvanite.Final.Uc.Call.cliCalls n) ∧
            ∀ (w : Sylvanite.Final.Uc.Call free → ℕ) (n : ℕ),
              Sylvanite.Final.Model.Calls E w n → Sylvanite.Final.Model.Calls (Sylvanite.Final.Uc.pinned E) w n) ∧
      @Sylvanite.Impl.Code.SimulatesSealed (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.C S) (Sylvanite.Claim.Row.F S) (Sylvanite.Claim.Row.field S)
          (Sylvanite.Claim.Row.finite S) (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S) (Sylvanite.Claim.Row.key S) (Sylvanite.Claim.Row.D S) id ⋯
          (Sylvanite.Claim.Row.plain S) ∧
        (Sylvanite.Params.nMain (Sylvanite.Claim.Row.P S) = (1 : ℕ) →
            @Sylvanite.Impl.Code.Simulates (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.C S) (Sylvanite.Claim.Row.F S) (Sylvanite.Claim.Row.field S)
              (Sylvanite.Claim.Row.finite S) (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S) (Sylvanite.Claim.Row.key S) (Sylvanite.Claim.Row.D S) id
              ⋯ (Sylvanite.Claim.Row.plain S)) ∧
          (Sylvanite.Claim.Row.verifiable S = Bool.true →
              @Sylvanite.Impl.Code.SimulatesVerifiable (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.C S) (Sylvanite.Claim.Row.F S)
                (Sylvanite.Claim.Row.field S) (Sylvanite.Claim.Row.finite S) (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S)
                (Sylvanite.Claim.Row.key S) (Sylvanite.Claim.Row.D S) id ⋯ (Sylvanite.Claim.Row.plain S)) ∧
            (Sylvanite.Params.nMain (Sylvanite.Claim.Row.P S) = (1 : ℕ) →
              ∀ (twice : Bool) (h : (O : List Sylvanite.Byte → Sylvanite.Block) → Sylvanite.Hashing O) (free : Sylvanite.Final.Bytes → Prop),
                (∀ (b : Sylvanite.Final.Bytes), free b → Sylvanite.Final.Uc.Untouched (Sylvanite.Claim.Row.C S) b) →
                  @Sylvanite.Final.Uc.Jkx.Fig3 (Option Bool)
                    (Sylvanite.Consts.suite (Sylvanite.Claim.Row.C S)
                      (@Sylvanite.proofs (Sylvanite.Claim.Row.P S) (Sylvanite.Consts.hashes (Sylvanite.Claim.Row.C S)) (Sylvanite.Claim.Row.F S)
                        (Sylvanite.Claim.Row.field S) (Sylvanite.Claim.Row.finite S) (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S)
                        (Sylvanite.Claim.Row.key S)))
                    ⋯ free (Sylvanite.Impl.Code.ucReal (Sylvanite.Claim.Row.D S) id twice h) (Sylvanite.Claim.Row.spec S)
                    (Sylvanite.Final.Uc.Simulator.mapLeak Sylvanite.Impl.Code.noAttempt
                      (@Sylvanite.Final.Data.ucSim (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.C S) (Sylvanite.Claim.Row.F S) (Sylvanite.Claim.Row.field S)
                        (Sylvanite.Claim.Row.finite S) (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S) (Sylvanite.Claim.Row.key S)
                        (Sylvanite.Claim.Row.D S)))
                    (Sylvanite.Claim.Row.setup S)
                    (@Sylvanite.Final.Data.ucRed (Sylvanite.Claim.Row.P S) (Sylvanite.Claim.Row.C S) (Sylvanite.Claim.Row.F S) (Sylvanite.Claim.Row.field S)
                      (Sylvanite.Claim.Row.finite S) (Sylvanite.Claim.Row.algebra S) (Sylvanite.Claim.Row.cl S) (Sylvanite.Claim.Row.key S)
                      (Sylvanite.Claim.Row.D S) (Option Bool) Sylvanite.Impl.Code.noAttempt free)
                    (Sylvanite.Claim.Row.plain S) (Sylvanite.Claim.Row.Allowed S) fun (t : ℕ) =>
                    Sylvanite.SuiteId.runFails s (0 : ℕ) ((2 : ℕ) ^ (42 : ℕ)) + (↑t : ENNReal) ^ (2 : ℕ) / (2 : ENNReal) ^ (445 : ℕ))
```
