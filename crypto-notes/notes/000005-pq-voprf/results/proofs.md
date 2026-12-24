# Proofs of the claims

The theorems from which lean/Sylvanite/Solution proves each claim.

| Claim | Module | Theorems |
|---|---|---|
| Claim.fips | Proof.Impl.HashInst | shipped_shake |
| Claim.fips | Proof.Math.Hash | Hash.shakeBlock_bits |
| Claim.correct | Proof.Headline | SuiteId.apiSecure, SuiteId.shipped |
| Claim.correct | Proof.HeadlineKeccakTrace | SuiteId.perm_traced |
| Claim.correct | Proof.HeadlineOptions | SuiteId.options |
| Claim.correct | Proof.HeadlineTrace | SuiteId.apiTraced |
| Claim.correct | Proof.Impl.Api | Impl.Api.api_verified |
| Claim.correct | Proof.Impl.ApiLen | SuiteId.lengths |
| Claim.correct | Proof.Impl.Bridge | Impl.Bridge.bridge_verified, Impl.Bridge.module_plain |
| Claim.correct | Proof.Impl.Claims.PwCalls | Impl.Pw.HardenCall.runs |
| Claim.correct | Proof.Impl.Final.Suites | SuiteId.code |
| Claim.correct | Proof.Impl.NumbersPd | SuiteId.pd |
| Claim.correct | Proof.Impl.NumbersShape | SuiteId.same, SuiteId.shape |
| Claim.correct | Proof.Impl.Pw.Limit | Impl.Pw.limit_enrolled, Impl.Pw.limit_verified |
| Claim.correct | Proof.Impl.SchemePlain | Impl.Scheme.plain_verified |
| Claim.correct | Proof.Impl.Verified | SuiteId.verified |
| Claim.correct | Proof.Math.Numbers.Table | Numbers.tableLean_B192, Numbers.tableLean_P192T, Numbers.tableLean_V192, Numbers.tableLean_V192T, Numbers.table_B192, Numbers.table_P192T, Numbers.table_V192, Numbers.table_V192T |
| Claim.correct | Spec.Lemmas.Math.Nizk.ClientSuites | Nizk.cl_B192_ok, Nizk.cl_P192T_ok, Nizk.cl_V192T_ok, Nizk.cl_V192_ok |
| Claim.correct | Spec.Protocol | Params.primeq |
| Claim.correct | Spec.Suite | SuiteId.fits, SuiteId.instFactIrreducibleHSubPolynomialZModQPHPowNatXDegCoeRingHomCOfNat, SuiteId.instNonemptyFinMPSuite, SuiteId.proofFits |
| Claim.ct | Proof.Impl.Claims.Calls | Claim.secretCalls_ct |
| Claim.ct | Proof.Leak.Marks | SuiteId.marked, SuiteId.shipped_marks |
| Claim.ct | Proof.Leak.MarksAll | SuiteId.shipped_marksAll |
| Claim.ct | Spec.Suite | SuiteId.fits, SuiteId.proofFits |
| Claim.fault | Proof.HeadlineFault | Headline.latch, Headline.sums |
| Claim.fault | Proof.Impl.Api | SuiteId.api, SuiteId.api_noPanic |
| Claim.fault | Proof.Impl.Fault | Impl.Api.tolerates |
| Claim.fault | Proof.Impl.SumChecked | Impl.Sum.joined |
| Claim.live | Proof.Headline | SuiteId.apiDefined, SuiteId.apiLive, SuiteId.apiSecure, SuiteId.returns |
| Claim.live | Proof.HeadlineDefinedTrace | SuiteId.defined_traced, SuiteId.q_defined_traced |
| Claim.live | Proof.HeadlineQLists | SuiteId.q_code_prf_red |
| Claim.live | Proof.HeadlineQLive | SuiteId.q_correctness_code, SuiteId.q_defined, SuiteId.q_liveness_code |
| Claim.live | Proof.HeadlineQTraced | SuiteId.q_final_stop |
| Claim.live | Proof.Impl.Final.Live | Impl.Code.lintegral_rom |
| Claim.live | Proof.Math.Final.DefinedPop | Final.Scheme.within_failing |
| Claim.live | Proof.Math.Final.TransferFamily | Final.mean.congr_simp |
| Claim.live | Proof.Math.Protocol.ByteTheorems | SuiteId.correct |
| Claim.live | Proof.Math.Quantum.ListSuites | SuiteId.tags |
| Claim.live | Proof.Math.Quantum.PubSuites | SuiteId.tries_pos |
| Claim.live | Proof.Math.Quantum.QDefined | Final.aims_failing, Final.ideal_le |
| Claim.live | Spec.Final.QDefined | Final.QDefined.real |
| Claim.live | Spec.Leak.Defined | Final.DefinedIn.real |
| Claim.live | Spec.Protocol | Params.primeq |
| Claim.live | Spec.Suite | SuiteId.instFactIrreducibleHSubPolynomialZModQPHPowNatXDegCoeRingHomCOfNat, SuiteId.instNonemptyFinMPSuite |
| Claim.omu | Proof.Headline | SuiteId.apiSecure |
| Claim.omu | Spec.Final.Claims | Final.Secure.omu |
| Claim.omu | Spec.Protocol | Params.primeq |
| Claim.omu | Spec.Suite | SuiteId.instFactIrreducibleHSubPolynomialZModQPHPowNatXDegCoeRingHomCOfNat, SuiteId.instNonemptyFinMPSuite |
| Claim.prf | Proof.Headline | SuiteId.apiSecure |
| Claim.prf | Proof.HeadlineSim | SuiteId.simulator |
| Claim.prf | Spec.Final.Claims | Final.Secure.omuAll, Final.Secure.password, Final.Secure.poprf |
| Claim.prf | Spec.Protocol | Params.primeq |
| Claim.prf | Spec.Suite | SuiteId.instFactIrreducibleHSubPolynomialZModQPHPowNatXDegCoeRingHomCOfNat, SuiteId.instNonemptyFinMPSuite |
| Claim.priv | Proof.Headline | SuiteId.apiSecure |
| Claim.priv | Proof.HeadlineCrowd | SuiteId.crowd |
| Claim.priv | Proof.HeadlineLoads | SuiteId.loadsAlike |
| Claim.priv | Spec.Final.Claims | Final.Secure.key, Final.Secure.laws, Final.Secure.popriv1, Final.Secure.priv, Final.Secure.sim |
| Claim.priv | Spec.Protocol | Params.primeq |
| Claim.priv | Spec.Suite | SuiteId.instFactIrreducibleHSubPolynomialZModQPHPowNatXDegCoeRingHomCOfNat, SuiteId.instNonemptyFinMPSuite |
| Claim.ver | Proof.Headline | SuiteId.apiVerifiable |
| Claim.ver | Proof.HeadlineCrowd | SuiteId.crowd, SuiteId.crowd_unlink |
| Claim.ver | Proof.HeadlineUnlink | SuiteId.unlink |
| Claim.ver | Spec.Final.Claims | Final.Verifiable.batch, Final.Verifiable.exact, Final.Verifiable.popriv2, Final.Verifiable.uniq, Final.Verifiable.unlink, Final.Verifiable.verif |
| Claim.ver | Spec.Protocol | Params.primeq |
| Claim.ver | Spec.Suite | SuiteId.instFactIrreducibleHSubPolynomialZModQPHPowNatXDegCoeRingHomCOfNat |
| Claim.qomu | Proof.HeadlineQLists | SuiteId.q_code_search_red |
| Claim.qomu | Proof.HeadlineQRed | SuiteId.q_code_red |
| Claim.qomu | Proof.Math.Quantum.PubSuites | SuiteId.tries_pos |
| Claim.qomu | Spec.Protocol | Params.primeq |
| Claim.qomu | Spec.Suite | SuiteId.instFactIrreducibleHSubPolynomialZModQPHPowNatXDegCoeRingHomCOfNat |
| Claim.qprf | Proof.HeadlineQLists | SuiteId.q_code_prf_red, SuiteId.q_code_search_red |
| Claim.qprf | Proof.Math.Quantum.ListSuites | SuiteId.tags |
| Claim.qprf | Proof.Math.Quantum.PubSuites | SuiteId.tries_pos |
| Claim.qprf | Spec.Protocol | Params.primeq |
| Claim.qprf | Spec.Suite | SuiteId.instFactIrreducibleHSubPolynomialZModQPHPowNatXDegCoeRingHomCOfNat |
| Claim.qpriv | Proof.HeadlineCrowd | SuiteId.q_crowd, SuiteId.q_crowd_unlink |
| Claim.qpriv | Proof.HeadlineLoads | SuiteId.loadsAlike |
| Claim.qpriv | Proof.HeadlineUnlinkQ | SuiteId.q_unlink |
| Claim.qpriv | Proof.Impl.Final.QClaims | Impl.Code.qholds |
| Claim.qpriv | Proof.Impl.Final.Suites | SuiteId.code |
| Claim.qpriv | Proof.Math.Quantum.QSuites | SuiteId.qprivate, SuiteId.qverifiable |
| Claim.qpriv | Spec.Final.QClaims | Final.QPrivate.key, Final.QPrivate.laws, Final.QPrivate.popriv1, Final.QPrivate.priv, Final.QPrivate.sim |
| Claim.qpriv | Spec.Protocol | Params.primeq |
| Claim.qpriv | Spec.Suite | SuiteId.instFactIrreducibleHSubPolynomialZModQPHPowNatXDegCoeRingHomCOfNat |
| Claim.traced | Proof.HeadlineLeakSim | SuiteId.leak_simulator |
| Claim.traced | Proof.HeadlineQTraced | SuiteId.q_final, SuiteId.q_final_seek, SuiteId.q_final_stop, SuiteId.q_final_verifiable |
| Claim.traced | Proof.HeadlineTrace | SuiteId.apiTraced, SuiteId.traced_verifiable |
| Claim.traced | Proof.HeadlineUnlink | SuiteId.unlink_traced |
| Claim.traced | Proof.HeadlineUnlinkQ | SuiteId.q_unlink_traced |
| Claim.traced | Proof.Math.Quantum.ListSuites | SuiteId.tags |
| Claim.traced | Spec.Protocol | Params.primeq |
| Claim.traced | Spec.Suite | SuiteId.instFactIrreducibleHSubPolynomialZModQPHPowNatXDegCoeRingHomCOfNat, SuiteId.instNonemptyFinMPSuite |
| Claim.perm | Proof.HeadlineDefinedTrace | SuiteId.perm_defined_traced |
| Claim.perm | Proof.HeadlineKeccak | Headline.sponge, SuiteId.perm_code, SuiteId.perm_code_verifiable, SuiteId.perm_defined, SuiteId.perm_live_code |
| Claim.perm | Proof.HeadlineKeccakTrace | SuiteId.perm_traced, SuiteId.perm_traced_verifiable |
| Claim.perm | Proof.HeadlineUnlink | SuiteId.perm_unlink_traced |
| Claim.perm | Spec.Protocol | Params.primeq |
| Claim.perm | Spec.Suite | SuiteId.instFactIrreducibleHSubPolynomialZModQPHPowNatXDegCoeRingHomCOfNat, SuiteId.instNonemptyFinMPSuite |
| Claim.time | Proof.HeadlineQLists | Headline.q_lists_prf, Headline.q_lists_runs, Headline.q_lists_runs_prf, Headline.q_lists_table |
| Claim.time | Proof.HeadlineQRed | Headline.q_red_runs |
| Claim.time | Proof.HeadlineQTraced | SuiteId.q_final_adds, SuiteId.q_final_ops |
| Claim.time | Proof.HeadlineUcQRed | Headline.uc_red_runs |
| Claim.time | Proof.Impl.Final.Claims | Impl.Code.apiPlay_eq |
| Claim.time | Proof.Impl.Final.Suites | SuiteId.code |
| Claim.time | Proof.Impl.ReduceSharpSuites | SuiteId.sharpRates |
| Claim.time | Proof.Impl.ReduceSpongeSharp | Cost.Sharp.perm |
| Claim.time | Proof.Math.Sponge.Lazy | Final.carries, Final.exactPrice_le |
| Claim.time | Spec.Final.QClaimsRed | Final.Thin.Frugal.counts |
| Claim.time | Spec.Final.QClaimsRedPrf | Final.Thin.FrugalM.counts |
| Claim.time | Spec.Lemmas.Math.Final.LazyCosts | SuiteId.lazySizes |
| Claim.time | Spec.Lemmas.Math.Final.LengthsMore | SuiteId.small |
| Claim.time | Spec.Lemmas.Math.Oracle.Basic | Comp.Cost.mono_weight |
| Claim.time | Spec.Math.Final.LazyNear | SuiteId.lazyFits |
| Claim.time | Spec.Math.Quantum.PrfEffDefs | Suite.QPrf.instNonemptyEntR |
| Claim.time | Spec.Math.Quantum.TableDefs | Quantum.instNonemptySumR |
| Claim.time | Spec.Protocol | Params.primep, Params.primeq |
| Claim.time | Spec.QuantumExp | Final.QPrf.instNonemptyInR |
| Claim.time | Spec.QuantumRed | Final.Thin.Uses.meas, Final.Thin.Uses.ops, Final.Thin.Uses.queries, Final.Thin.Uses.quiet, Final.Thin.Uses.start, Final.Thin.Uses.syms |
| Claim.time | Spec.QuantumThin | ProofSys.Thin.neD, Quantum.Carve.dom_dom |
| Claim.time | Spec.Suite | SuiteId.fits, SuiteId.instFactIrreducibleHSubPolynomialZModQPHPowNatXDegCoeRingHomCOfNat, SuiteId.proofFits |
| Claim.ind | Proof.HeadlineInd | SuiteId.ind, SuiteId.perm_ind, SuiteId.q_ind |
| Claim.client | Proof.HeadlineIndShipped | SuiteId.q_shipped_ind, SuiteId.shipped_ind |
| Claim.tok | Proof.HeadlineTokens | Headline.tokens_one_key, SuiteId.q_tokens_shipped, SuiteId.tokens_correct, SuiteId.tokens_shipped |
| Claim.tok | Proof.HeadlineTokensKeccak | SuiteId.tokens_once |
| Claim.tok | Proof.HeadlineTokensQLists | SuiteId.q_tokens_red |
| Claim.tok | Proof.Impl.Tokens.ClientLocal | Impl.Tok.Cl.rust_blindOk, Impl.Tok.Cl.rust_oneTry, Impl.Tok.Cl.rust_postOk, Impl.Tok.Cl.rust_showOk, Impl.Tok.Cl.rust_silent, Impl.Tok.Cl.rust_urlOk |
| Claim.tok | Proof.Impl.Tokens.DirKeys | Impl.Tok.mirror_rules, Impl.Tok.no_refusal, Impl.Tok.selection |
| Claim.tok | Proof.Impl.Tokens.InForce | Impl.Tok.admission, Impl.Tok.challenges, Impl.Tok.in_force, Impl.Tok.listed, Impl.Tok.mirror_returns, Impl.Tok.tests_return |
| Claim.tok | Proof.Impl.Tokens.Lists | Impl.Tok.updated_sound |
| Claim.tok | Proof.Impl.Tokens.MachineCalls | Impl.Tok.Cl.c_allows |
| Claim.tok | Spec.Protocol | Params.primeq |
| Claim.tok | Spec.Suite | SuiteId.instFactIrreducibleHSubPolynomialZModQPHPowNatXDegCoeRingHomCOfNat, SuiteId.instNonemptyFinMPSuite |
| Claim.desk | Proof.HeadlineTokensDesk | SuiteId.q_tokens_ind, SuiteId.tokens_ind |
| Claim.desk | Proof.HeadlineTokensDeskFeeds | Headline.tokens_feeds |
| Claim.desk | Proof.HeadlineTokensDeskKinds | Headline.tokens_desk_kinds, Headline.tokens_desk_lead, Headline.tokens_desk_reports |
| Claim.desk | Proof.Impl.Tokens.DeskEnds | Tok.Desk.returns_plain |
| Claim.desk | Proof.Impl.Tokens.DeskRounds | Tok.Desk.rounds |
| Claim.harden | Proof.HeadlinePasswordsCode | Headline.pw_code_shapes |
| Claim.harden | Proof.HeadlinePasswordsPorterCapped | SuiteId.web_open_capped_code |
| Claim.harden | Proof.HeadlinePasswordsPorterLive | Headline.pw_porter_covers, SuiteId.porter_open_sure_code, SuiteId.porter_sure_code |
| Claim.harden | Proof.HeadlinePasswordsPorterOffline | SuiteId.web_offline_code, SuiteId.web_open_offline_code |
| Claim.harden | Proof.HeadlinePasswordsPorterRaid | SuiteId.web_open_raid_code, SuiteId.web_raid_code |
| Claim.harden | Proof.HeadlinePasswordsPorterSealed | SuiteId.web_open_sealed_code, SuiteId.web_sealed_code |
| Claim.harden | Proof.HeadlinePasswordsPorterSealedOffline | SuiteId.web_open_sealed_offline_code, SuiteId.web_sealed_offline_code |
| Claim.harden | Proof.HeadlinePasswordsPorterStretched | SuiteId.web_open_stretched_code, SuiteId.web_stretched_code |
| Claim.harden | Proof.Impl.Final.Suites | SuiteId.code |
| Claim.harden | Proof.Impl.Pw.Api | Impl.Pw.uniformDigest_eq, SuiteId.brief |
| Claim.harden | Proof.Impl.Pw.Clip | Impl.Pw.CodeGame.clip_covers |
| Claim.harden | Proof.Impl.Pw.LimitMoreJoined | Impl.Pw.LimitPlay.rationed |
| Claim.harden | Proof.Impl.Pw.PorterCurrent | Impl.Pw.RulesPlay.current_code, Impl.Pw.RulesPlay.current_same |
| Claim.harden | Proof.Impl.Pw.YardCode | Impl.Pw.YardPlay.yard_code |
| Claim.harden | Proof.Impl.Pw.YardDrained | Impl.Pw.YardPlay.drained |
| Claim.harden | Proof.Impl.Pw.YardOffCode | Impl.Pw.YardPlay.yardOff_code |
| Claim.harden | Proof.Impl.Pw.YardQuota | Impl.Pw.YardPlay.thrifty |
| Claim.harden | Proof.Impl.Pw.YardSealedCode | Impl.Pw.YardPlay.kept_code |
| Claim.harden | Proof.Impl.Pw.YardSealedOff | Impl.Pw.YardPlay.keptOff_code |
| Claim.harden | Proof.Impl.Pw.YardStorySuites | Impl.Pw.YardStory.porter_carried_code |
| Claim.harden | Proof.Math.Final.AverageRom | Final.Model.Pointwise.fixed, Final.Model.Pointwise.rom |
| Claim.harden | Proof.Math.Passwords.Sealed.Lin | Pw.Yard.sealed_linear |
| Claim.harden | Proof.Math.Passwords.Sure.YardUses | Pw.Sure.at_capped, Pw.Sure.at_of, Pw.Sure.at_plain |
| Claim.harden | Proof.Math.Passwords.Yard.Lin | Pw.Yard.forging_linear, Pw.Yard.guessing_linear |
| Claim.harden | Proof.Math.Passwords.YardOff.Lin | Pw.Yard.forgingOff_linear, Pw.Yard.guessingOff_linear |
| Claim.harden | Proof.Math.Passwords.YardOff.SealedLin | Pw.Yard.sealedOff_linear |
| Claim.harden | Proof.Math.Uc.SecureSuites | SuiteId.oneInput, SuiteId.simulates, SuiteId.simulatesVerifiable |
| Claim.harden | Spec.Claims.Hardening | Claim.Limit.empty |
| Claim.harden | Spec.Claims.Suite | Claim.Row.columns |
| Claim.harden | Spec.Code.Pw.Suites | Impl.Pw.Given.short |
| Claim.harden | Spec.Math.Passwords.InstBase | Pw.outside_of_free |
| Claim.harden | Spec.Protocol | Params.primeq |
| Claim.harden | Spec.Suite | SuiteId.instFactIrreducibleHSubPolynomialZModQPHPowNatXDegCoeRingHomCOfNat, SuiteId.instNonemptyFinMPSuite |
| Claim.hidden | Proof.HeadlinePasswordsAccounts | Headline.pw_accounts_code, Headline.pw_accounts_kinds, Headline.pw_q_accounts_code |
| Claim.hidden | Proof.HeadlinePasswordsIndWebProbe | Headline.pw_probe_code, Headline.pw_q_probe_code |
| Claim.hidden | Proof.HeadlinePasswordsLimitedNoted | Headline.pw_q_rogue_free_limited, Headline.pw_rogue_free_limited |
| Claim.hidden | Proof.Impl.Final.Suites | SuiteId.code |
| Claim.hidden | Proof.Impl.Pw.AccountPlays | Impl.Pw.AccountPlay.account_code |
| Claim.hidden | Proof.Impl.Pw.Api | Impl.Pw.uniformDigest_eq, SuiteId.brief |
| Claim.hidden | Proof.Impl.Pw.LimitBlindApi | Impl.Pw.LimitBlind.oblivious_limited_code, Impl.Pw.LimitBlind.onCode, Impl.Pw.LimitBlind.unveiled_limited_code |
| Claim.hidden | Proof.Impl.Pw.LimitRaidApi | Impl.Pw.LimitPlay.binding_limited_code, Impl.Pw.LimitPlay.rogue_limited_code |
| Claim.hidden | Proof.Impl.Pw.LimitRaidJoined | Impl.Pw.LimitPlay.undenied |
| Claim.hidden | Proof.Impl.Pw.PlaySim | Impl.Pw.clip_cost |
| Claim.hidden | Proof.Impl.Pw.WebProbe | Impl.Pw.ProbePlay.probe_code |
| Claim.hidden | Proof.Impl.Pw.WebProbeQuota | Impl.Pw.ProbePlay.OnCode.refilled |
| Claim.hidden | Proof.Math.Passwords.LinHarden | Pw.Harden.binding_linear, Pw.Harden.denying_linear |
| Claim.hidden | Proof.Math.Passwords.WebProbeDrawn | Pw.Probe.drawn |
| Claim.hidden | Spec.Claims.Hardening | Claim.Limit.empty, Claim.Limit.window |
| Claim.hidden | Spec.Passwords.Budget | Pw.Weights.Bounds.calls, Pw.Weights.Bounds.hash, Pw.Weights.Bounds.keys, Pw.Weights.Bounds.own, Pw.Weights.Bounds.pos, Pw.Weights.Bounds.thefts |
| Claim.hidden | Spec.Passwords.LimitBlind | Pw.Harden.Blinded.binding |
| Claim.hidden | Spec.Protocol | Params.primeq |
| Claim.hidden | Spec.Suite | SuiteId.instFactIrreducibleHSubPolynomialZModQPHPowNatXDegCoeRingHomCOfNat |
| Claim.uc | Proof.Impl.Final.Suites | SuiteId.code |
| Claim.uc | Proof.Impl.Uc | Impl.Code.frugal, Impl.Code.simulates, Impl.Code.simulatesSealed, Impl.Code.simulatesVerifiable, Impl.Code.ucReal_eq |
| Claim.uc | Proof.Math.Live.EndSuites | SuiteId.correctness |
| Claim.uc | Proof.Math.Uc.FrugalSuites | SuiteId.simulatesSealed, SuiteId.ucFrugal |
| Claim.uc | Proof.Math.Uc.JkxClaim | Final.Uc.Jkx.Inert.mapLeak, Final.Uc.Jkx.Runs.mapLeak, Final.Uc.Jkx.fig3 |
| Claim.uc | Proof.Math.Uc.JkxCode | Final.Uc.Std.inert, Final.Uc.Std.runs |
| Claim.uc | Proof.Math.Uc.Pinned | Final.Uc.calls_pinned, Final.Uc.sealed_pinned, Final.Uc.within_pinned |
| Claim.uc | Proof.Math.Uc.Secure | Final.Uc.Supplies.real_eq |
| Claim.uc | Proof.Math.Uc.SecureSuites | SuiteId.simulates, SuiteId.simulatesVerifiable, SuiteId.supplies |
| Claim.uc | Proof.Math.Uc.Tie | Final.Uc.real_mapLeak |
| Claim.uc | Spec.Lemmas.Math.Uc.Secure | Final.Uc.Supplies.prime |
| Claim.uc | Spec.Math.Uc.InstSuites | SuiteId.std |
| Claim.uc | Spec.Protocol | Params.primep, Params.primeq |
| Claim.uc | Spec.Suite | SuiteId.instFactIrreducibleHSubPolynomialZModQPHPowNatXDegCoeRingHomCOfNat, SuiteId.instNonemptyFinMPSuite |
