import Sylvanite.Spec.Final.Play
import Sylvanite.Spec.Final.Simulator
import Sylvanite.Spec.Final.Unlink
import Sylvanite.Spec.Reductions
import Sylvanite.Spec.Lemmas.Math.Protocol.ConcreteSmall
/-!
The form of the claims in the classical random-oracle model. `Γ` gives the winning
probabilities, of the specification or of the code; `S` is the specification, which supplies the
challengers' constants and the ideal worlds. `T` bounds the adversary's hash calls plus the calls of
the honest parties that it sets in motion, where a whole stream counts as one call.
-/
open ENNReal
namespace Sylvanite.Final
open Model Scheme

noncomputable abbrev Rom := rom Bytes (Bridge.RB Bytes Block)

/-- The distance between two probabilities. -/
noncomputable def gap (a b : ℝ≥0∞) : ℝ≥0∞ := (a - b) ⊔ (b - a)

/-- Numbers of calls: hash; key, upkeep, eval, value, check, session or start, and finish at the
servers; load, start and finish at the clients. -/
structure Count where
  (hash key upkeep eval value check session close load start finish : ℕ)

def Count.work (n : Count) : ℕ :=
  n.hash + 2 ^ 43 * (n.key + n.upkeep) + 2 ^ 12 * (n.eval + n.load) + 2 ^ 5 * (n.value + n.check) +
    2 ^ 40 * (n.session + n.start) + 2 ^ 9 * (n.close + n.finish) + 2 ^ 10

variable {G : Type} {RG : G → Type} {α Leak : Type} {M : Model Bytes (Bridge.RB Bytes Block)}

/-- `A` stays within `n`, when each of its calls `q` stands for the server calls `s q` and the
client calls `c q`. -/
structure Within (A : M.Adv G RG α) (s : G → List Srv) (c : G → List (Cli Unit)) (n : Count) :
    Prop where
  hash : Model.Hashes A n.hash
  key : Calls A (fun q => ((s q).map Srv.wKey).sum) n.key
  upkeep : Calls A (fun q => ((s q).map Srv.wUpkeep).sum) n.upkeep
  eval : Calls A (fun q => ((s q).map Srv.wEval).sum) n.eval
  value : Calls A (fun q => ((s q).map Srv.wValue).sum) n.value
  check : Calls A (fun q => ((s q).map Srv.wCheck).sum) n.check
  session : Calls A (fun q => ((s q).map Srv.wSession).sum) n.session
  close : Calls A (fun q => ((s q).map Srv.wFinish).sum) n.close
  load : Calls A (fun q => ((c q).map Cli.wLoad).sum) n.load
  start : Calls A (fun q => ((c q).map Cli.wStart).sum) n.start
  finish : Calls A (fun q => ((c q).map Cli.wFinish).sum) n.finish

abbrev AtServers {RG' : Srv → Type} (A : M.Adv Srv RG' α) := Within A ([·]) fun _ => []
def Cli.shape {I} : Cli I → Cli Unit
  | .load l => .load l | .start k t _ => .start k t () | .finish j r => .finish j r
abbrev AtClients {I} {RG' : Cli I → Type} (A : M.Adv (Cli I) RG' α) :=
  Within A (fun _ => []) ([·.shape])

def Pop1.calls : Pop1 → List Srv
  | .srv q => [q] | .trans i t x₀ x₁ => [.session i t x₀ true, .session i t x₁ true]
def Pop2.calls : Pop2 → List (Cli Unit)
  | .load l => [.load l] | .req k k' t .. => [.start k t (), .start k' t ()]
  | .fin j _ r => [.finish j r]
def Batch.calls : Batch → List (Cli Unit)
  | .load l => [.load l] | .start _ t a => [.start (a 0).1 t ()] | .finish j r => [.finish j r]
  | .reveal _ => []
def Unlink.calls : Unlink → List (Cli Unit)
  | .load l => [.load l] | .start k t _ => [.start k t ()] | .finish j r => [.finish j r] | _ => []
def Pw.srvCalls : Pw → List Srv
  | .srv q => [q] | .steal i t => [.value i t []] | .watch i t => [.session i t [] false]
  | .start i t => [.start i t []] | _ => []
def Pw.cliCalls : Pw → List (Cli Unit) | .cli q => [q] | _ => []

/-- For each kind of adversary and a bound on its number of keys, a forger against one key of the
protocol with typed hash functions (Spec/Games). -/
structure Reductions (Z : Suite) (Leak : Type) where
  omu : ℕ → Rom.Adv Srv (Srv.Ans Leak) Forgery → Z.OmuAdv
  prf : ∀ {α : Type}, ℕ → Rom.Adv Srv (Srv.Ans Leak) α → Z.OmuAdv
  pw : ℕ → ℕ → ℝ≥0∞ → Rom.Adv Pw (Pw.Ans Leak) Bytes → Z.OmuAdv

/-- The constants in the bounds of a suite. -/
structure Numbers where
  /-- The loss of the reduction, the bits of privacy per session and the bits of soundness per
  rejected response. -/
  K : ℝ≥0∞
  (b e : ℕ)

variable {Z : Suite} [Nonempty (Fin Z.P.m)]

/-- The programs of Spec/Reductions for the forger `F`, with the extractor and simulators of `C`. -/
abbrev against (C : Z.Setup) (F : Z.OmuAdv) : Z.Setup := { C with A := F }

/-- The sum of the advantages of `C`: against Module-LWE with CBD(2) secrets and errors, in two shapes with the
weights `m` and `(e + 1) m`, and against the power-residue PRF. -/
noncomputable def assumed (C : Z.Setup) : ℝ≥0∞ :=
  Z.P.m * mlweAdv Z.P (Consts.cbdElt Z.P) (Fin Z.P.n) (Suite.oneColumn Z.P (Consts.cbdElt Z.P) C.redB)
    + (Z.P.e + 1) * Z.P.m * mlweAdv Z.P (Consts.cbdElt Z.P) (Fin Z.P.n ⊕ Fin Z.P.m)
      (Suite.oneColumn Z.P (Consts.cbdElt Z.P) C.redUV)
    + prfAdv Z.P C.redPrf

/-- The bound for servers with `u` keys. -/
noncomputable def Numbers.server (k : Numbers) (C : Z.Setup) (u T : ℕ) : ℝ≥0∞ :=
  u * (k.K * (assumed C + T / 2 ^ num(level)) + T ^ 2 / 2 ^ num(digestBits - 6) + 1 / 2 ^ 200)

/-- The cost of simulating `q` client sessions. -/
noncomputable def Numbers.client (k : Numbers) (q T : ℕ) : ℝ≥0∞ :=
  q / 2 ^ k.b + 4 * T / 2 ^ num(level) + T ^ 2 / 2 ^ num(digestBits - 8)

/-- The forger makes at most `T` hash calls, `e` requests and `v` tests. The PRF is asked at most once for each slot
and each output of a request, once for each test, and once more. -/
def Uses (C : Z.Setup) (F : Z.OmuAdv) (T e v : ℕ) : Prop :=
  F.Bounded T e v ∧ (against C F).redPrf.QBound ((2 * Z.P.nMain + Z.P.nChk) * e + v + 1)

variable (Γ : Play Rom Leak) (S : Scheme Bytes (Bridge.RB Bytes Block) Leak) (X : S.ClientSim)
  (L : S.Last) (Y : Simulator Rom Rom Leak) (C : Z.Setup) (red : Reductions Z Leak) (k : Numbers)

/-- What holds in all suites. -/
structure Secure : Prop where
  /-- The free parts of the games mean what they should, for every hash function. -/
  laws : ∀ H, S.Consistent H ∧ S.Verifies H ∧ X.Names H ∧ X.NamesShort H ∧ ∀ sk t x,
    ((S.evaluate sk t x).eval H).map Prod.snd =
      ((L.point sk t x).eval H).map (Option.map fun q => L.out q (H q))
  /-- One-more unforgeability, without direct evaluations or honest sessions. -/
  omu : ∀ A n T, AtServers A n → 0 < n.key → n.value = 0 → n.session = 0 → n.close = 0 →
    n.work ≤ T →
    Γ.servers (S.omu A) ≤ k.server (against C (red.omu n.key A)) n.key T ∧
      Uses C (red.omu n.key A) T n.eval n.check
  poprf : ∀ A n T, AtServers A n → 0 < n.key → n.work + 6 * n.hash ≤ T →
    gap (Γ.servers A) (S.ideal Y A true) ≤
      k.server (against C (red.prf n.key A)) n.key T + k.client n.session T ∧
      Uses C (red.prf n.key A) T n.eval n.hash
  /-- One-more unforgeability with all calls. -/
  omuAll : ∀ A n T, AtServers A n → 0 < n.key → n.work + 6 * n.hash ≤ T →
    Γ.servers (S.omu A) ≤
      k.server (against C (red.prf n.key (S.omu A))) n.key T + k.client n.session T ∧
      Uses C (red.prf n.key (S.omu A)) T n.eval n.hash
  password : ∀ g p A n T, Within A Pw.srvCalls Pw.cliCalls n → 0 < n.key →
    n.work + 6 * n.hash ≤ T →
    Γ.pw g p A ≤ p + k.server (against C (red.pw n.key g p A)) n.key T + k.client n.session T +
      k.client n.start T ∧ Uses C (red.pw n.key g p A) T n.eval n.hash
  popriv1 : ∀ A n T, Within A Pop1.calls (fun _ => []) n → n.work ≤ T →
    gap (Γ.servers (Prod.fst <$> wrap (trans false) A ()))
      (Γ.servers (Prod.fst <$> wrap (trans true) A ())) ≤ 2 * k.client n.session T
  priv : ∀ A n T, AtClients A n → n.work ≤ T →
    gap (Γ.clients ⊤ (Prod.fst <$> wrap (leftRight false) A []))
      (Γ.clients ⊤ (Prod.fst <$> wrap (leftRight true) A [])) ≤ 2 * k.client n.start T
  sim : ∀ lim A n T, AtClients A n → n.work ≤ T →
    gap (Γ.clients lim A) ((S.simulated X false).withClients lim A true) ≤ k.client n.start T
  key : ∀ A n T, AtClients A n → n.work ≤ T → Γ.key A ≤ k.client 0 T

/-- What holds in the verifiable suites, when clients stop after `R` errors. -/
structure Verifiable : Prop where
  verif : ∀ (R : ℕ) A n T, AtClients A n → n.work + 2 ^ 14 * n.finish + R ≤ T →
    Γ.verif R A ≤ R / 2 ^ k.e + k.client n.start T
  uniq : ∀ (R : ℕ) A n T, AtClients A n → n.work + 2 ^ 14 * n.finish + R ≤ T →
    Γ.uniq R A ≤ R / 2 ^ k.e + k.client n.start T
  exact : ∀ (R : ℕ) A n T, AtClients A n → n.work + R ≤ T →
    gap (Γ.clients R A) ((S.simulated X true).withClients R A true) ≤
      R / 2 ^ k.e + k.client n.start T
  popriv2 : ∀ (R : ℕ) A n T, Within A (fun _ => []) Pop2.calls n → n.work + R ≤ T →
    gap (Γ.clients R (Prod.fst <$> wrap (pairs false) A ([], fun _ => none)))
      (Γ.clients R (Prod.fst <$> wrap (pairs true) A ([], fun _ => none))) ≤
      R / 2 ^ k.e + 2 * k.client n.start T
  batch : ∀ (R m b b' : ℕ) A n T, b < m → b' < m → Within A (fun _ => []) Batch.calls n →
    n.work + R ≤ T →
    gap (Γ.clients R (Prod.fst <$> wrap (batch m b) A {}))
      (Γ.clients R (Prod.fst <$> wrap (batch m b') A {})) ≤ R / 2 ^ k.e + 2 * k.client n.start T
  /-- The inputs are drawn from `D`, with one length for each head. -/
  unlink : ∀ (R m : ℕ) (D : Head → PMF Bytes) (len : Head → ℕ) A n T,
    (∀ h, ∀ x ∈ (D h).support, x.length = len h) → Within A (fun _ => []) Unlink.calls n →
    n.work + R ≤ T →
    Γ.clients R ((fun o => decide (o.2.hidden = some o.1)) <$> wrap (unlink D S.nOut m) A {}) ≤
      (m : ℝ≥0∞)⁻¹ + (R / 2 ^ k.e + k.client n.start T)

end Sylvanite.Final
