import Sylvanite.Spec.Leak.Extra
/-! Simulators, reductions and claims for `S.addLeak E`. -/
open ENNReal
namespace Sylvanite.Final
open Model Scheme Tell
section
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {Leak Leak' : Type}
  (E : View → Comp Q R (Leak → Leak')) {S : Scheme Q R Leak}

@[reducible] def Scheme.ClientSim.addLeak (X : S.ClientSim) : (S.addLeak E).ClientSim :=
  { X with
    St := X.St × Mark
    start := fun k t l => Prod.map id (Option.map (Prod.map id (·, t.length, l, false))) <$>
      completed E (.blind t.length l) (X.start k t l)
    finish := fun st r => (fun o => ((o.1, o.2.1), o.2.2, st.2.1, st.2.2.1, true)) <$>
      completed E (.finalize st.2 r) ((fun o => (o.1.1, o.1.2, o.2)) <$> X.finish st.1 r) }

@[reducible] def Scheme.Last.addLeak (L : S.Last) : (S.addLeak E).Last :=
  { L with
    point := fun k => L.point k.1
    permit := fun r t n => completed E (.value t.length n) (L.permit r t n)
    verdict := fun r t n m b => (fun l => (· l) <$> E (.check t.length n m)) =<< L.verdict r t n m b }

variable {M : Model Q R} {M' : Model Q' R'}

/-- Runs `E` with the hash calls answered by the simulator. -/
def Simulator.complete (Y : Simulator M M' Leak) (vs : List View) (s : Y.σ) :
    M'.Adv Triple (fun _ => Option Bytes) (List (Leak → Leak') × Y.σ) :=
  (vs.mapM E).sim (fun q => Y.step (.inl (.inr q))) s

/-- The simulator that completes its leakage from what it is asked and what it answers. -/
def Simulator.addLeak (Y : Simulator M M' Leak) : Simulator M M' Leak' where
  σ := Y.σ × Srvs
  init := (Y.init, [], [])
  step
    | .inl q, (y, s) => (fun o => (o.1, o.2, s)) <$> Y.step (.inl q) y
    | .inr (.corrupt i), (y, s) => (fun o => (o.1, o.2, s)) <$> Y.step (.inr (.corrupt i)) y
    | .inr (.respond i t r), (y, s) => (fun o => (o.1, o.2, s)) <$> Y.step (.inr (.respond i t r)) y
    | .inr (.accept i t r), (y, s) => do
      let (fs, y) ← Y.complete E [.request (s.key i).1 t r] y
      (fun o => ((fill fs o.1.1, o.1.2), o.2, s)) <$> Y.step (.inr (.accept i t r)) y
    | .inr (.key src), (y, s) => do
      let (r, y) ← Y.step (.inr (.key src)) y
      (fun o => ((fill o.1 r.1, r.2), o.2, s.1 ++ [r.2], s.2)) <$> Y.complete E [.keyGen] y
    | .inr (.upkeep i), (y, s) => do
      let (r, y) ← Y.step (.inr (.upkeep i)) y
      (fun o => ((fill o.1 r.1, r.2), o.2, s)) <$> Y.complete E [.upkeep (s.key i).1 (s.key i).2] y
    | .inr (.permit i t n), (y, s) => do
      let (r, y) ← Y.step (.inr (.permit i t n)) y
      (fun o => ((fill o.1 r.1, r.2), o.2, s)) <$> Y.complete E [.value t.length n] y
    | .inr (.verdict i t n m b), (y, s) => do
      let (r, y) ← Y.step (.inr (.verdict i t n m b)) y
      (fun o => (fill o.1 r, o.2, s)) <$> Y.complete E [.check t.length n m] y
    | .inr (.session i t l), (y, s) => do
      let (r, y) ← Y.step (.inr (.session i t l)) y
      (fun o => ((fill o.1 r.1, r.2), o.2, s)) <$> Y.complete E (session s i t l r.2.1 r.2.2.1) y
    | .inr (.start i t l), (y, s) => do
      let (r, y) ← Y.step (.inr (.start i t l)) y
      (fun o => ((fill o.1 r.1, r.2), o.2, s.1, started t l r.2 s.2)) <$> Y.complete E (opening s i t l) y
    | .inr (.finish j resp), (y, s) => do
      let (r, y) ← Y.step (.inr (.finish j resp)) y
      (fun o => ((fill o.1 r.1, r.2), o.2, s.1, closed j r.1 s.2)) <$> Y.complete E (closing j resp s.2) y

/-- `Tell.srv.told`, except that a request is looked at before it is sent. -/
def toldFirst {α} (A : M.Adv Srv (Srv.Ans Leak') α) : M.Adv Srv (Srv.Ans Leak) α :=
  Prod.fst <$> wrap (fun
    | .eval i t req, s => do
      let f ← alone (hon (E (.request (Srvs.key s i).1 t req)))
      (fun r => ((fill [f] r.1, r.2), s)) <$> call (RG := Srv.Ans Leak) (.eval i t req)
    | q, s => do
      let r ← call (RG := Srv.Ans Leak) q
      let fs ← alone (hon ((srv.views q r s).mapM E))
      pure (srv.attach q fs r, srv.next q r s)) A (([], []) : Srvs)
end

variable {Leak : Type} {Z : Suite} [Nonempty (Fin Z.P.m)]
  (c : ℕ) (Γ : Play Rom Leak) (S : Scheme Bytes (Bridge.RB Bytes Block) Leak) (X : S.ClientSim)
  (L : S.Last) (Y : Simulator Rom Rom Leak) (C : Z.Setup) (k : Numbers)

/-- The forgers that the reductions build. -/
structure Forgers (Z : Suite) (Leak : Type) where
  (omu omuAll : ℕ → Rom.Adv Srv (Srv.Ans Leak) Forgery → Z.OmuAdv)
  prf : ℕ → Rom.Adv Srv (Srv.Ans Leak) Bool → Z.OmuAdv
  pw : ℕ → ℕ → ℝ≥0∞ → Rom.Adv Pw (Pw.Ans Leak) Bytes → Z.OmuAdv

noncomputable def Reductions.told {Leak' : Type} (red : Reductions Z Leak)
    (E : View → Comp Bytes (Bridge.RB Bytes Block) (Leak → Leak')) : Forgers Z Leak' where
  omu u A := red.omu u (srv.told E A)
  omuAll u A := red.prf u (S.omu (srv.told E A))
  prf u A := red.prf u (toldFirst E A)
  pw u g p A := red.pw u g p ((Tell.pw S.nOut).told E A)

variable (red : Forgers Z Leak)

/-- `Secure`, with `c` more hash calls counted for each check of a request and `8 c` for a key. -/
structure SecureAt : Prop where
  /-- The free parts of the games mean what they should, for every hash function. -/
  laws : ∀ H, S.Consistent H ∧ S.Verifies H ∧ X.Names H ∧ X.NamesShort H ∧ ∀ sk t x,
    ((S.evaluate sk t x).eval H).map Prod.snd =
      ((L.point sk t x).eval H).map (Option.map fun q => L.out q (H q))
  /-- One-more unforgeability, without direct evaluations or honest sessions. -/
  omu : ∀ A n T, AtServers A n → 0 < n.key → n.value = 0 → n.session = 0 → n.close = 0 →
    (n.told c).work ≤ T →
    Γ.servers (S.omu A) ≤ k.server (against C (red.omu n.key A)) n.key T ∧
      Uses C (red.omu n.key A) T n.eval n.check
  poprf : ∀ A n T, AtServers A n → 0 < n.key → (n.told c).work + 6 * (n.told c).hash ≤ T →
    gap (Γ.servers A) (S.ideal Y A true) ≤
      k.server (against C (red.prf n.key A)) n.key T + k.client n.session T ∧
      Uses C (red.prf n.key A) T n.eval (n.told c).hash
  /-- One-more unforgeability with all calls. -/
  omuAll : ∀ A n T, AtServers A n → 0 < n.key → (n.told c).work + 6 * (n.told c).hash ≤ T →
    Γ.servers (S.omu A) ≤
      k.server (against C (red.omuAll n.key A)) n.key T + k.client n.session T ∧
      Uses C (red.omuAll n.key A) T n.eval (n.told c).hash
  password : ∀ g p A n T, Within A Pw.srvCalls Pw.cliCalls n → 0 < n.key →
    (n.told c).work + 6 * (n.told c).hash ≤ T →
    Γ.pw g p A ≤ p + k.server (against C (red.pw n.key g p A)) n.key T + k.client n.session T +
      k.client n.start T ∧ Uses C (red.pw n.key g p A) T n.eval (n.told c).hash
  popriv1 : ∀ A n T, Within A Pop1.calls (fun _ => []) n → (n.told c).work ≤ T →
    gap (Γ.servers (Prod.fst <$> wrap (trans false) A ()))
      (Γ.servers (Prod.fst <$> wrap (trans true) A ())) ≤ 2 * k.client n.session T
  priv : ∀ A n T, AtClients A n → (n.told c).work ≤ T →
    gap (Γ.clients ⊤ (Prod.fst <$> wrap (leftRight false) A []))
      (Γ.clients ⊤ (Prod.fst <$> wrap (leftRight true) A [])) ≤ 2 * k.client n.start T
  sim : ∀ lim A n T, AtClients A n → (n.told c).work ≤ T →
    gap (Γ.clients lim A) ((S.simulated X false).withClients lim A true) ≤ k.client n.start T
  key : ∀ A n T, AtClients A n → (n.told c).work ≤ T → Γ.key A ≤ k.client 0 T

/-- `Verifiable`, likewise. -/
structure VerifiableAt : Prop where
  verif : ∀ (R : ℕ) A n T, AtClients A n → (n.told c).work + 2 ^ 14 * n.finish + R ≤ T →
    Γ.verif R A ≤ R / 2 ^ k.e + k.client n.start T
  uniq : ∀ (R : ℕ) A n T, AtClients A n → (n.told c).work + 2 ^ 14 * n.finish + R ≤ T →
    Γ.uniq R A ≤ R / 2 ^ k.e + k.client n.start T
  exact : ∀ (R : ℕ) A n T, AtClients A n → (n.told c).work + R ≤ T →
    gap (Γ.clients R A) ((S.simulated X true).withClients R A true) ≤
      R / 2 ^ k.e + k.client n.start T
  popriv2 : ∀ (R : ℕ) A n T, Within A (fun _ => []) Pop2.calls n → (n.told c).work + R ≤ T →
    gap (Γ.clients R (Prod.fst <$> wrap (pairs false) A ([], fun _ => none)))
      (Γ.clients R (Prod.fst <$> wrap (pairs true) A ([], fun _ => none))) ≤
      R / 2 ^ k.e + 2 * k.client n.start T
  batch : ∀ (R m b b' : ℕ) A n T, b < m → b' < m → Within A (fun _ => []) Batch.calls n →
    (n.told c).work + R ≤ T →
    gap (Γ.clients R (Prod.fst <$> wrap (batch m b) A {}))
      (Γ.clients R (Prod.fst <$> wrap (batch m b') A {})) ≤ R / 2 ^ k.e + 2 * k.client n.start T
  /-- The inputs are drawn from `D`, with one length for each head. -/
  unlink : ∀ (R m : ℕ) (D : Head → PMF Bytes) (len : Head → ℕ) A n T,
    (∀ h, ∀ x ∈ (D h).support, x.length = len h) → Within A (fun _ => []) Unlink.calls n →
    (n.told c).work + R ≤ T →
    Γ.clients R ((fun o => decide (o.2.hidden = some o.1)) <$> wrap (unlink D S.nOut m) A {}) ≤
      (m : ℝ≥0∞)⁻¹ + (R / 2 ^ k.e + k.client n.start T)

end Sylvanite.Final
