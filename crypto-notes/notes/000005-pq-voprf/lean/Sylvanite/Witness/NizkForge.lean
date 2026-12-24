import Sylvanite.Witness.NizkKey
import Sylvanite.Proof.Math.Final.Lengths
import Sylvanite.Proof.Math.Final.Core
/-!
Cheating provers in one form: the verifier's own commitment code with other messages and another
rule for the nonce. What they achieve holds for every hash function, except that they may restart.
-/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Witness.Cheat
open Nizk Privacy Final Merkle

variable {St Wit Coins Msg Part Leaf X D : Type} {m : Type → Type*} [Monad m]

/-- The verifier without the comparison of the root. The opened leaves then play no part. -/
def verifyNoRoot (P : Iop St Wit Coins Msg Part Leaf X) (O : Oracle m St Msg Leaf D X) (st : St)
    (π : Proof Msg Part D) : m Bool := do
  let h₀ ← O.hash (.init st)
  let h₁ ← O.hash (.root h₀ π.rt)
  let hx ← Iop.replay O h₁ [] π.msgs
  let x ← O.xof (.query hx.1 π.nonce)
  match P.pos x with
  | none => pure false
  | some S => pure (decide (π.msgs.length = P.n) && decide (π.parts.length = S.length) &&
      P.grind x && P.check st π.msgs hx.2)

/-- A prover for the verifier `V` that sends `msg` and takes the first nonce that passes `gr`. -/
def aim (V : Iop St Wit Coins Msg Part Leaf X) (msg : St → Wit → Coins → List X → Msg)
    (gr : X → Bool) : Iop St Wit Coins Msg Part Leaf X := { V with msg := msg, grind := gr }

variable {V : Iop St Wit Coins Msg Part Leaf X} {msg : St → Wit → Coins → List X → Msg}
  {gr : X → Bool} {st : St} {w : Wit}

/-- Every nonce that passes `gr` passes the verifier's grinding test, and the messages pass the last test whenever they
pass the tests of the rounds. -/
def Passes (V : Iop St Wit Coins Msg Part Leaf X) (msg : St → Wit → Coins → List X → Msg)
    (gr : X → Bool) (st : St) (w : Wit) : Prop :=
  (∀ x, gr x = true → V.grind x = true) ∧ ∀ c xs, xs.length = V.n →
    (∀ i < V.n, V.ok st (((aim V msg gr).transcript st w c xs).take (i + 1)) (xs.take (i + 1)) = true) →
    V.final st ((aim V msg gr).transcript st w c xs) xs = true

/-- The verifier rebuilds the committed leaves at the positions that the prover lets it open. -/
def Opens (V : Iop St Wit Coins Msg Part Leaf X) (msg : St → Wit → Coins → List X → Msg)
    (gr : X → Bool) (st : St) (w : Wit) : Prop :=
  ∀ c xs, xs.length = V.n →
    (∀ i < V.n, V.ok st (((aim V msg gr).transcript st w c xs).take (i + 1)) (xs.take (i + 1)) = true) →
    ∀ x S, gr x = true → V.pos x = some S → ∀ i ∈ S,
      V.derive st ((aim V msg gr).transcript st w c xs) xs i (V.part (V.leaf st w c i)) = V.leaf st w c i

variable [Inhabited D] [DecidableEq D]

theorem aim_accepts (hp : Passes V msg gr st w)
    (hpos : ∀ x S, V.pos x = some S → S ≠ [] ∧ S.Pairwise (· < ·) ∧ ∀ i ∈ S, i < 2 ^ V.logN)
    (O : Oracle Id St Msg Leaf D X) {c π} (e : ((aim V msg gr).prove O st w c).run = some π) :
    π.msgs.length = V.n ∧ (verifyNoRoot V O st π).run = true ∧
      (Opens V msg gr st w → (V.verify O st π).run = true) := by
  set P := aim V msg gr
  simp only [Iop.prove, Id.run_bind] at e
  split at e
  · cases e
  rename_i h ms xs hr
  rw [Id.run_bind] at e
  split at e
  · cases e
  rename_i nonce x hn
  split at e
  · cases e
  rename_i S hS
  obtain rfl := Option.some.inj e
  obtain ⟨h1, h2, h3, t, h4, h5⟩ := P.rounds_some O (xs := []) (by simp) hr
  obtain ⟨hx, hg, -⟩ := P.findNonce_some O hn
  obtain rfl : t = ms := by simpa [Iop.transcript] using h4.symm
  have hlen : xs.length = V.n := (by simpa using h2 : _ = P.n)
  have hok : ∀ i < V.n, V.ok st ((P.transcript st w c xs).take (i + 1)) (xs.take (i + 1)) = true := by
    rw [← h1, ← hlen]; exact h3
  have hf := hp.2 c xs hlen hok
  have hS' : V.pos x = some S := hS
  obtain ⟨p1, p2, p3⟩ := hpos x S hS
  have hl : t.length = V.n := by rw [h1]; simpa using hlen
  have hc : V.check st t xs = true := by
    simp only [Iop.check, Bool.and_eq_true, List.all_eq_true, List.mem_range]
    exact ⟨fun i hi => h3 i (by omega), by rw [h1]; exact hf⟩
  refine ⟨hl, ?_, fun ho => ?_⟩
  · simp only [verifyNoRoot, Id.run_bind, h5, ← hx, hS', Id.run_pure]
    simp [hl, hc, hp.1 x hg]
  have hd := ho c xs hlen hok x S hg hS
  simp only [Iop.verify, Id.run_bind, h5, ← hx, hS', mapM_id, Id.run_pure]
  have hop : (S.zip (S.map fun i => P.part (P.leaf st w c i))).map (fun ip =>
      (ip.1, (O.hash (.leaf (2 ^ V.logN + ip.1) (V.derive st t xs ip.1 ip.2))).run)) =
      S.map fun i => (i, (P.hashLeaves O (P.leaf st w c)).run.getD i default) := by
    rw [show S.zip (S.map fun i => P.part (P.leaf st w c i)) =
      S.map fun i => (i, P.part (P.leaf st w c i)) by simpa using List.zip_map' (f := id) (l := S),
      List.map_map]
    refine List.map_congr_left fun i hi => ?_
    have := p3 i hi
    have e := hd i hi
    change V.derive st (P.transcript st w c xs) xs i (P.part (P.leaf st w c i)) = P.leaf st w c i at e
    simp [Iop.hashLeaves, h1, e, show P.logN = V.logN from rfl, this]
  rw [hop]
  have hrt := root_complete (fun i a b => (O.hash (.node i a b)).run) V.logN
    (fun i => (P.hashLeaves O (P.leaf st w c)).run.getD i default) p1 p2 p3
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨hl, by simp⟩, hp.1 x hg⟩, hrt⟩, hc⟩

omit [Inhabited D] [DecidableEq D] in
theorem eval_verifyNoRoot (H : ∀ q, Ans St Msg Leaf D X q) (st π) :
    (verifyNoRoot V romOracle st π).eval H = PMF.pure (verifyNoRoot V (funOracle H) st π).run := by
  have h := rel_eval H
  refine (simEval H).bind (h.hash _) fun _ => (simEval H).bind (h.hash _) fun _ =>
    (simEval H).bind (h.replay ..) fun _ => (simEval H).bind (h.xof _) fun x => ?_
  split <;> exact (simEval H).pure _

/-- A verifier as the proof systems of the protocol run it. -/
abbrev Verifier (St Msg Part Leaf X : Type) :=
  St → Proof Msg Part Digest → Comp (Q St Msg Leaf Digest) (Ans St Msg Leaf Digest X) Bool

/-- The whole verifier, as `Iop.toSys` runs it. -/
def whole (V : Iop St Wit Coins Msg Part Leaf X) : Verifier St Msg Part Leaf X := fun st π =>
  if π.msgs.length = V.n then V.verify romOracle st π else pure false

def rootless (V : Iop St Wit Coins Msg Part Leaf X) : Verifier St Msg Part Leaf X := fun st π =>
  if π.msgs.length = V.n then verifyNoRoot V romOracle st π else pure false

variable [Fintype Coins] [Nonempty Coins]

/-- The prover with fresh coins. -/
noncomputable def forger (P : Iop St Wit Coins Msg Part Leaf X) (st : St) (w : Wit) :
    Comp (Q St Msg Leaf Digest) (Ans St Msg Leaf Digest X) (Option (Proof Msg Part Digest)) :=
  Comp.coin (U Coins) >>= P.prove romOracle st w

variable [Fintype X] [Nonempty X] [DecidableEq (Q St Msg Leaf Digest)]

/-- `G` makes proofs of `st` that `A` accepts and that have the property `ok`, under every hash
function. From a table of at most `T` entries it fails with probability at most `ε`. -/
structure Forges (A : Verifier St Msg Part Leaf X) (ok : Proof Msg Part Digest → Prop)
    (G : Comp (Q St Msg Leaf Digest) (Ans St Msg Leaf Digest X) (Option (Proof Msg Part Digest)))
    (st : St) (T : ℕ) (ε : ℝ≥0∞) : Prop where
  accepts : ∀ H π, May H G (some π) → Gives H (A st π) true ∧ ok π
  fails : ∀ L : Log _ (Ans St Msg Leaf Digest X), L.length ≤ T →
    Pr (G.run (ro (unif _)) L) (fun o => o.1 = none) ≤ ε

theorem Forges.mono {A ok ok' G T ε ε'} (h : Forges (X := X) (Leaf := Leaf) (Msg := Msg) (Part := Part) A ok G st T ε)
    (ho : ∀ π, ok π → ok' π) (he : ε ≤ ε') : Forges A ok' G st T ε' :=
  ⟨fun H π e => ⟨(h.accepts H π e).1, ho _ (h.accepts H π e).2⟩, fun L hL => (h.fails L hL).trans he⟩

/-- The proof has an encoding, with at most `l` paths of siblings. -/
def Sendable {St' : Type} (c : Codec St' Msg Leaf Part) (l logN : ℕ) (π : Proof Msg Part Digest) : Prop :=
  c.Wf l π ∧ π.sibs.length ≤ l * logN

theorem of_may {P : Iop St Wit Coins Msg Part Leaf X} {H π} (e : May H (forger P st w) (some π)) :
    ∃ c, (P.prove (funOracle H) st w c).run = some π := by
  rw [May, forger, eval_bind] at e
  obtain ⟨c, -, e⟩ := (PMF.mem_support_bind_iff ..).1 e
  rw [eval_prove] at e
  exact ⟨c, ((PMF.mem_support_pure_iff ..).1 e).symm⟩

variable [Inhabited X] [Inhabited Msg] [Inhabited Leaf]

/-- The bound on restarts. -/
theorem aim_fails {p₀ φp : ℝ≥0∞} {φ : ℕ → ℝ≥0∞}
    (hfresh : ∀ st w i ℓ, Pr (U Coins) (fun c => V.leaf st w c i = ℓ) ≤ p₀)
    (hφ : ∀ c (xs : List X), xs.length < V.n → Pr (U X) (fun x =>
      V.ok st ((aim V msg gr).transcript st w c (xs ++ [x])) (xs ++ [x]) = false) ≤ φ xs.length)
    (hp : Pr (U X) (fun x => gr x = true ∧ V.pos x = none) ≤ φp * Pr (U X) fun x => gr x = true)
    {T} (L : Log _ (Ans St Msg Leaf Digest X)) (hL : L.length ≤ T) :
    Pr ((forger (aim V msg gr) st w).run (ro (unif _)) L) (fun o => o.1 = none) ≤
      ∑ i ∈ Finset.range V.n, φ i + (Pr (U X) (fun x => gr x = false) ^ V.maxNonce + φp)
        + (T + 1 : ℕ) * (p₀ + (Fintype.card Digest : ℝ≥0∞)⁻¹) :=
  (freshOnly (P := aim V msg gr) hfresh).restart_le st w hφ hp L hL

theorem aim_sound (hp : Passes V msg gr st w)
    (hpos : ∀ x S, V.pos x = some S → S ≠ [] ∧ S.Pairwise (· < ·) ∧ ∀ i ∈ S, i < 2 ^ V.logN)
    {H π} (e : May H (forger (aim V msg gr) st w) (some π)) :
    Gives H (rootless V st π) true ∧ (Opens V msg gr st w → Gives H (whole V st π) true) := by
  obtain ⟨c, e⟩ := of_may e
  obtain ⟨h1, h2, h3⟩ := aim_accepts hp hpos _ e
  exact ⟨by rw [Gives, rootless, if_pos h1, eval_verifyNoRoot, h2],
    fun ho => by rw [Gives, whole, if_pos h1, eval_verify, h3 ho]⟩

theorem aim_sendable {c : Codec St Msg Leaf Part} {l} (hn : V.n = c.n) (hm : V.maxNonce ≤ 2 ^ 32)
    (hl : ∀ x S, V.pos x = some S → S.length = l)
    (hmsg : ∀ st w k (xs : List X) i, xs.length = i + 1 → i < V.n →
      V.ok st ((aim V msg gr).transcript st w k xs) xs = true → (c.msg i (msg st w k xs)).isSome)
    {H π} (e : May H (forger (aim V msg gr) st w) (some π)) : Sendable c l V.logN π := by
  obtain ⟨k, e⟩ := of_may e
  exact ⟨Codec.wf_of_prove (P := aim V msg gr) hn hm hl hmsg _ e,
    Iop.sibs_of_prove (P := aim V msg gr) hl _ e⟩

theorem qbound_forger (P : Iop St Wit Coins Msg Part Leaf X) :
    (forger P st w).QBound (2 * 2 ^ P.logN + 2 * P.n + P.maxNonce + 1) :=
  .sample _ _ _ fun c => qbound_prove P st w c

end Sylvanite.Witness.Cheat
