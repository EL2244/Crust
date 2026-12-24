import Sylvanite.Spec.Final.QClaimsRed
import Sylvanite.Spec.QuantumExp
import Sylvanite.Spec.Final.ThinSim
import Sylvanite.Spec.Final.QuantumWork
/-!
POPRF and password guessing, with the form of the reductions and their resources in the claim.
The simulator depends on the count `a`; guessing excludes the password laws that are not `Guessable`.

Not counted here and in QClaimsRed.lean, besides what QuantumRed.lean lists: the parsing of strings,
key lookup, symbols and lookups in the server's state inside each query; the circuit of the
adversary's query, run up to 27 times per query (about 400 in the simulator); the functions
that are measured, each a scan of the list and table for each level of the tree when the rule among preimages and the orders
are natural ones; the draw of the password; the test whether a query reads the second list, whose
branches act alike. After a failed KeyGen unused key ids are chosen, which is not an algorithm.
-/
open ENNReal
namespace Sylvanite.Final
open Model Scheme Quantum Seeding Bridge Sylvanite.Cost QPrf
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (U : Thin C N) (T : Setting C N)
  (π : (C.suite N).pk.Proof) {M : Reg Bytes} {α : Type}

/-- As `Counts`: superposition queries, each with eight queries to the second list; all operations and
reads but the adversary's instruments and the symbol calls; measurements of the first list; symbol calls. -/
structure QPrf.CountsM {E u} (c : EM T E u M Bool) (n ops e syms : ℕ) : Prop where
  queries : c.Cost (fun | .inl (.query _) => 1 | _ => 0) n
  ops : c.Cost (fun | .inl (.act _) => 0 | .inr (.inr _) => 0 | _ => 1) ops
  meas : c.Cost (fun | .inl (.meas _) => 1 | _ => 0) e
  syms : c.Cost (fun | .inr (.inr _) => 1 | _ => 0) syms

variable {K₁ K₂ : Type} [LinearOrder K₁] [LinearOrder K₂]
  (κ₁ : ∀ u, (regE T U.E (u + 1) M).D ↪ K₁) (κ₂ : ∀ u, domO C N (u + 1) M ↪ K₂)
  (J : Maker C N)

/-- The advantages against the assumptions of the search that stops `B` at one of its first `m`
queries that can hit a hidden input (`false`) or requests (`true`), on lists of `2 V + 1` and `16 V + 1` entries. -/
noncomputable def Thin.stops (u : ℕ) (B : RestS T M α) (V : ℕ) (two : Bool) (m : ℕ+) : ℝ≥0∞ :=
  hardSum P (U.playWith (expRunG T U.E U.read (standIn π) J (κ₁ u) (κ₂ u) V B two m))

/-- The distance in amplitude that the two searches give, on lists for `a` queries. -/
noncomputable def Thin.dist (k : Numbers) (u : ℕ) (B : RestS T M α)
    (e a : ℕ+) (h s V : ℕ) : ℝ≥0∞ :=
  k.qaim (U.stops T π κ₁ κ₂ J u B a false a) (U.stops T π κ₁ κ₂ J u B a true e) (u + 1) e a h s V

/-- Their resources, for `B` built on the adversary `A` with `e` requests. Apart from
one measurement of the register they run no instrument but those of `A`, and no more queries. -/
structure Thin.FrugalM {G RG β} (u : ℕ) (B : RestS T M α)
    (A : (Qrom M).Adv G RG β) (V ops e : ℕ) : Prop where
  start : U.Starts (2 ^ 42)
  counts : ∀ two (m : ℕ+) k, CountsM T (expG (u := u) T U.E U.read (standIn π) J B two m k) V
    ops (e + 1) (e * P.nMain + (P.nChk + 1))
  plain : ∀ (p : Instr M.W → ℕ) (v : Bytes → ℕ) (a n : ℕ),
    A.Cost (fun
      | .inl (.inl (.act I)) => p I
      | .inl (.inl (.query _)) => a
      | .inl (.inr b) => if Used b then 0 else v b
      | _ => 0) n →
    ∀ two (m : ℕ+) k, (expG (u := u) T U.E U.read (standIn π) J B two m k).Cost (fun
      | .inl (.act I) => p I
      | .inl (.query _) => a
      | .inr (.inl (.inl b)) => if Used b then 0 else v b
      | _ => 0) (n + p (Instr.readOut M.W))

variable {Leak : Type} (Γ : Play (Qrom M) Leak) (S : Scheme Bytes (RB Bytes Block) Leak) (k : Numbers)
  (f : ℕ → Leak)

/-- Pseudorandomness for `u + 1` keys with the simulator `Y u a`, whose own oracle is on strings.
It gives up if KeyGen fails, which costs `rt (u + 1) / 2^115`. The searches run `rest A`;
`c` is the count in the cost of extraction. -/
def Thin.PseudorandomG (c : Count → ℕ) (rest : (Qrom M).Adv Srv (Srv.Ans Leak) Bool → RestS T M Bool)
    (Y : ℕ → ℕ → QSim (RB Bytes Block) (RB Bytes Block) M Leak) : Prop :=
  (∀ u V, (Y u V).Cheap (u + 1)) ∧
  ∀ A n q u (e a : ℕ+) V, AtServers A n → Aims A q → n.key = u + 1 → n.eval ≤ e → n.aim q ≤ a →
    n.work + 2 ^ 11 * n.session ≤ V →
    let d := U.dist T π κ₁ κ₂ J k u (rest A) e a n.few (c n) V + rt n.key / 2 ^ 115
    Γ.servers A ≤ (rt (S.ideal (Y u a).simulator A true) + d) ^ 2 + k.qseen n V ∧
    gap (Γ.servers A) (S.ideal (Y u a).simulator A true) ≤ 2 * d + k.qseen n V ∧
    U.FrugalM T π J u (rest A) A V n.ops n.eval

/-- Password guessing when the passwords have one length and any `g + 1` of them have probability at most `p`. -/
def Thin.GuessingG (c : Count → ℕ)
    (rest : ℕ → (Qrom M).Adv Pw (Pw.Ans Leak) Bytes → RestS T M Bool) : Prop :=
  ∀ g p A n q u (e a : ℕ+) V, Within A Pw.srvCalls Pw.cliCalls n → Aims A q → n.key = u + 1 →
    n.eval ≤ e → n.aim q ≤ a → Calls A (Pw.wLoose g p) 0 → n.work + 2 ^ 11 * n.session ≤ V →
    Γ.pw g p A ≤ (rt p + U.dist T π κ₁ κ₂ J k u (rest g A) e a n.few (c n) V) ^ 2 + k.qseen n V +
      k.qvictim n V ∧
    U.FrugalM T π J u (rest g A) A V n.ops n.eval

/-- The claims when the leakage is `f` of the number of attempts of Blind. -/
def Thin.Pseudorandom := U.PseudorandomG T π κ₁ κ₂ (.plain T) Γ S k Count.heard fun A =>
  T.restS (upA T.β.lower askStr (seeing (Srv.relabel f) A))
def Thin.Guessing := U.GuessingG T π κ₁ κ₂ (.plain T) Γ k Count.heard fun g A =>
  T.restS (pwPlain T.sim g (upA T.β.lower askStr (seeing (Pw.relabel f) A)))

/-- The simulator, on a list of at most `6 V + 1` entries; `p` chooses among preimages under H1. -/
noncomputable def Thin.simulator (hT : TS.Tags T) (p : ∀ u, Nizk.Pick (Suite.QPrf.Tri (C.suite N) u))
    {K : Type} [LinearOrder K] (κ : ∀ u, (M.on (TS.inD T (u + 1) U.E M)).D ↪ K) (u V : ℕ) :
    QSim (RB Bytes Block) (RB Bytes Block) M Leak :=
  (T.thinOuter (u + 1) (TS.thinSim T U.E U.read (Suite.QPrf.points _ _ (p _).pick (p _).mem fun s _ h =>
    Set.eq_empty_of_forall_notMem fun x hx => (p _).some s x hx h) hT (standIn π) (κ u)
    (6 * V + 1))).mapLeak f

end Sylvanite.Final
