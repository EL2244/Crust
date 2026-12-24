import Meta.Num
import Sylvanite.Spec.Leak.QExtra
import Sylvanite.Spec.Leak.QExtraWork
import Sylvanite.Spec.Final.QClaimsRedPrf
/-!
The claims of Spec/Final/QClaimsRed{,Prf}.lean with `c` more hash calls counted for each check of a
request and `8 c` for a key; `Count.aim` does not grow, since these are not H2 or CHECK calls, and `r` is the count in the cost of extraction. The reductions run `see A`, which completes the leakage itself, and their
resources refer to it; `Telling` bounds the hash calls that it adds; its classical work is not counted.
-/
open ENNReal
namespace Sylvanite.Final
open Model Scheme Quantum Seeding Bridge Sylvanite.Cost QPrf
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (U : Thin C N) {M : Reg Bytes}
  {K₁ K₂ : Type} [LinearOrder K₁] [LinearOrder K₂] {Leak Leak₀ : Type}

/-- `Count.heard` for an adversary that computes the traces. Checking a request reads at most `2 ^ 9` blocks of
a query stream and `2 ^ 18 - 2 ^ 10` strings of the client's proof, and checking a key reads none. The second
term bounds the reads of challenges: each such string of the adversary counts as one, and the honest parties
read `2 ^ 10` per request or session. -/
def Count.heardAt (c : ℕ) (n : Count) : ℕ :=
  max (((n.loud + 2 ^ 9 * (n.eval + n.session)) * (n.told c).proved).sqrt + 1)
    (n.hash + 2 ^ 18 * (n.eval + n.session) + 2 ^ 10 * n.start)

section
variable (κ₁ : (carve U.β U.E).dom M ↪ K₁) (κ₂ : M.D ↪ K₂) (c : ℕ) (Γ : Play (Qrom M) Leak)
  (S : Scheme Bytes (RB Bytes Block) Leak) (k : Numbers)

def Thin.UnforgeableAllAt (r : Count → ℕ)
    (see : (Qrom M).Adv Srv (Srv.Ans Leak) Forgery → (Qrom M).Adv Srv (Srv.Ans Leak₀) Forgery)
    (red : ℕ → (Qrom M).Adv Srv (Srv.Ans Leak₀) Forgery → U.Body M) : Prop :=
  ∀ A n u T, AtServers A n → n.key = u + 1 → (n.told c).work + 2 ^ 11 * n.session ≤ T →
    Γ.servers (S.omu A) ≤
      k.qfind (U.assumed κ₁ κ₂ (n.told c).hash (red u (see A))) ((n.check + 1) / 2 ^ num(digestBits)) n.key (n.told c).few (r n) T +
      n.key * (k.qseen (n.told c) T + derived n.key T) + derived n.key T ∧
    U.Frugal (red u (see A)) (see A) T (n.told c).ops n.eval (n.symbols (C.suite N) + (n.eval * P.nMain + 1))

def Thin.GuessingOneAt (r : Count → ℕ)
    (see : (Qrom M).Adv Pw (Pw.Ans Leak) Bytes → (Qrom M).Adv Pw (Pw.Ans Leak₀) Bytes)
    (red : ℕ → ℕ → (Qrom M).Adv Pw (Pw.Ans Leak₀) Bytes → U.Body M) : Prop :=
  ∀ g p A n u T, Within A Pw.srvCalls Pw.cliCalls n → n.key = u + 1 →
    (u = 0 ∨ ∃ i, Calls A (Pw.wOther i) 0) → Calls A (Pw.wLoose g p) 0 →
    (n.told c).work + 2 ^ 11 * n.session ≤ T →
    Γ.pw g p A ≤ k.qfind (U.assumed κ₁ κ₂ (n.told c).hash (red g u (see A))) p n.key (n.told c).few (r n) T +
      (rt (guessed p (n.told c).few) + extracting (r n) T) ^ 2 +
      (n.key + 1) * (k.qseen (n.told c) T + derived n.key T) + derived n.key T + k.qvictim (n.told c) T ∧
    U.Frugal (red g u (see A)) (see A) T (n.told c).ops n.eval (n.symbols (C.suite N))
end

variable (T : Setting C N) (π : (C.suite N).pk.Proof) (κ₁ : ∀ u, (regE T U.E (u + 1) M).D ↪ K₁)
  (κ₂ : ∀ u, domO C N (u + 1) M ↪ K₂) (J : Maker C N) (c : ℕ) (Γ : Play (Qrom M) Leak)
  (S : Scheme Bytes (RB Bytes Block) Leak) (k : Numbers)

def Thin.PseudorandomAt (r : Count → ℕ)
    (see : (Qrom M).Adv Srv (Srv.Ans Leak) Bool → (Qrom M).Adv Srv (Srv.Ans Leak₀) Bool)
    (rest : (Qrom M).Adv Srv (Srv.Ans Leak₀) Bool → RestS T M Bool)
    (Y : ℕ → ℕ → QSim (RB Bytes Block) (RB Bytes Block) M Leak) : Prop :=
  (∀ u V, (Y u V).CheapAt c (u + 1)) ∧
  ∀ A n q u (e a : ℕ+) V, AtServers A n → Aims A q → n.key = u + 1 → n.eval ≤ e → n.aim q ≤ a →
    (n.told c).work + 2 ^ 11 * n.session ≤ V →
    let d := U.dist T π κ₁ κ₂ J k u (rest (see A)) e a (n.told c).few (r n) V + rt n.key / 2 ^ 115
    Γ.servers A ≤ (rt (S.ideal (Y u a).simulator A true) + d) ^ 2 + k.qseen (n.told c) V ∧
    gap (Γ.servers A) (S.ideal (Y u a).simulator A true) ≤ 2 * d + k.qseen (n.told c) V ∧
    U.FrugalM T π J u (rest (see A)) (see A) V (n.told c).ops n.eval

def Thin.GuessingAt (r : Count → ℕ)
    (see : (Qrom M).Adv Pw (Pw.Ans Leak) Bytes → (Qrom M).Adv Pw (Pw.Ans Leak₀) Bytes)
    (rest : ℕ → (Qrom M).Adv Pw (Pw.Ans Leak₀) Bytes → RestS T M Bool) : Prop :=
  ∀ g p A n q u (e a : ℕ+) V, Within A Pw.srvCalls Pw.cliCalls n → Aims A q → n.key = u + 1 →
    n.eval ≤ e → n.aim q ≤ a → Calls A (Pw.wLoose g p) 0 → (n.told c).work + 2 ^ 11 * n.session ≤ V →
    Γ.pw g p A ≤ (rt p + U.dist T π κ₁ κ₂ J k u (rest g (see A)) e a (n.told c).few (r n) V) ^ 2 + k.qseen (n.told c) V +
      k.qvictim (n.told c) V ∧
    U.FrugalM T π J u (rest g (see A)) (see A) V (n.told c).ops n.eval

end Sylvanite.Final
