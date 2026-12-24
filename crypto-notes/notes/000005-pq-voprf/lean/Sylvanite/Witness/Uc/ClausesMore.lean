import Sylvanite.Witness.Uc.Clauses
import Sylvanite.Spec.Claims.Rom
import Sylvanite.Spec.Code.Uc
import Sylvanite.Spec.Uc.JkxClaims
import Sylvanite.Spec.Lemmas.Math.Final.Basic
/-! More clauses on small inputs: tickets, prefixes and references of the functionality, the filter on responses, the
check on Upkeep, the shared strings, the forms of the claim; and environments that meet the premises of `Claim.uc`. -/
namespace Sylvanite.Witness.UcClauses
open Final Uc Model

/-- Key 0 has a session with request 2, and has answered request 4. -/
def f₁ : Uc.Fn := { f₀ with
  held := [some [9], some [6]], named := [([1], [9])], sessions := [some ⟨[9], [], [2], [[7]], true⟩]
  answers := [((0, [], [4]), [3])] }

/-- The request of a session gives no ticket. -/
theorem session_no_ticket : (f₁.grant id 1 0 [] [2]).tickets 0 [] = 0 := by decide
/-- The prefix of a session or of an answered request is not fresh. -/
theorem prefix_new : !f₁.fresh id [9] [] [2] ∧ !f₁.fresh id [9] [] [4] ∧ f₁.fresh id [9] [] [5] := by decide
/-- An answer under another tag does not pay for a session. -/
theorem other_tag_pays : (f₁.settle id false ⟨[9], [5], [4], [[7]], true⟩ [] (some [none])).isNone := by decide
/-- A ticket is used up. -/
theorem ticket_spent : (((f₀.grant id 1 0 [] [2]).spend 0 [] 1).bind (·.spend 0 [] 1)).isNone := by decide
/-- Only the plain form takes a fingerprint, and it names another function. -/
theorem fingerprints : (f₁.settle id true ⟨[6], [], [2], [[7]], true⟩ [] (some [some []])).isNone ∧
    (f₁.settle id false ⟨[9], [], [2], [[7]], true⟩ [] (some [some []])).map Prod.fst = some [.other [9] (some [])] := by
  decide
/-- A load asks for the reference that the client names and for the one that the public key had before. -/
theorem references : f₁.wanted (.full [0] (some [5])) = [[5]] ∧ f₁.wanted (.full [1] none) = [[9]] ∧
    f₁.wanted (.short [] [5]) = [[5]] := by decide
/-- The simulator gets no value without a ticket. -/
theorem buys : (·.1) <$> access (W := W₀) (.inr (0, [], [])) f₀ = pure none := rfl

/-- A simulator that offers the reference `r` for every new key. -/
noncomputable def offer (r : Bytes) : Simulator (fixed (Q := Empty) (R := Empty.elim) fun q => q.elim) W₀ Unit :=
  { spy with step := fun | .inr (.key _), s => pure (([], some ([], r)), s) | q, s => spy.step q s }
/-- A new key has a reference that no key has and no client holds. -/
theorem key_new (S : Scheme Empty Empty.elim Unit) : ∀ p ∈ [([8], []), ([6], []), ([5], [[5]])],
    (·.2.2.keys.drop 2 |>.reduceOption) <$>
      functionality S (offer p.1) false ⊤ (free := fun _ => False) (.key none) ([], f₁) = pure p.2 := by
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨rfl, rfl, rfl⟩

/-- The simulator takes no part in the hashes of other protocols. -/
theorem shared_hash {Q O R Leak M W free} (S : Scheme Q R Leak) (X : Simulator M (O := O) W Leak) (v lim q h s) :
    functionality S X v lim (free := free) (.hash q h) s = (·, s) <$> hash q := rfl

/-- Session 0 is under an honest key, whose server gave answer 3, and session 1 under another key. -/
def c₀ : Wire := { keys := [some [9]], sessions := [some ([9], [], [2]), some ([6], [], [2])], answers := [((0, [], [2]), [3])] }
/-- The filter passes the server's answer once, and every response under another key. -/
theorem filter : !c₀.alters 0 [3] ∧ c₀.alters 0 [4] ∧ { c₀ with done := [0] }.alters 0 [3] ∧ !c₀.alters 1 [4] := by decide

/-- The check on Upkeep drops another public key. -/
theorem pin_drops {Q R M free} : pin (Q := Q) (R := R) (Leak := Unit) (M := M) (free := free) (.upkeep 0) [some [1]] =
    (fun r => ((r.1, r.2.filter (· = [1])), [some [1]])) <$> call (RG := Call.Ans R Unit) (.upkeep 0) := by
  simp [pin, eq_comm]

/-- The empty string, which has no tag word, is shared. -/
theorem shared (s : SuiteId) : Untouched s.row.C [] := .inl (by unfold Uc.free; cases s <;> decide)

/-- With one input per request the claim behind the filter covers any number of altered responses. -/
theorem sealed_form {Leak} {Z : Suite} [Nonempty (Fin Z.P.m)] {free : Bytes → Prop} {real S X C red k}
    (h : SimulatesSealed (Leak := Leak) (Z := Z) (free := free) real S X C red k) (one : S.nOut = 1) {m lim E n g T}
    (w : Within E Call.srvCalls Call.cliCalls n) (c : Calls E Call.wHash g) (u : 0 < n.key) (t : ucWork n g m ≤ T) :
    gap (real lim (sealed m E)) (ideal S X false lim (sealed m E) true) ≤
      bound C k (red lim n.key (n.hash + g) m (sealed m E)) n T :=
  (h m lim E n g T (.inr one) w c u t).1

/-- The claim for clients that stop after `R` errors is about the verifiable form. -/
theorem verifiable_form {Leak} {Z : Suite} [Nonempty (Fin Z.P.m)] {free : Bytes → Prop} {real S X C red k}
    (h : SimulatesVerifiable (Leak := Leak) (Z := Z) (free := free) real S X C red k) {R : ℕ} {E n g T}
    (w : Within E Call.srvCalls Call.cliCalls n) (c : Calls E Call.wHash g) (u : 0 < n.key) (t : ucWork n g 0 + R ≤ T) :
    gap (real R E) (ideal S X true R E true) ≤ bound C k (red R n.key (n.hash + g) 0 E) n T + R / 2 ^ k.e :=
  (h R E n g T w c u t).1

/-! ### The premises -/

variable {Leak : Type} {free : Bytes → Prop}

theorem pays {G RG α w q n} {k : RG q → Comp G RG α} (h : w q ≤ n) (hk : ∀ r, (k r).Cost w (n - w q)) :
    (Comp.ask q >>= k).Cost w n := .query' hk (by omega)

/-- A key, a session on `xs` whose messages are delivered, and a direct evaluation. -/
noncomputable def visit (xs : List Bytes) : Env Rom free Leak Bool := do
  let k ← call (RG := Call.Ans _ Leak) (.key none)
  let _ ← call (RG := Call.Ans _ Leak) (.cli (.load (.full (k.2.elim [] Prod.fst) none)))
  let r ← call (RG := Call.Ans _ Leak) (.cli (.start 0 [] xs))
  let a ← call (RG := Call.Ans _ Leak) (.eval 0 [] (r.2.getD []))
  let y ← call (RG := Call.Ans _ Leak) (.cli (.finish 0 (a.2.getD [])))
  let v ← call (RG := Call.Ans _ Leak) (.value 0 [] (xs.headD []))
  pure (y.2.bind List.head? = v.2)

theorem visit_within (xs) : Within (visit (free := free) (Leak := Leak) xs) Call.srvCalls Call.cliCalls
      ⟨0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 1⟩ ∧ Calls (visit (free := free) (Leak := Leak) xs) Call.wHash 0 ∧
    ucWork ⟨0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 1⟩ 0 1 ≤ 2 ^ 45 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, by decide⟩ <;>
    (iterate 6 refine pays (Nat.le_of_ble_eq_true rfl) fun _ => ?_) <;> exact .pure ..

/-- No call is barred, and none counts more than once. -/
theorem every_call (q : Call free) : Within (call q : Env Rom free Leak _) Call.srvCalls Call.cliCalls
    ⟨0, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1⟩ ∧ Calls (call q : Env Rom free Leak _) Call.wHash 1 := by
  rcases q with _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) <;>
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
    exact (Comp.Cost.ask _).mono (Nat.le_of_ble_eq_true rfl)

theorem every_call_jkx {len} (q : Jkx.Call free len) :
    Jkx.Bounded (call q : Jkx.Env Rom free len Leak _) ⟨0, 1, 1, 1, 1, 1⟩ := by
  rcases q with _ | (_ | _ | _ | _) | (_ | _ | _ | _) <;> constructor <;>
    exact (Comp.Cost.ask _).mono (Nat.le_of_ble_eq_true rfl)

/-- In a suite with one input per request, every input of 32 bytes is admitted under the empty tag. -/
theorem allowed (s : SuiteId) (h : s.row.P.nMain = 1) (x : Jkx.Input 32) : s.row.Allowed [] [x.1] := by
  simpa [Claim.Row.Allowed, Final.Allowed, x.2] using h.symm

end Sylvanite.Witness.UcClauses
