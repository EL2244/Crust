import Sylvanite.Spec.Final.Defined
import Sylvanite.Spec.Traced.MarksAll
import Sylvanite.Spec.Code.Final.Code
import Sylvanite.Spec.Code.SumDefs
import Sylvanite.Spec.Claims.Calls.ConstantTime
import Sylvanite.Spec.Claims.Calls.TokensCoins
import Sylvanite.Spec.Lemmas.Math.Oracle.Basic
/-! Single clauses under `correct`, `ct` and `live`: each fails if the clause is narrowed. -/
open Aeneas Aeneas.Std sylvanite_core Result
namespace Sylvanite.Witness.CodeClauses
open Final Final.Scheme Impl Leak
open Sylvanite.Comp hiding pure bind

section
variable {Q : Type} {R : Q → Type} {L : Type} (S : Scheme Q R L) (H : ∀ q, R q)

/-- A scheme that makes no key fails every honest run. -/
theorem no_key (l : L) (h : ∀ s, S.keyGen s = pure (l, none)) (ok A) : (S.honest ok A).eval H = PMF.pure false := by
  simp [honest, h]

/-- A session whose output differs from that of Evaluate fails the check. -/
theorem other_outputs (sk pk t x y y' l r) (l' : L) (h : S.session sk pk t [x] = pure (l, r, r, some [y]))
    (e : S.evaluate sk t x = pure (l', some y')) (n : y' ≠ y) : S.checked sk pk t [x] = pure false := by
  simp [checked, h, e, n]

/-- A refused Blind under a key that loads is a failure. -/
theorem no_request (pk r ck t xs) (l : L) (v : S.validate pk r = pure (l, some ck)) (b : S.blind ck t xs = pure (l, none)) :
    S.blinds (fun _ _ => True) (pure (.full pk r, t, xs)) = pure false := by
  simp [blinds, v, b]; rfl

/-- A refused Key, and a session that ends after its request or after its response, are failures. -/
theorem refusals (t xs q p) : S.Fails (fun _ _ => True) {} (.key none) ([], none) ∧
    S.Fails (fun _ _ => True) {live := [true]} (.session 0 t xs false) ([], some q, none, none) ∧
    S.Fails (fun _ _ => True) {live := [true]} (.session 0 t xs true) ([], some q, some p, none) := by
  simp [Fails]

/-- A key that was returned is live. -/
theorem key_live (k) : (Alive.grow (Leak := L) {} (.key none) ([], some k)).live = [true] := rfl
/-- A failure is kept. -/
theorem failure_kept {M : Model Q R} (ok q) (s : Alive) (h : s.failed = true) :
    (·.2.failed) <$> S.watch (M := M) ok q s = (fun _ => true) <$> Model.call (RG := Srv.Ans L) q := by
  simp [watch, h]
end

/-- The longest tag and inputs are admissible. -/
theorem longest (n) : Allowed n true (List.replicate 65534 0) (List.replicate n (List.replicate 65534 0)) := by
  refine ⟨by rw [List.length_replicate]; omega, nofun, List.length_replicate .., fun x h => ?_⟩
  rw [List.eq_of_mem_replicate h, List.length_replicate]; omega

/-- `Matches` lets the code neither refuse what the specification accepts nor accept what it refuses. -/
theorem matches_exact {α β} (r : α → β → Prop) (a b e) : ¬ Matches r (.Err e) (some b) ∧ ¬ Matches r (.Ok a) none := ⟨id, id⟩
/-- Results with different leakage are not related. -/
theorem both_leak : ¬ Both (fun _ _ : Unit => True) (true, none) (false, none) := fun h => nomatch h.1
/-- A panic is no refusal. -/
theorem panic_shows {α ε} (f) : Code.shown f (fail .panic : Result (core.result.Result α ε)) = (none, none) ∧
    ¬ Returns (fail .panic : Result α) := ⟨by simp [Code.shown, Code.value], fun ⟨_, h⟩ => fail_not_ok h⟩

/-- A loaded server, whose check is on, is a server. -/
theorem loaded_on {O} [Hashing O] (cx sk key) (h : server.load_sk cx sk = ok (.Ok key)) :
    Api.IsServer cx (Api.serverOf cx sk key) := ⟨sk, key, true, h, rfl⟩
/-- Words whose sum is not the key's, read with the unchanged check value, count as a change of the key (`Sum.Meets`). -/
theorem sum_met {K} [Sum.Words K] (value) (k seen : K) (c) (h : (Sum.Words.words k).sum ≠ (Sum.Words.words seen).sum) :
    Sum.Meets value k c seen c := .inl ⟨h, rfl⟩

/-- Another value than the stated one is refused. -/
theorem stated_value : ¬ LeakCode.Declassifies (ok ()) [.pub [1]] [[0]] := fun h => nomatch h.2

/-- Of the inputs and the sources of the check slots, the view of a session shows only the lengths. -/
theorem session_hidden (s : api.Session) (xs src) (h : lens xs = lens s.st.inputs) (h' : lenV src = lenV s.st.src) :
    shapeSession { s with st := { s.st with inputs := xs, src } } = shapeSession s := by simp [shapeSession, h, h']
/-- Of the PRF key, the second copy and the encoded key, the view of a server shows only the lengths; of the PRF key,
so does the view of an evaluator. -/
theorem keys_hidden (s : api.Server) (e : api.Evaluator) (k k' t b) (h : lenV k = lenV s.key.ek.k) (h' : lenV t = lenV s.second)
    (h'' : lenV b = lenV s.sk) (g : lenV k' = lenV e.ek.k) :
    viewServer { s with key := { s.key with ek := { s.key.ek with k } }, second := t, sk := b } = viewServer s ∧
      shapeEvaluator { e with ek := { e.ek with k := k' } } = shapeEvaluator e := by
  simp [viewServer, loadedServer, shapeServer, shapeEvaluator, h, h', h'', g]

/-- The rows for Blind and KeyGen show the lengths of the inputs, and neither their values nor coins nor the seed. -/
theorem rows_hidden (k xs xs' t r r' id s s') (h : lens xs = lens xs') :
    ((Leak.Api.calls[1]'(by simp [Leak.Api.calls])).over ⟨⟩).view (k, xs, t, r) =
      ((Leak.Api.calls[1]'(by simp [Leak.Api.calls])).over ⟨⟩).view (k, xs', t, r') ∧
    ((Leak.Api.calls[5]'(by simp [Leak.Api.calls])).over ⟨⟩).view (id, s) =
      ((Leak.Api.calls[5]'(by simp [Leak.Api.calls])).over ⟨⟩).view (id, s') :=
  ⟨congrArg (shapePublic k, ·, lenS t) h, rfl⟩
/-- The row for `coins` shows the lengths of the token inputs, which hold the nonces, and of the wallet that is written. -/
theorem coins_hidden (c xs xs' i r x x' y y') (h : lens xs = lens xs') (hx : lenV x = lenV x') (hy : lenV y = lenV y') :
    let row := (Leak.Plain.Tokens.callsCoins[0]'(by simp [Leak.Plain.Tokens.callsCoins])).over ⟨⟩
    row.view (c, .Blind xs i) = row.view (c, .Blind xs' i) ∧ row.view (c, .Swap r x y) = row.view (c, .Swap r x' y') :=
  ⟨congrArg (fun l => (Leak.Plain.Tokens.client c, Sum.inr (4 :: l, some i))) h,
    congrArg₂ (fun a b => (Leak.Plain.Tokens.client c, Sum.inr ([0, r.val, a, b], none))) hx hy⟩

end Sylvanite.Witness.CodeClauses
