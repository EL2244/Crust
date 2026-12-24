import Sylvanite.Spec.Traced.Final.Mode
import Sylvanite.Witness.ClientFlaws
import Sylvanite.Proof.Math.Final.Basic
/-! A game is won through a trace, and the traces of the clients' calls in the games are those of functions of api.rs. -/
open Aeneas Aeneas.Std sylvanite_core ENNReal
namespace Sylvanite.Witness.Flaw
open Final Scheme Model Bridge Impl Impl.Code Leak Leak.Of.sylvanite_core
variable {M : Model Final.Bytes (RB Final.Bytes Block)}

/-- Code whose results tell nothing. -/
def mute : Calls where
  SK := Unit
  CK := Unit
  St := Strs
  Err := Unit
  invalid _ := false
  derive _ _ := .ok (.Ok [])
  generate _ := .ok (.Ok ((), []))
  secret _ := []
  ref _ := []
  blindEval _ _ _ := .ok (.Ok [])
  evaluate _ _ _ := .ok (.Ok [])
  verify _ _ _ _ := .ok true
  upkeep _ := .ok (.Ok [])
  validate _ _ := .ok (.Ok ())
  shorten _ := .ok (.Ok [])
  stored _ _ := .ok (.Ok ())
  cref _ := []
  blind _ _ xs _ := .ok (.Ok ([], xs))
  finalize xs _ := .ok (.Ok [], xs)
  spend := id

/-- An index for each byte of the inputs. -/
def indices (xs : Strs) : Trace := xs.val.flatMap fun x => x.val.map fun b => .see [b.val]

/-- Blind, if `early`, or else Finalize indexes memory with the inputs. -/
def indexing (early : Bool) : Traces mute where
  generate _ := []
  blindEval _ _ _ := []
  evaluate _ _ _ := []
  verify _ _ _ _ := []
  upkeep _ := []
  validate _ _ := []
  stored _ _ := []
  blind _ _ xs _ := if early then indices xs else []
  finalize xs _ := if early then [] else indices xs

theorem small {n} (h : n ≤ 1) : n ≤ Usize.max := h.trans (by scalar_tac)

/-- One session, and a test of the leakage of Blind and Finalize. -/
def listen {L} (f : List L → List L → Bool) : M.Adv (Cli Sides) (Cli.Ans L) Bool := do
  let _ ← call (RG := Cli.Ans L) (.load (.full [] none))
  let r ← call (RG := Cli.Ans L) (.start 0 [] ([[0]], 0, [[1]]))
  let r' ← call (RG := Cli.Ans L) (.finish 0 [])
  pure (f r.1 r'.1)

theorem lr_leaks {L} (S : Scheme Final.Bytes (RB Final.Bytes Block) L) {l ck} {l₁ l₂ : Byte → L} {q o} {st st' : Byte → S.St}
    (h₀ : S.validate [] none = .pure (l, some ck))
    (h₁ : ∀ x, ∃ g, S.blind ck [] [[x]] = g <$> .coin (.pure ([] : Final.Bytes)) ∧ g [] = (l₁ x, some (q, st x)))
    (h₂ : ∀ x, S.finalize (st x) [] = .pure ((l₂ x, o), st' x)) (f : List L → List L → Bool) (b) :
    S.withClients (M := M) ⊤ (Prod.fst <$> wrap (leftRight b) (listen f) []) =
      .pure (f [l₁ (if b then 1 else 0)] [l₂ (if b then 1 else 0)]) := by
  have hf : Fair [some (S.cref ck)] 0 0 [[0]] [[1]] := ⟨rfl, rfl, rfl⟩
  obtain ⟨g, hg, e⟩ := h₁ (if b then 1 else 0)
  have i : (if b then [[1]] else [[0]] : List Final.Bytes) = [[if b then 1 else 0]] := by cases b <;> rfl
  simp only [withClients, listen, wrap_bind, wrap_call, leftRight, loadRef, serve_bind, serve_map, serve_call, clients, hon_bind,
    bind_map_left, bind_assoc, hon_pure, Comp.pure_def, Comp.pure_bind', _root_.map_bind, h₀, List.nil_append,
    Option.map_some, hf, not_true, if_false, ite_self, List.getElem?_cons_zero, i, hg]
  refine (run_seed rfl).trans ?_
  generalize (if b then 1 else 0 : Byte) = x at e ⊢
  simp [Comp.bind, e, h₂, hon, wrap, serve, PMF.pure_map]

theorem priv_traced (early : Bool) : (mute.traced (indexing early) (({} : Client).scheme _ _)).privAdv (M := M)
    (listen fun a b => (if early then a else b) = [some (!early, [.see [1]])]) = 1 := by
  have f₀ : Fits [] := small (by simp)
  have f₁ : ∀ x, Fits [x] := fun _ => small (by simp)
  have one := small le_rfl
  have v : ∀ x : Byte, ∃ w, vecs [[x]] = some w ∧ indices w = [.see [x.toNat]] := fun x => by
    simp [vecs, vec, slice, f₁, one, indices]; exact ⟨_, rfl, rfl⟩
  choose w hw hi using v
  have key := lr_leaks (M := M) (mute.traced (indexing early) (({} : Client).scheme _ _)) (l := some (true, [])) (ck := ())
    (l₁ := fun x => some (false, if early then [.see [x.toNat]] else []))
    (l₂ := fun x => some (true, if early then [] else [.see [x.toNat]])) (q := []) (st := w) (o := some []) (st' := w)
    (by simp [Calls.traced, Calls.scheme, Calls.validateOn, slice, f₀, mute, indexing, seen, plain, shown, value]; rfl)
    (fun x => ⟨_, rfl, by simp [Calls.blindOn, slice, f₀, hw, hi, on₂, mute, indexing, seen, shown, value]; rfl⟩)
    (fun x => by simp [Calls.traced, Calls.scheme, slice, f₀, hi, mute, indexing, seen, plain, shown, value]; rfl)
    fun a b => (if early then a else b) = [some (!early, [.see [1]])]
  rw [privAdv, key, key]
  cases early <;> simp [adv]

/-- In every variant, the traces of the clients' calls are those of the code: Blind, after `inputs_ok` if it is guarded;
`finalize_one` or `finalize`; validation without and with a reference; and the load of a short key. -/
theorem client_traces {O} (h : Hashing O) (d id m k t xs st r q) (rnd : Code.Str) (e : rnd.val.length = num(digestBytes))
    (ref : Code.Str) (hq : api.parse_ref ref = .ok (.Ok q)) : letI := h.toHasher
    let T := modeTraces h d id m
    let blind := api.PublicKey.blind.tr d k xs t (.make _ rnd.val e)
    (m.guard = false → T.blind k t xs rnd = blind) ∧
    (m.guard = true → ∀ b, api.PublicKey.inputs_ok k xs.len (longest xs) = .ok b →
      T.blind k t xs rnd = api.PublicKey.inputs_ok.tr k xs.len (longest xs) ++ if b then blind else []) ∧
    T.finalize st r = (if m.one ∧ st.1.cx.s.n_main.val = 1 then api.PublicKey.finalize_one.tr d st.1 st.2 r
      else api.PublicKey.finalize.tr d st.1 st.2 r) ∧
    T.validate r none = api.PublicKey.validate_any.tr d id r ∧
    T.validate r (some ref) = api.parse_ref.tr ref ++ api.PublicKey.validate.tr d id r q ∧
    T.stored r ref = api.parse_ref.tr ref ++ api.PublicKey.from_short.tr d id r q := by
  refine ⟨fun hg => ?_, fun hg b hb => ?_, rfl, rfl, ?_, ?_⟩ <;>
    simp [modeTraces, tracesOn, thenTr, Leak.Tr.seq, Leak.Tr.after, *]

end Sylvanite.Witness.Flaw
