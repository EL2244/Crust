import Sylvanite.Spec.Traced.Final.Watch
import Sylvanite.Proof.Leak.Final.Dict
import Sylvanite.Proof.Leak.Twins
import Sylvanite.Proof.Math.Final.LazyCosts
/-! The traces of the verifiers, computed from public bytes by programs that hash few and short strings. -/
open Aeneas Aeneas.Std Result sylvanite_core

namespace Sylvanite.Leak
open Cost Final Impl Leak.Seq Hash

/-- At most `n` strings, all short. -/
def Slight (t : Trace) (n : ℕ) : Prop := (asked t).length ≤ n ∧ ∀ b ∈ asked t, b.length < 2 ^ 24

theorem askShort_cost {α : Type} (f : Code α) (n) : (askShort f n).QBound n := by
  have := Comp.Cost.subst (w' := fun _ => 1)
    (g := fun b : Bytes => (if b.length < 2 ^ 24 then Comp.ask b else .pure 0 : Asking Block))
    (fun b => by split; exacts [Comp.Cost.ask .., .pure ..]) (asking_cost f n)
  exact this

theorem askShort_short {α : Type} (f : Code α) (n) : (askShort f n).Cost (wLong (2 ^ 24)) 0 := by
  unfold askShort
  induction asking f n with
  | pure => exact .pure ..
  | sample p k ih => exact .sample _ _ _ ih
  | query b k ih =>
    refine Comp.Cost.bind (n := 0) (m := 0) ?_ ih
    dsimp only
    split
    · exact (Comp.Cost.ask ..).mono (by simp [wLong]; omega)
    · exact .pure ..

def clipped (O : Bytes → Block) (b : Bytes) : Block := if b.length < 2 ^ 24 then O b else 0

theorem askShort_eval {α : Type} (f : Code α) (n O) : (askShort f n).eval O = (asking f n).eval (clipped O) :=
  Comp.eval_subst_of _ _ _ (fun b => by unfold clipped; split <;> rfl) _

theorem askShort_det {α : Type} (f : Code α) (n O) : ∃ v, (askShort f n).eval O = PMF.pure v :=
  askShort_eval f n O ▸ asking_det f n _

theorem Seq.K.same {α : Type} {O O'} {m m' : Result α} {t t' a a'} (k : K O O' m t m' t') (e : m = ok a)
    (e' : m' = ok a') (h : ∀ b ∈ asked t, O b = O' b) : t = t' ∧ a = a' :=
  (k _ _ e e').resolve_left fun ⟨_, b, _, _, x, _, ne⟩ => ne (h b (by simp [x]))

theorem askShort_gives {α : Type} {m : (Bytes → Block) → Result α} {t n O a}
    (k : ∀ O O', K O O' (m O) (t O) (m O') (t O')) (tot : ∀ O, ∃ a, m O = ok a)
    (hn : Slight (t O) n) (e : m O = ok a) : (askShort (code m t) n).eval O = PMF.pure (some a) := by
  obtain ⟨a', e'⟩ := tot (clipped O)
  obtain ⟨x, rfl⟩ := (k O _).same e e' fun b hb => (if_pos (hn.2 b hb)).symm
  rw [askShort_eval]; exact asking_gives k tot (x ▸ hn.1) e'

theorem showing_ok {α : Type} {m : Result α} {a} (u) (e : m = ok a) : showing m u = ok (a, u) := by
  simp [showing, e]

theorem Seq.K.showing {α : Type} {O O'} {m m' : Result α} {t t' u u'} (k : K O O' m t m' t')
    (h : ∀ a, m' = ok a → (∀ b ∈ asked t', O b = O' b) → u = u') :
    K O O' (showing m u) t (showing m' u') t' := by
  intro a a' e e'
  obtain ⟨b, hb, e⟩ := bind_eq_ok e
  obtain ⟨b', hb', e'⟩ := bind_eq_ok e'
  cases Result.ok_injective e; cases Result.ok_injective e'
  rcases k _ _ hb hb' with p | ⟨rfl, rfl⟩
  · exact .inl p
  by_cases c : ∀ b ∈ asked t, O b = O' b
  · exact .inr ⟨rfl, by rw [h _ hb' c]⟩
  · push Not at c
    obtain ⟨b, hb, ne⟩ := c
    obtain ⟨p, s, e⟩ := List.append_of_mem hb
    exact .inl ⟨p, b, s, s, e, e, ne⟩

variable [δ : Dict]
open Of.sylvanite_core

section
variable (id : U8) (b : Slice U8) (r : Array U8 num(digestBytes + 1)#usize) (n : ℕ)

variable {id b r n} {O : Bytes → Block}

theorem seeAny_gives (tot : ∀ O, ∃ a, @api.PublicKey.validate_any (Hasher.oracle O) id b = ok a)
    (hn : Slight (anyTr id b O) n) {a} (e : @api.PublicKey.validate_any (Hasher.oracle O) id b = ok a) :
    (seeAny id b n).eval O =
      PMF.pure (some (a, @api.PublicKey.validate_any.tr (Hasher.oracle O) δ.d id b)) :=
  askShort_gives (fun O O' => (Seq.runs.sylvanite_core.api.PublicKey.validate_any id b O O').showing fun _ =>
      δ.steady (m := fun h => @api.PublicKey.validate_any h id b)
        (t := fun h d => @api.PublicKey.validate_any.tr h d id b)
        (Twin.runs.sylvanite_core.api.PublicKey.validate_any · id b)
        fun O => @api.PublicKey.validate_any.hide (Hasher.oracle O) δ.d id b δ.d δ.unhashed)
    (fun O => (tot O).elim fun _ e => ⟨_, showing_ok _ e⟩) hn (showing_ok _ e)

theorem seeFull_gives (tot : ∀ O, ∃ a, @api.PublicKey.validate (Hasher.oracle O) id b r = ok a)
    (hn : Slight (fullTr id b r O) n) {a} (e : @api.PublicKey.validate (Hasher.oracle O) id b r = ok a) :
    (seeFull id b r n).eval O =
      PMF.pure (some (a, @api.PublicKey.validate.tr (Hasher.oracle O) δ.d id b r)) :=
  askShort_gives (fun O O' => (Seq.runs.sylvanite_core.api.PublicKey.validate id b r O O').showing fun _ =>
      δ.steady (m := fun h => @api.PublicKey.validate h id b r)
        (t := fun h d => @api.PublicKey.validate.tr h d id b r)
        (Twin.runs.sylvanite_core.api.PublicKey.validate · id b r)
        fun O => @api.PublicKey.validate.hide (Hasher.oracle O) δ.d id b r δ.d δ.unhashed)
    (fun O => (tot O).elim fun _ e => ⟨_, showing_ok _ e⟩) hn (showing_ok _ e)

theorem seeShort_gives (tot : ∀ O, ∃ a, @api.PublicKey.from_short (Hasher.oracle O) id b r = ok a)
    (hn : Slight (shortTr id b r O) n) {a} (e : @api.PublicKey.from_short (Hasher.oracle O) id b r = ok a) :
    (seeShort id b r n).eval O =
      PMF.pure (some (a, @api.PublicKey.from_short.tr (Hasher.oracle O) δ.d id b r)) :=
  askShort_gives (fun O O' => (Seq.runs.sylvanite_core.api.PublicKey.from_short id b r O O').showing fun _ =>
      δ.steady (m := fun h => @api.PublicKey.from_short h id b r)
        (t := fun h d => @api.PublicKey.from_short.tr h d id b r)
        (Twin.runs.sylvanite_core.api.PublicKey.from_short · id b r)
        fun O => @api.PublicKey.from_short.hide (Hasher.oracle O) δ.d id b r δ.d δ.unhashed)
    (fun O => (tot O).elim fun _ e => ⟨_, showing_ok _ e⟩) hn (showing_ok _ e)
end

section
variable (cx : params_ctx.Ctx) (pk info req : Slice U8) (n : ℕ) (O : Bytes → Block)

theorem byShort_runs (O') : K O O' (@keygen.shorten (Hasher.oracle O) cx pk >>= byShort cx info req O)
    (requestTr cx pk info req O) (@keygen.shorten (Hasher.oracle O') cx pk >>= byShort cx info req O')
    (requestTr cx pk info req O') :=
  K.bind (Seq.runs.sylvanite_core.keygen.shorten cx pk O O') fun
    | .Err _ => K.refl _ _
    | .Ok s => K.bind (Seq.runs.sylvanite_core.keygen.load_short cx s.deref O O') fun
      | .Err _ => K.refl _ _
      | .Ok key => (Seq.runs.sylvanite_core.server.verify_request cx key info req O O').showing fun _ =>
        δ.steady (m := fun h => @server.verify_request h cx key info req)
          (t := fun h d => @server.verify_request.tr h d cx key info req)
          (Twin.runs.sylvanite_core.server.verify_request · cx key info req)
          fun O => @server.verify_request.hide (Hasher.oracle O) δ.d cx key info req δ.d δ.unhashed
end

theorem byShort_total {O} (E : @Env O (.oracle O)) (pk info req) :
    ∃ a, (@keygen.shorten (Hasher.oracle O) (cxOf E) pk >>= byShort (cxOf E) info req O) = ok a := by
  obtain ⟨a, e⟩ := request_total E pk info req
  obtain ⟨r, e₁, e⟩ := bind_eq_ok e
  rw [e₁, bind_tc_ok]
  rcases r with s | _
  swap; · exact ⟨_, rfl⟩
  obtain ⟨r, e₂, e⟩ := bind_eq_ok e
  rw [byShort, e₂, bind_tc_ok]
  rcases r with k | _
  swap; · exact ⟨_, rfl⟩
  obtain ⟨_, e₃, -⟩ := bind_eq_ok e
  exact ⟨_, showing_ok _ e₃⟩

/-- If the server's verification asks for at most `n` short strings, then under `O` the program returns its verdict
and its trace. -/
theorem seeRequest_gives {O} (E : @Env O (.oracle O)) (R : @Env.Refines O (.oracle O) E)
    (all : ∀ O', ∃ E' : @Env O' (.oracle O'), cxOf E' = (cxOf E)) {d pk sk srv info req n v}
    (eg : @keygen.generate (Hasher.oracle O) (cxOf E) d = ok (.Ok (pk, sk)))
    (el : @server.load_sk (Hasher.oracle O) (cxOf E) sk.deref = ok (.Ok srv))
    (hn : Slight (requestTr (cxOf E) pk.deref info req O) n)
    (e : @server.verify_request (Hasher.oracle O) (cxOf E) srv.key info req = ok v) :
    (seeRequest (cxOf E) pk.deref info req n).eval O = PMF.pure (some (v,
      @server.verify_request.tr (Hasher.oracle O) δ.d (cxOf E) srv.key info req)) := by
  refine askShort_gives (byShort_runs _ _ _ _) (fun O' => ?_) hn ?_
  · obtain ⟨E', h⟩ := all O'
    exact h ▸ byShort_total E' ..
  · obtain ⟨s, key, e1, e2, h1, h2⟩ := @reload O (.oracle O) E _ _ _ _ eg el R
    have c := @verify_congr (Hasher.oracle O) (cxOf E) _ _ h1 h2 δ.d info req
    refine (congrArg (· >>= byShort (cxOf E) info req O) e1).trans ((bind_tc_ok ..).trans ?_)
    refine (congrArg (· >>= byKey (cxOf E) info req O) e2).trans ((bind_tc_ok ..).trans ?_)
    exact (showing_ok _ (c.1.trans e)).trans (by rw [c.2])

end Sylvanite.Leak
