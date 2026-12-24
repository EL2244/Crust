import Sylvanite.Spec.Traced.Verifiers
import Meta.Hide
import Meta.Instrument
import Meta.Seq
import Sylvanite.Proof.Impl.HashInst
import Sylvanite.Spec.Leak.Ideal
import Sylvanite.Proof.Math.Cost.Tree
import Sylvanite.Proof.Impl.ProtoMain
import Sylvanite.Proof.Impl.ProtoKeys
import Sylvanite.Proof.Impl.ProtoShort
import Sylvanite.Proof.Impl.ProtoServe
/-!
Lemmas for computing the verifiers' traces from public bytes with few hash calls: the cost and determinism of
`asking`, `verify_congr`, `Expanded` keys, `reload` and `request_total`.
-/
open Aeneas Aeneas.Std Result sylvanite_core

namespace Sylvanite.Leak
open Cost Final Impl Leak.Seq Hash

theorem tree_cost {α : Type} (f : Code α) : ∀ n L, (f.tree n L).Cost (Sum.elim (fun _ => 0) fun _ => 1) n := by
  intro n
  induction n with
  | zero =>
    intro L; unfold Code.tree; dsimp only; split
    · exact .pure ..
    · split
      · exact Comp.Cost.query' (n := 0) (fun _ => .pure ..) le_rfl
      · omega
      · exact .pure ..
  | succ n ih =>
    intro L; unfold Code.tree; dsimp only; split
    · exact .pure ..
    · split
      · exact Comp.Cost.query' (n := 0) (fun _ => .pure ..) (by simp)
      · rename_i e; cases e
        exact Comp.Cost.query' (fun _ => ih _) (by simp [add_comm])
      · omega

theorem asking_cost {α : Type} (f : Code α) (n) : (asking f n).QBound n :=
  Comp.Cost.subst (by rintro (_ | _); exacts [.pure .., Comp.Cost.ask ..]) (tree_cost f n [])

/-- The program draws no coins. -/
theorem asking_det {α : Type} (f : Code α) (n O) : ∃ v, (asking f n).eval O = PMF.pure v := by
  suffices ∀ n L, ∃ v, (f.tree n L).eval (untick O) = PMF.pure v from (this n []).imp fun _ h =>
    (Comp.eval_subst_of (untick O) O _ (by rintro (_ | _) <;> rfl) _).trans h
  intro n
  induction n with
  | zero =>
    intro L; unfold Code.tree; dsimp only; split
    · exact ⟨_, rfl⟩
    · split
      · exact ⟨_, rfl⟩
      · omega
      · exact ⟨_, rfl⟩
  | succ n ih =>
    intro L; unfold Code.tree; dsimp only; split
    · exact ⟨_, rfl⟩
    · split
      · exact ⟨_, rfl⟩
      · rename_i e; cases e; exact ih _
      · omega

theorem asking_gives {α : Type} {m : (Bytes → Block) → Result α} {t n O a}
    (k : ∀ O O', K O O' (m O) (t O) (m O') (t O')) (tot : ∀ O, ∃ a, m O = ok a)
    (hn : (asked (t O)).length ≤ n) (e : m O = ok a) :
    (asking (code m t) n).eval O = PMF.pure (some a) := by
  have := tree_eval (f := code m t) (K.seq k)
    (fun O => by obtain ⟨a, e⟩ := tot O; simp [code, Run.of, e, Option.ofResult]) (H := O) hn
  refine (Comp.eval_subst_of (untick O) O _ ?_ _).trans (this.trans ?_)
  · rintro (_ | _) <;> rfl
  · simp [code, Run.of, e, Option.ofResult]

theorem traced_ok {α : Type} {m : Result α} {a} (t) (e : m = ok a) : traced m t = ok (a, hide t) := by
  simp [traced, e]

/-- Verification reads the id and the statement matrix of a key. -/
theorem verify_congr [Hasher] {cx} {k k' : keygen.Key} (h : k.kid = k'.kid) (h' : k.mx = k'.mx) (d info req) :
    server.verify_request cx k info req = server.verify_request cx k' info req ∧
    Of.sylvanite_core.server.verify_request.tr d cx k info req =
      Of.sylvanite_core.server.verify_request.tr d cx k' info req := by
  unfold server.verify_request Of.sylvanite_core.server.verify_request.tr
  rw [h, h']; exact ⟨rfl, rfl⟩

def Expanded (cx : params_ctx.Ctx) (k : keygen.Key) : Prop := ∃ kid a body, keygen.expand_key cx kid a body = ok k

theorem Expanded.mx {cx k k'} (e : Expanded cx k) (e' : Expanded cx k') (a : k.a = k'.a)
    (b : k.body.b = k'.body.b) (u : k.body.u = k'.body.u) (v : k.body.v = k'.body.v) : k.mx = k'.mx := by
  obtain ⟨_, _, _, e⟩ := e
  obtain ⟨_, _, _, e'⟩ := e'
  unfold keygen.expand_key at e e'
  obtain ⟨s, e1, e⟩ := bind_eq_ok e
  obtain ⟨m, e2, e⟩ := bind_eq_ok e
  obtain ⟨s', e1', e'⟩ := bind_eq_ok e'
  obtain ⟨m', e2', e'⟩ := bind_eq_ok e'
  cases Result.ok_injective e; cases Result.ok_injective e'
  unfold keygen.cut_key at e1 e1'
  simp only at a b u v
  rw [a, b, u, v] at e1
  cases Result.ok_injective (e1.symm.trans e1')
  exact Result.ok_injective (e2.symm.trans e2')

theorem expanded_short [Hasher] {cx b k} (e : keygen.load_short cx b = ok (.Ok k)) : Expanded cx k := by
  unfold keygen.load_short at e
  repeat' first
    | (cases Result.ok_injective e; done)
    | (cases Result.ok_injective e; exact ⟨_, _, _, ‹_›⟩)
    | obtain ⟨_, _, e⟩ := bind_eq_ok e
    | split at e

theorem expanded_sk [Hasher] {cx b k} (e : server.load_sk cx b = ok (.Ok k)) : Expanded cx k.key := by
  unfold server.load_sk at e
  repeat' first
    | (cases Result.ok_injective e; done)
    | (cases Result.ok_injective e; exact ⟨_, _, _, ‹_›⟩)
    | obtain ⟨_, _, e⟩ := bind_eq_ok e
    | split at e
    | dsimp only at e

theorem matVals_unique {r : ring.Ring} {q N logn : ℕ} {ψ : ZMod q} {h : Ring.WF r q N logn ψ} {m n : ℕ}
    {a b : List U64} {M : Matrix (Fin m) (Fin n) (Neg (ZMod q) N)} (ha : MatVals h a M) (hb : MatVals h b M) :
    a = b := by
  refine ha.red.ext hb.red (ha.len.trans hb.len.symm) fun t ht => ?_
  have hN : 0 < N := by rw [h.hN]; positivity
  have hi : t / N < m * n := by rw [Nat.div_lt_iff_lt_mul hN, ← ha.len]; exact ht
  have hn : 0 < n := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hi)
  have := congrFun ((ha.eq ⟨t / N / n, by rwa [Nat.div_lt_iff_lt_mul hn]⟩ ⟨_, Nat.mod_lt (t / N) hn⟩).trans
    (hb.eq _ _).symm) ⟨_, Nat.mod_lt t hN⟩
  simpa only [blk, Nat.div_add_mod'] using this

section
variable {𝒪 : Bytes → Block} [Hashing 𝒪] (E : Env)

/-- The short form of a generated public key loads to the id and matrix that the server holds. -/
theorem reload {d pk sk srv} (eg : keygen.generate E.cx d = ok (.Ok (pk, sk)))
    (el : server.load_sk E.cx sk.deref = ok (.Ok srv)) (R : E.Refines) :
    ∃ s key, keygen.shorten E.cx pk.deref = ok (.Ok s) ∧ keygen.load_short E.cx s.deref = ok (.Ok key) ∧
      key.kid = srv.key.kid ∧ key.mx = srv.key.mx := by
  obtain ⟨o, ho, hm⟩ := spec_of_ok (R.generate d) eg
  rcases o with _ | ⟨a, k⟩
  · exact hm.elim
  obtain ⟨-, e, esk⟩ := hm
  obtain ⟨_, c, hs⟩ := (spec_of_ok (R.loadSk _) el).2.1 _ _ _ ho (by rw [deref_val]; exact esk)
  cases c
  obtain ⟨A, eA, hk⟩ := Option.bind_eq_some_iff.1 (keyOf_of_keyGen E ho)
  obtain ⟨π, -, rfl⟩ := Option.map_eq_some_iff.1 hk
  replace e := (congrArg bytesV (deref_val pk)).trans e
  obtain ⟨_, es, s, rfl⟩ := WP.spec_imp_exists (shorten_ok E _ e eA)
  have e2 : bytesV s.deref.val = E.shortBytes (E.pkOf (E.sigmaOf (digestV d) a) A) (E.dProof π) := by
    obtain ⟨pk', ws, e1, -, e3⟩ := spec_of_ok (shorten_sound E _) es s rfl
    obtain ⟨rfl, rfl⟩ := encPk_inj (e.symm.trans e1)
    rw [deref_val]; exact e3
  obtain ⟨_, el', key, rfl⟩ := WP.spec_imp_exists (load_short_ok E s.deref e2 eA)
  obtain ⟨pk', d, A', e3, eA', hk⟩ := spec_of_ok (load_short_sound E _) el' key rfl
  obtain ⟨rfl, ed⟩ := encPk_inj (e2.symm.trans e3)
  obtain rfl := List.ofFn_injective ed
  obtain rfl := Option.some.inj (eA.symm.trans ((E.toA_eq _).symm.trans eA'))
  exact ⟨s, key, es, el', digestV_inj (hk.kid.trans hs.key.kid.symm),
    (expanded_short el').mx (expanded_sk el) (alloc.vec.Vec.ext _ _ (matVals_unique hk.a hs.key.a))
      (alloc.vec.Vec.ext _ _ (matVals_unique hk.b hs.key.b)) (alloc.vec.Vec.ext _ _ (matVals_unique hk.u hs.key.u))
      (alloc.vec.Vec.ext _ _ (matVals_unique hk.v hs.key.v))⟩
end

abbrev cxOf {O} (E : @Env O (.oracle O)) : params_ctx.Ctx := @Env.cx O (.oracle O) E

theorem request_total {O} (E : @Env O (.oracle O)) (pk info req) :
    ∃ a, (@keygen.shorten (Hasher.oracle O) (cxOf E) pk >>= underShort (cxOf E) info req O) = ok a := by
  let := Hashing.oracle O
  obtain ⟨r, e, -⟩ := WP.spec_imp_exists (shorten_sound E pk)
  refine (congrArg (fun x => ∃ a, x >>= _ = ok a) e).mpr ?_
  rw [bind_tc_ok]
  rcases r with s | _
  swap; · exact ⟨_, rfl⟩
  obtain ⟨r, e, h⟩ := WP.spec_imp_exists (load_short_sound E s.deref)
  refine (congrArg (fun x => ∃ a, x >>= _ = ok a) e).mpr ?_
  rw [bind_tc_ok]
  rcases r with k | _
  swap; · exact ⟨_, rfl⟩
  obtain ⟨_, _, _, -, -, hk⟩ := h k rfl
  obtain ⟨_, e, -⟩ := WP.spec_imp_exists (verify_request_spec E k hk info req)
  exact ⟨_, traced_ok _ e⟩

end Sylvanite.Leak
