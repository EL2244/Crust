import Sylvanite.Spec.Code.ProtoMain
import Sylvanite.Proof.Impl.ProtoDefs
import Sylvanite.Proof.Math.Protocol.Bytes.FactsCorrect
/-! Consequences of the refinement statements: correctness and absence of panics. -/
open Aeneas Aeneas.Std sylvanite_core
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Params Hash

theorem digestV_inj {a b : Array U64 num(digestWords)#usize} (h : digestV a = digestV b) : a = b := by
  have la : a.val.length = num(digestWords) := by simp
  have lb : b.val.length = num(digestWords) := by simp
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem (by omega)
  intro i h1 h2
  have e := congrFun h ⟨i, by omega⟩
  simp only [digestV] at e
  rw [getElem!_pos a.val i h1, getElem!_pos b.val i h2] at e
  exact U64.bv_eq_imp_eq _ _ e

theorem spec_of_ok {α} {x : Result α} {p : α → Prop} {a} (h : WP.spec x p) (e : x = .ok a) : p a := by
  subst e; simpa using h

theorem Computes.ok {Q : Type} {R : Q → Type} {α β : Type} {H : ∀ q, R q} {c : Comp Q R (Option β)}
    {rel : α → β → Prop} {a} (h : Computes H c rel (.Ok a)) :
    ∃ b, c.val H = some (some b) ∧ rel a b := by
  obtain ⟨_ | b, h1, h2⟩ := h
  · exact h2.elim
  · exact ⟨b, h1, h2⟩

theorem Computes.of_some {Q : Type} {R : Q → Type} {α β : Type} {H : ∀ q, R q}
    {c : Comp Q R (Option β)} {rel : α → β → Prop} {r b} (h : Computes H c rel r)
    (e : c.val H = some (some b)) : ∃ a, r = .Ok a ∧ rel a b := by
  obtain ⟨o, h1, h2⟩ := h
  obtain rfl : o = some b := Option.some.inj (h1.symm.trans e)
  cases r with
  | Ok a => exact ⟨a, rfl, h2⟩
  | Err _ => exact h2.elim

namespace Env
variable (E : Env)

/-- The facts about the specification on which correctness rests. -/
structure Good : Prop where
  supported : E.Z.Supported
  noWrap : E.P.NoWrap
  bounded : ∃ w β, E.S.Bounded w β
  cl : E.N.cl.Complete fun _ _ _ => True
  pk : E.N.pk.Complete E.S.HonPk
  detCl : ∀ st K π, (E.N.cl.verify st K π).Det
  detPk : ∀ st A π, (E.N.pk.verify st A π).Det

end Env

theorem returns {α} {x : Result α} {p : α → Prop} (h : WP.spec x p) : Returns x := by
  obtain ⟨a, e, -⟩ := WP.spec_imp_exists h
  exact ⟨a, e⟩

namespace Env
variable {E : Env}

theorem matVals_eq {a b : ℕ} {l} {M M' : Matrix (Fin a) (Fin b) E.P.Rq}
    (h : MatVals E.wf.rg l M) (h' : MatVals E.wf.rg l M') : M = M' := by
  funext i j
  exact (Neg.nttEquiv E.C.h2 E.C.hN E.C.ψ E.C.hψ).injective ((h.eq i j).symm.trans (h'.eq i j))

theorem cols_inj {ι α : Type} {M M' : ι → E.P.Col → α} (h : cols M = cols M') : M = M' := by
  funext i c
  simpa [cols] using congrFun (congrFun h i) (finProdFinEquiv c)

/-- A Rust key represents one key. -/
theorem KeyRep.unique {key ck ck'} (h : E.KeyRep key ck) (h' : E.KeyRep key ck') : ck = ck' := by
  obtain ⟨kid, ⟨⟨B, U, V⟩, A⟩⟩ := ck
  obtain ⟨kid', ⟨⟨B', U', V'⟩, A'⟩⟩ := ck'
  obtain rfl : kid = kid' := h.kid.symm.trans h'.kid
  obtain rfl : A = A' := matVals_eq h.a h'.a
  obtain rfl : B = B' := matVals_eq h.b h'.b
  obtain rfl : U = U' := cols_inj (matVals_eq h.u h'.u)
  obtain rfl : V = V' := cols_inj (matVals_eq h.v h'.v)
  rfl

theorem Refines.keyRep (R : E.Refines) {key} (h : Loaded E.cx key) : ∃ ck, E.KeyRep key ck := by
  rcases h with ⟨b, e⟩ | ⟨b, e⟩
  · obtain ⟨h1, h2⟩ := spec_of_ok (R.validate b) e
    obtain ⟨pk, π, hw, hb⟩ := h1 ⟨_, rfl⟩
    obtain ⟨ck, -, hk⟩ := (h2 pk π hw hb).ok
    exact ⟨ck, hk⟩
  · obtain ⟨pk, d, A, -, -, hk⟩ := (spec_of_ok (R.loadShort b) e).1 key rfl
    exact ⟨_, hk⟩

theorem Refines.ekRep (R : E.Refines) {ek} (h : LoadedEk E.cx ek) : ∃ kid k, E.EkRep ek kid k := by
  rcases h with ⟨b, e⟩ | ⟨b, srv, e, rfl⟩
  · obtain ⟨h1, h2⟩ := spec_of_ok (R.loadEk b) e
    obtain ⟨kid, k, hb⟩ := h1 ⟨_, rfl⟩
    obtain ⟨ek', he, hr⟩ := h2 kid k hb
    cases he; exact ⟨kid, k, hr⟩
  · obtain ⟨k, hk, -⟩ := (spec_of_ok (R.loadSk b) e).1 srv rfl
    exact ⟨_, _, hk.ek⟩

theorem Refines.noPanic (R : E.Refines) : NoPanic E.cx where
  generate s := returns (R.generate s)
  validate b := returns (R.validate b)
  shorten b := returns (R.shorten b)
  loadShort b := returns (R.loadShort b)
  loadSk b := returns (R.loadSk b)
  loadEk b := returns (R.loadEk b)
  putEk ek h := by obtain ⟨_, _, h⟩ := R.ekRep h; exact returns (R.putEk _ _ _ h)
  evaluate ek info x h := by obtain ⟨_, _, h⟩ := R.ekRep h; exact returns (R.evaluate _ _ _ info x h)
  blind key info xs rnd h := by
    obtain ⟨ck, h⟩ := R.keyRep h; exact returns (R.blind key ck info xs rnd h)
  blindEvaluate b srv info req e := by
    obtain ⟨k, hk, -⟩ := (spec_of_ok (R.loadSk b) e).1 srv rfl
    exact returns (R.blindEvaluate srv k info req hk)
  finalize key info xs rnd req st resp h e := by
    obtain ⟨ck, h⟩ := R.keyRep h
    obtain ⟨h1, h2⟩ := spec_of_ok (R.blind key ck info xs rnd h) e
    obtain ⟨tag, ins, ht, hi⟩ := h1 ⟨_, rfl⟩
    obtain ⟨b, -, -, -, hs⟩ := (h2 tag ins ht hi).ok
    exact returns (R.finalize st _ resp hs)

theorem Refines.sessions (R : E.Refines) (G : E.Good) {seed a k key srv ek}
    (hk : (E.Z.keyGen seed).val E.H = some (some (a, k))) (hkey : E.KeyRep key ⟨k.kid, k.full⟩)
    (hsrv : E.ServerRep srv k) (hek : E.EkRep ek k.kid k.coins.k) : Sessions E.cx key srv ek := by
  intro info inputs rnd req st eb outs ho
  obtain ⟨h1, h2⟩ := spec_of_ok (R.blind key _ info inputs rnd hkey) eb
  obtain ⟨tag, xs, ht, hx⟩ := h1 ⟨_, rfl⟩
  obtain ⟨⟨rq, cs⟩, hb, hwf, hreq, hst⟩ := (h2 tag xs ht hx).ok
  have hlen : inputs.val.length = E.S.P.nMain := by simpa using congrArg List.length hx
  have hol : outs.length = E.S.P.nMain := ho.length_eq.symm.trans hlen
  have hdir : ∀ i : Fin E.S.P.nMain, (E.Z.lift (E.S.direct k tag (xs i))).val E.H =
      some (some (digestV (outs[i.val]'(by rw [hol]; exact i.2)))) := by
    intro i
    have hi : i.val < inputs.val.length := by rw [hlen]; exact i.2
    have e1 := (List.forall₂_iff_get.1 ho).2 i hi (by rw [hol]; exact i.2)
    have hxi : bytesV inputs.val[i.val].deref.val = (xs i).1 := by
      have := List.getElem_of_eq hx (i := i.val) (by simpa using hi)
      simpa [deref_val] using this
    obtain ⟨o, h3, h4⟩ :=
      ((spec_of_ok (R.evaluate ek _ _ info _ hek) e1).2 tag (xs i) ht hxi).ok
    rw [← h4] at h3; exact h3
  obtain ⟨w, β, hB⟩ := G.bounded
  obtain ⟨resp, out, c1, c2, c3⟩ := Seeding.correct G.supported G.noWrap hB G.cl G.detCl hk hb
    fun i e' => by cases Option.some.inj ((hdir i).symm.trans e')
  obtain ⟨re, ee, -, he⟩ := WP.spec_imp_exists (R.blindEvaluate srv k info req.deref hsrv)
  obtain ⟨rb, rfl, hrb⟩ := (he tag rq ht hwf (by rw [deref_val]; exact hreq)).of_some c1
  obtain ⟨rf, ef, -, hf⟩ := WP.spec_imp_exists (R.finalize st cs rb.deref hst)
  obtain ⟨res, rfl, hres⟩ := (hf resp (by rw [deref_val]; exact hrb)).of_some c2
  refine ⟨rb, res, ee, ef, List.map_injective_iff.2 (fun _ _ => digestV_inj) (hres.trans ?_)⟩
  apply List.ext_getElem (List.length_ofFn.trans (hol.symm.trans (List.length_map _).symm))
  intro i i1 i2
  have := (c3 ⟨i, by simpa using i1⟩).symm.trans (hdir ⟨i, by simpa using i1⟩)
  rw [List.getElem_ofFn]
  exact (Option.some.inj (Option.some.inj this)).trans (List.getElem_map _).symm

theorem Refines.correct (R : E.Refines) (G : E.Good) : Correct E.cx := by
  intro seed pk sk e
  obtain ⟨⟨a, k⟩, hk, hw, hpk, hsk⟩ := Computes.ok (spec_of_ok (R.generate seed) e)
  have hc := Seeding.checkKey_keyGen G.supported G.pk G.detPk hk
  have epk : bytesV pk.deref.val = E.pkBytes k.pk k.π := by rw [deref_val]; exact hpk
  obtain ⟨rv, ev, -, hv⟩ := WP.spec_imp_exists (R.validate pk.deref)
  obtain ⟨key, rfl, hkey⟩ := (hv k.pk k.π hw epk).of_some hc
  obtain ⟨rs, es, -, hs, -⟩ := WP.spec_imp_exists (R.loadSk sk.deref)
  obtain ⟨srv, rfl, hsrv⟩ := hs _ a k hk (by rw [deref_val]; exact hsk)
  obtain ⟨short, key', ck, e1, e2, k1, k2⟩ := R.shortAgrees _ _ ev
  obtain rfl := k1.unique hkey
  obtain ⟨ekb, e3, hb⟩ := WP.spec_imp_exists (R.putEk _ _ _ hsrv.ek)
  obtain ⟨re, e4, -, hl⟩ := WP.spec_imp_exists (R.loadEk ekb.deref)
  obtain ⟨ek', rfl, hek⟩ := hl _ _ (by rw [deref_val]; exact hb)
  refine ⟨key, srv, short, key', ekb, ek', ev, es, e1, e2, e3, e4, fun x hx y hy => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  refine R.sessions G hk ?_ hsrv ?_
  · rcases hx with rfl | rfl; exacts [hkey, k2]
  · rcases hy with rfl | rfl; exacts [hsrv.ek, hek]

end Env
end Sylvanite.Impl
