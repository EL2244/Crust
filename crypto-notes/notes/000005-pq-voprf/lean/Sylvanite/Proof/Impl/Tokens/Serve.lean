import Sylvanite.Spec.Tokens.Engine
import Sylvanite.Proof.Impl.Tokens.View
import Sylvanite.Proof.Math.Tokens.Machine
import Sylvanite.Proof.Math.Final.TransferRefine
import Sylvanite.Spec.Lemmas.Eqns.Impl.HashView
/-! serve.rs does what the forging game's glue does. -/
open Aeneas Aeneas.Std sylvanite_tokens
namespace Sylvanite.Impl.Tok.Engine
open Final hiding Bytes
open Final.Model Sylvanite.Tok Sylvanite.Tok.Engine Sylvanite.Comp

theorem val_ok {α} (a : α) : val (.ok a) = some a := by simp [val]
theorem val_some {α} {x : Result α} {a} : val x = some a ↔ x = .ok a := by
  refine x.cases (motive := fun x => val x = some a ↔ x = .ok a) ?_ ?_ ?_ <;> simp [val]
theorem val_bind {α β} (x : Result α) (f : α → Result β) : val (x >>= f) = (val x).bind fun a => val (f a) := by
  refine x.cases (motive := fun x => val (x >>= f) = (val x).bind fun a => val (f a)) ?_ ?_ ?_ <;> simp [val]

theorem toVec_bytes (v : V) : toVec (bytesV v.val) = some v := by
  rw [toVec, dif_pos (by simp [bytesV])]
  congr 1; ext1; simp [bytesV, Function.comp_def]

theorem bv_deref (v : V) : bv v.deref = bytesV v.val := by simp [bv, alloc.vec.Vec.deref]
theorem bind_pure_map {α β} (p : PMF α) (f : α → β) : (p.bind fun a => PMF.pure (f a)) = p.map f := rfl

variable [sylvanite_core.Hasher] {T K St Sk E : Type} {I : sylvanite_core.scheme.Scheme T K St Sk E} {code : U8}
  {Q : Type} {R : Q → Type} {Leak : Type} {S : Scheme Q R Leak} {M : Model Q R} {H : ∀ q, R q} (ρ : Runs I code S H)

theorem admits (hM : M.Fixed H) : Admits ρ M := by
  intro k o keys field now s t hl ow tot
  unfold claim serve.admit
  rw [val_bind]
  rcases val (auth.read_credential field) with _ | c | e
  · rfl
  swap
  · simp [core.result.Result.Insts.CoreOpsTry.branch, val_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
  simp only [Option.bind_some, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, val_bind, val_ok]
  rcases val (origin.check o c now) with _ | c | e
  · rfl
  swap
  · simp [val_ok, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]
  simp only [Option.bind_some, val_ok]
  by_cases h : c.key.val < keys.length
  swap
  · refine ⟨false, fun u x hx => ?_⟩
    rw [List.getElem?_eq_none (by simp at h hl ⊢; omega)] at hx
    simp [verdict] at hx
    rw [if_neg (by scalar_tac), hx, val_ok]; rfl
  rw [if_pos (by scalar_tac)]
  have ix : Slice.index_usize keys c.key = .ok keys.val[c.key.val] := by
    simp [Slice.index_usize, List.getElem?_eq_getElem h]
  simp only [ix, bind_tc_ok, lift, val_bind]
  have fin : ∀ v : Bool, val (if v = true then .ok (core.result.Result.Ok c) else .ok (.Err error.TokenError.Forged)) =
      some (if v then core.result.Result.Ok c else .Err .Forged) := fun v => by cases v <;> exact val_ok _
  rcases e : o.keys.val[c.key.val]?.bind (s.owner k) with _ | j
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (tot _ (List.getElem_mem h) c.input.deref c.info.deref c.auth.to_slice)
    refine ⟨v, fun u x hx => ?_⟩
    simp [verdict] at hx
    rw [hv, Option.bind_some, fin, hx]
  · obtain ⟨en, he, hj⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨b, pk, hk, x, hx, r⟩ := ow _ _ _ he hj
    obtain rfl : keys.val[c.key.val] = x := by simpa [List.getElem?_eq_getElem h] using hx
    obtain ⟨v, hv, a⟩ := ρ.verify _ _ c.input.deref c.info.deref c.auth.to_slice r
    refine ⟨false, fun u x hx => ?_⟩
    simp only [verdict, Tok.ask, Scheme.noted, serve_map, serve_call, Scheme.servers, Scheme.onKey, hk, run_map, hM.hon,
      eval_map, PMF.map_comp, PMF.mem_support_map_iff] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [hv, val_ok, Option.bind_some, fin, ← a y (by simpa [bv_deref, bv] using hy)]; rfl

/-- The answer to one request. -/
def item (I : sylvanite_core.scheme.Scheme T K St Sk E) (secrets : Slice Sk) (x : message.Request × Option Usize) :
    Result issuer.Answer :=
  match x.2 with
  | none => .ok .Refused
  | some i => match secrets.val[i.val]? with
    | some s => serve.evaluate I s x.1.blinded.deref x.1.extensions.deref
    | none => .ok .Broken

omit [sylvanite_core.Hasher] in
theorem one_eq (secrets : Slice Sk) (p : issuer.Plan) (i : Usize) (h1 : i.val < p.requests.length)
    (h2 : i.val < p.keys.length) :
    serve.one I secrets p i = item I secrets (p.requests.val[i.val], p.keys.val[i.val]) := by
  unfold serve.one item
  simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, Slice.index_usize]
  simp only [alloc.vec.Vec.getElem?_Nat_eq, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
    bind_tc_ok]
  rcases p.keys.val[i.val] with _ | j
  · rfl
  dsimp only
  by_cases h : j.val < secrets.length
  · rw [if_pos (by scalar_tac)]; simp [List.getElem?_eq_getElem h]
  · rw [if_neg (by scalar_tac), List.getElem?_eq_none (by simpa using h)]

omit [sylvanite_core.Hasher] in
theorem answer_eq (secrets : Slice Sk) (p : issuer.Plan) (an : List issuer.Answer)
    (hk : p.keys.length = p.requests.length)
    (h : List.Forall₂ (fun x a => item I secrets x = .ok a) (p.requests.val.zip p.keys.val) an) :
    val (serve.answer I secrets p) = (toSlice an).bind fun an => val (issuer.reply p an) := by
  have l : an.length = p.requests.length := by have := h.length_eq; simp at this hk ⊢; omega
  have lp : serve.answer_loop I secrets p.form p.requests p.keys p.charge (.new _) 0#usize ⦃ v => v.val = an ⦄ := by
    unfold serve.answer_loop
    apply loop.spec_decr_nat (fun x : alloc.vec.Vec issuer.Answer × Usize => p.requests.length - x.2.val)
      (fun x => x.2.val ≤ p.requests.length ∧ x.1.val = an.take x.2.val)
    · rintro ⟨v, i⟩ ⟨a, b⟩
      unfold serve.answer_loop.body
      dsimp only at *
      split
      · have c : i.val < p.requests.length := by scalar_tac
        have e := (List.forall₂_iff_get.1 h).2 i.val (by simp at hk c ⊢; omega) (by omega)
        rw [one_eq secrets p i c (by omega)]
        simp only [List.get_eq_getElem, List.getElem_zip] at e
        rw [e, bind_tc_ok]
        have : v.length = i.val := by simp [b]; omega
        step as ⟨w, hw⟩
        step as ⟨j, hj⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hw, b, hj, List.take_succ_eq_append_getElem]
      · simp only [WP.spec_ok]
        rw [b, List.take_of_length_le (by scalar_tac)]
    · simp
  obtain ⟨v, e, rfl⟩ := WP.spec_imp_exists lp
  unfold serve.answer
  dsimp only
  rw [if_neg (by scalar_tac), e, bind_tc_ok, toSlice, dif_pos (by scalar_tac)]
  rfl

omit [sylvanite_core.Hasher] in
theorem answers_lift (hM : M.Fixed H) (k) (keys : Slice directory.Entry) (secrets : Slice Sk) (other broken) (t : S.Servers)
    (u) (l : List (message.Request × Option Usize)) (s : Ledger)
    (ow : Owned k keys.val s t (fun i b => ∃ x, secrets.val[i]? = some x ∧ ρ.sk x b))
    (h : ∀ n r (i : Option Usize), l.reverse[n]? = some (r, i) → match (i.bind (keys.val[·.val]?)).bind (s.owner k) with
      | some _ => broken n = false
      | none => item I secrets (r, i) = .ok (toAnswer (broken n) (other n))) :
    Lift (fun _ o => List.Forall₂ (fun x a => item I secrets x = .ok a) l o.1.1.2.1) 0
      (PMF.pure ()) ((serve S.servers (answers S k keys other broken l s) t).run M.step u) := by
  induction l generalizing s with
  | nil => exact Lift.pure .nil
  | cons a l ih =>
    obtain ⟨r, i⟩ := a
    have h0 := h l.length r i (by simp)
    have next : ∀ b lk a, item I secrets (r, i) = .ok (toAnswer (broken l.length) a) → Lift
        (fun _ o => List.Forall₂ (fun x a => item I secrets x = .ok a) ((r, i) :: l) o.1.1.2.1) 0 (PMF.pure ())
        (((serve S.servers (answers S k keys other broken l { s with book := b }) t).run M.step u).map fun o =>
          (((lk ++ o.1.1.1, toAnswer (broken l.length) a :: o.1.1.2.1, o.1.1.2.2), o.1.2), o.2)) := fun b lk a e => by
      rw [← PMF.pure_map id]
      exact Lift.map_iff ((ih { s with book := b } ow fun n r i hn => h n r i (by
        rw [List.reverse_cons, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hn).1, hn])).mono
        (fun _ _ x => .cons e x) le_rfl)
    simp only [answers]
    rcases e : (i.bind (keys.val[·.val]?)).bind (s.owner k) with _ | j <;> rw [e] at h0 <;> dsimp only at h0 ⊢
    · simp only [serve_bind, run_bind, pure_def, serve_pure, run_pure, PMF.pure_bind, bind_pure_map]
      exact next s.book [] _ h0
    · obtain ⟨en, he, hj⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨i, rfl, he⟩ := Option.bind_eq_some_iff.1 he
      obtain ⟨b, pk, hk, x, hx, rel⟩ := ow _ _ _ he hj
      obtain ⟨y, hy, n1, cp⟩ := ρ.answer x b r.blinded.deref r.extensions.deref rel
      rw [bv_deref, bv_deref] at cp
      simp only [serve_bind, run_bind, bind_pure_map, Tok.ask, Scheme.noted, serve_map, serve_call, Scheme.servers, Scheme.onKey, hk, run_map, hM.hon, eval_map,
        PMF.map_comp, PMF.bind_map, Function.comp_def, pure_def, serve_pure, run_pure]
      refine Lift.bind_right fun o ho => ?_
      refine next (S.note s.book (.eval j (bytesV r.extensions.val) (bytesV r.blinded.val)) ([o.1], o.2)) [o.1] o.2 ?_
      simp only [item, hx, serve.evaluate, hy, bind_tc_ok, h0, toAnswer, ← cp o ho]
      rcases y with y | y
      · simp [okOf, toVec_bytes]
      · cases y <;> first | rfl | exact (n1 rfl).elim

/-- An answer as the game's parameters `other` and `broken` give it. -/
def parts : issuer.Answer → Option Bytes × Bool
  | .Done v => (some (bytesV v.val), false)
  | .Refused => (none, false)
  | .Broken => (none, true)

omit [sylvanite_core.Hasher] in
theorem toAnswer_parts (a) : toAnswer (parts a).2 (parts a).1 = a := by
  cases a <;> simp [parts, toAnswer, toVec_bytes]

theorem answers_ok (hM : M.Fixed H) : Answers ρ M := by
  intro k keys secrets p s t hl rng ow foreign
  let l := p.requests.val.zip p.keys.val
  let f (n : ℕ) : Option Bytes × Bool := match l.reverse[n]? with
    | none => (none, false)
    | some (r, i) => match (i.bind (keys.val[·.val]?)).bind (s.owner k) with
      | some _ => (none, false)
      | none => parts ((val (item I secrets (r, i))).getD .Refused)
  refine ⟨fun n => (f n).1, fun n => (f n).2, fun u => ?_⟩
  have len : p.requests.val.length = p.keys.val.length := by simpa using hl.symm
  have snd : l.map Prod.snd = p.keys.val := List.map_snd_zip len.ge
  have := answers_lift ρ hM k keys secrets (fun n => (f n).1) (fun n => (f n).2) t u l s ow fun n r i hn => by
    have h2 : p.keys.val.reverse[n]? = some i := by rw [← snd, ← List.map_reverse, List.getElem?_map, hn]; rfl
    have h1 : p.requests.val.reverse[n]? = some r := by
      rw [← List.map_fst_zip len.le, ← List.map_reverse, List.getElem?_map, hn]; rfl
    simp only [f, hn]
    rcases e : (i.bind (keys.val[·.val]?)).bind (s.owner k) with _ | j <;> dsimp only
    · rw [toAnswer_parts]
      rcases i with _ | i
      · simp [item, val_ok]
      obtain tot := foreign n i h2 (by simpa using e)
      have lt := (rng i (List.mem_reverse.1 (List.mem_of_getElem? h2))).1
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (tot _ (List.getElem?_eq_getElem lt) r h1)
      simp only [item, Option.getD_some, List.getElem?_eq_getElem lt, ha]
      exact val_some.1 ha
  rw [← PMF.pure_map (fun _ : Unit => val (serve.answer I secrets p))]
  exact Lift.eq_of this fun _ o x => answer_eq secrets p _ hl x

end Sylvanite.Impl.Tok.Engine
