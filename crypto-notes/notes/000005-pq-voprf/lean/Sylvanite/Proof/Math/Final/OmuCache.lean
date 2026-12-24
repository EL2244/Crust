import Sylvanite.Spec.Final.RedCache
import Sylvanite.Proof.Math.Protocol.Bytes.WireOmu
import Sylvanite.Proof.Math.Hash
import Sylvanite.Proof.Math.Pack
import Sylvanite.Proof.Math.Final.Basic
import Sylvanite.Proof.Math.Protocol.Bytes.FactsCorrect
/-! The cache is a perfect simulation under every hash function. -/
open ENNReal
namespace Sylvanite.Final
open Function Model Suite Seeding
open Sylvanite.Comp hiding pure

theorem eval_right {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {α} (H : ∀ q, SumR R R' q)
    (c : Comp Q' R' α) : (liftR c).eval H = c.eval fun q => H (.inr q) :=
  eval_subst_of (fun q => H (.inr q)) H _ (fun _ => rfl) c

section
variable {S : Suite} {Z : Seeding S} (H : ∀ q, Z.R q) {α : Type}

theorem eval_zlift (c : S.M α) : (Z.lift c).eval H = c.eval (induced H) :=
  eval_subst_of _ H _ (fun q => eval_of_val (val_base H q)) c

theorem mem_firstSome {Q T β : Type} {R : Q → Type} {H : ∀ q, R q} {c : T → Comp Q R (Option β)} {ts b}
    (h : some b ∈ ((firstSome c ts).eval H).support) : ∃ t, some b ∈ ((c t).eval H).support := by
  induction ts with
  | nil => simp [firstSome] at h
  | cons t ts ih =>
    simp only [firstSome, eval_bind, PMF.mem_support_bind_iff] at h
    obtain ⟨_ | a, ha, h⟩ := h
    · exact ih h
    · obtain rfl : b = a := by simpa using h
      exact ⟨t, ha⟩

/-- The matrix and the id of a generated key are those that anyone computes. -/
theorem keyGen_public {seed a sk} (h : some (a, sk) ∈ ((Z.keyGen seed).eval H).support) :
    S.H.toA (induced H (.inl (.expA sk.pk.seed))) = some sk.A ∧
      sk.kid = induced H (.inl (.kid sk.pk sk.π)) := by
  simp only [Seeding.keyGen, eval_bind, PMF.mem_support_bind_iff, eval_zlift] at h
  obtain ⟨ts, -, h⟩ := h
  replace h := mem_firstSome h
  obtain ⟨t, h⟩ := h
  simp only [eval_map, PMF.mem_support_map_iff, Option.map_eq_some_iff] at h
  obtain ⟨_, h, sk', rfl, e⟩ := h
  obtain ⟨-, rfl⟩ := Prod.mk.inj e
  simp only [Seeding.keyAttempt, eval_bind, Suite.hash, eval_ask, PMF.pure_bind] at h
  split at h
  · rename_i A hA
    split_ifs at h with hc
    · split at h
      · simp only [eval_bind, PMF.mem_support_bind_iff] at h
        obtain ⟨_ | π, -, h⟩ := h
        · simp at h
        · simp at h
          subst h
          exact ⟨hA, rfl⟩
      · simp at h
    · simp at h
  · simp at h

theorem evaluate_eq (sk : S.ServerKey) (t r) : S.evaluate sk t r =
    recheck ⟨sk.kid, sk.full⟩ t r >>= fun b => if b then
      some <$> S.respond sk.kid t r.ct (Params.decrypt sk.coins.S r.ct) else pure none := by
  simp only [evaluate, recheck, bind_assoc]
  congr 1; funext x
  cases S.H.toH x <;> rfl
end

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {M : Model (TQ C N) (TR C N)}
  {W : (C.suite N).Codec} {Good : P.PkWit → Prop}

/-- The scheme of the one-key game. -/
noncomputable abbrev freshT (W : (C.suite N).Codec) (Good : P.PkWit → Prop) :=
  (typed W (attempts W) Good).fresh

/-- A request starts with its ciphertext. -/
def CtFirst (W : (C.suite N).Codec) : Prop := ∀ r, (W.req r).take (8 * P.ctWords) = r.ct.enc

theorem CtFirst.cut (h : CtFirst W) {b r} (e : partialInv W.req (cut b) = some r) :
    b.take (8 * P.ctWords) = r.ct.enc := by
  have e := partialInv_some e
  have h := h r
  unfold Final.cut at e
  split_ifs at e
  · rw [← e, h]
  · have l := congrArg List.length h
    rw [e, Params.Ct.length_enc] at l
    rw [← h, e, show 8 * P.ctWords = 0 from l.symm.trans (by simp)]; simp

abbrev LState (W : (C.suite N).Codec) (Good : P.PkWit → Prop) :=
  (Unit × Book) × (freshT W Good).Servers

noncomputable def leftH (q : Scheme.One) (s : LState W Good) :
    Comp (TQ C N) (TR C N) (q.srv.Ans ℕ × LState W Good) :=
  (fun o => (o.1, ((), (freshT W Good).note s.1.2 q.srv o.1), o.2)) <$>
    (freshT W Good).servers q.srv s.2

abbrev RState (C : Consts P) (N : Proofs P C.hashes) := Cache × ((C.suite N).H.Tag → ℕ)

noncomputable def rightEval (W : (C.suite N).Codec) (sk : (C.suite N).ServerKey)
    (k : (C.suite N).ClientKey) (info req : Bytes) (s : RState C N) :
    Comp (TQ C N) (TR C N) ((List ℕ × Option Bytes) × RState C N) :=
  match partialInv W.tag info, partialInv W.req (cut req) with
  | some t, some r => match s.1.lookup (info, req.take (8 * P.ctWords)) with
    | some y => (fun b => (([0], if b then some y else none), s)) <$>
        liftR ((C.seeding N).lift (recheck k t r))
    | none => (fun o : Option (C.suite N).Response × _ => (([0], o.1.map W.resp),
        (o.1.map fun y => ((info, req.take (8 * P.ctWords)), W.resp y)).toList ++ s.1, o.2)) <$>
        liftR ((C.seeding N).omuOracle sk (.inl (.eval t r)) s.2)
  | _, _ => pure (([0], none), s)

noncomputable def rightCheck (W : (C.suite N).Codec) (sk : (C.suite N).ServerKey)
    (info input out : Bytes) (s : RState C N) :
    Comp (TQ C N) (TR C N) ((List ℕ × Bool) × RState C N) :=
  match partialInv W.tag info, partialInv W.input input, partialInv encD out with
  | some t, some x, some d => (fun o : Bool × _ => (([0], o.1), s.1, o.2)) <$>
      liftR ((C.seeding N).omuOracle sk (.inl (.check t x d)) s.2)
  | _, _, _ => pure (([0], false), s)

noncomputable def rightH (W : (C.suite N).Codec) (sk : (C.suite N).ServerKey)
    (k : (C.suite N).ClientKey) (pk : Bytes) : ∀ q : Scheme.One, RState C N →
    Comp (TQ C N) (TR C N) (q.srv.Ans ℕ × RState C N)
  | .eval info req, s => rightEval W sk k info req s
  | .check info input out, s => rightCheck W sk info input out s
  | .upkeep, s => pure (([0], some pk), s)

theorem serve_cached (sk k pk) {α} (A : M.Adv Scheme.One (fun q => q.srv.Ans ℕ) α) (c n) :
    serve (fun q n => liftR ((C.seeding N).omuOracle sk (.inl q) n)) (wrap (cached W k pk) A c) n =
      (fun o => ((o.1, o.2.1), o.2.2)) <$> serve (rightH W sk k pk) A (c, n) := by
  refine serve_wrap_of _ _ _ ?_ A c n
  rintro (⟨info, req⟩ | ⟨info, x, y⟩ | _) s
  · simp only [cached, rightH, rightEval]
    rcases partialInv W.tag info with _ | t
    · rfl
    rcases partialInv W.req (cut req) with _ | r
    · rfl
    dsimp only
    rcases s.1.lookup (info, req.take (8 * P.ctWords)) with _ | y <;> simp <;>
      exact (hon_map ..).symm
  · simp only [cached, rightH, rightCheck]
    rcases partialInv W.tag info with _ | t
    · rfl
    rcases partialInv W.input x with _ | x
    · rfl
    rcases partialInv encD y with _ | y
    · rfl
    simp; exact (hon_map ..).symm
  · rfl

theorem serve_one {α} (A : M.Adv Scheme.One (fun q => q.srv.Ans ℕ) α) (b s) :
    serve (freshT W Good).servers (wrap (freshT W Good).noted
      (wrap (fun q (u : Unit) => (·, u) <$> call (RG := Srv.Ans ℕ) q.srv) A ()) b) s =
      (fun o => (((o.1, ()), o.2.1.2), o.2.2)) <$> serve leftH A (((), b), s) := by
  rw [wrap_wrap, serve_map, serve_wrap_of _ _ leftH, Functor.map_map]
  intro q s
  simp [Scheme.noted, leftH]

section
variable {sk : (C.suite N).ServerKey} {e pk : Bytes} {s : (freshT W Good).Servers}
  (hk : s.keys = [some ((sk, e), pk)]) (u : Unit) (b : Book)
include hk

theorem leftH_eval (info req) : leftH (.eval info req) ((u, b), s) = (fun o => (([0], o),
    ((), if o.isSome then b.answer (0, info, req.take (8 * P.ctWords)) else b), s)) <$>
    liftR ((C.seeding N).wEvaluate W sk info (cut req)) := by
  obtain ⟨_, _, _, _⟩ := s
  obtain rfl := hk
  show _ <$> _ <$> _ <$> liftR (_ <$> _) = _
  simp only [liftR, subst_map, Functor.map_map]
  exact (Functor.map_map ..).trans (Functor.map_map ..)

theorem leftH_check (info x y) : leftH (.check info x y) ((u, b), s) =
    (fun o => (([0], decide (o.map encD = some y)),
      ((), { b with tested := (0, info, x) :: b.tested }), s)) <$>
    liftR ((C.seeding N).wPrf W sk.kid sk.coins.k info x) := by
  obtain ⟨_, _, _, _⟩ := s
  obtain rfl := hk
  show _ <$> _ <$> _ <$> liftR (_ <$> _) = _
  simp only [liftR, subst_map, Functor.map_map]
  exact (Functor.map_map ..).trans (Functor.map_map ..)

theorem leftH_upkeep : leftH .upkeep ((u, b), s) =
    pure (([0], some (W.pk (sk.pk, sk.π))), ((), b), s) := by
  obtain ⟨_, _, _, _⟩ := s
  obtain rfl := hk
  rfl
end

/-- The book against the cache and the counters. -/
structure Agree (H : ∀ q, TR C N q) (sk : (C.suite N).ServerKey) (e pk : Bytes)
    (l : LState W Good) (r : Cache × ((C.suite N).H.Tag → ℕ)) : Prop where
  keys : l.2.keys = [some ((sk, e), pk)]
  given : l.1.2.given = []
  cnt : ∀ t, l.1.2.cnt 0 (W.tag t) = r.2 t
  seen : ∀ a b, (0, a, b) ∈ l.1.2.seen ↔ (r.1.lookup (a, b)).isSome
  good : ∀ t (ct : P.Ct) y, r.1.lookup (W.tag t, ct.enc) = some y → ∃ y', W.resp y' = y ∧
    ((C.suite N).respond sk.kid t ct (Params.decrypt sk.coins.S ct)).eval
      (induced fun q => H (.inr q)) = PMF.pure y'

theorem eval_up {α β} (H : ∀ q, TR C N q) (f : α → β) (c : (C.suite N).M α) :
    (f <$> liftR ((C.seeding N).lift c)).eval H = (c.eval (induced fun q => H (.inr q))).map f := by
  rw [eval_map, eval_right, eval_zlift]

variable (hW : W.Ok) (hc : CtFirst W) {H : ∀ q, TR C N q} {sk : (C.suite N).ServerKey} {e pk : Bytes}
  {u : Unit} {b : Book} {s : (freshT W Good).Servers} {r : Cache × ((C.suite N).H.Tag → ℕ)}
  (h : Agree H sk e pk ((u, b), s) r)
include h

include hW in
theorem Agree.new {t : (C.suite N).H.Tag} {ct : P.Ct} {y'} (hl : r.1.lookup (W.tag t, ct.enc) = none)
    (hy : ((C.suite N).respond sk.kid t ct (Params.decrypt sk.coins.S ct)).eval
      (induced fun q => H (.inr q)) = PMF.pure y') :
    Agree H sk e pk (((), b.answer (0, W.tag t, ct.enc)), s)
      (((W.tag t, ct.enc), W.resp y') :: r.1, update r.2 t (r.2 t + 1)) := by
  have ns : (0, W.tag t, ct.enc) ∉ b.seen := fun m => by simpa [hl] using (h.seen _ _).1 m
  refine ⟨h.keys, ?_, fun t' => ?_, fun a c => ?_, fun t' ct' y e => ?_⟩
  · simpa [Book.answer, ns] using h.given
  · have := h.cnt t'
    by_cases e : t' = t
    · subst e; simpa [Book.answer, ns] using this
    · simpa [Book.answer, ns, e, hW.tag.ne e] using this
  · have := h.seen a c
    simp only [Book.answer, ns, if_false, List.lookup_cons, List.mem_cons] at this ⊢
    rw [this]
    by_cases e : (a, c) = (W.tag t, ct.enc)
    · cases e; simp
    · have e' : ((a, c) == (W.tag t, ct.enc)) = false := by simpa using e
      simp only [e', Prod.mk.injEq, true_and, or_iff_right_iff_imp]
      exact fun x => absurd (Prod.ext x.1 x.2) e
  · simp only [List.lookup_cons] at e
    split at e
    · rename_i e'
      obtain ⟨e1, e2⟩ := Prod.mk.inj (eq_of_beq e')
      obtain rfl := hW.tag e1
      obtain rfl := Params.Ct.enc_injective e2
      exact ⟨y', Option.some.inj e, hy⟩
    · exact h.good _ _ _ e

include hW hc in
theorem agree_eval (info req) :
    Lift (fun (o : (List ℕ × Option Bytes) × _) (o' : (List ℕ × Option Bytes) × _) =>
      o.1 = o'.1 ∧ Agree H sk e pk o.2 o'.2) 0 (Comp.eval (α := (List ℕ × Option Bytes) × LState W Good) H (leftH (.eval info req) ((u, b), s)))
      ((rightEval W sk ⟨sk.kid, sk.full⟩ info req r).eval H) := by
  erw [leftH_eval h.keys]
  unfold rightEval wEvaluate
  rcases ht : partialInv W.tag info with _ | t
  · refine Lift.pure ?_; exact ⟨rfl, h⟩
  rcases hr : partialInv W.req (cut req) with _ | rq
  · refine Lift.pure ?_; exact ⟨rfl, h⟩
  obtain rfl := partialInv_some ht
  rw [hc.cut hr]
  obtain ⟨y', hy'⟩ := (det_respond (S := C.suite N) sk.kid t rq.ct
    (Params.decrypt sk.coins.S rq.ct)).eval_pure (H := induced fun q => H (.inr q))
  have ev : ((C.suite N).evaluate sk t rq).eval (induced fun q => H (.inr q)) =
      ((recheck ⟨sk.kid, sk.full⟩ t rq).eval (induced fun q => H (.inr q))).map
        fun b => if b then some y' else none := by
    rw [evaluate_eq, eval_bind, PMF.map]
    congr 1; funext b
    cases b <;> simp [hy', PMF.pure_map]
  have e1 : (liftR (Option.map W.resp <$> (C.seeding N).lift ((C.suite N).evaluate sk t rq))).eval H
      = ((recheck ⟨sk.kid, sk.full⟩ t rq).eval (induced fun q => H (.inr q))).map
        fun b => if b then some (W.resp y') else none := by
    rw [eval_right, eval_map, eval_zlift, ev, PMF.map_comp]
    congr 1; funext b; cases b <;> rfl
  dsimp only
  rw [eval_map, e1, PMF.map_comp]
  rcases hl : r.1.lookup (W.tag t, rq.ct.enc) with _ | y
  · have e2 : (liftR ((C.seeding N).omuOracle sk (.inl (.eval t rq)) r.2)).eval H =
        ((recheck ⟨sk.kid, sk.full⟩ t rq).eval (induced fun q => H (.inr q))).map
        fun b => if b then (some y', update r.2 t (r.2 t + 1)) else (none, r.2) := by
      refine (eval_right ..).trans ((eval_zlift ..).trans ((eval_bind ..).trans ?_))
      rw [ev, PMF.bind_map, PMF.map]
      congr 1; funext b; cases b <;> rfl
    dsimp only
    rw [eval_map, e2, PMF.map_comp]
    refine (Lift.of_map _ _ _ fun ok _ => ?_)
    cases ok
    · exact ⟨rfl, h⟩
    · exact ⟨rfl, h.new hW hl hy'⟩
  · obtain ⟨y'', rfl, e⟩ := h.good t rq.ct y hl
    obtain rfl : y'' = y' := by
      have := e.symm.trans hy'
      simpa using congrArg PMF.support this
    have ms : (0, W.tag t, rq.ct.enc) ∈ b.seen := (h.seen _ _).2 (by simp [hl])
    dsimp only
    rw [eval_up]
    refine Lift.of_map _ _ _ fun ok _ => ?_
    cases ok
    · exact ⟨rfl, h⟩
    · refine ⟨rfl, ?_⟩
      show Agree H sk _ pk (((), b.answer _), s) r
      rw [Book.answer, if_pos ms]; exact h

theorem agree_check (info x y) :
    Lift (fun (o : (List ℕ × Bool) × _) (o' : (List ℕ × Bool) × _) =>
      o.1 = o'.1 ∧ Agree H sk e pk o.2 o'.2) 0 (Comp.eval (α := (List ℕ × Bool) × LState W Good) H (leftH (.check info x y) ((u, b), s)))
      ((rightCheck W sk info x y r).eval H) := by
  erw [leftH_check h.keys]
  unfold rightCheck wPrf
  have h' : Agree H sk e pk (((), { b with tested := (0, info, x) :: b.tested }), s) r :=
    ⟨h.keys, h.given, h.cnt, h.seen, h.good⟩
  rcases partialInv W.tag info with _ | t
  · refine Lift.pure ?_; exact ⟨Prod.ext rfl (decide_eq_false (p := (none : Option Bytes) = some y) nofun), h'⟩
  rcases partialInv W.input x with _ | x'
  · refine Lift.pure ?_; exact ⟨Prod.ext rfl (decide_eq_false (p := (none : Option Bytes) = some y) nofun), h'⟩
  dsimp only
  rw [eval_up]
  rcases hy : partialInv encD y with _ | d
  · refine Lift.map_left (Lift.of_forall fun o _ _ m => ?_)
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 m
    refine ⟨Prod.ext rfl (decide_eq_false ?_), h'⟩
    rcases o with _ | o
    · exact nofun
    · exact fun e => partialInv_none.1 hy ⟨o, Option.some.inj e⟩
  · obtain rfl := partialInv_some hy
    have e2 : (liftR ((C.seeding N).omuOracle sk (.inl (.check t x' d)) r.2)).eval H =
        (((C.suite N).prf sk.kid sk.coins.k t x').eval (induced fun q => H (.inr q))).map
        fun o => (decide (o = some d), r.2) := by
      exact (eval_right ..).trans ((eval_zlift ..).trans (eval_bind ..))
    dsimp only
    rw [eval_map, e2]
    erw [PMF.map_comp]
    refine (Lift.of_map _ _ _ fun o _ => ⟨Prod.ext rfl ?_, h'⟩)
    rcases o with _ | o
    · rfl
    · exact decide_eq_decide.2 ⟨fun e => congrArg some (encD_injective (Option.some.inj e)),
        fun e => congrArg (Option.map encD) e⟩

omit h in
include hW hc in
theorem agree_step (q l) (h : Agree (W := W) (Good := Good) H sk e pk l r) :
    Lift (fun o o' => o.1 = o'.1 ∧ Agree H sk e pk o.2 o'.2) 0 ((leftH q l).eval H)
      ((rightH W sk ⟨sk.kid, sk.full⟩ (W.pk (sk.pk, sk.π)) q r).eval H) := by
  obtain ⟨⟨u, b⟩, s⟩ := l
  rcases q with ⟨info, req⟩ | ⟨info, x, y⟩ | _
  · exact agree_eval hW hc h info req
  · exact agree_check h info x y
  · rw [leftH_upkeep h.keys]
    exact Lift.pure ⟨rfl, h⟩

end Sylvanite.Final
