import Sylvanite.Proof.Math.Quantum.SeekLazyProve
import Sylvanite.Proof.Math.Quantum.LazyInst
/-! The public programs and KeyGen, as programs, under two functions that agree where it matters. -/
set_option linter.unusedSectionVars false
namespace Sylvanite
open Quantum Suite Seeding Bridge Nizk Consts Final
open Sylvanite.Comp hiding pure

/-- The handlers `ι` and `ι'` make the same program of `c`. -/
def SameP {Q Y : Type} {R : Q → Type} {RY : Y → Type} (ι ι' : ∀ q, Comp Y RY (R q)) {α : Type}
    (c : Comp Q R α) : Prop := c.subst ι = c.subst ι'

namespace SameP
variable {Q Y : Type} {R : Q → Type} {RY : Y → Type} {ι ι' : ∀ q, Comp Y RY (R q)} {α β : Type}

theorem pure (a : α) : SameP ι ι' (Pure.pure a) := rfl
theorem coin (p : PMF α) : SameP ι ι' (Comp.coin p) := rfl
theorem ask {q : Q} (h : ι q = ι' q) : SameP ι ι' (Comp.ask q) :=
  (subst_ask ..).trans (h.trans (subst_ask ..).symm)

theorem bind' {c : Comp Q R α} {f : α → Comp Q R β} {p : α → Prop} (h : SameP ι ι' c)
    (e : (c.subst ι').Ends p) (hf : ∀ a, p a → SameP ι ι' (f a)) : SameP ι ι' (c >>= f) := by
  unfold SameP at *
  rw [Comp.subst_bind, Comp.subst_bind, h]
  exact bind_ends_congr e hf

theorem bind {c : Comp Q R α} {f : α → Comp Q R β} (h : SameP ι ι' c)
    (hf : ∀ a, SameP ι ι' (f a)) : SameP ι ι' (c >>= f) := by
  unfold SameP at *
  rw [Comp.subst_bind, Comp.subst_bind, h, funext hf]

theorem map {c : Comp Q R α} (h : SameP ι ι' c) (f : α → β) : SameP ι ι' (f <$> c) := by
  unfold SameP at *; rw [subst_map, subst_map, h]

theorem forFin {n : ℕ} {c : Fin n → Comp Q R α} (h : ∀ i, SameP ι ι' (c i)) :
    SameP ι ι' (Suite.forFin c) := by
  induction n with
  | zero => exact pure _
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => pure _

theorem retryN {c : Comp Q R (Option α)} (h : SameP ι ι' c) (n) : SameP ι ι' (Suite.retryN c n) := by
  induction n with
  | zero => exact pure _
  | succ n ih => exact h.bind fun | none => ih.map _ | some _ => pure _

theorem subst {Q' : Type} {R' : Q' → Type} {g : ∀ q, Comp Q R (R' q)} {c : Comp Q' R' α}
    (h : SameP (fun q => (g q).subst ι) (fun q => (g q).subst ι') c) : SameP ι ι' (c.subst g) :=
  (subst_subst ..).trans (h.trans (subst_subst ..).symm)

/-- A program without coins whose calls are all answered from functions. -/
theorem det {c : Comp Q R α} (d : c.Det) {H H' : ∀ q, R q} (h : SameLaw H H' c)
    (e : ∀ q, ι q = .pure (H q)) (e' : ∀ q, ι' q = .pure (H' q)) :
    SameP ι ι' c ∧ (c.subst ι').Ends (· ∈ (c.eval H').support) := by
  obtain ⟨a, ha⟩ := d.eval_pure (H := H')
  rw [SameP, funext e, funext e', d.subst_eq ha, d.subst_eq (h.trans ha), ha]
  exact ⟨rfl, .pure _ ((PMF.mem_support_pure_iff _ _).2 rfl)⟩
end SameP

namespace Final
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {Y : Type} {RY : Y → Type}

/-- Handlers that agree where the functions agree, and that answer the key proof's queries from the
functions. -/
structure HandK (H H' : ∀ q, TR C N q) (ι ι' : ∀ q, Comp Y RY (TR C N q)) : Prop where
  same : ∀ q, H q = H' q → ι q = ι' q
  pk : ∀ q, ι (.inr (.inl (.inr (.inr q)))) = .pure (H _)
  pk' : ∀ q, ι' (.inr (.inl (.inr (.inr q)))) = .pure (H' _)

/-- They also answer the queries `shut` of the client's proof from the functions. -/
structure Hand (shut : N.cl.Q → Prop) (H H' : ∀ q, TR C N q) (ι ι' : ∀ q, Comp Y RY (TR C N q)) :
    Prop extends HandK H H' ι ι' where
  cl : ∀ q, shut q → ι (.inr (.inl (.inr (.inl q)))) = .pure (H _)
  cl' : ∀ q, shut q → ι' (.inr (.inl (.inr (.inl q)))) = .pure (H' _)

/-- The same for the client's proof alone. -/
structure HandC (shut : N.cl.Q → Prop) (H H' : ∀ q, N.cl.R q) (ι ι' : ∀ q, Comp Y RY (N.cl.R q)) :
    Prop where
  same : ∀ q, H q = H' q → ι q = ι' q
  cl : ∀ q, shut q → ι q = .pure (H q)
  cl' : ∀ q, shut q → ι' q = .pure (H' q)

/-- What the two functions must share. -/
structure ProgAlike (W : (C.suite N).Codec) (okCl okPk) (shut : N.cl.Q → Prop)
    (H H' : ∀ q, TR C N q) : Prop extends Alike W okCl okPk H H' where
  verify : ∀ {Y : Type} {RY : Y → Type} {ι ι' : ∀ q, Comp Y RY (N.cl.R q)},
    HandC shut (fun q => H (.inr (.inl (.inr (.inl q))))) (fun q => H' (.inr (.inl (.inr (.inl q)))))
      ι ι' → ∀ st K π, okCl π → SameP ι ι' (N.cl.verify st K π)
  prove : ∀ {Y : Type} {RY : Y → Type} {ι ι' : ∀ q, Comp Y RY (N.cl.R q)},
    HandC shut (fun q => H (.inr (.inl (.inr (.inl q))))) (fun q => H' (.inr (.inl (.inr (.inl q)))))
      ι ι' → ∀ st K w m, SameP ι ι' (N.cl.prove st K w m)
  detV : ∀ pk A π, (N.pk.verify pk A π).Det
  detP : ∀ pk A w m r, (N.provePk pk A w m r).Det

namespace ProgAlike
variable {W : (C.suite N).Codec} {okCl okPk shut} {H H' : ∀ q, TR C N q}
  (z : ProgAlike W okCl okPk shut H H') {ι ι' : ∀ q, Comp Y RY (TR C N q)} {α : Type}

/-- The handler on typed queries; `sh` is the one on the suite's queries. -/
abbrev zh (ι : ∀ q, Comp Y RY (TR C N q)) (q : (C.seeding N).Q) := ι (.inr q)
noncomputable abbrev sh (ι : ∀ q, Comp Y RY (TR C N q)) (q : (C.suite N).Q) := ((C.seeding N).base q).subst (zh ι)

theorem typ {c : (C.seeding N).M α} (e : SameP (zh ι) (zh ι') c) : SameP ι ι' (liftR c) :=
  .subst (by simpa only [subst_ask] using e)
theorem lift {c : (C.suite N).M α} (e : SameP (sh ι) (sh ι') c) :
    SameP (zh ι) (zh ι') ((C.seeding N).lift c) := .subst e

theorem onCl {c : Comp N.cl.Q N.cl.R α}
    (e : SameP (fun q => sh ι (.inr (.inl q))) (fun q => sh ι' (.inr (.inl q))) c) :
    SameP (sh ι) (sh ι') (liftCl c) := .subst (by simpa only [subst_ask] using e)

include z
section Key
variable (h : HandK H H' ι ι')
include h

theorem x (q : (C.seeding N).XQ) (e : ∀ π, q = .kid2 π → okPk π := by nofun) :
    SameP (zh ι) (zh ι') (Seeding.extra q) := .ask (h.same _ (z.near.extra q e))

theorem hsh (q : (C.suite N).HQ) (e : ∀ pk π, q ≠ .kid pk π := by nofun) :
    SameP (sh ι) (sh ι') (Suite.hash q) := by
  refine .ask ?_
  cases q <;> first
    | exact absurd rfl (e _ _)
    | exact SameP.ask (ι := zh ι) (ι' := zh ι') (h.same _ (z.near.hash _ e))

theorem kid (pk) {π} (e : okPk π) : SameP (sh ι) (sh ι') (Suite.hash (.kid pk π)) :=
  .ask ((z.x h (.kid1 pk)).bind fun _ => (z.x h (.kid2 π) (by rintro _ ⟨⟩; exact e)).bind fun _ =>
    z.x h (.kid0 ..))

omit z in
theorem onPk {c : Comp N.pk.Q N.pk.R α} (d : c.Det)
    (e : SameLaw (fun q => H (.inr (.inl (.inr (.inr q))))) (fun q => H' (.inr (.inl (.inr (.inr q))))) c) :
    SameP (sh ι) (sh ι') (liftPk c) ∧ ((liftPk c).subst (sh ι')).Ends
      (· ∈ (c.eval fun q => H' (.inr (.inl (.inr (.inr q))))).support) := by
  have := SameP.det (ι := fun q => sh ι (.inr (.inr q))) (ι' := fun q => sh ι' (.inr (.inr q))) d e
    (fun q => (subst_ask ..).trans (h.pk q)) fun q => (subst_ask ..).trans (h.pk' q)
  refine ⟨.subst (by simpa only [subst_ask] using this.1), ?_⟩
  unfold Suite.liftPk; erw [subst_subst]
  simpa only [subst_ask] using this.2

theorem checkKey (pk) {π} (e : okPk π) : SameP (sh ι) (sh ι') ((C.suite N).checkKey pk π) := by
  refine (z.hsh h _).bind fun r => ?_
  split
  · refine (onPk h (z.detV ..) (z.near.verifyPk _ _ _ e)).1.bind fun b => ?_
    split
    · exact (z.kid h _ e).bind fun _ => .pure _
    · exact .pure _
  · exact .pure _

theorem wValidate (b) : SameP (zh ι) (zh ι') ((C.seeding N).wValidate W (cut b)) := by
  unfold Seeding.wValidate; split
  · rename_i e; exact lift (z.checkKey h _ (z.pk _ _ (partialInv_eq e)))
  · exact .pure _

theorem keyAttempt (t) : SameP (sh ι) (sh ι') ((C.seeding N).keyAttempt t) ∧
    (((C.seeding N).keyAttempt t).subst (sh ι')).Ends fun o => ∀ k, o = some k → okPk k.π := by
  unfold Seeding.keyAttempt
  refine ⟨(z.hsh h _).bind fun r => ?_, ?_⟩
  · split
    · dsimp only
      split
      · exact .pure _
      split
      · obtain ⟨a, b⟩ := onPk h (z.detP ..) (z.near.provePk ..)
        refine a.bind' b fun o ho => ?_
        rcases o with _ | π
        · exact .pure _
        · exact (z.kid h _ (z.near.okPk _ _ _ _ _ _ _ ho)).bind fun _ => .pure _
      · exact .pure _
    · exact .pure _
  · rw [Comp.subst_bind]
    refine Ends.bind' _ fun r => ?_
    split
    · dsimp only
      split
      · exact .pure _ nofun
      split
      · rw [Comp.subst_bind]
        refine (onPk h (z.detP ..) (z.near.provePk ..)).2.bind fun o ho => ?_
        rcases o with _ | π
        · exact .pure _ nofun
        · dsimp only; rw [Comp.subst_bind]
          exact Ends.bind' _ fun _ => .pure _ (by rintro _ ⟨⟩; exact z.near.okPk _ _ _ _ _ _ _ ho)
      · exact .pure _ nofun
    · exact .pure _ nofun

theorem keyGenZ (s) : SameP (zh ι) (zh ι') ((C.seeding N).keyGen s) ∧
    (((C.seeding N).keyGen s).subst (zh ι')).Ends fun o => ∀ k, o = some k → okPk k.2.π := by
  have l : ∀ (ts : Fin P.keyTries → (C.seeding N).KT) l,
      SameP (sh ι) (sh ι') (firstSome (fun a => Option.map (a, ·) <$> (C.seeding N).keyAttempt (ts a)) l) ∧
      ((firstSome (fun a => Option.map (a, ·) <$> (C.seeding N).keyAttempt (ts a)) l).subst (sh ι')).Ends
        fun o => ∀ k, o = some k → okPk k.2.π := fun ts l => by
    induction l with
    | nil => exact ⟨.pure _, .pure _ nofun⟩
    | cons a l ih =>
      refine ⟨((z.keyAttempt h _).1.map _).bind fun | none => ih.1 | some _ => .pure _, ?_⟩
      simp only [firstSome, Comp.subst_bind, bind_map_left]
      refine (z.keyAttempt h _).2.bind ?_
      rintro (_ | k) hk
      · exact ih.2
      · exact .pure _ (by rintro _ ⟨⟩; exact hk _ rfl)
  refine ⟨SameP.bind ((SameP.forFin fun a => z.x h (.kseed a _)).bind fun σ =>
    .forFin fun a => z.x h (.ktape (σ a))) fun ts => lift (l ts _).1, ?_⟩
  rw [Seeding.keyGen, Comp.subst_bind]
  refine Ends.bind' _ fun ts => ?_
  rw [Seeding.lift, subst_subst]
  exact (l ts _).2

variable (Good : P.PkWit → Prop)

theorem keyGen (s) : SameP ι ι' ((typed W (attempts W) Good).keyGen s) := by
  simp only [Final.typed]; split
  · exact .pure _
  refine typ (SameP.bind' (p := fun o => ∀ k, o.2 = some k → okPk k.2.π)
    ((z.keyGenZ h _).1.map _) ?_ fun ⟨l, o⟩ e => ?_)
  · erw [subst_map]
    exact (z.keyGenZ h _).2.bind fun o ho => Ends.pure (P := fun o : ℕ × _ => ∀ k, o.2 = some k → _) _ ho
  rcases o with _ | ⟨a, sk⟩
  · exact .pure _
  · exact (z.x h _ (by rintro _ ⟨⟩; exact e _ rfl)).bind fun _ => .pure _

theorem make : SameP ι ι' (typed W (attempts W) Good).make :=
  (SameP.coin _).bind (z.keyGen h Good)

theorem validate (pk r) : SameP ι ι' ((typed W (attempts W) Good).validate pk r) :=
  (typ ((z.wValidate h pk).map _)).map _

theorem stored (b r) : SameP ι ι' ((typed W (attempts W) Good).stored b r) := by
  refine (typ (SameP.map ?_ _)).map _
  unfold loadShort; split
  · exact .pure _
  refine (lift (z.hsh h _)).bind fun r => ?_
  split
  · exact SameP.bind ((z.x h (.kid1 _)).bind fun _ => z.x h (.kid0 ..)) fun _ => .pure _
  · exact .pure _

theorem finish : ∀ st r, SameP ι ι' ((clientSim W Good).finish st r)
  | none, _ => .pure _
  | some (_, _, _, _), r => by
    simp only [Final.clientSim]; split
    · exact .pure _
    refine (typ (lift ?_)).map _
    unfold Suite.simAccept; split_ifs
    · exact .pure _
    · exact .pure _
    · exact (SameP.coin _).bind fun _ => (z.hsh h _).bind fun _ => .pure _

theorem reply : ∀ st, SameP ι ι' ((echo W Good).reply st)
  | none => .pure _
  | some (_, _, _, _) => by
    refine typ ((lift ?_).map _)
    unfold Suite.respond; dsimp only; split
    · exact .pure _
    · exact (z.hsh h _).bind fun _ => .pure _

end Key

variable (h : Hand shut H H' ι ι') (Good : P.PkWit → Prop)
include h

omit z in
theorem handC : HandC shut (fun q => H (.inr (.inl (.inr (.inl q)))))
    (fun q => H' (.inr (.inl (.inr (.inl q))))) (fun q => sh ι (.inr (.inl q)))
    fun q => sh ι' (.inr (.inl q)) :=
  ⟨fun _ e => SameP.ask (ι := zh ι) (ι' := zh ι') (h.same _ e),
    fun q e => (subst_ask ..).trans (h.cl q e), fun q e => (subst_ask ..).trans (h.cl' q e)⟩

theorem start (k t l) : SameP ι ι' ((clientSim W Good).start k t l) := by
  simp only [Final.clientSim]; split
  swap; · exact .pure _
  split
  · exact .pure _
  refine (typ (lift ((z.hsh h.toHandK _).bind fun r => ?_))).map _
  split
  swap; · exact .pure _
  refine onCl (SameP.retryN ((SameP.coin _).bind fun c => ?_) _)
  split
  · refine (z.prove (handC h) ..).bind fun o => ?_
    rcases o with _ | π
    · exact .pure _
    · dsimp only; split <;> exact .pure _
  · exact .pure _

theorem again (pk t q r) : SameP ι ι' ((echo W Good).again pk t q r) := by
  refine (typ ?_).map _
  unfold Final.again; split
  swap; · exact .pure _
  rename_i e
  refine (z.wValidate h.toHandK pk).bind fun o => ?_
  rcases o with _ | ck
  · exact .pure _
  refine lift ((z.hsh h.toHandK _).bind fun r => ?_)
  split
  · exact (onCl (z.verify (handC h) _ _ _ (z.req _ _ (partialInv_eq e)))).map _
  · exact .pure _

end ProgAlike

variable {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K] {c : ClientCfg P K} {k : KeyCfg P}
  (h : C.Fits) (f : ProofFits c k) (s : C.Small c k) (z : LazyFits c k)

include s z in
open Classical in
/-- Lazy and full reading, when the streams of both proofs and the key proof's hashes are read. -/
theorem progAlike (O) : ProgAlike (N := proofs C.hashes c k) (C.wire c k) ((C.clCodec c).Wf c.l)
    (ShortPk C k) (fun q => Sum.isRight q) (lazyFn O (bridge h (proofBytes h f)))
    (fullFn (bridge h (proofBytes h f)) O) := by
  have := countable_of_st (fun _ => rfl) (stCl_inj h)
  have : NeZero c.B := ⟨f.Bc⟩
  have ncl := wire_near O (clCodec_ok h f).inj (g := c.g) (logN := c.logN) z.cl.1 z.cl.2.1
    (fun _ => rfl) (fun _ _ => used_cl h s)
    (H := fun q => lazyFn O (bridge h (proofBytes h f)) (.inr (.inl (.inr (.inl q)))))
    (fun _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
  have fcl : ∀ key, ((c.tail C.hashes).iop.comap (·, key)).Fit
      fun i m => ((C.clCodec c).msg i m).isSome := fun key =>
    ⟨Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ z.cl.2.2.1),
      show c.μ + 3 ≤ _ by have := z.cl.2.2.2; omega, le_rfl,
      fun _ _ e => (Sampler.run_queries e).2.1.2,
      fun st W r => TailA.msg_isSome (c.tail C.hashes) rfl c.bits (st, key) W r⟩
  refine ⟨lazy_agree h f s z O, fun g st key π w => ?_, fun g st key w m => ?_, fun pk A π => ?_,
    fun _ _ _ _ _ => det_prove ..⟩
  · change Comp.subst _ (if π.msgs.length = _ then _ else _) =
      Comp.subst _ (if π.msgs.length = _ then _ else _)
    erw [if_pos w.len]
    exact verify_prog (H := fun q => lazyFn O (bridge h (proofBytes h f)) (.inr (.inl (.inr (.inl q)))))
      (H' := (Wire.bridge (clCodec_ok h f).inj c.B).typedFn O) ncl (fcl key)
      (fun q => g.same (.inl q)) (fun q => g.cl (.inr q) rfl) (fun q => g.cl' (.inr q) rfl)
      _ w.len w.msg w.nonce
  · exact (SameP.coin _).bind fun _ =>
      prove_prog (H := fun q => lazyFn O (bridge h (proofBytes h f)) (.inr (.inl (.inr (.inl q)))))
      (H' := (Wire.bridge (clCodec_ok h f).inj c.B).typedFn O) ncl (fcl key)
      (fun q => g.same (.inl q)) (fun q => g.cl (.inr q) rfl) (fun q => g.cl' (.inr q) rfl) ..
  · change Comp.Det (if π.msgs.length = _ then _ else _)
    by_cases e : π.msgs.length = (k.tail C.hashes).iop.n
    · erw [if_pos e]; exact det_verify ..
    · erw [if_neg e]; exact .pure _

end Final
end Sylvanite
