import Sylvanite.Proof.Math.Uc.QMixLocalDefs
import Sylvanite.Proof.Math.Uc.InstLazy
import Sylvanite.Spec.Uc.QMixInside
import Sylvanite.Proof.Math.Quantum.ZkDefs
import Sylvanite.Proof.Math.Quantum.Closure
import Sylvanite.Proof.Math.Protocol.Omu.Queries
/-! Parties under listed keys ask no hash that names another key. -/
namespace Sylvanite.Final.Uc
open Function (partialInv)
open Suite Seeding Bridge Consts Nizk
open Sylvanite.Comp hiding pure

section
variable {Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type}

open Classical in
theorem deaf_of_cost {p : Q → Prop} {c : Comp Q R α} (h : c.Cost (fun q => if p q then 1 else 0) 0) :
    Deaf p c := fun H H' e => by
  induction c with
  | pure a => rfl
  | sample d k ih => simp only [eval_sample]; exact congrArg _ (funext fun b => ih b (h.of_sample b))
  | query q k ih =>
    obtain ⟨h0, hk⟩ := h.of_query
    have : ¬ p q := fun hp => by simp [hp] at h0
    simp only [eval_query, e q this]
    exact ih _ ((hk _).mono (by omega))

theorem bind0 {w : Q → ℕ} {c : Comp Q R α} {k : α → Comp Q R β} (h : c.Cost w 0)
    (hk : ∀ a, (k a).Cost w 0) : (c >>= k).Cost w 0 := Cost.bind (n := 0) (m := 0) h hk

theorem forFin0 {w : Q → ℕ} {n} {c : Fin n → Comp Q R α} (h : ∀ i, (c i).Cost w 0) :
    (forFin c).Cost w 0 := by simpa using cost_forFin h

theorem ends_subst {P : α → Prop} {c : Comp Q R α} (h : c.Ends P) (g : ∀ q, Comp Q' R' (R q)) :
    (c.subst g).Ends P := by
  induction h with
  | pure a h => exact .pure _ h
  | query q k _ ih => exact .bind' _ ih
  | sample p k _ ih => exact .sample _ _ ih

theorem ends_map {P : β → Prop} {f : α → β} {c : Comp Q R α} (h : c.Ends fun a => P (f a)) :
    (f <$> c).Ends P := h.bind fun _ e => .pure _ e

theorem ends_may {P : α → Prop} {c : Comp Q R α} (h : c.Ends P) {H a} (e : May H c a) : P a := by
  induction h with
  | pure a h => cases (PMF.mem_support_pure_iff _ _).1 e; exact h
  | query q k _ ih => exact ih _ e
  | sample p k _ ih =>
    obtain ⟨b, -, e⟩ := (PMF.mem_support_bind_iff _ _ _).1 e
    exact ih b e

theorem ends_firstSomeN {T : Type} {P : α → Prop} {c : T → Comp Q R (Option α)}
    (h : ∀ t, (c t).Ends fun o => ∀ a, o = some a → P a) (l : List T) :
    (firstSomeN c l).Ends fun o => ∀ a, o.2 = some a → P a := by
  induction l with
  | nil => exact .pure _ (by simp)
  | cons t l ih =>
    refine (h t).bind fun o e => ?_
    cases o with
    | none => exact ends_map ih
    | some a => exact .pure _ e
end

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (p : Digest → Prop) {α : Type}

open Classical in
/-- Weight one on hashes that name a key in `p`. -/
noncomputable def wKid (q : (C.seeding N).Q) : ℕ := if ∃ k, kidOf q = some k ∧ p k then 1 else 0

noncomputable def wKidS (q : (C.suite N).Q) : ℕ := wKid p (Sum.inl q : (C.seeding N).Q)

variable {p}

theorem wKid_none {q : (C.seeding N).Q} (h : kidOf q = none) : wKid p q = 0 := by simp [wKid, h]
theorem wKid_some {q : (C.seeding N).Q} {k} (h : kidOf q = some k) (hk : ¬ p k) : wKid p q = 0 := by
  simp [wKid, h, hk]

theorem extra0 (q : (C.seeding N).XQ) : (extra q).Cost (wKid p) 0 :=
  (Cost.ask _).mono (wKid_none (by rfl)).le
theorem hash0 {q : (C.suite N).HQ} (h : wKid p (.inl (.inl q) : (C.seeding N).Q) = 0) :
    (Suite.hash q).Cost (wKidS p) 0 := (Cost.ask _).mono h.le
theorem lift0 {c : (C.suite N).M α} (h : c.Cost (wKidS p) 0) : ((C.seeding N).lift c).Cost (wKid p) 0 := by
  refine cost_subst_zero (fun q e => ?_) h
  rcases q with (_ | _ | _ | _ | _ | _) | _
  case inl.kid => exact bind0 (extra0 _) fun _ => bind0 (extra0 _) fun _ => extra0 _
  all_goals exact (Cost.ask _).mono e.le
theorem cl0 (c : Comp (C.suite N).cl.Q (C.suite N).cl.R α) : (liftCl c).Cost (wKidS p) 0 :=
  Cost.subst (w := fun _ => 0) (w' := wKidS p) (fun q => (Cost.ask (w := wKidS p) _).mono
    (wKid_none (q := .inl (.inr (.inl q))) rfl).le) (Cost.zero c)
theorem pk0 (c : Comp (C.suite N).pk.Q (C.suite N).pk.R α) : (liftPk c).Cost (wKidS p) 0 :=
  Cost.subst (w := fun _ => 0) (w' := wKidS p) (fun q => (Cost.ask (w := wKidS p) _).mono
    (wKid_none (q := .inl (.inr (.inr q))) rfl).le) (Cost.zero c)

theorem keyGen0 (seed) : ((C.seeding N).keyGen seed).Cost (wKid p) 0 := by
  refine bind0 (bind0 (forFin0 fun _ => extra0 _) fun _ => forFin0 fun _ => extra0 _) fun ts =>
    lift0 ((Weigh.firstSome_cost (m := 0) (fun i => Cost.map ?_ _) _).1.mono (by simp))
  refine bind0 (hash0 (wKid_none (by rfl))) fun r => ?_
  dsimp only
  split
  · split_ifs
    · split
      · refine bind0 (pk0 _) fun π => ?_
        split
        exacts [bind0 (hash0 (wKid_none (by rfl))) fun _ => .pure .., .pure ..]
      · exact .pure ..
    · exact .pure ..
  · exact .pure ..

variable (W : (C.suite N).Codec)

theorem validate0 (pk) : ((C.seeding N).wValidate W pk).Cost (wKid p) 0 := by
  unfold wValidate; split
  swap; · exact .pure ..
  refine lift0 (bind0 (hash0 (wKid_none (by rfl))) fun r => ?_)
  split
  · refine bind0 (pk0 _) fun o => ?_
    split_ifs
    exacts [bind0 (hash0 (wKid_none (by rfl))) fun _ => .pure .., .pure ..]
  · exact .pure ..

theorem load0 (s) : (loadShort C N s).Cost (wKid p) 0 := by
  unfold loadShort; split
  · exact .pure ..
  refine bind0 (lift0 (hash0 (wKid_none (by rfl)))) fun r => ?_
  split
  swap; · exact .pure ..
  exact bind0 (bind0 (extra0 _) fun _ => extra0 _) fun _ => .pure ..

theorem blind0 {ck : (C.suite N).ClientKey} (h : ¬ p ck.kid) (t xs rnd) :
    ((C.seeding N).wBlind W ck t xs rnd).Cost (wKid p) 0 := by
  unfold wBlind; split
  swap; · exact .pure ..
  refine Cost.map (bind0 ?_ fun ts => lift0 ?_) _
  · refine bind0 (extra0 _) fun _ => bind0 ?_ fun _ => ?_ <;> exact forFin0 fun _ => extra0 _
  refine bind0 (hash0 (wKid_some (by rfl) h)) fun r => ?_
  split
  swap; · exact .pure ..
  refine bind0 (forFin0 fun i => (hash0 (wKid_some (by rfl) h)).map _) fun r => ?_
  split_ifs
  exacts [.pure .., cl0 _]

theorem blindEval0 {sk : (C.suite N).ServerKey} (h : ¬ p sk.kid) (t r) :
    ((C.seeding N).wEvaluate W sk t r).Cost (wKid p) 0 := by
  unfold wEvaluate; split
  swap; · exact .pure ..
  refine (lift0 (bind0 (hash0 (wKid_some (by rfl) h)) fun r => ?_)).map _
  split
  swap; · exact .pure ..
  refine bind0 (cl0 _) fun o => ?_
  split_ifs
  swap; · exact .pure ..
  refine Cost.map ?_ _
  unfold respond; dsimp only; split_ifs
  exacts [.pure .., bind0 (hash0 (wKid_some (by rfl) h)) fun _ => .pure ..]

theorem finalize0 {st : (C.suite N).ClientState} (h : ¬ p st.kid) (r) :
    ((C.seeding N).wFinalize W st r).Cost (wKid p) 0 := by
  unfold wFinalize; split
  swap; · exact .pure ..
  refine lift0 (bind0 ?_ fun o => ?_)
  · unfold accept; split_ifs
    exacts [.pure .., .pure .., bind0 (hash0 (wKid_some (by rfl) h)) fun _ => .pure ..]
  · split_ifs
    exacts [(forFin0 fun i => hash0 (q := .h2 _ _ (st.inputs i) _) (wKid_some (by rfl) h)).map _, .pure ..]

theorem prf0 {kid} (h : ¬ p kid) (k t x) : ((C.seeding N).wPrf W kid k t x).Cost (wKid p) 0 := by
  unfold wPrf; split
  swap; · exact .pure ..
  refine lift0 (bind0 (hash0 (wKid_some (by rfl) h)) fun r => ?_)
  split
  swap; · exact .pure ..
  refine bind0 (hash0 (wKid_some (by rfl) h)) fun r => ?_
  dsimp only; split_ifs
  exacts [.pure .., (hash0 (wKid_some (by rfl) h)).map _]

theorem blind_kid (ck : (C.suite N).ClientKey) (t xs rnd) :
    ((C.seeding N).wBlind W ck t xs rnd).Ends fun o => ∀ a, o.2 = some a → a.2.kid = ck.kid := by
  unfold wBlind; split
  swap; · exact .pure _ (by simp)
  refine ends_map (Ends.mono (P := fun o => ∀ a, o.2 = some a → a.2.kid = ck.kid)
    (.bind' _ fun ts => ends_subst (.bind' _ fun r => ?_) _) fun o e a ha => ?_)
  · split
    swap; · exact .pure _ (by simp)
    refine .bind' _ fun r => ?_
    split_ifs
    · exact .pure _ (by simp)
    refine ends_subst (ends_firstSomeN (fun t => ?_) _) _
    unfold Seeding.blindAttempt
    dsimp only
    split
    swap; · exact .pure _ (by simp)
    split
    swap; · exact .pure _ (by simp)
    refine .bind' _ fun π => ?_
    split
    · split_ifs
      exacts [.pure _ (by rintro _ ⟨⟩; rfl), .pure _ (by simp)]
    · exact .pure _ (by simp)
  · obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 ha
    exact e b hb

variable {W} (h : C.Fits) {B : ProofBytes N} {ι : ∀ q, Comp Bytes (RB Bytes Block) (TR C N q)}
  (hι : Follows (bridge h B) ι)

/-- The weight on strings and typed queries; these programs ask no strings. -/
noncomputable def wKidT (p : Digest → Prop) : TQ C N → ℕ := Sum.elim (fun _ => 1) (wKid p)

theorem up0 {c : (C.seeding N).M α} (hc : c.Cost (wKid p) 0) :
    (liftR c : Comp (TQ C N) (TR C N) α).Cost (wKidT p) 0 := Cost.liftR hc

include hι in
theorem deaf_lower {f : Bytes → Prop}
    (hf : ∀ b, f b → ∃ x k, (bridge h B).dec b = some x ∧ kidOf x.1 = some k ∧ p k)
    {c : Comp (TQ C N) (TR C N) α} (hc : c.Cost (wKidT p) 0) : Deaf f (c.subst ι) := by
  refine deaf_of_cost (cost_subst_zero (fun q e => ?_) hc)
  rcases q with b | q
  · cases e
  refine hι.typed q _ (fun i => if_neg fun e' => ?_) fun b hb => if_neg fun e' => ?_
  · obtain ⟨x, k, hx, hk⟩ := hf _ e'
    rw [dec_enc] at hx; cases hx
    simp [wKidT, wKid, hk.1, hk.2] at e
  · obtain ⟨⟨q', i⟩, k, hx, hk, -⟩ := hf _ e'
    obtain rfl := (bridge h B).dec_eq_some hx
    rcases q' with (q' | q') | q'
    · have := kindOf_hEnc (w := B.w) N h ⟨q', i⟩
      change 0x40 ≤ kindOf (C.hEnc N B.w ⟨q', i⟩) at hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this; omega
    all_goals cases hk

theorem fgn_spec {β : Bridge Bytes Block (C.seeding N).Q (C.seeding N).R} {l b} (e : fgn β l b) :
    ∃ x k, β.dec b = some x ∧ kidOf x.1 = some k ∧ kref C k ∉ l := by
  obtain ⟨k, hk, e⟩ := (Option.any_eq_true _ _).1 e
  obtain ⟨x, hx, hk⟩ := Option.bind_eq_some_iff.1 hk
  exact ⟨x, k, hx, hk, by simpa using e⟩

/-- The session's key has a listed reference. -/
def Listed' (C : Consts P) (N : Proofs P C.hashes) (l : List Bytes)
    (st : Option (C.suite N).ClientState) : Prop := ∀ s, st = some s → kref C s.kid ∈ l

theorem ends_expect (r) (c : Comp (TQ C N) (TR C N) (ℕ × Option (C.suite N).ClientKey)) :
    (expect (some r) <$> c).Ends fun o => ∀ ck, o.2 = some ck → kref C ck.kid = r :=
  ends_map ((Ends.triv c).mono fun _ _ ck e =>
    (by simpa using (Option.filter_eq_some_iff.1 e).2 : r = _).symm)

include hι in
theorem avoid (W : (C.suite N).Codec) (Good : P.PkWit → Prop) :
    Avoid (lowered W Good ι) (fgn (bridge h B)) (Listed' C N) where
  keyGen s := by
    refine deaf_lower h hι (p := fun _ => True) (c := (typed W (attempts W) Good).keyGen s)
      (fun b ⟨l, e⟩ => let ⟨x, k, a, b, _⟩ := fgn_spec e; ⟨x, k, a, b, trivial⟩) ?_
    dsimp only [typed]; split
    · exact .pure ..
    refine up0 (bind0 ((keyGen0 _).map _) fun o => ?_)
    rcases o with ⟨l, _ | ⟨i, k⟩⟩
    exacts [.pure .., bind0 (extra0 _) fun _ => .pure ..]
  upkeep _ _ _ _ _ _ := rfl
  blindEval l sk t r e := deaf_lower h hι (fun _ => fgn_spec)
    (up0 ((blindEval0 W (not_not.2 e) ..).map _))
  evaluate l sk t x e := deaf_lower h hι (fun _ => fgn_spec)
    ((up0 ((prf0 W (not_not.2 e) ..).map _)).map _)
  verify l sk t x y e := deaf_lower h hι (fun _ => fgn_spec) (up0 ((prf0 W (not_not.2 e) ..).map _))
  validate l pk r := deaf_lower h hι (fun _ => fgn_spec) ((up0 ((validate0 W _).map _)).map _)
  stored l sh r := deaf_lower h hι (fun _ => fgn_spec) ((up0 ((load0 _).map _)).map _)
  blind l ck t xs e := by
    refine ⟨deaf_lower h hι (fun _ => fgn_spec) (bind0 (.coin _ 0) fun _ =>
      (up0 (blind0 W (not_not.2 e) ..)).map _), fun H a o ho => ?_⟩
    have : ((typed W (attempts W) Good).blind ck t xs).Ends fun o =>
        ∀ a, o.2 = some a → Listed' C N l a.2 :=
      .bind' _ fun rnd => ends_map ((ends_subst (blind_kid W ck t xs rnd) _).mono fun o k a ha => by
        obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 ha
        rintro _ ⟨⟩
        exact k b hb ▸ e)
    exact ends_may (ends_subst this ι) ho o rfl
  finalize l st r e := by
    cases st with
    | none => exact ⟨fun _ _ _ => rfl, fun H o ho => by cases (PMF.mem_support_pure_iff _ _).1 ho; exact e⟩
    | some s =>
      refine ⟨deaf_lower h hι (fun _ => fgn_spec)
        ((up0 ((finalize0 W (not_not.2 (e s rfl)) _).map _)).map _), fun H o ho => ?_⟩
      have : ((typed W (attempts W) Good).finalize (some s) r).Ends fun o => Listed' C N l o.2 :=
        ends_map ((Ends.triv _).mono fun _ _ _ e => by cases e)
      exact ends_may (ends_subst this ι) ho
  pinned H pk r a ck e := ends_may (ends_subst (ends_expect r _) ι) e ck rfl
  pinnedShort H sh r a ck e := ends_may (ends_subst (ends_expect r _) ι) e ck rfl

/-- `Avoid` for the lazy reading. -/
theorem _root_.Sylvanite.Final.Setting.avoid_lazy {K : Type} [Field K] [Fintype K]
    [Algebra (ZMod P.q) K] {c : ClientCfg P K} {k : KeyCfg P}
    (T : Final.Setting C (proofs C.hashes c k)) :
    Avoid (lazy T.β T.W (attempts T.W) T.Good) (fgn T.β) (Listed' C _) :=
  Uc.avoid T.fits (follows_lazy T.fits _) T.W T.Good

end Sylvanite.Final.Uc
