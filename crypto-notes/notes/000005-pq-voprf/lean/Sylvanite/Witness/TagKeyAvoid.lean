import Sylvanite.Witness.TagKey
import Sylvanite.Witness.TagKeyTerms
import Sylvanite.Witness.Fields
import Sylvanite.Proof.Math.Final.Secure
/-! Through the reductions of the claims, the forger of TagKey never touches the tag it forges under. -/
open ENNReal
namespace Sylvanite.Witness.TagKey
open Final Final.Model Suite Seeding Bridge Function
open Sylvanite.Comp hiding pure

section zero
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {α σ : Type} {w : Q → ℕ} {w' : Q' → ℕ}
  {c : Comp Q R α}

theorem sim0 (hc : c.Cost w 0) {h : ∀ q, σ → Comp Q' R' (R q × σ)}
    (e : ∀ q s, w q = 0 → (h q s).Cost w' 0) (s) : (c.sim h s).Cost w' 0 := by
  induction c generalizing s with
  | pure a => exact .pure _ _
  | query q k ih =>
    obtain ⟨h1, h2⟩ := hc.of_query
    exact (e q s (by omega)).bind0 fun o => ih _ ((h2 _).mono (by omega)) _
  | sample p k ih => exact .sample _ _ _ fun b => ih b (hc.of_sample b) s

theorem subst0 (hc : c.Cost w 0) {h : ∀ q, Comp Q' R' (R q)}
    (e : ∀ q, w q = 0 → (h q).Cost w' 0) : (c.subst h).Cost w' 0 := by
  induction c with
  | pure a => exact .pure _ _
  | query q k ih =>
    obtain ⟨h1, h2⟩ := hc.of_query
    exact (e q (by omega)).bind0 fun o => ih _ ((h2 _).mono (by omega))
  | sample p k ih => exact .sample _ _ _ fun b => ih b (hc.of_sample b)

theorem ask0 {q : Q} (h : w q = 0) : (ask q : Comp Q R _).Cost w 0 := h ▸ Cost.ask q

theorem always_of_all {p : α → Prop} (h : Omu.All p c) : Always p c := by
  induction c with
  | pure a => exact h
  | query q k ih => exact fun r => ih r (h r)
  | sample p k ih => exact fun b _ => ih b (h b)

variable {M : Model Q R} {G : Type} {RG : G → Type}
/-- Weights on hash queries and on calls. -/
abbrev both (M : Model Q R) (w : Q → ℕ) (g : G → ℕ) : (M.E ⊕ Q) ⊕ G → ℕ :=
  Sum.elim (Sum.elim (fun _ => 0) w) g

theorem hon0 (hc : c.Cost w 0) (g : G → ℕ) : (alone (RG := RG) (hon (M := M) c)).Cost (both M w g) 0 :=
  subst0 (subst0 (w' := Sum.elim (fun _ => 0) w) hc fun _ e => ask0 (by exact e)) fun _ e => ask0 (by exact e)

/-- Weight zero: a fresh key and requests under `t`. -/
def only (t : Bytes) : Srv → ℕ
  | .key none => 0
  | .eval _ u _ => if u = t then 0 else 1
  | _ => 1

theorem client0 {Leak} {S : Scheme Q R Leak} {t t' xs k} (h1 : ∀ a b, (S.validate a b).Cost w 0)
    (h2 : ∀ a, (S.blind a t xs).Cost w 0) (h3 : ∀ a b, (S.finalize a b).Cost w 0) :
    (Omu.client S M t t' [xs] k).Cost (both M w (only t)) 0 := by
  refine Cost.bind0 (ask0 (by exact rfl)) fun ⟨_, o⟩ => ?_
  rcases o with _ | _; · exact .pure _ _
  refine (hon0 (h1 ..) _).bind0 fun ⟨_, o⟩ => ?_
  rcases o with _ | _; · exact .pure _ _
  refine .bind0 ((hon0 (h2 ..) _).bind0 fun ⟨_, o⟩ => ?_) fun _ => .pure _ _
  rcases o with _ | _; · exact .pure _ _
  refine Cost.bind0 (ask0 (by exact (if_pos rfl))) fun ⟨_, o⟩ => ?_
  rcases o with _ | _; · exact .pure _ _
  refine (hon0 (h3 ..) _).bind0 fun ⟨⟨_, o⟩, _⟩ => ?_
  rcases o with _ | _; · exact .pure _ _
  dsimp only; split_ifs
  exacts [.map (.pure _ _) _, .pure _ _]
end zero

section typed
variable {S : Suite} {Z : Seeding S} {t₀ t₁ : S.H.Tag}

/-- Hashes of the tag `t₁`. -/
abbrev onS (t₁ : S.H.Tag) (q : S.Q) : ℕ := touch t₁ (.hash q)
abbrev onZ (Z : Seeding S) (t₁ : S.H.Tag) : Z.Q → ℕ := Sum.elim (onS t₁) fun _ => 0

theorem lift0 {α} {c : S.M α} (h : c.Cost (onS t₁) 0) : (Z.lift c).Cost (onZ Z t₁) 0 := by
  refine subst0 h fun q e => ?_
  rcases q with (_ | _ | _ | _ | _ | _) | q
  case inl.kid => exact Cost.bind0 (ask0 (by exact rfl)) fun _ => Cost.bind0 (ask0 (by exact rfl)) fun _ => ask0 (by exact rfl)
  all_goals exact ask0 (by exact e)

theorem le_moved (h : t₁ ≠ t₀) (q) : onZ Z t₁ q ≤ moved Z t₀ q := by
  rcases q with ((_ | _ | _ | _ | _ | _) | _) | _ <;> try exact Nat.zero_le _
  simp only [onZ, Sum.elim_inl, touch, moved]
  split_ifs with a b <;> first | omega | exact (h (a.symm.trans b)).elim

theorem checkKey0 (pk π) : (S.checkKey pk π).Cost (onS t₁) 0 := by
  refine .bind0 (quiet_hash _ (by exact rfl)) fun r => ?_
  split; swap; · exact .pure _ _
  refine .bind0 (Poprf.cost_liftPk (fun _ => rfl) _) fun r => ?_
  split_ifs; swap; · exact .pure _ _
  exact .bind0 (quiet_hash _ (by exact rfl)) fun _ => .pure _ _

theorem blindN0 (h : t₁ ≠ t₀) (ck xs r) : (Z.blindN ck t₀ xs r).Cost (onZ Z t₁) 0 := by
  refine .bind0 (.bind0 (ask0 (by exact rfl)) fun _ => .bind0 (cost_forFin (m := 0) fun _ => ask0 (by exact rfl)) fun _ =>
    cost_forFin (m := 0) fun _ => ask0 (by exact rfl)) fun ts => lift0 ?_
  refine .bind0 (quiet_hash _ (by exact (if_neg h.symm))) fun r => ?_
  split; swap; · exact .pure _ _
  refine .bind0 (cost_forFin (m := 0) fun i => (quiet_hash _ (by exact rfl)).map _) fun r => ?_
  split_ifs
  exacts [.pure _ _, Poprf.cost_liftCl (fun _ => rfl) _]

theorem finalize0 (st r) : (S.finalize st r).Cost (onS t₁) 0 := by
  refine .bind0 ?_ fun r => ?_
  · unfold accept; split_ifs
    exacts [.pure _ _, .pure _ _, .bind0 (quiet_hash _ (by exact rfl)) fun _ => .pure _ _]
  · split_ifs
    · refine .map (cost_forFin (m := 0) fun i => ?_) _
      exact quiet_hash _ rfl
    · exact .pure _ _
end typed

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N)
  {t₀ t₁ : (C.suite N).H.Tag}

open Classical in
/-- The strings that TagLift reads for `t₁`. -/
noncomputable def onB (t₁ : (C.suite N).H.Tag) (b : Bytes) : ℕ :=
  if ∃ q i, onZ _ t₁ q ≠ 0 ∧ b = T.β.enc ⟨q, i⟩ then 1 else 0
noncomputable abbrev onT (t₁ : (C.suite N).H.Tag) : TQ C N → ℕ := Sum.elim (onB T t₁) (onZ _ t₁)

theorem liftR0 {α} {c : (C.seeding N).M α} (h : c.Cost (onZ _ t₁) 0) :
    (liftR c : Comp (TQ C N) (TR C N) _).Cost (onT T t₁) 0 := subst0 h fun _ e => ask0 (by exact e)

theorem read0 {q} (h : onZ _ t₁ q = 0) : (T.β.read q).Cost (onB T t₁) 0 := by
  refine .map ?_ _
  induction (Finset.univ : Finset (T.β.I q)).toList with
  | nil => exact .pure _ _
  | cons i l ih =>
    refine Cost.query' (n := 0) (fun _ => ih.map _) (le_of_eq (if_neg ?_))
    rintro ⟨q', i', a, e⟩
    cases T.β.enc_inj e; exact a h

theorem forger0 (hW : Injective T.W.tag) (h : t₁ ≠ t₀) (xs) :
    (Omu.client (swapped T t₀ t₁) Rom (T.W.tag t₀) (T.W.tag t₁) [xs] 1).Cost
      (both Rom (onB T t₁) (only (T.W.tag t₀))) 0 := by
  have th : ∀ {α} {c : Comp (TQ C N) (TR C N) α}, c.Cost (onT T t₁) 0 →
      (c.subst (through T (swap _ t₀ t₁))).Cost (onB T t₁) 0 := fun hc => subst0 hc (by
    rintro (b | ((_ | _ | _ | _ | _ | _) | _) | _) e
    · exact ask0 (by exact e)
    all_goals (simp only [through, swap, subst_ask]; first | exact read0 T rfl | exact read0 T e))
  refine client0 (fun a b => th (.map (liftR0 T (.map ?_ _)) _))
    (fun a => th ((Cost.coin _ _).bind0 fun r => .map (liftR0 T ?_) _)) fun a b => th ?_
  · unfold wValidate; split; exacts [lift0 (checkKey0 ..), .pure _ _]
  · simp only [attempts, wBlind, partialInv_left hW]
    cases partialInv T.W.inputs xs
    exacts [.pure _ _, (blindN0 h ..).map _]
  · cases a; · exact .pure _ _
    refine .map (liftR0 T (.map ?_ _)) _
    unfold wFinalize; split; exacts [lift0 (finalize0 ..), .pure _ _]

variable (setup : (C.suite N).OmuAdv → (C.suite N).Setup)

def oneOnly (t : Bytes) : Scheme.One → ℕ := fun q => only t q.srv

theorem avoids (hW : Injective T.W.tag) (h : t₁ ≠ t₀) {A : Rom.Adv Srv (Srv.Ans ℕ) Scheme.Forgery}
    (hc : A.Cost (both Rom (onB T t₁) (only (T.W.tag t₀))) 0) (ha : Always (·.2.1 = T.W.tag t₁) A) :
    Avoids t₁ ((red₀ (T.data setup)).omu 1 A) := by
  have any := fun {Q R α} (c : Comp Q R α) => Always.of_forall (P := fun _ => True) (fun _ => trivial) c
  let F := typedAdv T.β.lower (ownSpare (Model.seeing (Srv.relabel id) A))
  have c1 : F.Cost (both _ (onT T t₁) (only (T.W.tag t₀))) 0 := by
    refine subst0 (w := both Rom (onB T t₁) (only (T.W.tag t₀))) (.map (sim0
      (w := both Rom (onB T t₁) (only (T.W.tag t₀))) (subst0 hc ?_) ?_ _) _) ?_
    · rintro (q | q) e
      exacts [ask0 (by exact e), Cost.map (ask0 (by exact e)) _]
    · rintro ((z | b) | q) L e; · exact z.elim
      · dsimp only; split_ifs
        exacts [Cost.coin _ _, Cost.map (ask0 (by exact e)) _]
      · exact Cost.map (ask0 (by exact e)) _
    · rintro ((z | b) | q) e; · exact z.elim
      all_goals exact ask0 (by exact e)
  have a1 : Always (·.2.1 = T.W.tag t₁) F :=
    Always.subst ((always_sim (ha.subst _) _ _).map fun _ => id) _
  let S := Final.typed T.W (attempts T.W) T.Good
  have c2 : ∀ k, (S.fresh.guess (1 - 1 + 1) F k).Cost (both _ (onT T t₁) (oneOnly (T.W.tag t₀))) 0 := by
    refine fun k => (Cost.coin _ _).bind0 fun i => .map (sim0 c1 ?_ _) _
    have ev : ∀ j r s, (S.fresh.servers (.eval j (T.W.tag t₀) r) s).Cost (onT T t₁) 0 := fun j r s => by
      simp only [Scheme.servers, onKey_elim]
      cases s.keys[j]?.join; · exact .pure _ _
      refine .map (.map (liftR0 T (.map ?_ _)) _) _
      simp only [wEvaluate, partialInv_left hW]
      cases partialInv T.W.req (Final.cut r)
      exacts [.pure _ _, ((moved_evaluate ..).mono_weight (le_moved h)).map _]
    rintro (q | q) s e
    · rcases q with q | q; · exact q.elim
      exact Cost.map (ask0 (by exact e)) _
    rcases q with (_ | _) | _ | _ | ⟨j, u, r⟩ | _ | _ | _ | _ | _ <;> try cases e
    · simp only [Scheme.others]
      split_ifs; swap; · exact .map (hon0 ((Cost.coin _ _).map _) _) _
      refine .map (hon0 (.bind0 ((Cost.coin _ _).map _) fun ⟨o, s⟩ => ?_) _) _
      cases o; · exact .pure _ _
      refine .bind0 ?_ fun _ => .pure _ _
      simp only [S, Scheme.fresh, Final.typed]; split; · exact .pure _ _
      refine liftR0 T (.bind0 (((moved_keyGen _).mono_weight (le_moved h)).map _) fun ⟨_, o⟩ => ?_)
      rcases o with _ | _; · exact .pure _ _
      exact .bind0 (ask0 (by exact rfl)) fun _ => .pure _ _
    · obtain rfl : u = T.W.tag t₀ := by simpa [only] using e
      simp only [Scheme.others]
      split_ifs
      exacts [Cost.map (ask0 (by exact (if_pos rfl))) _, .map (hon0 (ev ..) _) _]
  have a2 : ∀ k, Always (·.1 = T.W.tag t₁) (S.fresh.guess (1 - 1 + 1) F k) := fun k =>
    (any _).bind fun i _ => (always_sim a1 _ _).map fun _ => id
  intro pk π
  have c3 : (cache T.W Data.emptyTag (S.fresh.guess (1 - 1 + 1) F) pk π).Cost
      (both _ (onT T t₁) (touch t₁)) 0 := by
    refine .bind0 (hon0 (liftR0 T (lift0 (.bind0 (quiet_hash _ (by exact rfl)) fun _ =>
      .bind0 (quiet_hash _ (by exact rfl)) fun _ => .pure _ _))) _) fun k => .map (sim0 (c2 _) ?_ _) _
    rintro ((q | q) | (⟨u, r⟩ | _ | _)) s e
    · exact q.elim
    · exact Cost.map (ask0 (by exact e)) _
    any_goals cases e
    obtain rfl : u = T.W.tag t₀ := by simpa [oneOnly, Scheme.One.srv, only] using e
    simp only [cached, partialInv_left hW]
    cases partialInv T.W.req (Final.cut r); · exact .pure _ _
    dsimp only; split
    · refine .map (hon0 (liftR0 T (lift0 (.bind0 (quiet_hash _ (by exact (if_neg h.symm))) fun r => ?_))) _) _
      split; exacts [Poprf.cost_liftCl (fun _ => rfl) _, .pure _ _]
    · exact Cost.map (ask0 (by exact (if_neg h.symm))) _
  have toO : ∀ q, onZ _ t₁ q = 0 → (toOmu (Z := C.seeding N) q).Cost (Sum.elim (touch t₁) fun _ => 0) 0 := by
    rintro (q | q) e <;> exact ask0 (by exact e)
  have via : ∀ {α} {c : (C.suite N).M α}, c.Cost (onS t₁) 0 → (c.subst viaO).Cost (touch t₁) 0 :=
    fun hc => subst0 hc fun _ e => ask0 (by exact e)
  constructor
  · refine .bind0 (via (qb_reg ..)) fun t => .map (sim0 (w := Sum.elim (touch t₁) fun _ => 0)
      (.map (sim0 (w := Sum.elim (onB T t₁) (Sum.elim (touch t₁) fun _ => 0)) (subst0 c3 ?_) ?_ _) _) ?_ _) _
    · rintro ((q | b | q) | q) e
      · exact q.elim
      · exact ask0 (by exact e)
      · exact subst0 (toO q e) fun _ e => ask0 (by exact e)
      · exact ask0 (by exact e)
    · rintro (b | q) t e; swap; · exact Cost.map (ask0 (by exact e)) _
      simp only [raiseStr, Bridge.raise]
      split
      · rename_i q i hd
        refine (toO q (by_contra fun z => ?_)).bind0 fun _ => .sample _ _ _ fun _ => .pure _ _
        have := (T.β.enc_inj.isPartialInv _ _).1 hd
        simp only [Sum.elim_inl, onB, ite_eq_right_iff, one_ne_zero, imp_false] at e
        exact e ⟨q, i, z, this.symm⟩
      · exact .sample _ _ _ fun _ => .pure _ _
    · rintro ((q | _ | _) | x) t e
      · refine via ?_
        by_cases hq : ∀ pk π, q ≠ .inl (.kid pk π)
        · rw [raiseB_of hq]; exact Cost.map (ask0 (by exact e)) _
        · push Not at hq; obtain ⟨pk, π, rfl⟩ := hq; exact (Cost.coin _ _).map _
      · exact Cost.map (ask0 (by exact e)) _
      · exact Cost.map (ask0 (by exact e)) _
      · refine via ?_
        cases x with
        | kid0 d d' =>
          simp only [raiseX]; split
          exacts [(quiet_hash _ (by exact rfl)).map _, qb_own _ _]
        | _ => exact qb_own _ _
  · have a3 : Always (fun f => f.2 ≠ [] → f.1 = t₁)
        (cache T.W Data.emptyTag (S.fresh.guess (1 - 1 + 1) F) pk π) := ?_
    · exact (any _).bind fun t _ => (always_sim (p := fun f => f.2 ≠ [] → f.1 = t₁)
        ((always_sim (a3.subst _) _ _).map fun _ => id) _ _).map fun _ => id
    refine (any _).bind fun k _ => (always_sim (a2 _) _ _).map fun o e => ?_
    unfold parseFg; split_ifs with c
    · exact fun _ => hW ((congrArg Prod.fst c.choose_spec).symm.trans e)
    · exact fun z => (z rfl).elim

end Sylvanite.Witness.TagKey
