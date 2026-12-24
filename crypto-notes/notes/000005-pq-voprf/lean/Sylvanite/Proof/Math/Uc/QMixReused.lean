import Sylvanite.Proof.Math.Uc.QMixMid
import Sylvanite.Spec.Uc.QMixDummy
import Sylvanite.Proof.Math.Quantum.ZkDefs
import Sylvanite.Proof.Math.Quantum.Closure
import Sylvanite.Proof.Math.Uc.CtEntropySuites
import Sylvanite.Proof.Math.Final.Setting
/-! A session under a key of the adversary rarely repeats a prefix. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Final.Uc.Mix
open Quantum Model Privacy
open Sylvanite.Comp hiding pure

section ends
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}

theorem ends_map {P : β → Prop} (c : Comp Q R α) {f : α → β} (e : ∀ a, P (f a)) : (f <$> c).Ends P :=
  Ends.bind' c fun a => .pure _ (e a)

theorem ends_subst {P : α → Prop} {c : Comp Q R α} (h : c.Ends P) (g : ∀ q, Comp Q' R' (R q)) :
    (c.subst g).Ends P := by
  induction h with
  | pure a ha => exact .pure _ ha
  | query q k _ ih => exact Ends.bind' _ ih
  | sample p k _ ih => exact .sample _ _ ih

theorem ends_run {P : α → Prop} {c : Comp Q R α} (h : c.Ends P) (g : ∀ q, σ → PMF (R q × σ)) (s) :
    ∀ o ∈ (c.run g s).support, P o.1 := by
  induction h generalizing s with
  | pure a ha => intro o ho; simp only [run_pure, PMF.mem_support_pure_iff] at ho; exact ho ▸ ha
  | query q k _ ih =>
    intro o ho
    rw [run_query, PMF.mem_support_bind_iff] at ho
    obtain ⟨r, -, ho⟩ := ho
    exact ih r.1 r.2 o ho
  | sample p k _ ih =>
    intro o ho
    rw [run_sample, PMF.mem_support_bind_iff] at ho
    obtain ⟨b, -, ho⟩ := ho
    exact ih b s o ho
end ends

section generic
variable {Q O : Type} {R : Q → Type} {Leak α : Type} [DecidableEq Q] {S : Scheme Q R Leak}
  [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {M : Reg Q} {W : World Q R O} {D : Dummy S}
  (Y : Engine M W Leak) (v : Bool) (out : Y.σ → Site → W.M.Prog (Option O))

variable (D) in
/-- The prefix of a request is hard to predict, whatever the oracle answers. -/
def Spread (ε ε' : ℝ≥0∞) : Prop :=
  ∀ ck t lens (ps : List Bytes), (D.start ck t lens).Rare
    (fun o => ∃ r ∈ o.1.2, S.reqId r.1 ∈ ps) (ps.length * ε + ε')

def wStarts : (Op R M ⊕ Q) ⊕ Call (fun _ : Q => False) → ℕ
  | .inr (.cli (.start ..)) => 1
  | _ => 0

theorem step_frame (made lim q) (s : Mid D × Low Y) : (step D Y v out made lim q s).Ends fun o =>
    o.2.1.sessions.length = s.1.sessions.length + wStarts q ∧
      (wStarts q = 0 → o.2.1.flags.reused → s.1.flags.reused) := by
  obtain ⟨s, t⟩ := s
  have live : ∀ q i d, (onLive D Y v q i d (s, t)).Ends fun o =>
      o.2.1.sessions.length = s.sessions.length + 0 ∧ (0 = 0 → o.2.1.flags.reused → s.flags.reused) := by
    intro q i d; unfold onLive; split
    exacts [ends_map _ fun _ => ⟨rfl, fun _ => id⟩, .pure _ ⟨rfl, fun _ => id⟩]
  rcases q with ((I | q) | q) | q
  iterate 3 exact ends_map _ fun _ => ⟨rfl, fun _ => id⟩
  rcases q with ⟨_, h⟩ | _ | _ | _ | _ | _ | _ | (l | ⟨k, tag, xs⟩ | ⟨j, resp⟩)
  · exact h.elim
  · exact .pure _ ⟨rfl, fun _ => id⟩
  · exact live (.corrupt _) _ _
  · exact live (.upkeep _) _ _
  · exact live (.eval ..) _ _
  · exact live (.value ..) _ _
  · exact live (.check ..) _ _
  · cases l with
    | full pk ref =>
      refine Ends.bind' _ fun ⟨⟨l, ck⟩, t⟩ => ?_
      cases ck with
      | none => exact .pure _ ⟨rfl, fun _ => id⟩
      | some ck =>
        dsimp only; split_ifs
        exacts [ends_map _ fun _ => ⟨rfl, fun _ => id⟩, .pure _ ⟨rfl, fun _ => id⟩,
          ends_map _ fun _ => ⟨rfl, fun _ => id⟩]
    | short sh ref =>
      simp only [step, answer]; split_ifs
      · exact ends_map _ fun _ => ⟨rfl, fun _ => id⟩
      · exact ends_map _ fun ⟨⟨_, o⟩, _⟩ => by cases o <;> exact ⟨rfl, fun _ => id⟩
      · exact .pure _ ⟨rfl, fun _ => id⟩
  · simp only [step, answer]; split
    · exact .pure _ ⟨List.length_append, fun e => by cases e⟩
    all_goals exact ends_map _ fun _ => ⟨List.length_append, fun e => by cases e⟩
  · simp only [step, answer]; split
    · exact .pure _ ⟨rfl, fun _ => id⟩
    split_ifs
    · exact .pure _ ⟨rfl, fun _ => id⟩
    refine Ends.bind (P := fun o => o.2.1.sessions.length = s.sessions.length ∧
      (o.2.1.flags.reused → s.flags.reused)) ?_ fun o ho => .pure _ ⟨ho.1, fun _ => ho.2⟩
    split
    · exact ends_map _ fun _ => ⟨rfl, id⟩
    refine Ends.bind' _ fun ⟨⟨⟨l, ls⟩, st⟩, t⟩ => ?_
    cases ls with
    | none => exact .pure _ ⟨List.length_set, id⟩
    | some ls => exact Ends.bind' _ fun _ => .pure _ ⟨List.length_set, id⟩

/-- The prefixes of the sessions. -/
def Mid.prefixes (s : Mid D) : List Bytes :=
  s.sessions.map fun | some (.inr (e, _)) => S.reqId e.req | _ => []

theorem onOracle_rare {β} {c : Comp Q R β} {E ε} (h : c.Rare E ε) (P t) :
    (onOracle Y P c t).Rare (fun o => E o.1) ε := h.sim _ _

theorem step_rare {ε ε'} (h : Spread D ε ε') (made lim q) (s : Mid D × Low Y) (hb : ¬ s.1.flags.reused) :
    (step D Y v out made lim q s).Rare (fun o => o.2.1.flags.reused)
      (wStarts q * (s.1.sessions.length * ε + ε')) := by
  by_cases e : wStarts q = 0
  · exact fun _ g w => (pr_eq_zero fun o ho hr =>
      hb ((ends_run (step_frame Y v out made lim q s) g w o ho).2 e hr)).le.trans zero_le
  obtain ⟨s, t⟩ := s
  obtain ⟨k, tag, xs, rfl⟩ : ∃ k tag xs, q = .inr (.cli (.start k tag xs)) := by
    unfold wStarts at e; split at e
    exacts [⟨_, _, _, rfl⟩, absurd rfl e]
  simp only [step, answer, wStarts, Nat.cast_one, one_mul]; split
  · exact .of_not hb
  · exact .bind_right _ fun _ => .of_not hb
  · rename_i ck _
    refine .mono (.map (onOracle_rare Y (h ck tag _ s.prefixes) _ _) _ ?_) (by simp [Mid.prefixes])
    rintro ⟨o, t⟩ (e | ⟨r, hr, e, st, m, he⟩)
    · exact absurd e hb
    · refine ⟨r, hr, List.mem_map.2 ⟨_, m, ?_⟩⟩
      exact (Prod.ext_iff.1 (Prod.ext_iff.1 he).2).2

theorem reused_rare {ε ε'} (h : Spread D ε ε') (u lim) {Z : Env (qrom R M) (fun _ => False) Leak α}
    {w qS} (hS : Calls Z w qS) (hw : ∀ k t xs, 1 ≤ w (.cli (.start k t xs))) :
    (mid D Y v out u lim Z).Rare (fun o => o.2.flags.reused) (qS * (qS * ε + ε')) := by
  have hS' : Z.Cost wStarts qS := Cost.mono_weight (fun q => by
    unfold wStarts; split
    exacts [hw .., Nat.zero_le _]) hS
  refine .bind_right _ fun ⟨made, t⟩ => .bind_right _ fun t => ?_
  refine .map (E := fun o => o.2.1.flags.reused) (fun τ g w => ?_) _ fun _ => id
  erw [run_sim, Pr_map]
  refine run_hazard (σ := (Mid D × Low Y) × τ) (fun m s => s.1.1.sessions.length + m ≤ qS) (fun s => s.1.1.flags.reused)
    (fun q m s hs _ o ho => .inr ?_) (fun q m s hs hb => ?_) hS' hS' _ (by simp) id
  · obtain ⟨o, ho', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    have := (ends_run (step_frame Y v out made lim q s.1) g s.2 o ho').1
    dsimp only; omega
  · refine (Pr_map ..).le.trans ((step_rare Y v out h made lim q s.1 hb _ g s.2).trans ?_)
    gcongr; omega

end generic

section instance_
variable {S : Suite} {X : S.cl.Sim} (code : X.Code) {ε δ : ℝ≥0∞}

theorem blank_rare (h : S.CtSpread ε δ) (ck tag) (Y : Finset S.P.Ct) :
    (blankBlind code ck tag).Rare (fun r => ∃ a ∈ r.1.2, a.1.ct ∈ Y) (S.P.blindTries * (Y.card * ε + δ)) := by
  refine .bind_right _ fun r => ?_
  split
  swap
  · exact .of_not (by simp)
  rename_i hh _
  have : (simAttempt code ck tag hh (S.dummyView X ck tag hh)).Rare (fun o => ∃ a ∈ o, a.1.ct ∈ Y)
      (Y.card * ε + δ) := by
    rw [← add_zero (_ + δ)]
    refine (Comp.Rare.coin (E := fun o => ∃ a ∈ o, a.1 ∈ Y) ?_).bind fun
      | none, _ => .of_not (by simp)
      | some a, ha => .bind_right _ fun o => .of_not (by
          rintro ⟨_, e, hy⟩
          obtain ⟨_, -, rfl⟩ := Option.mem_map.1 e
          exact ha ⟨a, rfl, hy⟩)
    rw [← add_zero (_ + δ)]
    refine Pr_bind_le_add _ _ _ _ (h ck.K hh Y) fun o ho => (pr_eq_zero fun a ha => ?_).le
    cases o with
    | none => rw [PMF.mem_support_pure_iff] at ha; simp [ha]
    | some c =>
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha
      rintro ⟨_, ⟨⟩, hy⟩; exact ho ⟨c, rfl, hy⟩
  let _ := S.cl.decQ
  exact ((this.retryN _).sim _ _).subst _

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {X : (C.suite N).cl.Sim} (code : X.Code)

theorem dummy_sound (W Good β ι) : Dummy.Sound (dummy (N := N) W Good β ι code)
    (fun _ n => n = P.nMain) (· = none) where
  start ck t lens := by
    simp only [dummy, dummyStart]; split
    · split_ifs with e
      · exact .pure _ fun _ e => by cases e
      · exact ends_map _ fun _ _ _ => ⟨by_contra fun n => e (.inl n), rfl⟩
    · exact .pure _ fun _ e => by cases e
  finish st r := by
    refine Ends.bind (P := fun o : (ℕ × Option (List P.F)) × Option (Final.Dummy P) => o.2 = none ∧ (st = none → o.1.2 = none) ∧
      ∀ ls ∈ o.1.2, ls.length = P.nMain) (ends_subst ?_ _) fun o ho => .pure _
        ⟨ho.1, fun e => congrArg (Option.map (List.map labelOf)) (ho.2.1 e), ?_⟩
    · rcases st with _ | ⟨kid, t, ct, z⟩
      · exact .pure _ (by simp)
      simp only [clientSim]; split
      · exact .pure _ (by simp)
      · exact ends_map _ fun ok => ⟨rfl, by simp, by cases ok <;> rintro _ ⟨⟩; exact List.length_ofFn⟩
    · rintro _ rfl ls e
      obtain ⟨d, hd, rfl⟩ := Option.mem_map.1 e
      exact (List.length_map _).trans (ho.2.2 d hd)

theorem dummy_spread (h : C.Spreads) (wcl wpk Good β ι) :
    Spread (dummy (C.codec N wcl wpk) Good β ι code) (P.blindTries * (2 ^ num(digestBits))⁻¹)
      (P.blindTries * (2 ^ 131)⁻¹) := by
  classical
  intro ck tag lens ps
  let Y : Finset P.Ct := ps.toFinset.preimage Params.Ct.enc Params.Ct.enc_injective.injOn
  have hY : Y.card ≤ ps.length :=
    (Finset.card_preimage _ _ _).trans_le ((Finset.card_filter_le _ _).trans ps.toFinset_card_le)
  simp only [dummy, dummyStart]
  split
  · split_ifs
    · exact .of_not (by rintro ⟨_, ⟨⟩, -⟩)
    · rename_i t _ _
      have := (((blank_rare code (h.ct N) ck t Y).subst (C.seeding N).base).subst
        (fun q => Comp.ask (Q := TQ C N) (R := TR C N) (.inr q))).subst ι
      have := this.bind (δ := 0) (f := fun o => (o.1, ·) <$> lowerLog β (clLog o.2))
        (F := fun r => ∃ a ∈ r.1.2, a.1.ct ∈ Y) fun o ho => .bind_right _ fun _ => .of_not ho
      refine .mono (.map this _ ?_) ?_
      · rintro ⟨⟨n, _ | ⟨req, z⟩⟩, L⟩ ⟨a, ha, hp⟩
        · cases ha
        · obtain rfl := Option.some.inj ha
          refine ⟨_, rfl, Finset.mem_preimage.2 (List.mem_toFinset.2 ?_)⟩
          exact List.take_left' (Params.Ct.length_enc req.ct) ▸ hp
      · rw [add_zero, mul_add, mul_left_comm]; gcongr; exacts [hY, le_rfl, le_rfl]
  · exact .of_not (by rintro ⟨_, ⟨⟩, -⟩)

/-- For a setting; the suites have `SuiteId.spreads`. -/
theorem setting_spread (T : Setting C N) (h : C.Spreads) (ι) :
    Spread (dummy T.W T.Good T.β ι code) (P.blindTries * (2 ^ num(digestBits))⁻¹) (P.blindTries * (2 ^ 131)⁻¹) :=
  dummy_spread code h _ _ _ _ _

end instance_
end Sylvanite.Final.Uc.Mix
