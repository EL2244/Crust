import Sylvanite.Proof.Math.Quantum.ThinStr
/-! The typed experiment and the experiment on strings have the same law. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Final
open Quantum Suite Seeding Bridge
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes}
  (β : Bridge Bytes Block (C.seeding N).Q (C.seeding N).R) (E : (C.suite N).cl.Thin)
  {M : Reg Bytes} {DT : Finset E.T}

/-- Inner inputs are single strings. -/
def Single : Prop := ∀ q t, E.src q = some t → Subsingleton (β.I (.inl (.inr (.inl q))))

/-- The register of the typed forger. -/
noncomputable abbrev regT (M : Reg Bytes) := (C.seeding N).keyReg Block ((apart β).reg M)

variable {β E}

theorem dom_typed (hD : (carve β E).Dom M DT) :
    (E.carve (R₂ := (C.suite N).R)).Dom (regV (regT β M)) DT := fun t => by
  rw [hD]
  constructor
  · rintro ⟨b, hb, e⟩
    simp only [carve] at e
    split at e
    · rename_i q i h
      refine ⟨.inl q, Finset.mem_image.2 ⟨.inr (.inl q), Finset.mem_biUnion.2
        ⟨.inr (.inl (.inr (.inl q))), Finset.mem_biUnion.2 ⟨b, hb, ?_⟩, ?_⟩, rfl⟩, e⟩
      · simp [Local.inr, toLocal, h]
      · exact Option.mem_toFinset.2 rfl
    · cases e
  · rintro ⟨q | q, h, e⟩
    swap; · cases e
    obtain ⟨q₁, h, e₁⟩ := Finset.mem_image.1 h
    obtain rfl : q₁ = .inr (.inl q) := by rcases q₁ with _ | _ | _ <;> cases e₁; rfl
    obtain ⟨q₂, h, e₂⟩ := Finset.mem_biUnion.1 h
    obtain rfl : q₂ = .inr (.inl (.inr (.inl q))) := by
      have e₂ := Option.mem_toFinset.1 e₂
      rcases q₂ with _ | (q₂ | _) | _
      · cases e₂
      · cases q₂ <;> cases e₂
      · cases e₂; rfl
      · cases e₂
    obtain ⟨b, hb, e₃⟩ := Finset.mem_biUnion.1 h
    refine ⟨b, hb, ?_⟩
    have e₃ := Option.mem_toFinset.1 e₃
    simp only [Local.inr, toLocal] at e₃
    cases hd : β.dec b with
    | none => simp [hd] at e₃
    | some x =>
      obtain ⟨q', i⟩ := x
      obtain rfl : q' = .inl (.inr (.inl q)) := by simpa [hd] using e₃
      simp only [carve, hd]; exact e

variable (H : ∀ q, (C.suite N).R q) (Hc : ∀ q, (C.suite N).cl.R q) (Hk : ∀ q, TR C N q)
  (Hr : ∀ q, β.SideR q)

/-- The function on strings. -/
noncomputable abbrev strFn : Bytes → Block :=
  β.toLocal.Φ ((C.seeding N).joinZ Bytes Block H Hc Hk) Hr

theorem typedFn_strFn (q) :
    β.typedFn (strFn H Hc Hk Hr) q = (C.seeding N).joinZ Bytes Block H Hc Hk q := by
  have := (eval_of_val (β.val_read (strFn H Hc Hk Hr) q)).symm.trans (β.eval_read_toLocal _ _ q)
  exact (PMF.mem_support_pure_iff _ _).1 (this ▸ (PMF.mem_support_pure_iff _ _).2 rfl)

theorem join_str (hs : Single β E) (G : E.T → E.D) :
    (apart β).Φ (((C.seeding N).keyEmb Bytes Block).join
      (pull (E.carve.join G (joinH Hc H))) Hk) Hr = (carve β E).join G (strFn H Hc Hk Hr) := by
  funext b
  simp only [Local.inr, toLocal, Carve.join, carve, strFn]
  cases hd : β.dec b with
  | none => rfl
  | some x =>
    obtain ⟨(q | q | q) | q, i⟩ := x
    · cases q <;> rfl
    · change (β.split _).symm ((E.src q).elim (Hc q) fun t => E.val q (G t), _) i =
        (E.src q).elim ((β.split _).symm (Hc q, _) i) fun t => (β.split _).symm
          (E.val q (G t), (β.split _ fun _ => (β.split _).symm (Hc q, _) i).2) i
      cases e : E.src q with
      | none => rfl
      | some t =>
        have := hs q t e
        have h : (fun _ => (β.split (.inl (.inr (.inl q)))).symm (Hc q, Hr (.inl (.inl (.inr (.inl q))))) i) =
            (β.split _).symm (Hc q, Hr (.inl (.inl (.inr (.inl q))))) :=
          funext fun j => by rw [Subsingleton.elim i j]
        simp only [Option.elim_some, h, Equiv.apply_symm_apply]
    · rfl
    · rfl

/-- A typed query when all but the inner values are fixed. -/
noncomputable def readAt : ∀ q : (C.seeding N).Q, Comp E.T (fun _ => E.D) ((C.seeding N).R q)
  | .inl (.inr (.inl q)) => E.at Hc q
  | q => .pure ((C.seeding N).joinZ Bytes Block H Hc Hk q)

theorem readS_typed (q) : (readS β E β.read (.inr q)).subst (atR (strFn H Hc Hk Hr)) = readAt H Hc Hk q := by
  have h : ∀ q, (liftR (β.read q)).subst (atR (RX := fun _ : E.T => E.D) (strFn H Hc Hk Hr)) =
      .pure ((C.seeding N).joinZ Bytes Block H Hc Hk q) := fun q => by
    rw [read_at, typedFn_strFn]
  rcases q with (q | q | q) | q
  exacts [h _, E.read_at Hc (fun q => h (.inl (.inr (.inl q)))) q, h _, h _]

theorem readS_str (hs : Single β E) (b) : (readS β E β.read (.inl b)).subst (atR (strFn H Hc Hk Hr)) =
    (β.dec b).elim (.pure (Hr (.inr b))) fun x =>
      (fun r => (β.split x.1).symm (r, Hr (.inl x.1)) x.2) <$> readAt H Hc Hk x.1 := by
  change (((carve β E).src b).elim (pure (strFn H Hc Hk Hr b)) fun t => (fun d =>
    (carve β E).put b d (strFn H Hc Hk Hr b)) <$> ask (Q := E.T ⊕ Bytes)
      (R := SumR (fun _ => E.D) (RB Bytes Block)) (.inl t)).subst _ = _
  simp only [toLocal, carve, strFn]
  cases hd : β.dec b with
  | none => rfl
  | some x =>
    obtain ⟨(q | q | q) | q, i⟩ := x
    · rfl
    · simp only [Option.elim_some, readAt, ProofSys.Thin.at]
      cases e : E.src q with
      | none => rfl
      | some t =>
        have := hs q t e
        have h : ∀ r, (fun _ => (β.split (.inl (.inr (.inl q)))).symm
            (r, Hr (.inl (.inl (.inr (.inl q))))) i) =
            (β.split _).symm (r, Hr (.inl (.inl (.inr (.inl q))))) := fun r =>
          funext fun j => by rw [Subsingleton.elim i j]
        simp only [Option.elim_some, h, Equiv.apply_symm_apply]
        rfl
    · rfl
    · rfl

variable (hD : (carve β E).Dom M DT) (k : (C.suite N).Pub) (G : (C.suite N).SymQ → (C.suite N).P.F)

/-- The calls of the forger on independent oracles, with its own table fixed. -/
noncomputable def kOwn (x : (Op (TR C N) ((apart β).reg M) ⊕ TQ C N) ⊕ (C.suite N).OQ) (s : TSt E) :=
  (((fromOQ x).subst (((C.seeding N).keyEmb Bytes Block).keep.advAt Hk)).subst toOQ).sim
    (kTyped k H G E (dom_typed hD) Hc) s

theorem sim_kOwn {α} (c : Comp ((Op (TR C N) ((apart β).reg M) ⊕ TQ C N) ⊕ (C.suite N).OQ)
    (SumR (SumR OpR (TR C N)) (C.suite N).OR) α) (s) :
    ((c.subst fromOQ).subst (((C.seeding N).keyEmb Bytes Block).keep.advAt Hk)).sim
      (fun x s => (toOQ x).sim (kTyped k H G E (dom_typed hD) Hc) s) s =
      c.sim (kOwn H Hc Hk hD k G) s := by
  rw [subst_subst, sim_subst]
  congr 1
  funext x s
  rw [kOwn, sim_subst toOQ]

theorem kOwn_typed (q n L s f ψ) :
    wp (kOwn H Hc Hk hD k G (.inl (.inr (.inr q))) (n, (), L, s)) f ψ =
      wp ((readAt H Hc Hk q).sim cread L) (fun o => f (o.1, n, (), o.2, s)) ψ := by
  have h : ∀ q, wKid q = 0 → kOwn H Hc Hk hD k G (.inl (.inr (.inr (.inl q)))) (n, (), L, s) =
      (liftR (ask (R := (C.suite N).OR) (.hash q)) >>= Comp.pure).sim
        (kTyped k H G E (dom_typed hD) Hc) (n, (), L, s) := by
    rintro (q | q | q) hq
    · cases q <;> first | rfl | cases hq
    · rfl
    · rfl
  rcases q with q | q
  swap; · rfl
  by_cases hq : wKid q = 0
  · rw [h q hq]
    refine (wp_sim_query ..).trans ((kTyped_hash ..).trans ?_)
    rcases q with q | q | q
    · cases q <;> first | rfl | cases hq
    · rfl
    · rfl
  · rcases q with q | q
    · cases q <;> first | exact absurd rfl hq | rfl
    · exact absurd rfl hq

theorem step_eq (hs : Single β E) (x s f ψ) :
    wp ((viaAt (apart β) Hr x).sim (kOwn H Hc Hk hD k G) s) (fun o => f (o.1, o.2.2.2.2, o.2.2.2.1, ())) ψ =
      wp (kStr β E hD (strFn H Hc Hk Hr) G k β.read x (s.2.2.2, s.2.2.1, ())) f ψ := by
  obtain ⟨n, ⟨⟩, L, s⟩ := s
  have e : ∀ q, wKid (.inl q) = 0 → β.typedFn (strFn H Hc Hk Hr) (.inl (.inl q)) = H (.inl q) :=
    fun q hq => by rw [typedFn_strFn]; cases q <;> first | rfl | cases hq
  have e' := gAt_congr (H := H) (H' := fun q => β.typedFn (strFn H Hc Hk Hr) (.inl q)) G e k
  rcases x with ((I | q) | b | q) | q | ⟨tag, req⟩ | ⟨tag, i, o⟩
  · rfl
  · refine Eq.trans ?_ (kStr_query s L ..).symm
    refine (wp_sim_query ..).trans ((wp_sim_query ..).trans ((kTyped_query ..).trans ?_))
    refine congrArg (fun q' => f ((), s, L, ()) (cquery (M := M.on DT) L q' ψ)) ?_
    simp only [Carve.mixed]
    congr 1
    · funext w
      change Option.bind (Option.map toV (Option.bind (Option.bind (q.at' w) _) _)) _ = _
      cases q.at' w with
      | none => rfl
      | some b =>
        simp only [Option.bind_some, Local.inr, toLocal, carve]
        cases β.dec b with
        | none => rfl
        | some x =>
          obtain ⟨(q | q | q) | q, i⟩ := x
          · cases q <;> rfl
          all_goals rfl
    · funext G'
      exact congrArg q.σ (join_str H Hc Hk Hr hs G')
  · refine Eq.trans ?_ (kStr_read s L ..).symm
    rw [readS_str H Hc Hk Hr hs]
    simp only [viaAt, Local.stepFix, Local.inr, toLocal]
    cases β.dec b with
    | none => rfl
    | some x =>
      refine (wp_sim_query ..).trans ((kOwn_typed ..).trans ?_)
      exact Eq.symm (wp_sim_map ..)
  · refine Eq.trans ?_ (kStr_read s L ..).symm
    rw [readS_typed]
    exact (wp_sim_query ..).trans (kOwn_typed ..)
  · refine Eq.trans ?_ (kStr_hash s L ..).symm
    rw [readS_typed]
    exact (wp_sim_query ..).trans (kOwn_typed H Hc Hk hD k G (.inl q) ..)
  · refine Eq.trans ?_ (kStr_eval (read_at β E _) s L ..).symm
    rw [e _ rfl]
    refine (wp_sim_query ..).trans ((wp_sim_query ..).trans
      ((kTyped_eval n L s tag req (fun o => f (o.1, o.2.2, o.2.1, ())) ψ).trans ?_))
    refine congrArg (Option.elim _ _) (funext fun h => ?_)
    rw [E.wp_check Hc (fun _ => rfl)]
    erw [E.wp_check Hc (fun q => (read_at β E _ (.inl (.inr (.inl q)))).trans
      (congrArg _ (typedFn_strFn H Hc Hk Hr _)))]
    simp only [e']
    rfl
  · refine Eq.trans ?_ (kStr_check (read_at β E _) s L ..).symm
    rw [e']
    exact (wp_sim_query ..).trans ((wp_sim_query ..).trans (kTyped_check ..))

theorem ext_of_ex {p p' : PMF Bool} (key : Ex p (fun b => if b then 1 else 0) =
    Ex p' fun b => if b then 1 else 0) : p = p' := by
  have t : ∀ p : PMF Bool, Ex p (fun b => if b then 1 else 0) = p true := fun p => by
    simp [Ex, tsum_fintype]
  rw [t, t] at key
  have f : ∀ p : PMF Bool, p false = 1 - p true := fun p => by
    have := p.tsum_coe
    rw [tsum_fintype, Fintype.sum_bool] at this
    exact ENNReal.eq_sub_of_add_eq (p.apply_ne_top _) ((add_comm ..).trans this)
  refine PMF.ext fun b => ?_
  cases b
  · rw [f, f, key]
  · exact key

/-- The program that runs `B` on strings. -/
noncomputable abbrev flatS (B : TypedForger (qromT β M)) : Comp Bytes (RB Bytes Block) Bool :=
  Quantum.flat G ((carve β E).ops hD (playS β E k (B k.pk k.π))).run

/-- The value of a forger on the typed oracles and the final test. -/
noncomputable def valT (c : Comp ((Op (C.suite N).R (regT β M) ⊕ (C.suite N).Q) ⊕ (C.suite N).FQ)
    (SumR (SumR OpR (C.suite N).R) (C.suite N).FR) (C.suite N).Forgery) : ℝ≥0∞ :=
  wp (c.sim (fun x s => (toOQ x).sim (kTyped k H G E (dom_typed hD) Hc) s)
    (fun _ => 0, (), [], ⟨fun _ => 0, fun _ _ => none⟩))
    (Quantum.out fun o => finalAt k H G o.1 o.2.2.2.2) (start _ _)

theorem out_finalAt_le {B} [Fintype B] (o : (C.suite N).Forgery × TSt E) (φ : Vec B) :
    Quantum.out (fun o => finalAt k H G o.1 o.2.2.2.2) o φ ≤ nsq φ :=
  (mul_le_mul_left (finalAt_le ..) _).trans_eq (one_mul _)

theorem valT_typed (B : TypedForger (qromI β M)) (e : H (.inl (.kid k.pk k.π)) = k.kid) :
    wp ((B.typed k.pk k.π).sim (kTyped k H G E (dom_typed hD) Hc)
      (fun _ => 0, (), [], ⟨fun _ => 0, fun _ _ => none⟩))
      (Quantum.out fun o => finalAt k H G o.1 o.2.2.2.2) (start _ _) =
    Ex (C.seeding N).twoSd fun d => valT H Hc hD k G (((C.seeding N).keyEmb Bytes Block).keep.adv
      (B.kadv ⟨k.pk, k.π, k.kid, 0⟩) (kidTab k.pk k.π k.kid d)) := by
  refine (wp_sim_query ..).trans ((kTyped_hash ..).trans ?_)
  change wp (Comp.sim _ (Comp.subst toOQ (B.kadv.typed
    ⟨k.pk, k.π, H (.inl (.kid k.pk k.π)), 0⟩)) _) _ _ = _
  rw [e, sim_subst, KAdv.typed, wp_sim_bind, sim_coin, wp_map, wp_coin]
  rfl

theorem mean_own (c) (L) : Mean (fun Hk => valT H Hc hD k G (Comp.subst
      (((C.seeding N).keyEmb Bytes Block).keep.advAt (L.overlay Hk)) c))
    (valT H Hc hD k G (((C.seeding N).keyEmb Bytes Block).keep.adv c L)) :=
  Local.mean_adv _ (fun _ _ => Sub.sim (sub_kTyped _ _ _ _ _ _) _ _) (out_finalAt_le H k G) _ _ _ _

theorem ex_flatS (hs : Single β E) (B : TypedForger (qromT β M)) :
    wp ((Comp.subst (viaAt (apart β) Hr) (B k.pk k.π)).sim (kOwn H Hc Hk hD k G)
      (fun _ => 0, (), [], ⟨fun _ => 0, fun _ _ => none⟩))
      (Quantum.out fun o => finalAt k H G o.1 o.2.2.2.2) (start _ _) =
    Ex ((flatS hD k G B).eval (strFn H Hc Hk Hr)) fun b => if b then 1 else 0 := by
  rw [Carve.ex_ops]
  erw [val_playS _ _ _ _ _ _ (read_at β E _), sim_subst]
  simp only [finalAt_congr (H := H) (H' := fun q => β.typedFn (strFn H Hc Hk Hr) (.inl q)) G
    (fun q hq => by rw [typedFn_strFn]; cases q <;> first | rfl | cases hq)]
  exact wp_sim_state (fun s : TSt E => (s.2.2.2, s.2.2.1, ())) _ _
    (step_eq H Hc Hk Hr hD k G hs) _ _ (Quantum.out fun o => finalAt k H G o.1 o.2.1) _

end Sylvanite.Final
