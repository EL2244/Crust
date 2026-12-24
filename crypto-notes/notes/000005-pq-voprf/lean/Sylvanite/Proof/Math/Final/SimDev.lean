import Sylvanite.Spec.Suite
import Sylvanite.Proof.Math.Final.DevGeneric
import Sylvanite.Proof.Math.Final.Setting
import Sylvanite.Proof.Math.Final.SimDefs
/-! Simulated clients with check slots accept a deviating response only by a lucky guess. -/
open ENNReal
namespace Sylvanite.Final
open Suite Seeding Bridge Model Scheme _root_.Sylvanite.Comp Privacy

namespace Dev
section
variable {Q Q' α γ : Type} {R : Q → Type} {R' : Q' → Type}

/-- Every result satisfies `p`, whatever the answers. -/
def Ret (p : α → Prop) : Comp Q R α → Prop
  | .pure a => p a
  | .query _ k => ∀ r, Ret p (k r)
  | .sample d k => ∀ b ∈ d.support, Ret p (k b)

theorem Ret.triv (c : Comp Q R α) : Ret (fun _ => True) c := by
  induction c with
  | pure => trivial
  | query q k ih => exact ih
  | sample d k ih => exact fun b _ => ih b

theorem Ret.bind {p q} {c : Comp Q R α} {f : α → Comp Q R γ} (h : Ret p c)
    (hf : ∀ a, p a → Ret q (f a)) : Ret q (c >>= f) := by
  induction c with
  | pure a => exact hf a h
  | query _ k ih => exact fun r => ih r (h r)
  | sample d k ih => exact fun b hb => ih b (h b hb)

theorem Ret.subst {p} {c : Comp Q R α} (h : Ret p c) (g : ∀ q, Comp Q' R' (R q)) :
    Ret p (c.subst g) := by
  induction c with
  | pure a => exact h
  | query q k ih => exact (Ret.triv (g q)).bind fun r _ => ih r (h r)
  | sample d k ih => exact fun b hb => ih b (h b hb)

theorem Ret.run {p σ} {c : Comp Q R α} (h : Ret p c) (g : ∀ q, σ → PMF (R q × σ)) (s) :
    ∀ o ∈ (c.run g s).support, p o.1 := by
  induction c generalizing s with
  | pure a => intro o ho; obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho; exact h
  | query q k ih =>
    intro o ho; obtain ⟨a, -, ho⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho
    exact ih _ (h _) _ o ho
  | sample d k ih =>
    intro o ho; obtain ⟨a, ha, ho⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho
    exact ih _ (h a ha) _ o ho

theorem Ret.retryN {p : α → Prop} {c : Comp Q R (Option α)} (h : Ret (∀ a ∈ ·, p a) c) (n) :
    Ret (fun o => ∀ a ∈ o.2, p a) (retryN c n) := by
  induction n with
  | zero => intro a ha; cases ha
  | succ n ih =>
    refine h.bind ?_
    rintro (_ | a) ha
    exacts [ih.bind fun _ h => h, ha]
end

variable {S : Suite} {Z : Seeding S} (β : Bridge Bytes Block Z.Q Z.R) {α : Type}

theorem ret_dummyBlind (ck t) : Ret (fun o => ∀ a ∈ o.2, ∀ j, a.2 j ≠ 0) (S.dummyBlind ck t) := by
  refine (Ret.triv _).bind fun r _ => ?_
  split
  swap; · intro a ha; cases ha
  refine (Ret.retryN (p := fun a : S.Request × (S.P.Slot → S.P.F) => ∀ j, a.2 j ≠ 0) ?_ _).subst _
  unfold dummyAttempt
  rw [coin_bind]
  rintro (_ | c) hc
  · intro a ha; cases ha
  refine (Ret.triv (S.cl.prove _ _ _ _)).bind ?_
  rintro (_ | π) -
  · intro a ha; cases ha
  dsimp only
  split_ifs
  · rintro _ ⟨⟩; exact (mem_encCoins hc).2.1
  · intro a ha; cases ha

/-- The model `romT` with typed tables and simulated strings. -/
noncomputable def romZ : Model (Bytes ⊕ Z.Q) (SumR (RB Bytes Block) Z.R) where
  E := Empty
  RE := Empty.elim
  σ := β.Tab × Z.Logs
  init := PMF.pure (([], []), Z.noLogs)
  step
    | .inl e, _ => e.elim
    | .inr q, s => compose β.raise Z.rom q s
  cost := Empty.elim

theorem step_romZ (c : (romT β).Prog α) (s) : c.run (romZ β).step s =
    (flat β c).run (compose β.raise Z.rom) s := by
  refine Eq.symm ((run_subst ..).trans ?_)
  congr 1; funext q s
  rcases q with e | q
  · exact e.elim
  · exact run_ask ..

theorem romT_eq_romZ (c : (romT β).Prog α) : (romT β).run c = (romZ β).run c := by
  rw [romT_typed, run_map, run_sim, PMF.map_comp, PMF.map_comp]
  refine Eq.trans ?_ (PMF.pure_bind (β := α) (([], []), Z.noLogs) _).symm
  exact congrArg _ (step_romZ β c _).symm

theorem serve_romZ {G σ} {RG : G → Type} (h : ∀ q, σ → Comp _ _ (RG q × σ))
    (A : (romT β).Adv G RG α) (s) : 
    Model.serve (M := romT β) h A s = Model.serve (M := romZ β) h A s := by
  unfold Model.serve; congr 1; funext q s; cases q <;> rfl

/-- Check-hash queries, and strings, which may be such queries. -/
def wZ : Z.Q → ℕ := Sum.elim wHc fun _ => 0
def wT : Bytes ⊕ Z.Q → ℕ := Sum.elim (fun _ => 1) wZ

theorem wT_le (q : Bytes ⊕ Z.Q) : wT q ≤ 1 := by
  rcases q with _ | q | _
  exacts [le_rfl, wHc_le q, Nat.zero_le _]

theorem cost_raise (q : Bytes ⊕ Z.Q) (t) : (β.raise q t).Cost wZ (wT q) := by
  rcases q with b | q
  · simp only [Bridge.raise]
    split
    · rename_i q _ _
      exact .query' (fun _ => .sample _ _ 0 fun _ => .pure _ _) (wT_le (.inr q))
    · exact .sample _ _ _ fun _ => .pure _ _
  · exact .query' (fun _ => .pure _ 0) le_rfl

theorem rom_digsZ (q : Z.Q) (L : Z.Logs) : ∀ o ∈ (Z.rom q L).support,
    digs L.1 <:+ digs o.2.1 ∧ (digs o.2.1).length ≤ (digs L.1).length + wZ q := by
  intro o ho
  rcases q with q | q <;> obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
  exacts [rom_digs q L.1 a ha, ⟨List.suffix_refl _, le_rfl⟩]

theorem coll_le {c : Comp (Bytes ⊕ Z.Q) (SumR (RB Bytes Block) Z.R) α} {n} (h : c.Cost wT n) :
    Pr (c.run (compose β.raise Z.rom) (([], []), Z.noLogs)) (fun o => ¬ (digs o.2.2.1).Nodup)
      ≤ (n : ℝ≥0∞) ^ 2 / Fintype.card S.H.Dig := by
  have := hazard_state Z.rom (fun L => ¬ (digs L.1).Nodup) (fun L => (digs L.1).length)
    (n * (Fintype.card S.H.Dig : ℝ≥0∞)⁻¹) n (fun q s o ho => (rom_digsZ q s o ho).2)
    (fun q s hB hs => by
      rcases q with q | q
      · exact (Pr_map ..).trans_le (rom_coll n q s.1 hB hs)
      · exact (Pr_map ..).trans_le ((pr_eq_zero fun _ _ => hs).le.trans zero_le))
    (Cost.sim (cost_raise β) h ([], [])) Z.noLogs (by simp [Suite.digs]) (by simp [Suite.digs])
  rw [run_sim, Pr_map] at this
  exact this.trans (le_of_eq (by rw [div_eq_mul_inv]; ring))

theorem back (q) (t : (romZ β).σ) : ∀ o ∈ ((romZ β).step q t).support,
    (digs o.2.2.1).Nodup → (digs t.2.1).Nodup := by
  rcases q with e | q
  · exact e.elim
  intro o ho k
  obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
  exact k.sublist (run_inv Z.rom (fun L => digs t.2.1 <:+ digs L.1)
    (fun q s i o ho => i.trans (rom_digsZ q s o ho).1) _ _ (List.suffix_refl _) a ha).sublist

theorem run_typed {c : S.M α} (hc : c.Cost wKey 0) (t : (romZ β).σ) :
    ((liftR (Z.lift c)).run (romZ β).hash t).map Prod.fst = (c.run S.rom t.2.1).map Prod.fst := by
  induction c generalizing t with
  | pure a => simp [lift, liftR, PMF.pure_map]
  | sample p k ih =>
    exact (PMF.map_bind ..).trans ((congrArg _ (funext fun b => ih b (hc.of_sample b) t)).trans
      (PMF.map_bind ..).symm)
  | query q k ih =>
    have h := hc.of_query
    have e : Z.base q = ask (Q := Z.Q) (R := Z.R) (.inl q) :=
      base_of (by rintro pk π rfl; simp [wKey] at h)
    rw [lift, subst_query, e]
    refine (PMF.map_bind ..).trans (Eq.trans ?_ (PMF.map_bind ..).symm)
    have : (romZ β).hash (.inr (.inl q)) t = (S.rom q t.2.1).map fun o => (o.1, t.1, o.2, t.2.2) := by
      simp [Model.hash, romZ, compose, Bridge.raise, rom_b, Function.comp_def, PMF.map]
    erw [this, PMF.bind_map]
    congr 1; funext o
    exact ih o.1 ((h.2 _).mono (by omega)) _

theorem cost_liftZ {c : S.M α} {n} (hc : c.Cost wHc n) : (Z.lift c).Cost wZ n := by
  refine Cost.subst (w' := wZ) (fun q => ?_) hc
  rcases q with (_ | _ | _ | _ | _ | _) | q
  case inl.kid =>
    exact (Cost.ask (w := wZ) (.inr (.kid1 _))).bind (m := 0) fun _ =>
      (Cost.ask (w := wZ) (.inr (.kid2 _))).bind (m := 0) fun _ => Cost.ask (w := wZ) (.inr (.kid0 _ _))
  all_goals exact Cost.ask (w := wZ) (.inl _)

theorem wHc_cl (c : Comp S.cl.Q S.cl.R α) : (liftCl c).Cost wHc 0 :=
  Cost.subst (w := fun _ => 0) (fun q => Cost.ask (w := wHc) (.inr (.inl q))) (Cost.zero c)

theorem cost_mapM {Q R ι} {w : Q → ℕ} {f : ι → Comp Q R α} (h : ∀ i, (f i).Cost w 0) (l : List ι) :
    (l.mapM f).Cost w 0 := by
  induction l with
  | nil => exact .pure _ _
  | cons a l ih => rw [List.mapM_cons]; exact .bind0 (h a) fun _ => .bind0 ih fun _ => .pure _ _

end Dev
open Dev
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (W : (C.suite N).Codec)
  (Good : P.PkWit → Prop) (β : Bridge Bytes Block (C.seeding N).Q (C.seeding N).R)

theorem Dev.cost_clients (exact lim q s) :
    (((typed W (attempts W) Good).simulated (clientSim W Good).marked exact).clients lim q s).Cost
      wT (Cli.wFinish q) := by
  rcases q with (⟨pk, ref⟩ | ⟨sh, ref⟩) | ⟨k, tag, xs⟩ | ⟨j, resp⟩
  · refine .bind0 (Cost.map (Cost.liftR (Cost.map ?_ _)) _) fun _ => .pure _ _
    unfold wValidate
    split
    · refine cost_liftZ (.bind0 (cost_hash_wHc _) fun _ => ?_)
      split
      · exact cost_checkKeyG (fun _ => some _) _ _
      · exact .pure _ _
    · exact .pure _ _
  · rw [clients]
    split_ifs
    swap; · exact .pure _ _
    refine .bind0 (Cost.map (Cost.liftR (Cost.map ?_ _)) _) fun _ => .pure _ _
    unfold loadShort
    split
    · exact .pure _ _
    · refine .bind0 (cost_liftZ (cost_hash_wHc _)) fun _ => ?_
      split
      · exact .bind0 (.bind0 (Cost.ask (w := wZ) (.inr (.kid1 _))) fun _ =>
          Cost.ask (w := wZ) (.inr (.kid0 _ _))) fun _ => .pure _ _
      · exact .pure _ _
  · rw [clients]
    split
    swap; · exact .pure _ _
    refine .bind0 (Cost.map (Cost.map ?_ _) _) fun _ => .pure _ _
    simp only [clientSim]
    split
    swap; · exact .pure _ _
    split_ifs
    · exact .pure _ _
    refine Cost.map (Cost.liftR (cost_liftZ (.bind0 (cost_hash_wHc _) fun _ => ?_))) _
    split
    exacts [wHc_cl _, .pure _ _]
  · rw [clients]
    split
    swap; · exact .pure _ _
    split_ifs
    · exact .pure _ _
    rename_i a st _ _
    obtain ⟨b, st, fl⟩ := st
    refine .bind (m := 0) (.bind (m := 0) (Cost.map ?_ _) ?_) fun _ => .pure _ _
    · rcases st with _ | ⟨kid, t, ct, z⟩
      · exact .pure _ _
      simp only [clientSim]
      split
      · exact .pure _ _
      · exact Cost.map (Cost.liftR (cost_liftZ (cost_simAccept ..))) _
    · rintro ⟨⟨l, _ | d⟩, st'⟩
      · exact .pure _ _
      refine .bind0 (cost_mapM (fun xd => Cost.map (Cost.liftR ?_) _) _) fun _ => .pure _ _
      unfold keyFn
      split
      swap; · exact .pure _ _
      refine cost_liftZ (.bind0 (cost_hash_wHc _) fun _ => ?_)
      split
      swap; · exact .pure _ _
      refine .bind0 (cost_hash_wHc _) fun _ => ?_
      dsimp only
      split
      exacts [.pure _ _, (cost_hash_wHc _).map _]

def Dev.NonZero (st : Option (Dummy P)) : Prop := ∀ d ∈ st, ∀ j, d.2.2.2 j ≠ 0

abbrev Dev.Plain (o : (ℕ × Option (List P.F)) × Option (Dummy P)) : Prop :=
  ¬ ∃ d, o.1.2 = some d ∧ ∃ a ∈ d, a ≠ 1

theorem Dev.hyp {ε} (hS : (C.suite N).SelSound ε) (hn : P.nChk ≠ 0) :
    DevHyp (clientSim W Good) (romZ β) (fun t => (digs t.2.1).Nodup)
      NonZero (ε + (Fintype.card Digest : ℝ≥0∞)⁻¹) where
  back := Dev.back β
  start k tag l t := by
    refine Ret.run (p := fun o : ℕ × Option (Bytes × Option (Dummy P)) => ∀ r ∈ o.2, NonZero r.2)
      ?_ _ _
    simp only [clientSim]
    split
    swap; · intro a ha; cases ha
    split_ifs
    · intro a ha; cases ha
    refine (((ret_dummyBlind _ _).subst _).subst _).bind ?_
    rintro ⟨n, _ | a⟩ h _ ⟨⟩ _ ⟨⟩
    exact h a rfl
  keep st r t := by
    refine Ret.run (p := fun o : _ × Option (Dummy P) => NonZero o.2) ?_ _ _
    rcases st with _ | ⟨kid, t, ct, z⟩
    · intro a ha; cases ha
    simp only [clientSim]
    split
    · intro a ha; cases ha
    · exact (Ret.triv _).bind fun _ _ a ha => by cases ha
  fin st r t hz ok := by
    rcases st with _ | ⟨kid, tag, ct, z⟩
    · exact .inl (Ret.run (p := Plain)
        (by rintro ⟨_, ⟨⟩, -⟩) _ _)
    simp only [clientSim]
    split
    · exact .inl (Ret.run (p := Plain)
        (by rintro ⟨_, ⟨⟩, -⟩) _ _)
    rename_i r _
    by_cases hδ : (C.suite N).delta z r = 1
    · refine .inl (Ret.run (p := Plain)
        ((Ret.triv _).bind fun b _ => ?_) _ _)
      rintro ⟨d, e, a, ha, n⟩
      cases b <;> cases e
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
      exact n (congrFun hδ i)
    refine .inr ?_
    have h := simAccept_wrong (kid := kid) (tag := tag) (ct := ct) hS hn (hz _ rfl) hδ ok
    have e := congrArg (Pr · (· = true)) (run_typed β (quiet_simAccept kid tag ct z r) t)
    simp only [Pr_map] at e
    rw [run_map, Pr_map]
    refine le_trans (Pr_mono _ fun o _ h => ?_) (e.trans_le h)
    by_contra n; simp [n] at h

/-- One guess of the selectors or of a digest per rejection, and a collision of check digests. -/
theorem devCore {ε} (hS : (C.suite N).SelSound ε) (hn : P.nChk ≠ 0) :
    (typed W (attempts W) Good).DevCore (clientSim W Good) (romT β)
      fun lim qH _ _ qF => (C.suite N).rejErr ε lim (qH + qF) := by
  intro α A lim qH qL qS qF h
  refine le_of_eq_of_le (by unfold devAdv; rw [romT_eq_romZ, serve_romZ])
    ((Dev.hyp W Good β hS hn).le (exact := true) (lim := lim) A fun t ht => ?_)
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 ht
  erw [step_romZ]
  refine coll_le β (Cost.subst (w := Sum.elim Empty.elim wT) ?_ (Cost.sim ?_ (h.hash.add h.finish) _))
  · rintro (e | q)
    exacts [e.elim, Cost.ask _]
  · rintro ((e | q) | q) s
    · exact e.elim
    · exact ((Cost.ask _).map _).mono (wT_le q)
    · exact (Cost.subst (w' := Sum.elim Empty.elim wT) (fun x => Cost.ask (Q := Empty ⊕ _)
        (R := SumR Empty.elim _) (.inr x)) (Dev.cost_clients W Good true lim q s)).mono
        (Nat.zero_add _).ge

theorem devCore_closed {ε} (hS : (C.suite N).SelSound ε) (hn : P.nChk ≠ 0) :
    (typed W (attempts W) Good).DevCore (clientSim W Good) (romT β)
      fun lim qH _ _ qF => lim * ε + 2 * (lim + qH + qF : ℕ) ^ 2 / 2 ^ num(digestBits) :=
  fun A lim qH qL qS qF h => (devCore W Good β hS hn A lim qH qL qS qF h).trans
    (rejErr_le (S := C.suite N) Nizk.KeyCfg.card_digest (by omega) (by omega))

end Sylvanite.Final

namespace Sylvanite.Suites
open Final

protected theorem _root_.Sylvanite.SuiteId.devCore (s : SuiteId) (hv : s.verifiable) : (typed s.codec (attempts s.codec) s.priv.Good).DevCore
    (clientSim s.codec s.priv.Good) (romT s.bridge)
    fun lim qH _ _ qF => lim / 2 ^ s.e + 2 * (lim + qH + qF : ℕ) ^ 2 / 2 ^ num(digestBits) :=
  devCore_closed _ _ _ (s.sel hv) (by cases s <;> first | exact absurd hv (by decide) | decide)

end Sylvanite.Suites
