import Aggregate.Statement.Module
import Digest.Proof.Decode
import Digest.Proof.Hiding
import Digest.Proof.World
import Digest.Proof.Plant
/-! # The digest over a module, and the flat forms, meet the claims of the abstract statement -/
noncomputable section
namespace Aggregate
open Classical Common Function Finset Fips204 Digest Form

/-! ## Programs with no calls, as distributions -/

theorem law_closed_eq {α : Type} (p : Closed α) : Env.closed.law p = (lawWith Env.closed.answer p ()).map Prod.fst :=
  PMF.pure_bind (α := Unit) () _

theorem law_draw_eq {β α : Type} (μ : PMF β) (k : β → Closed α) :
    Env.closed.law (Prog.draw μ k) = μ.bind fun b => Env.closed.law (k b) := by
  simp only [law_closed_eq, lawWith, PMF.map_bind]

theorem law_ret_eq {α : Type} (a : α) : Env.closed.law (Prog.ret a : Closed α) = PMF.pure a := by
  simp only [law_closed_eq, lawWith, PMF.pure_map]

theorem map_decide_true_eq (μ : PMF Prop) : (μ.map fun p => decide p) true = μ True := by
  rw [PMF.map_apply, tsum_eq_single True]
  · simp
  · intro p hp
    rw [if_neg]
    intro h
    exact hp (eq_true (of_decide_eq_true h.symm))

/-! ## Binding -/
variable {Addr : Type} [Fintype Addr]

theorem addTo_apply (c : KeyMatrix) (x : Stream) : addTo c x = (matrixOf x).elim x fun G => plant x (G + c) := by
  unfold addTo; rw [Equiv.coe_fn_mk]

theorem matrixOf_addTo (c : KeyMatrix) (x : Stream) : matrixOf (addTo c x) = (matrixOf x).map (· + c) := by
  rw [addTo_apply]
  cases h : matrixOf x with
  | none => simp only [Option.elim_none, h, Option.map_none]
  | some G => simp only [Option.elim_some, matrixOf_plant, h, Option.map_some]

theorem shift_apply (α β : Addr) (T : Addr → Stream) :
    (moduleDigest Addr).shift α T β = if β = α then addTo (Digest.shift α 0 α) (T β) else T β := by
  unfold moduleDigest
  rw [Equiv.piCongrRight_apply, Pi.map_apply]
  by_cases h : β = α
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, Equiv.Perm.coe_one, id]

theorem world_mem {K : Trapdoor} {T : Addr → Stream} (hw : (K, T) ∈ (moduleDigest Addr).world.support) :
    ∃ (G : Addr → KeyMatrix) (x : Addr → Stream), (K, G) ∈ (Digest.world Addr).support ∧
      T = fun α => plant (x α) (G α) := by
  have hw' : (K, T) ∈ ((Digest.world Addr).bind fun z => (PMF.uniformOfFintype (Addr → Stream)).bind fun x =>
      PMF.pure (z.1, fun α => plant (x α) (z.2 α))).support := hw
  rw [PMF.mem_support_bind_iff] at hw'
  obtain ⟨z, hz, hw'⟩ := hw'
  rw [PMF.mem_support_bind_iff] at hw'
  obtain ⟨x, -, hx⟩ := hw'
  rw [PMF.support_pure, Set.mem_singleton_iff] at hx
  obtain ⟨h1, h2⟩ := Prod.mk.inj hx
  subst h1 h2
  exact ⟨z.2, x, hz, Eq.refl _⟩

theorem moduleBinds_proof : ModuleBinds Addr := by
  intro K T α s d X hw _ hα hs hop
  obtain ⟨hsome, hop⟩ := hop
  obtain ⟨G, x, hG, rfl⟩ := world_mem hw
  have hM : ∀ β ∈ s, matrices ((moduleDigest Addr).shift α fun β => plant (x β) (G β)) β = Digest.shift α G β := by
    intro β hβ
    have h := hsome β hβ
    rw [shift_apply] at h
    unfold matrices
    rw [shift_apply]
    by_cases hb : β = α
    · rw [if_pos hb] at h ⊢
      rw [matrixOf_addTo, matrixOf_plant] at h ⊢
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (by simpa using h : (matrixOf (x β)).isSome)
      subst hb
      simp only [hy, Option.map_some, Option.getD_some, Digest.shift, Equiv.coe_addRight, Pi.add_apply,
        Pi.zero_apply, zero_add]
    · rw [if_neg hb] at h ⊢
      rw [matrixOf_plant] at h ⊢
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (by simpa using h : (matrixOf (x β)).isSome)
      simp only [hy, Option.map_some, Option.getD_some, Digest.shift, Equiv.coe_addRight, Pi.add_apply,
        Pi.single_eq_of_ne hb, add_zero]
  obtain ⟨h1, h2, h3, h4⟩ := worldTrapdoor K G id s α hG (Set.injOn_id _) hα hs
  have ht : IsTrapdoor (matrices ((moduleDigest Addr).shift α fun β => plant (x β) (G β))) s α K :=
    ⟨h1, h2, h3, fun i hi => by rw [hM i hi]; exact h4 i hi⟩
  exact decoding _ s α K d X ht hop

/-! ## Hiding -/

/-- Writing matrices over streams, address by address, is a bijection of pairs of tables. -/
def writeOver : (Addr → KeyMatrix) × (Addr → Stream) ≃ (Addr → Stream) × (Addr → KeyMatrix) :=
  (Equiv.prodComm _ _).trans ((Equiv.arrowProdEquivProdArrow _ _ _).symm.trans
    ((Equiv.piCongrRight fun _ => exchange_involutive.toPerm).trans (Equiv.arrowProdEquivProdArrow _ _ _)))

omit [Fintype Addr] in
theorem writeOver_fst (z : (Addr → KeyMatrix) × (Addr → Stream)) :
    (writeOver z).1 = fun a => plant (z.2 a) (z.1 a) := by
  funext a
  simp only [writeOver, Equiv.trans_apply, Equiv.prodComm_apply, Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_mk,
    Equiv.coe_fn_symm_mk, Equiv.piCongrRight_apply, Function.Involutive.coe_toPerm, Prod.fst_swap, Prod.snd_swap,
    Pi.map_apply, exchange]

theorem moduleHides_proof : ModuleHides Addr := by
  intro test
  set f : (Addr → Stream) → PMF Bool := fun T => (Env.closed.law (test T)).map fun p => decide p
  have real : chance (do test (← sample (moduleDigest Addr).world).2) =
      Digest.chance ((Digest.world Addr).bind fun w => onMatrices test w.2) := by
    have e1 : (do test (← sample (moduleDigest Addr).world).2 : Closed Prop) =
        Prog.draw (moduleDigest Addr).world fun z => test z.2 := rfl
    have e2 : (moduleDigest Addr).world = ((Digest.world Addr).bind fun z =>
        (PMF.uniformOfFintype (Addr → Stream)).bind fun x => PMF.pure (z.1, fun α => plant (x α) (z.2 α)) :
          PMF ((moduleDigest Addr).Trapdoor × (moduleDigest Addr).Table)) := rfl
    have e3 : ∀ G, onMatrices test G = (PMF.uniformOfFintype (Addr → Stream)).bind fun x =>
        f fun α => plant (x α) (G α) := fun _ => rfl
    rw [chance, Env.Pr, e1, law_draw_eq, e2, Digest.chance, PMF.bind_bind]
    simp only [e3, PMF.bind_bind, PMF.pure_bind, PMF.bind_apply, f, map_decide_true_eq]
  have ideal : chance (do test (← sample (unif (moduleDigest Addr).Table))) =
      Digest.chance ((PMF.uniformOfFintype (Addr → KeyMatrix)).bind (onMatrices test)) := by
    have e1 : (do test (← sample (unif (moduleDigest Addr).Table)) : Closed Prop) =
        Prog.draw (PMF.uniformOfFintype (Addr → Stream)) (fun T : Addr → Stream => test T) := rfl
    have e3 : onMatrices test = fun G => (PMF.uniformOfFintype (Addr → Stream)).bind fun x =>
        f fun α => plant (x α) (G α) := rfl
    rw [chance, Env.Pr, e1, law_draw_eq, Digest.chance, e3,
      bind_uniform_pair (fun (G : Addr → KeyMatrix) (x : Addr → Stream) => f fun α => plant (x α) (G α))]
    have := bind_uniform_equiv (writeOver (Addr := Addr)) (fun w => f w.1)
    simp only [writeOver_fst] at this
    rw [this, ← bind_uniform_pair (fun (T : Addr → Stream) (_ : Addr → KeyMatrix) => f T), PMF.bind_apply,
      PMF.bind_apply]
    refine congrArg ENNReal.toReal (tsum_congr fun T => ?_)
    rw [PMF.bind_const, map_decide_true_eq]
  show |_ - _| ≤ _
  rw [real, ideal]
  exact hides (onMatrices test)

/-! ## The flat forms are faithful -/
variable (X : Xof) (b : Bound)

theorem valid_iff (pk M sig : Bytes) :
    Valid (mldsa65 X b) pk M sig ↔ ∃ b', verifyInternal ml65 X b' pk M sig = some true := Iff.rfl

theorem flatForm_faithful (S : ProofSystem (List (Bytes × Bytes))) (sigs : S.Wit → Bytes × Bytes → Bytes)
    (hrel : ∀ x w, S.rel x w → ∀ e ∈ x, Valid (mldsa65 X b) e.1 e.2 (sigs w e)) :
    (flatForm X b S sigs).Faithful := by
  intro T s₀ lists o w e _ hr he
  exact ⟨Finset.mem_singleton_self _, le_of_eq (Finset.card_singleton _), fun _ => sigs w e, rfl, hrel o w hr e he⟩

omit [Fintype Addr] in
/-- Openings of a digest over positions are openings over the distinct addresses of those positions. -/
theorem opens_image {n : ℕ} (idx : Fin n → Addr) (inj : Injective idx) (M : Addr → KeyMatrix) (D : Digest.Value)
    (digits : Fin n → Digest.Digits) (h : Digest.Opens (fun j => M (idx j)) univ D digits) :
    Digest.Opens M (univ.image idx) D (fun α => if h : ∃ j, idx j = α then digits h.choose else 0) := by
  have hY : ∀ j, (if h : ∃ i, idx i = idx j then digits h.choose else 0) = digits j := by
    intro j
    have h : ∃ i, idx i = idx j := ⟨j, rfl⟩
    rw [dif_pos h, inj h.choose_spec]
  obtain ⟨hin, τ, hτ⟩ := h
  refine ⟨fun α hα => ?_, τ, fun t g hu => ⟨(hτ t g hu).1, ?_⟩⟩
  · obtain ⟨j, -, rfl⟩ := mem_image.1 hα
    dsimp only; rw [hY]; exact hin j (mem_univ _)
  · rw [(hτ t g hu).2, sum_image (fun i _ k _ h => inj h)]
    simp only [hY]

omit [Fintype Addr] in
/-- The same for a list of keys with messages, whose addresses differ. -/
theorem opens_list (l : List (Bytes × Bytes)) (addr : Bytes → Addr) (M : Addr → KeyMatrix)
    (hnd : (l.map fun e => addr e.1).Nodup) (D : Digest.Value) (digits : ℕ → Digest.Digits)
    (hop : Digest.Opens (fun j : Fin (l.map fun e => (e.1, e.2, M (addr e.1))).length =>
      ((l.map fun e => (e.1, e.2, M (addr e.1)))[j]).2.2) univ D (fun j => digits j)) :
    Digest.Opens M (l.map fun e => addr e.1).toFinset D
      (fun α => if h : ∃ j : Fin l.length, addr l[j].1 = α then digits h.choose else 0) := by
  let idx : Fin l.length → Addr := fun j => addr l[j].1
  have inj : Injective idx := by
    intro i j h
    have h' : (l.map fun e => addr e.1)[i.1]'(by simp) = (l.map fun e => addr e.1)[j.1]'(by simp) := by
      simpa [idx] using h
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 h')
  have hcover : (l.map fun e => addr e.1).toFinset = univ.image idx := by
    ext α
    simp only [List.mem_toFinset, List.mem_map, mem_image, mem_univ, true_and, idx]
    constructor
    · rintro ⟨e, he, rfl⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
      exact ⟨⟨j, hj⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨l[j], List.getElem_mem _, rfl⟩
  rw [hcover]
  refine opens_image idx inj M D (fun j => digits j) ?_
  let e : Fin l.length ≃ Fin (l.map fun e => (e.1, e.2, M (addr e.1))).length := finCongr (List.length_map _).symm
  obtain ⟨hin, τ, hτ⟩ := hop
  refine ⟨fun j _ => hin (e j) (mem_univ _), τ, fun t g hu => ⟨(hτ t g hu).1, ?_⟩⟩
  rw [(hτ t g hu).2, ← Equiv.sum_comp e]
  simp [e, idx]

theorem shownForm_faithful (addr : Bytes → Addr) (S : ProofSystem Shown)
    (hrel : ∀ x w, S.rel x w → ∃ digits, Signed X b x digits) : (shownForm X b addr S).Faithful := by
  intro T s₀ lists o w e hadm hr he
  change e ∈ o.1 at he
  obtain ⟨hlen, hnd, hmat⟩ := hadm
  obtain ⟨digits, hop, hsig⟩ := hrel _ w hr
  have hop' := opens_list o.1 addr (matrices T) hnd o.2 digits hop
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
  have hY : (if h : ∃ i : Fin o.1.length, addr o.1[i].1 = addr o.1[j].1 then digits h.choose else 0) = digits j := by
    have h : ∃ i : Fin o.1.length, addr o.1[i].1 = addr o.1[j].1 := ⟨⟨j, hj⟩, rfl⟩
    rw [dif_pos h]
    have h2 := h.choose_spec
    have h' : (o.1.map fun e => addr e.1)[h.choose.1]'(by simp) =
        (o.1.map fun e => addr e.1)[j]'(by rw [List.length_map]; exact hj) := by
      rw [List.getElem_map, List.getElem_map]; convert h2 using 3 <;> rfl
    rw [(List.Nodup.getElem_inj_iff hnd).1 h']
  have hjx : j < (o.1.map fun e => (e.1, e.2, matrices T (addr e.1))).length := by rw [List.length_map]; exact hj
  refine ⟨?_, ?_, _, ⟨fun α hα => ?_, hop'⟩, ?_⟩
  · change addr o.1[j].1 ∈ (o.1.map fun e => addr e.1).toFinset
    simp only [List.mem_toFinset, List.mem_map]
    exact ⟨o.1[j], List.getElem_mem _, rfl⟩
  · change ((o.1.map fun e => addr e.1).toFinset).card ≤ 4096
    exact (List.toFinset_card_le _).trans (by rw [List.length_map]; exact hlen)
  · change α ∈ (o.1.map fun e => addr e.1).toFinset at hα
    simp only [List.mem_toFinset, List.mem_map] at hα
    obtain ⟨e', he', rfl⟩ := hα
    exact hmat e' he'
  · change Valid (mldsa65 X b) o.1[j].1 o.1[j].2 (signatureOf X o.1[j].1 o.1[j].2
      (if h : ∃ i : Fin o.1.length, addr o.1[i].1 = addr o.1[j].1 then digits h.choose else 0))
    rw [hY]
    have h1 := hsig ⟨j, hjx⟩
    have e1 : (o.1.map fun e => (e.1, e.2, matrices T (addr e.1)))[j]'hjx =
        (o.1[j].1, o.1[j].2, matrices T (addr o.1[j].1)) := List.getElem_map ..
    change ∃ b', verifyInternal ml65 X b' ((o.1.map fun e => (e.1, e.2, matrices T (addr e.1)))[j]'hjx).1
      ((o.1.map fun e => (e.1, e.2, matrices T (addr e.1)))[j]'hjx).2.1
      (signatureOf X ((o.1.map fun e => (e.1, e.2, matrices T (addr e.1)))[j]'hjx).1
        ((o.1.map fun e => (e.1, e.2, matrices T (addr e.1)))[j]'hjx).2.1 (digits j)) = some true at h1
    rw [e1] at h1
    exact h1

end Aggregate
