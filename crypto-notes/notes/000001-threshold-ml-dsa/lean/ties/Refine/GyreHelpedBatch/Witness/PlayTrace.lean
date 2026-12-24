import GyreHelped.Engine.Witness.Relay.Batch
/-! # The true inputs of a signing batch, step by step -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Witness
open Classical Function Common Polynomial _root_.GyreHelped _root_.GyreHelped.Engine _root_.GyreHelped.Engine.Witness
open Finset hiding image

variable {p : Setup} {L : Layer.LockField} {α β 𝕋 : Type} (C : Crew p L p.κ)
/-- From the record on, all helpers stand at nodes of one kind, and the true inputs lead them to a pass at a record in `Φ`. -/
inductive Trace (N : Fin p.M → Desk p p.κ → Plan p.κ Fq α) (coin : List (Input p.κ) → Tag → Ext Fq) (Φ : Desk p p.κ → Prop) :
    Desk p p.κ → Prop
  | pass {D} : (∀ j, ∃ a, N j D = .pass a) → Φ D → Trace N coin Φ D
  | deal {D r n ys} : (∀ j, ∃ k, N j D = .deal r n k) → Trace N coin Φ (C.dealt D ⟨r, n⟩ ys) → Trace N coin Φ D
  | take {D} : (∀ j, ∃ k, N j D = .take k) →
      (∀ i j, (D.mail (.inl i) j).length = (Deal.sent p.toGeometry (D.cs.getLastD ⟨0, 0⟩) 0 i j).length) → (∀ i j, D.mail (.inr i) j = []) →
      Trace N coin Φ D.taken → Trace N coin Φ D
  | shown {D o} : (∀ j, ∃ v k, N j D = .show v k ∧ o.length = v.length) → Trace N coin Φ (D.next (.shown o)) → Trace N coin Φ D
  | echo {D} : (∀ j, ∃ k, N j D = .echo k) → Trace N coin Φ (D.next .echoed) → Trace N coin Φ D
  | list {D n Ls} : (∀ j, ∃ v k, N j D = .list v k ∧ v.length = n ∧ Opens j v Ls) →
      Trace N coin Φ (D.next (.listed (polysOf p.M n Ls))) → Trace N coin Φ D
  | coin {D t} : (∀ j, ∃ k, N j D = .coin t k) → Trace N coin Φ (D.next (.coin (coin (Input.hashed D.V) t))) → Trace N coin Φ D

def Kept (spec : ℕ → Deal.Count → Role p → Fin p.M → List Fq) (D : Desk p p.κ) (pend : Option Deal.Count) : Prop :=
  D.Good spec ∧ (pend = none → D.cs.length = D.gs.length) ∧ ∀ c, pend = some c →
    D.cs.getD D.gs.length ⟨0, 0⟩ = c ∧ D.mail = spec D.gs.length c ∧ D.cs.length = D.gs.length + 1
theorem Kept.next {spec} {D : Desk p p.κ} {pend} (h : Kept spec D pend) {e : Input p.κ} (he : e ≠ .taken) : Kept spec (D.next e) pend :=
  ⟨⟨by simpa [Desk.next, Engine.Witness.takesIn_snoc, he] using h.1.1, h.1.2⟩, h.2⟩
theorem sent_length (g : Geometry) (c st st' i j) : (Deal.sent g c st i j).length = (Deal.sent g c st' i j).length := by
  unfold Deal.sent; split_ifs <;> simp

theorem trace_of (hp : p.Ok) (N : Fin p.M → Desk p p.κ → Plan p.κ Fq α) {coin} (hO : ∀ V t, Off (coin V t))
    (Pl : Fin p.M → 𝕋 → Plan p.κ Fq α) (ag : Fin p.M → 𝕋 → ℕ → ℕ → Prop) (tp : Fin p.M → Desk p p.κ → 𝕋)
    (st : ℕ → Deal.Streams p.M) (g : Fin p.M → β → α) (hold : C.hold = fun _ _ => [])
    (hat : ∀ D j, N j D = (Pl j (tp j D)).run D.V)
    (hag : ∀ D j, D.Good (fun k c => Sum.elim (Deal.sent p.toGeometry c (st k)) fun _ _ => []) → ∀ k < D.gs.length,
      ag j (tp j D) k (D.cs.getD k ⟨0, 0⟩).random)
    {Φ : β → Prop} (c : Plan p.κ Fq[X] β) (ns : ∀ V v k, c.run V ≠ .sealed v k) : Flow p.M Φ c → ∀ (D : Desk p p.κ) pend m,
    Kept (fun k c => Sum.elim (Deal.sent p.toGeometry c (st k)) fun _ _ => []) D pend →
    (∀ j τ, (∀ k < D.gs.length, ag j τ k (D.cs.getD k ⟨0, 0⟩).random) →
      Twin (ag j τ) 0 (c.map (evalAt (helperPt j)) (g j)) ((Pl j τ).run D.V) D.gs.length pend m) →
    Trace C N coin (fun D => ∃ b, Φ b ∧ ∀ j, N j D = .pass (g j b)) D := by
  have j₀ : Fin p.M := ⟨0, by have := hp.1.2.2.1; omega⟩
  induction c with
  | stop => exact fun h => h.elim
  | sealed v k => exact absurd rfl (ns [] v k)
  | pass b =>
    intro hc D pend m hb ht
    have e (j) : N j D = .pass (g j b) := (hat D j).trans (ht j _ (hag D j hb.1))
    exact .pass (fun j => ⟨_, e j⟩) ⟨b, hc, e⟩
  | deal r n k ih =>
    intro hc D pend m hb ht
    have hn (j) := ht j _ (hag D j hb.1)
    simp only [Plan.map, Twin, ← hat] at hn
    have hlen := hb.2.1 (hn j₀).1
    have keep (k : ℕ) (hk : k < D.gs.length) : (D.cs ++ [(⟨r, n⟩ : Deal.Count)]).getD k ⟨0, 0⟩ = D.cs.getD k ⟨0, 0⟩ :=
      List.getD_append _ _ _ _ (by omega)
    refine .deal (ys := fun i => (List.finRange p.M).map (Deal.sent p.toGeometry ⟨r, n⟩ (st D.gs.length) i))
      (fun j => let ⟨_, k', h, _⟩ := hn j; ⟨k', h⟩) (ih (fun V => ns (.dealt :: V)) hc _ (some ⟨r, n⟩) m
        ⟨⟨?_, ?_, fun k hk => ?_⟩, by simp, fun c hc => ?_⟩ fun j τ hτ => ?_)
    · simpa [Crew.dealt, Engine.Witness.takesIn_snoc] using hb.1.1
    · simp [Crew.dealt, hlen]
    · exact (hb.1.2.2 k hk).trans (by rw [← keep k hk]; rfl)
    · obtain rfl := Option.some.inj hc
      refine ⟨by simp [Crew.dealt, ← hlen], ?_, by simp [Crew.dealt, hlen]⟩
      funext a b
      rcases a with i | i
      · exact Key.getD_map_finRange ..
      · show C.hold i b = _; rw [hold]; rfl
    · obtain ⟨-, k', hk, h⟩ := ht j τ fun k hk => by rw [← keep k hk]; exact hτ k hk
      show Twin _ _ _ ((Pl j τ).run (D.V ++ [.dealt])) _ _ _
      rw [Plan.run_append, hk]
      exact h
  | take k ih =>
    intro hc D pend m hb ht
    have hn (j) := ht j _ (hag D j hb.1)
    simp only [Plan.map, Twin, ← hat] at hn
    obtain ⟨-, cnt, -, hpend, -⟩ := hn j₀
    obtain ⟨b2, b3, b4⟩ := hb.2.2 cnt hpend
    refine .take (fun j => let ⟨k', _, h, _⟩ := hn j; ⟨k', h⟩) (fun i j => ?_) (fun i j => by rw [b3]; rfl)
      (ih (fun V => ns (.taken :: V)) hc D.taken none cnt.cover ⟨⟨?_, ?_, fun k hk => ?_⟩, fun _ => by simp [Desk.taken, b4], by simp⟩
        fun j τ hτ => ?_)
    · rw [b3, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, ← List.getD_eq_getElem?_getD, b4, Nat.add_sub_cancel, b2]
      exact sent_length ..
    · simpa [Desk.taken, Engine.Witness.takesIn_snoc] using hb.1.1
    · simp [Desk.taken, b4]
    · show (D.gs ++ [D.mail]).getD k _ = _
      by_cases e : k < D.gs.length
      · rw [List.getD_append _ _ _ _ e]; exact hb.1.2.2 k e
      · obtain rfl : k = D.gs.length := by simp [Desk.taken] at hk; omega
        show _ = Sum.elim (Deal.sent _ (D.cs.getD _ _) _) _
        rw [b2]; simpa using b3
    · obtain ⟨k', cnt', hk, e, h⟩ := ht j τ fun k hk => hτ k (by simp [Desk.taken]; omega)
      obtain rfl : cnt = cnt' := Option.some.inj (hpend.symm.trans e)
      show Twin _ _ _ ((Pl j τ).run (D.V ++ [.taken])) (D.gs ++ [D.mail]).length _ _
      rw [Plan.run_append, hk, List.length_append]
      exact h (b2 ▸ hτ D.gs.length (by simp [Desk.taken]))
  | echo k ih =>
    intro hc D pend m hb ht
    have hn (j) := ht j _ (hag D j hb.1)
    simp only [Plan.map, Twin, ← hat] at hn
    refine .echo (fun j => let ⟨k', h, _⟩ := hn j; ⟨k', h⟩) (ih (fun V => ns (.echoed :: V)) hc _ pend m (hb.next (by simp)) fun j τ hτ => ?_)
    obtain ⟨k', hk, h⟩ := ht j τ hτ
    show Twin _ _ _ ((Pl j τ).run (D.V ++ [.echoed])) _ _ _
    rw [Plan.run_append, hk]
    exact h
  | coin t k ih =>
    intro hc D pend m hb ht
    have hn (j) := ht j _ (hag D j hb.1)
    simp only [Plan.map, Twin, ← hat] at hn
    refine .coin (fun j => let ⟨k', h, _⟩ := hn j; ⟨k', h⟩)
      (ih (coin (Input.hashed D.V) t) (fun V => ns (.coin _ :: V)) (hc _ (hO _ _)) (D.next (.coin (coin (Input.hashed D.V) t))) pend m
        (hb.next (by simp)) fun j τ hτ => ?_)
    obtain ⟨k', hk, h⟩ := ht j τ hτ
    show Twin _ _ _ ((Pl j τ).run (D.V ++ [.coin _])) _ _ _
    rw [Plan.run_append, hk]
    exact h _
  | list v k ih =>
    intro hc D pend m hb ht
    have hn (j) := ht j _ (hag D j hb.1)
    simp only [Plan.map, Twin, ← hat] at hn
    refine .list (n := v.length) (Ls := ptsOf v) (fun j => let ⟨k', h, _⟩ := hn j; ⟨_, k', h, List.length_map _, opens_ptsOf hc.1 j⟩) ?_
    rw [polysOf_ptsOf hp hc.1]
    refine ih _ (fun V v' k' e => ns (.listed (v.map (·.1)) :: V) v' k' (by simpa [Plan.run_cons, Plan.after] using e)) hc.2 _ pend m
      (hb.next (by simp)) fun j τ hτ => ?_
    obtain ⟨k', hk, h⟩ := ht j τ hτ
    show Twin _ _ _ ((Pl j τ).run (D.V ++ [.listed (v.map (·.1))])) D.gs.length _ _
    rw [Plan.run_append, hk]
    simpa using h _
  | «show» v k ih =>
    intro hc D pend m hb ht
    have hn (j) := ht j _ (hag D j hb.1)
    simp only [Plan.map, Twin, ← hat, List.length_map] at hn
    obtain ⟨-, hc⟩ := hc
    generalize ho : (v.map fun y => toLanes p.κ y.value) = o at hc
    have hlen : o.length = v.length := by rw [← ho, List.length_map]
    refine .shown (o := o) (fun j => let ⟨k', h, _⟩ := hn j; ⟨_, k', h, by simpa using hlen⟩)
      (ih _ (fun V v' k' e => ns (.shown o :: V) v' k' (by simpa [Plan.run_cons, Plan.after, hlen] using e)) hc _ pend (m - v.length)
        (hb.next (by simp)) fun j τ hτ => ?_)
    obtain ⟨k', hk, -, h⟩ := ht j τ hτ
    show Twin _ _ _ ((Pl j τ).run (D.V ++ [.shown o])) D.gs.length _ _
    rw [Plan.run_append, hk]
    simpa [hlen] using h o (by simpa using hlen)

variable (E : Rho → Mat) (w : Own p L) (ω : Table p L)
/-- The node of helper `j` in the batch `rid`. -/
def nodeOf (rid : Rid p) (pk : Rho × Vec 6 Fq) (j : Fin p.M) (D : Desk p p.κ) : Plan p.κ Fq (Fin rid.task.val → Circuit.Out p.κ Fq) :=
  ((signCrew rid pk).proc w D j).signAt E (w.tab ω (.inl j)) D.V
attribute [local irreducible] Engine.Witness.Flow Twin batch Circuit.groups in
theorem trace_sign (hp : p.Ok) {coin} (hO : ∀ V t, Off (coin V t)) {rid : Rid p} (ht : rid.task.val = 1) (pk : Rho × Vec 6 Fq) :
    Trace (signCrew (L := L) rid pk) (nodeOf E w ω rid pk) coin (fun D => ∃ o, OutsFor p.D₀
      (Circuit.groups LinearMap.id rid.task.val (E pk.1) (w.lanes ω p.κ rid.run (ridDealing rid) 0)).run.2 o ∧
      ∀ j, nodeOf E w ω rid pk j D = .pass fun b => (o b).map (evalAt (helperPt j))) Desk.empty := by
  have hb (j : Fin p.M) : ((signCrew (L := L) rid pk).base j).party = .inl j ∧ ((signCrew (L := L) rid pk).base j).run =
    (signCrew (L := L) rid pk).run := ⟨rfl, rfl⟩
  let τP (k : ℕ) : ℕ → Fq[X] := w.tape ω p.κ rid.run (ridDealing rid) k
  refine trace_of _ hp _ hO (fun j (τ : ℕ → ℕ → Fq) => signOn (pubAt j) rid.task (E pk.1) (τ 0) (τ 1))
    (fun j τ k m => ∀ u < m, (evalAt (helperPt j) ∘ τP k) u = τ k u)
    (fun j D k => (((signCrew rid pk).proc w D j).held (w.tab ω (.inl j)) (ridDealing rid) D.V k).1)
    (w.among ω rid.run (ridDealing rid)) (fun j (o : Fin rid.task.val → Circuit.Out p.κ Fq[X]) b => (o b).map (evalAt (helperPt j))) rfl
    (fun D j => signAt_proc rid pk D j _) (fun D j hD k hk u hu => ?_) (signOn (lanePoly p.κ) rid.task (E pk.1) (τP 0) (τP 1))
    (fun V v k => Shape.batch_not_sealed _ _ _ _ _ _ _)
    (flow_sign hp rid.task ht (E pk.1) (τP 0) (τP 1) (tapePoly_natDegree (g := ⟨p.M, p.h, p.κ⟩) hp.1 _)
      (tapePoly_natDegree (g := ⟨p.M, p.h, p.κ⟩) hp.1 _)) Desk.empty none 0
    ⟨⟨rfl, le_rfl, by simp [Desk.empty]⟩, fun _ => rfl, by simp⟩ fun j τ _ => twin_start rid.task (E pk.1) τP j τ
  exact (proc_tape hb hk (hk.trans_le hD.2.1) (fun i j => congrFun (congrFun (hD.2.2 k hk) (.inl i)) j) (hD.1 ▸ hk) hp.1 j hu).symm
end Refine.GyreHelpedBatch.Play.Witness
