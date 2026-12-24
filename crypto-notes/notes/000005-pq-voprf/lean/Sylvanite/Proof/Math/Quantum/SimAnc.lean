import Sylvanite.Proof.Math.Quantum.PrfSim
import Sylvanite.Proof.Math.Quantum.Multi
/-! Game R4 without the ancilla that holds the tag hash during a query. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum
variable {Q T A : Type} {R : T → Type} [DecidableEq T] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  [Fintype A] [DecidableEq A] {M : Reg Q} {a₀ : A} {D : Finset T}

variable (a₀) in
/-- The vector with the ancilla in the state `a w`. -/
noncomputable def withAnc (a : M.W → A) (ψ : Vec (Bas R (M.on D))) : Vec (Bas R (M.anc a₀ D)) :=
  fun b => if b.1.2 = a b.1.1 then ψ (b.1.1, b.2) else 0

variable {a a' : M.W → A} (ψ : Vec (Bas R (M.on D)))

theorem nsq_withAnc : nsq (withAnc a₀ a ψ) = nsq ψ := by
  simp only [nsq, withAnc, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun db _ => ?_
  rw [Finset.sum_eq_single (a w)] <;> simp +contextual

theorem start_withAnc : start R (M.anc a₀ D) = withAnc a₀ (fun _ => a₀) (start R (M.on D)) := by
  funext b; simp only [start, withAnc]; split_ifs <;> rfl

theorem onW_withAnc (K : Matrix M.W M.W ℂ) (c : A) :
    onW (M := M.anc a₀ D) (onLeft (Equiv.refl _) K) (withAnc a₀ (fun _ => c) ψ) =
      withAnc a₀ (fun _ => c) (onW (M := M.on D) K ψ) := by
  funext b
  simp only [onW, withAnc, onLeft, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_prod_type,
    Matrix.of_apply, Equiv.refl_apply]
  split_ifs with h
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_eq_single c] <;> simp +contextual [h]
  · refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun d _ => ?_
    by_cases e : d = c <;> simp [e, h]

theorem swap_withAnc (x : (M.on D).D) : swap (M := M.anc a₀ D) x (withAnc a₀ a ψ) =
    withAnc a₀ a (swap x ψ) := by
  funext b; simp only [swap, withAnc, LinearMap.coe_mk, AddHom.coe_mk]; split_ifs <;> simp

theorem take_withAnc (x : (M.on D).D) (r) : take (M := M.anc a₀ D) x r (withAnc a₀ a ψ) =
    withAnc a₀ a (take x r ψ) := by
  funext b; simp only [take, withAnc, LinearMap.coe_mk, AddHom.coe_mk]; split_ifs <;> rfl

theorem proj_withAnc (p : Db R (M.on D) → Prop) :
    proj (fun b : Bas R (M.anc a₀ D) => p b.2) (withAnc a₀ a ψ) =
      withAnc a₀ a (proj (fun b => p b.2) ψ) := by
  funext b; simp only [proj, withAnc, LinearMap.coe_mk, AddHom.coe_mk]; split_ifs <;> rfl

theorem swapAt_withAnc {L} {q' : Query R (M.anc a₀ D)} {q : Query R (M.on D)}
    (h : ∀ w, q'.at' (w, a w) = q.at' w) :
    swapAt L q' (withAnc a₀ a ψ) = withAnc a₀ a (swapAt L q ψ) := by
  funext ⟨⟨w, c⟩, db⟩
  by_cases e : c = a w
  · subst e
    have : target L q' (w, a w) = target L q w :=
      Option.ext fun x => by rw [target_eq_some, target_eq_some, h]
    simp only [swapAt, LinearMap.coe_mk, AddHom.coe_mk, this]
    cases t : target L q w
    · simp [withAnc, t]
    · simp only [Option.elim_some]; rw [swap_withAnc]; simp [withAnc, t]
  · simp only [swapAt, LinearMap.coe_mk, AddHom.coe_mk]
    cases target L q' (w, c)
    · simp [withAnc, e]
    · simp only [Option.elim_some]; rw [swap_withAnc]; simp [withAnc, e]

theorem ctrl_withAnc {L} {q' : Query R (M.anc a₀ D)} {q : Query R (M.on D)}
    (h : ∀ G w, q'.σ G (w, a w) = (q.σ G w, a' (q.σ G w))) :
    ctrl L q' (withAnc a₀ a ψ) = withAnc a₀ a' (ctrl L q ψ) := by
  funext ⟨⟨v, c⟩, db⟩
  simp only [ctrl, LinearMap.funLeft_apply, withAnc]
  generalize hG : (view (M := M.on D) L db).total = G
  have hG' : (view (M := M.anc a₀ D) L db).total = G := hG
  rw [hG']
  by_cases e : c = a' v
  · have : (q'.σ G).symm (v, c) = ((q.σ G).symm v, a ((q.σ G).symm v)) := by
      rw [Equiv.symm_apply_eq, h, Equiv.apply_symm_apply, e]
    rw [this, if_pos rfl, if_pos e]
  · rw [if_neg e, if_neg]
    intro e'
    have := h G ((q'.σ G).symm (v, c)).1
    rw [← e', Prod.mk.eta, Equiv.apply_symm_apply, Prod.mk.injEq] at this
    exact e (this.1 ▸ this.2)

theorem cquery_withAnc {L} {q' : Query R (M.anc a₀ D)} {q : Query R (M.on D)}
    (h : ∀ w, q'.at' (w, a w) = q.at' w) (h' : ∀ G w, q'.σ G (w, a w) = (q.σ G w, a (q.σ G w))) :
    cquery L q' (withAnc a₀ a ψ) = withAnc a₀ a (cquery L q ψ) := by
  simp only [cquery, LinearMap.comp_apply, swapAt_withAnc _ h, ctrl_withAnc _ h']

theorem cread_withAnc (x L) (F) : wp (cread (M := M.anc a₀ D) x L) F (withAnc a₀ a ψ) =
    wp (cread (M := M.on D) x L) (fun o φ => F o (withAnc a₀ a φ)) ψ := by
  unfold cread
  cases L.get x with
  | some r => rfl
  | none =>
    by_cases h : x ∈ D
    · rw [dif_pos (show x ∈ (M.anc a₀ D).D from h), dif_pos (show x ∈ (M.on D).D from h)]
      simp only [wp_map, wp_measure, LinearMap.comp_apply]
      exact Finset.sum_congr rfl fun r _ => by
        erw [swap_withAnc ψ ⟨x, h⟩, take_withAnc _ ⟨x, h⟩]
    · rw [dif_neg (show x ∉ (M.anc a₀ D).D from h), dif_neg (show x ∉ (M.on D).D from h)]
      simp only [wp_map, wp_coin]

theorem cmeas_withAnc {β} (g : Part R → β) (L) (F) :
    wp (cmeas (M := M.anc a₀ D) g L) F (withAnc a₀ a ψ) =
      wp (cmeas (M := M.on D) g L) (fun o φ => F o (withAnc a₀ a φ)) ψ := by
  simp only [cmeas, wp_map, wp_measure]
  exact Finset.sum_congr rfl fun i _ => congrArg (F _)
    (proj_withAnc ψ fun db => g (view L db) = i.1)

theorem cquery_none {N : Reg T} (L) {q : Query R N} (h : ∀ w, q.at' w = none) (φ) :
    cquery L q φ = ctrl L q φ := by
  have : ∀ φ, swapAt L q φ = φ := fun φ => funext fun b => by
    have : target L q b.1 = none := Option.eq_none_iff_forall_ne_some.2 fun y hy => by
      simpa [h] using (target_eq_some.1 hy).1
    simp only [swapAt, LinearMap.coe_mk, AddHom.coe_mk, this, Option.elim_none]
  simp only [cquery, LinearMap.comp_apply, this]
end Sylvanite.Quantum

namespace Sylvanite.Suite.QPrf
open Quantum Params
open Sylvanite.Comp hiding pure
variable {S : Suite} {u : ℕ} {QR : Type} {RR : QR → Type} (K : Keys S u) (G : Syms S u)
  {M : Reg (Q S QR)} [DecidableEq QR] [∀ q, Nonempty (RR q)]
  (X : Points (R1 S u) (Grp S u) S.P.F) (Z : Outs S u) (H : ∀ q, R S RR q) {α : Type}

variable (u) in
abbrev reg0 (M : Reg (Q S QR)) : Reg (Tri S u) := M.on Finset.univ

/-- The tag hash that an input needs. -/
noncomputable def tagAt (c : Option (Q S QR)) : S.H.RT :=
  (c.bind K.tri).elim (rt₀ S) fun p => H (K.htIn (p.1.1, p.1.2.1))

variable (S u RR) in
/-- The server's state, the side tables, the open inputs, and the table of the input hash. -/
abbrev GateSt := (St S u × Side S u RR) × List (Tri S u × S.P.F) × Log (Tri S u) (R1 S u)

noncomputable def lookIn (op : List (Tri S u × S.P.F)) (p : Tri S u) : Option S.P.F :=
  @List.lookup _ _ instBEqOfDecidableEq p op

variable (q : Query (R S RR) M) (cor : List (Fin u))

noncomputable def hit0 : Query (R1 S u) (reg0 u M) where
  at' w := ((q.at' w).bind K.tri).map (·.1)
  σ η := q.onPart (fun c => GateHit K G cor η (tagAt K H c) c) (K.over (fun p _ => some (Z p)) H)
  dom _ _ _ := Finset.mem_univ _
  reads _ _ w h := on_congr q w (hit_congr K G h) fun _ _ _ => rfl
  keeps _ w := by rw [on_keeps]

noncomputable def rest0 (T : Log (Q S QR) (R S RR)) : Query (R1 S u) (reg0 u M) where
  at' w := ((q.at' w).bind K.tri).map (·.1)
  σ η := q.onPart (fun c => ¬ GateHit K G cor η (tagAt K H c) c ∧ ¬ Unc K cor c)
    (K.join η (T.overlay H))
  dom _ _ _ := Finset.mem_univ _
  reads η η' w h := congrArg Prod.fst
    ((reads_rest K G q cor (T.overlay H)).reads η η' (w, tagAt K H (q.at' w)) h)
  keeps _ w := by rw [on_keeps]

noncomputable def gate0 (s : St S u) (op : List (Tri S u × S.P.F)) : Query (R1 S u) (reg0 u M) where
  at' _ := none
  σ _ := q.onPart (Unc K s.cor) (K.over (gated s (some ∘ Z) (lookIn op)) H)
  dom _ _ h := by cases h
  reads _ _ _ _ := rfl
  keeps _ _ := rfl

open Classical in
noncomputable def kHash (s : GateSt S u RR) (c : Q S QR) :
    KProg (Bas (R1 S u) (reg0 u M)) (R S RR c × Log (Tri S u) (R1 S u)) :=
  match K.tri c with
  | none => pure (s.1.2.1.overlay H c, s.2.2)
  | some (p, none) => (fun o => (K.join (fun _ => o.1) H c, o.2)) <$> cread p s.2.2
  | some (p, some v) => (fun o => (if p.1 ∈ s.1.1.cor then K.over (fun _ _ =>
      if Correct G p.1 (H (K.htIn (p.1, p.2.1))) o.1 v then some (Z p) else none) H c
      else K.over (gated s.1.1 (some ∘ Z) fun _ => lookIn s.2.1 p) H c, o.2)) <$> cread p s.2.2

noncomputable def kWorld (L : Log (Tri S u) (R1 S u)) : ∀ c : IQ S u,
    Side S u RR × List (Tri S u × S.P.F) →
    KProg (Bas (R1 S u) (reg0 u M)) (IR S u c × Side S u RR × List (Tri S u × S.P.F))
  | .ht g, s => pure (H (K.htIn g), s)
  | .sym i q, s => pure (G i q, s)
  | .reveal g a, s => (fun o => ((), s.1, o.toList.map (·, a) ++ s.2)) <$> cmeas (X.find g a) L
  | .out p, s => pure (Z p, s)
  | .hc _ x c, s => pure (s.1.1.overlay H (hcIn K x c), s)
  | .hide _ x, s => (fun d => (d, (s.1.1, (x, d) :: s.1.2), s.2)) <$>
      coin (PMF.uniformOfFintype S.H.Dig)
  | .unveil x c, s => pure ((), s.1.unveil K x c, s.2)

/-- The calls of game R4 as Kraus programs. -/
noncomputable def kGate : ∀ x : Op (R S RR) M ⊕ (Q S QR ⊕ PQ S u), GateSt S u RR →
    KProg (Bas (R1 S u) (reg0 u M)) (SumR OpR (SumR (R S RR) (PR S u)) x × GateSt S u RR)
  | .inl (.act I), s => .query ⟨I.n, fun j => onW (M := reg0 u M) (I.K j)⟩ fun j => .pure (j, s)
  | .inl (.query q), s => (·, s) <$> apply (cquery s.2.2 (gate0 K Z H q s.1.1 s.2.1) ∘ₗ
      cquery s.2.2 (rest0 K G H q s.1.1.cor s.1.2.1) ∘ₗ cquery s.2.2 (hit0 K G Z H q s.1.1.cor))
  | .inr (.inl c), s => (fun o => (o.1, s.1, s.2.1, o.2)) <$> kHash K G Z H s c
  | .inr (.inr y), s => (fun o => (o.1.1, (o.1.2, o.2.1), o.2.2, s.2.2)) <$>
      (server K y s.1.1).sim (kWorld K G X Z H s.2.2) (s.1.2, s.2.1)

noncomputable abbrev anc0 (ψ : Vec (Bas (R1 S u) (reg0 u M))) : V u M := withAnc (rt₀ S) (fun _ => rt₀ S) ψ

theorem wi_gquery (s T op L F ψ) : wi X (gquery K G Z H s T q) op L F (anc0 ψ) =
    F () op L (anc0 (cquery L (gate0 K Z H q s op) (cquery L (rest0 K G H q s.cor T)
      (cquery L (hit0 K G Z H q s.cor) ψ)))) := by
  let id₀ : Query (R1 S u) (reg0 u M) := ⟨fun _ => none, fun _ => 1, by simp, by simp, by simp⟩
  let a : M.W → S.H.RT := fun w => tagAt K H (q.at' w)
  simp only [gquery, wi_bind]
  erw [wi_perm, wi_query, wi_query, wi_gate, wi_perm]
  have k : ∀ p H' w, a w = a (q.onPart p H' w) := fun _ _ w =>
    congrArg (tagAt K H) (on_keeps q _ _ w).symm
  have h₁ : ctrl L (blank (load K q H)) (anc0 ψ) = withAnc (rt₀ S) a ψ :=
    ctrl_withAnc (q := id₀) (a' := a) _ fun _ w => Prod.ext rfl (Equiv.swap_apply_left ..)
  have h₂ : ∀ φ, cquery L (reads_hit K G q s.cor (some ∘ Z) H).query (withAnc (rt₀ S) a φ) =
      withAnc (rt₀ S) a (cquery L (hit0 K G Z H q s.cor) φ) := fun φ =>
    cquery_withAnc _ (fun _ => rfl) fun η w => Prod.ext rfl (k ..)
  have h₃ : ∀ φ, cquery L (reads_rest K G q s.cor (T.overlay H)).query (withAnc (rt₀ S) a φ) =
      withAnc (rt₀ S) a (cquery L (rest0 K G H q s.cor T) φ) := fun φ =>
    cquery_withAnc _ (fun _ => rfl) fun η w => Prod.ext rfl
      (k (fun c => ¬ GateHit K G s.cor η (tagAt K H c) c ∧ ¬ Unc K s.cor c) (K.join η (T.overlay H)) w)
  have h₄ : ∀ φ, ctrl L (blank (σGate K q s (some ∘ Z) H (lookIn op))) (withAnc (rt₀ S) a φ) =
      withAnc (rt₀ S) a (cquery L (gate0 K Z H q s op) φ) := fun φ => by
    rw [cquery_none L (q := gate0 K Z H q s op) fun _ => rfl]
    exact ctrl_withAnc _ fun η w => Prod.ext rfl (k ..)
  have h₅ : ∀ φ, ctrl L (blank (load K q H)) (withAnc (rt₀ S) a φ) = anc0 φ := fun φ =>
    ctrl_withAnc (q := id₀) (a := a) (a' := fun _ => rt₀ S) _ fun _ w =>
      Prod.ext rfl (Equiv.swap_apply_right ..)
  rw [h₁, h₂, h₃]
  exact congrArg _ ((congrArg _ (h₄ _)).trans (h₅ _))

theorem wi_ghash (s : GateSt S u RR) (c F ψ) :
    wi X (ghash (M := M) K G Z H s.1.1 s.1.2.1 c) s.2.1 s.2.2 F (anc0 ψ) =
      wp (kHash K G Z H s c) (fun o φ => F o.1 s.2.1 o.2 (anc0 φ)) ψ := by
  unfold ghash kHash
  rcases K.tri c with _ | ⟨p, _ | v⟩
  · rfl
  · simp only [wi_map, wp_map]; exact (wi_ask ..).trans (cread_withAnc ..)
  · dsimp only
    split_ifs
    · simp only [wi_map, wp_map]; exact (wi_ask ..).trans (cread_withAnc ..)
    · simp only [wi_map, wp_map]; exact (wi_test ..).trans (cread_withAnc ..)

theorem wi_server {β} (c : IM S u β) (T op L F ψ) :
    wi X (c.sim (gworld (M := M) K G Z H) T) op L F (anc0 ψ) =
      wp (c.sim (kWorld K G X Z H L) (T, op)) (fun o φ => F (o.1, o.2.1) o.2.2 L (anc0 φ)) ψ := by
  induction c generalizing T op ψ with
  | pure a => rfl
  | sample p k ih => exact ex_congr _ fun b _ => ih b ..
  | query x k ih =>
    erw [sim_query, wi_bind, wp_sim_query]
    cases x with
    | reveal g a =>
      simp only [gworld, kWorld, wi_map, wp_map]
      refine (wi_reveal X g a ..).trans ((cmeas_withAnc ψ _ L _).trans ?_)
      exact congrArg (wp _ · ψ) (funext₂ fun o φ => ih () T _ φ)
    | hide s x => exact ex_congr _ fun b _ => ih b _ op ψ
    | _ => exact ih _ _ op ψ

theorem wi_gstep (x) (s : GateSt S u RR) (F ψ) :
    wi X (gstep (M := M) K G Z H x s.1) s.2.1 s.2.2 F (anc0 ψ) =
      wp (kGate K G X Z H x s) (fun o φ => F (o.1, o.2.1) o.2.2.1 o.2.2.2 (anc0 φ)) ψ := by
  rcases x with (I | q) | c | y
  · simp only [gstep, kGate, wi_map]
    change ∑ j, F (j, s.1) s.2.1 s.2.2 (onW (M := reg1 u M) (onLeft _ (I.K j)) (anc0 ψ)) = ∑ j, _
    exact Finset.sum_congr rfl fun j _ => congrArg _ (onW_withAnc (M := M) ψ (I.K j) _)
  · simp only [gstep, kGate, wi_map, wi_gquery, wp_map, wp_apply]; rfl
  · simp only [gstep, kGate, wi_map, wp_map]; exact wi_ghash ..
  · simp only [gstep, kGate, wi_map, wp_map]; exact wi_server ..

theorem wi_gate_run (B : Adv S u RR M α) (s : GateSt S u RR) (F ψ) :
    wi X (B.sim (gstep K G Z H) s.1) s.2.1 s.2.2 F (anc0 ψ) =
      wp (B.sim (kGate K G X Z H) s) (fun o φ => F (o.1, o.2.1) o.2.2.1 o.2.2.2 (anc0 φ)) ψ := by
  induction B generalizing s ψ with
  | pure a => rfl
  | sample p k ih => exact ex_congr _ fun b _ => ih b ..
  | query x k ih =>
    erw [sim_query, wi_bind, wp_sim_query, wi_gstep]
    exact congrArg (wp _ · ψ) (funext₂ fun o _ => ih o.1 o.2 _)

theorem idealVal_kGate (B : Adv S u RR M α) (g : α → ℝ≥0∞) :
    X.idealVal (gateProg K G Z H B) g =
      wp (B.sim (kGate K G X Z H) (({}, [], []), [], [])) (Quantum.out fun o => g o.1) (start _ _) := by
  have := wi_gate_run K G X Z H B (({}, [], []), [], []) (fun o _ _ => Quantum.out g o.1) (start _ _)
  simp only [Quantum.out, anc0, nsq_withAnc] at this
  refine Eq.trans ?_ this
  rw [← start_withAnc, Points.idealVal, gateProg, sim_map, wp_sim_map]
  rfl

end Sylvanite.Suite.QPrf
