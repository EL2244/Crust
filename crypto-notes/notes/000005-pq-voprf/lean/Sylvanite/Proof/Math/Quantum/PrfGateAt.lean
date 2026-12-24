import Sylvanite.Proof.Math.Quantum.PrfGateDefs
import Sylvanite.Proof.Math.Quantum.PrfServer
import Sylvanite.Proof.Math.Quantum.PrfVal
/-! On fixed functions, the real game with gates is R2. -/
open ENNReal Matrix
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum
variable {W A : Type} [Fintype W] [DecidableEq W] [Fintype A] [DecidableEq A]

/-- `ψ ⊗ |a₀⟩`. -/
def embV (a₀ : A) (ψ : W → ℂ) : W × A → ℂ := fun w => if w.2 = a₀ then ψ w.1 else 0

theorem sum_embV (a₀ : A) (ψ : W → ℂ) : ∑ w, ‖embV a₀ ψ w‖ ^ 2 = ∑ w, ‖ψ w‖ ^ 2 := by
  simp [embV, Fintype.sum_prod_type, apply_ite]

def Ket.emb (a₀ : A) (ψ : Ket W) : Ket (W × A) := ⟨embV a₀ ψ.1, (sum_embV a₀ _).trans ψ.2⟩

theorem onLeft_embV (a₀ : A) (K : Matrix W W ℂ) (ψ : W → ℂ) :
    onLeft (Equiv.refl _) K *ᵥ embV a₀ ψ = embV a₀ (K *ᵥ ψ) := by
  funext w
  by_cases h : w.2 = a₀ <;>
    simp [mulVec, dotProduct, onLeft, embV, Fintype.sum_prod_type, h]

theorem normalize_zero {φ : W → ℂ} (h : ∑ w, ‖φ w‖ ^ 2 = 0) (ψ : Ket W) : normalize φ ψ = ψ :=
  dif_pos h

theorem normalize_val {φ : W → ℂ} (h : ¬ ∑ w, ‖φ w‖ ^ 2 = 0) (ψ : Ket W) :
    (normalize φ ψ).1 = fun w => φ w / (√(∑ w, ‖φ w‖ ^ 2) : ℝ) :=
  congrArg Subtype.val (dif_neg h)

theorem normalize_emb (a₀ : A) (φ : W → ℂ) (ψ : Ket W) :
    normalize (embV a₀ φ) (ψ.emb a₀) = (normalize φ ψ).emb a₀ := by
  by_cases h : ∑ w, ‖φ w‖ ^ 2 = 0
  · rw [normalize_zero h, normalize_zero ((sum_embV a₀ φ).trans h)]
  · refine Subtype.ext ((normalize_val (fun e => h ((sum_embV a₀ φ).symm.trans e)) _).trans ?_)
    show _ = embV a₀ (normalize φ ψ).1
    rw [normalize_val h, sum_embV]
    funext w
    by_cases e : w.2 = a₀ <;> simp [embV, e]

theorem born_onLeft (a₀ : A) (I : Instr W) (ψ : Ket W) :
    (I.onLeft (Equiv.refl (W × A))).born (ψ.emb a₀) = (I.born ψ).map fun o => (o.1, o.2.emb a₀) := by
  rw [Instr.born, Instr.born, PMF.map_comp]
  congr 1
  · funext i
    exact Prod.ext rfl ((congrArg (normalize · _) (onLeft_embV a₀ _ _)).trans (normalize_emb ..))
  · ext i
    simp only [PMF.ofFintype_apply]
    exact congrArg _ ((congrArg (fun φ : W × A → ℂ => ∑ w, ‖φ w‖ ^ 2)
      (onLeft_embV a₀ _ _)).trans (sum_embV ..))

theorem born_perm (e : Equiv.Perm W) (ψ : Ket W) :
    (Instr.perm e).born ψ = PMF.pure ((0 : Fin 1), ψ.perm e) := by
  have h : ∀ i, (Instr.perm e).K i *ᵥ ψ.1 = (ψ.perm e).1 := fun i => by
    funext w
    simp [Instr.perm, mulVec, dotProduct, Ket.perm, ← Equiv.symm_apply_eq]
  have h1 := (ψ.perm e).2
  have n : normalize (ψ.perm e).1 ψ = ψ.perm e :=
    Subtype.ext ((normalize_val (fun h => one_ne_zero (h1.symm.trans h)) _).trans (by simp [h1]))
  exact (map_congr_support (g := fun _ => ((0 : Fin 1), ψ.perm e)) _ fun i _ =>
    Prod.ext (Subsingleton.elim (α := Fin 1) _ _) ((congrArg (normalize · ψ) (h i)).trans n)).trans
    (PMF.map_const _ _)

theorem perm_emb (a₀ : A) {E : Equiv.Perm (W × A)} {e : Equiv.Perm W}
    (h : ∀ w, E (w, a₀) = (e w, a₀)) (ψ : Ket W) : (ψ.emb a₀).perm E = (ψ.perm e).emb a₀ := by
  refine Subtype.ext (funext fun w => ?_)
  obtain ⟨⟨w, a⟩, rfl⟩ := E.surjective w
  simp only [Ket.perm, Ket.emb, embV, Equiv.symm_apply_apply]
  by_cases ha : a = a₀
  · subst ha; simp [h]
  · rw [if_neg ha, if_neg fun e' => ha ?_]
    have := h (e.symm (E (w, a)).1)
    rw [Equiv.apply_symm_apply, ← e'] at this
    exact ((Prod.ext_iff.1 (E.injective this)).2.symm).trans e'

theorem perm_perm (e e' : Equiv.Perm W) (ψ : Ket W) : (ψ.perm e).perm e' = ψ.perm (e.trans e') := rfl

end Sylvanite.Quantum

namespace Sylvanite.Suite.QPrf
open Quantum Params
open Sylvanite.Comp hiding pure
variable {S : Suite} {u : ℕ} {QR : Type} {RR : QR → Type} (K : Keys S u) (G : Syms S u)
  [DecidableEq QR] (Z : Outs S u) (H : ∀ q, R S RR q) (η : Tri S u → S.H.R1)

/-- The table holds check hashes only. -/
def HcOnly (T : Log (Q S QR) (R S RR)) : Prop :=
  ∀ q, T.get q ≠ none → ∃ kid t ct y c, q = .inl (.hc kid t ct y c)

variable {T : Log (Q S QR) (R S RR)} {s : St S u} {r : List (Grp S u × S.P.F)}

theorem HcOnly.overlay (hT : HcOnly T) (F : ∀ q, R S RR q) {q}
    (h : ∀ kid t ct y c, q ≠ .inl (.hc kid t ct y c)) : T.overlay F q = F q := by
  have : T.get q = none := by
    by_contra e
    obtain ⟨_, _, _, _, _, e⟩ := hT q e
    exact h _ _ _ _ _ e
  simp [Log.overlay, this]

/-- The function that the adversary queries in R2. -/
noncomputable abbrev F2 (s : St S u) (T : Log (Q S QR) (R S RR)) : ∀ q, R S RR q :=
  patched K Z (Shown G s) (T.overlay (K.join η H))

open Classical in
theorem F2_h2 (hT : HcOnly T) {kid t x v i} (e : K.idx kid = some i) :
    F2 K G Z H η s T (.inl (.h2 kid t x v)) =
      if Shown G s (i, t) (H (K.htIn (i, t))) (η (i, t, x)) v then Z (i, t, x)
      else H (.inl (.h2 kid t x v)) := by
  obtain rfl := K.kid_idx e
  simp only [F2, patched, e]
  rw [hT.overlay _ (by simp), hT.overlay _ (by simp), hT.overlay _ (by simp)]
  simp only [Keys.join, e, Option.elim, Keys.htIn]
  rfl

theorem tri_h2 {c : Q S QR} {p v} (h : K.tri c = some (p, some v)) :
    ∃ kid, c = .inl (.h2 kid p.2.1 p.2.2 v) ∧ K.idx kid = some p.1 := by
  rcases c with (_ | _ | _ | _ | _ | ⟨kid, t, x, v⟩) | _ <;> simp [Keys.tri] at h
  obtain ⟨i, e, rfl, rfl⟩ := h
  exact ⟨kid, rfl, e⟩

open Classical in
theorem F2_cor (hT : HcOnly T) {c p v} (h : K.tri c = some (p, some v)) (hc : p.1 ∈ s.cor) :
    F2 K G Z H η s T c = K.over (fun _ _ => if Correct G p.1 (H (K.htIn (p.1, p.2.1))) (η p) v
      then some (Z p) else none) H c := by
  obtain ⟨kid, rfl, e⟩ := tri_h2 K h
  rw [F2_h2 K G Z H η hT e]
  simp only [Keys.over, e, Shown, hc, if_true, Option.bind_some]
  split_ifs <;> rfl

theorem F2_unc (X : Points (R1 S u) (Grp S u) S.P.F) (hX : X.grp = fun p => (p.1, p.2.1))
    (hP : X.pt = fun _ => S.H.toX) (hT : HcOnly T) (hI : RevInv s r) {c p v}
    (h : K.tri c = some (p, some v)) (hc : p.1 ∉ s.cor) {b : Tri S u → Option S.P.F}
    (hb : b p = X.shown r p (η p)) :
    F2 K G Z H η s T c = K.over (gated s (some ∘ Z) b) H c := by
  obtain ⟨kid, rfl, e⟩ := tri_h2 K h
  rw [F2_h2 K G Z H η hT e]
  simp only [Keys.over, e, Shown, hc, if_false, Option.bind_some, gated, hb, Points.shown, hX, hP]
  by_cases h1 : S.H.toX (η p) ≠ 0 ∧ v ≠ 0 ∧ s.rev.lookup ((p.1, p.2.1), S.H.toX (η p)) = some v
  · rw [if_pos h1, if_pos ⟨_, if_pos (hI _ _ hc (by rw [h1.2.2]; rfl)), h1⟩]; rfl
  · rw [if_neg h1, if_neg]; · rfl
    rintro ⟨a, ha, h2⟩
    split_ifs at ha
    cases ha; exact h1 h2

theorem F2_rest (hT : HcOnly T) {c} (h : ∀ p v, K.tri c ≠ some (p, some v)) :
    F2 K G Z H η s T c = K.join η (T.overlay H) c := by
  rcases c with (_ | _ | ⟨kid, t, x⟩ | _ | _ | ⟨kid, t, x, v⟩) | _ <;> try rfl
  · simp only [F2, patched]
    rw [hT.overlay _ (by simp)]
    simp only [Keys.join]
    rw [hT.overlay _ (by simp)]
  · cases e : K.idx kid with
    | none => simp only [F2, patched, e]; rfl
    | some i => exact absurd (by simp [Keys.tri, e]) (h (i, t, x) v)

variable {M : Reg (Q S QR)}

theorem on_pos (q : Query (R S RR) M) {p H w} (h : p (q.at' w)) : q.onPart p H w = q.σ H w := if_pos h
theorem on_neg (q : Query (R S RR) M) {p H w} (h : ¬ p (q.at' w)) : q.onPart p H w = w := if_neg h

theorem gate_perm (X : Points (R1 S u) (Grp S u) S.P.F) (hX : X.grp = fun p => (p.1, p.2.1))
    (hP : X.pt = fun _ => S.H.toX) (hT : HcOnly T) (hI : RevInv s r) (q : Query (R S RR) M) (w) :
    load K q H (σGate K q s (some ∘ Z) H (fun c => X.shown r c (η c))
      (σRest K G q s.cor (T.overlay H) η (σHit K G q s.cor (some ∘ Z) H η
        (load K q H (w, rt₀ S))))) = (q.σ (F2 K G Z H η s T) w, rt₀ S) := by
  set a := ((q.at' w).bind K.tri).elim (rt₀ S) fun p => H (K.htIn (p.1.1, p.1.2.1)) with ha
  have l1 : load K q H (w, rt₀ S) = (w, a) := Prod.ext rfl (Equiv.swap_apply_left _ _)
  have l2 : ∀ F, load K q H (q.σ F w, a) = (q.σ F w, rt₀ S) := fun F =>
    Prod.ext rfl (by simp only [load, Equiv.prodCongrRight_apply, q.keeps, ← ha,
      Equiv.swap_apply_right])
  rw [l1, ← l2]
  refine congrArg _ (Prod.ext ?_ rfl)
  simp only [σGate, σRest, σHit, perA, Equiv.prodCongrLeft_apply]
  by_cases hh : GateHit K G s.cor η a (q.at' w)
  · have hu : ¬ Unc K s.cor (q.at' w) := fun ⟨_, _, e, h⟩ => by
      obtain ⟨_, _, e', h', -⟩ := hh
      cases e.symm.trans e'; exact h h'
    rw [on_pos q hh, on_neg q (p := fun c => ¬ GateHit K G s.cor η a c ∧ ¬ Unc K s.cor c)
      (by simp [q.keeps, hh]), on_neg q (by rwa [q.keeps])]
    refine q.reads _ _ _ fun c e => ?_
    obtain ⟨p, v, e', hc, hv⟩ := hh
    rw [ha, e'] at hv
    rw [e] at e'
    rw [F2_cor K G Z H η hT e' hc]
    erw [if_pos hv]
    obtain ⟨kid, rfl, e''⟩ := tri_h2 K e'
    simp [Keys.over, e'']
  rw [on_neg q hh]
  by_cases hu : Unc K s.cor (q.at' w)
  · rw [on_neg q (p := fun c => ¬ GateHit K G s.cor η a c ∧ ¬ Unc K s.cor c) (by simp [hu]), on_pos q hu]
    refine q.reads _ _ _ fun c e => ?_
    obtain ⟨p, v, e', hc⟩ := hu
    rw [e] at e'
    exact (F2_unc K G Z H η X hX hP hT hI e' hc rfl).symm
  rw [on_pos q (p := fun c => ¬ GateHit K G s.cor η a c ∧ ¬ Unc K s.cor c) ⟨hh, hu⟩,
    on_neg q (by rwa [q.keeps])]
  refine q.reads _ _ _ fun c e => ?_
  by_cases h2 : ∃ p v, K.tri c = some (p, some v)
  · obtain ⟨p, v, e'⟩ := h2
    have eb : (q.at' w).bind K.tri = some (p, some v) := by rw [e]; exact e'
    have hc : p.1 ∈ s.cor := by_contra fun h => hu ⟨p, v, eb, h⟩
    rw [F2_cor K G Z H η hT e' hc, if_neg fun h => hh ⟨p, v, eb, hc, by rw [ha, eb]; exact h⟩]
    obtain ⟨kid, rfl, e''⟩ := tri_h2 K e'
    simp only [Keys.over, Keys.join, e'', Option.bind_some, Option.getD_none]
    exact hT.overlay _ (by simp)
  · exact (F2_rest K G Z H η hT fun p v h => h2 ⟨p, v, h⟩).symm

variable [∀ q, Fintype (RR q)] [∀ q, Nonempty (RR q)] (X : Points (R1 S u) (Grp S u) S.P.F)

/-- The revealed points, the register and the input hash. -/
abbrev GS (S : Suite) (u : ℕ) {QR : Type} (M : Reg (Q S QR)) :=
  List (Grp S u × S.P.F) × Ket (reg1 u M).W × (Tri S u → S.H.R1)

/-- The calls of the real game with gates, on a fixed function. -/
noncomputable def gAt := compose (X.real (M := reg1 u M)) (stepAt id tabP)

variable {ψ : Ket (reg1 u M).W}

theorem gAt_act (I) : gAt X (.inl (.inl (.act I))) (r, ψ, η) =
    (I.born ψ).map fun o => (o.1, r, o.2, η) := by
  simp [gAt, compose, Points.real, Points.op, stepAt, opAt, PMF.map_comp, Function.comp_def]
theorem gAt_query (q) : gAt X (.inl (.inl (.query q))) (r, ψ, η) =
    PMF.pure ((), r, ψ.perm (q.σ η), η) := by
  simp [gAt, compose, Points.real, Points.op, stepAt, opAt, PMF.pure_map]
theorem gAt_ask (p) : gAt X (.inl (.inr p)) (r, ψ, η) = PMF.pure (η p, r, ψ, η) := by
  simp [gAt, compose, Points.real, Points.op, stepAt, tabP, PMF.pure_map]
theorem gAt_test (p) : gAt X (.inr (.test p)) (r, ψ, η) =
    PMF.pure (X.shown r p (η p), r, ψ, η) := by
  simp [gAt, compose, Points.real, Points.op, stepAt, tabP, PMF.pure_map]
theorem gAt_reveal (g a) : gAt X (.inr (.reveal g a)) (r, ψ, η) =
    PMF.pure ((), (g, a) :: r, ψ, η) := by
  simp [gAt, compose, Points.real, PMF.pure_map]
theorem gAt_gate (q) : gAt X (.inr (.query q)) (r, ψ, η) =
    PMF.pure ((), r, ψ.perm (q.σ fun c => X.shown r c (η c)), η) := by
  simp [gAt, compose, Points.real, Points.op, stepAt, opAt, PMF.pure_map, Query.via]

theorem map_of_pure {α β : Type} {p : PMF α} {a} (h : p = PMF.pure a) (f : α → β) :
    p.map f = PMF.pure (f a) := h ▸ PMF.pure_map f a

theorem run_gperm (e) : (gperm (M := M) e).run (gAt X) (r, ψ, η) =
    PMF.pure ((), r, ψ.perm e, η) := by
  simp only [gperm, gcall, run_map, run_ask]
  exact map_of_pure ((gAt_act η X _).trans (map_of_pure (born_perm _ _) _)) _

variable (hX : X.grp = fun p => (p.1, p.2.1)) (hP : X.pt = fun _ => S.H.toX)
include hX hP

theorem run_gquery (hT : HcOnly T) (hI : RevInv s r) (q : Query (R S RR) M) (φ : Ket M.W) :
    (gquery K G Z H s T q).run (gAt X) (r, φ.emb (rt₀ S), η) =
      PMF.pure ((), r, (φ.perm (q.σ (F2 K G Z H η s T))).emb (rt₀ S), η) := by
  simp only [gquery, gcall, run_bind, run_ask]
  erw [run_gperm, PMF.pure_bind, gAt_query, PMF.pure_bind, gAt_query, PMF.pure_bind, gAt_gate,
    PMF.pure_bind, run_gperm, perm_perm, perm_perm, perm_perm, perm_perm]
  exact congrArg (fun x => PMF.pure ((), r, x, η))
    (perm_emb _ (fun w => gate_perm K G Z H η X hX hP hT hI q w) φ)

theorem run_ghash (hT : HcOnly T) (hI : RevInv s r) (q : Q S QR) :
    (ghash (M := M) K G Z H s T q).run (gAt X) (r, ψ, η) =
      PMF.pure (F2 K G Z H η s T q, r, ψ, η) := by
  unfold ghash
  split
  · rename_i e
    rw [F2_rest K G Z H η hT (by simp [e])]
    rcases q with (_ | _ | ⟨kid, t, x⟩ | _ | _ | _) | _ <;> try rfl
    have : K.idx kid = none := by simpa [Keys.tri] using e
    simp only [Keys.join, this]; rfl
  · rename_i p e
    rw [F2_rest K G Z H η hT (by simp [e])]
    simp only [gcall, run_map, run_ask]
    refine (map_of_pure (gAt_ask η X p) _).trans ?_
    rcases q with (_ | _ | ⟨kid, t, x⟩ | _ | _ | _) | _ <;> simp [Keys.tri] at e
    obtain ⟨i, e, rfl⟩ := e
    simp only [Keys.join, e]; rfl
  · rename_i p v e
    split
    · rename_i hc
      rw [F2_cor K G Z H η hT e hc]
      simp only [gcall, run_map, run_ask]
      exact map_of_pure (gAt_ask η X p) _
    · rename_i hc
      rw [F2_unc K G Z H η X hX hP hT hI e hc (b := fun _ => X.shown r p (η p)) rfl]
      simp only [gcall, run_map, run_ask]
      exact map_of_pure (gAt_test η X p) _

omit hX hP

/-- The table of R2 that the side state stands for. -/
def SideRel (ψ : Ket (reg1 u M).W) (a : Side S u RR × GS S u M) (b : Tab S u RR) : Prop :=
  HcOnly a.1.1 ∧ b = (a.1.1.overlay (K.join η H), a.1.2) ∧ a.2.2 = (ψ, η)

theorem world_reveal (g a) (T : Side S u RR) :
    compose (gworld K G Z H) (gAt X) (.reveal g a) (T, r, ψ, η) =
      PMF.pure ((), T, (g, a) :: r, ψ, η) := by
  simp only [compose, gworld, gcall, run_map, run_ask]
  exact map_of_pure (map_of_pure (gAt_reveal η X g a) _) _

theorem unveil_rel {V} (hT : HcOnly T) (x c) :
    HcOnly (Side.unveil K (T, V) x c).1 ∧ world K G Z true (.unveil x c) (T.overlay (K.join η H), V) =
      PMF.pure ((), (Side.unveil K (T, V) x c).1.overlay (K.join η H), (Side.unveil K (T, V) x c).2) := by
  unfold Side.unveil world
  dsimp only
  cases V.lookup x with
  | none => exact ⟨hT, rfl⟩
  | some d =>
    refine ⟨fun q hq => ?_, ?_⟩
    · by_cases e : q = hcIn K x c
      · exact ⟨_, _, _, _, _, e⟩
      · exact hT q fun h => hq ((Log.get_cons_ne e _ _).trans h)
    · refine congrArg (fun F => PMF.pure ((), F, _)) ?_
      refine Eq.trans ?_ (overlay_cons' (hcIn K x c) d T (K.join η H)).symm
      congr
      exact Subsingleton.elim _ _

theorem world_step (q : IQ S u) (a b) (h : SideRel K H η ψ a b) :
    Lift (fun o o' => o.1 = o'.1 ∧ SideRel K H η ψ o.2 o'.2) 0
      (compose (gworld K G Z H) (gAt X) q a) (world K G Z true q b) := by
  obtain ⟨⟨T, V⟩, r, _, _⟩ := a
  obtain ⟨hT, rfl, ⟨⟩⟩ := h
  cases q
  case reveal g a => rw [world_reveal]; exact .pure ⟨rfl, hT, rfl, rfl⟩
  case unveil x c =>
    obtain ⟨h1, h2⟩ := unveil_rel K G Z H η (V := V) hT x c
    rw [h2]
    simp only [compose, gworld, pure_def, run_pure, PMF.pure_map]
    exact .pure ⟨trivial, h1, rfl, rfl⟩
  all_goals simp only [compose, gworld, world, run_map, pure_def, run_pure, PMF.pure_map, run_coin,
    PMF.map_comp, if_true]
  case ht g => exact .pure ⟨(hT.overlay (K.join η H) (q := K.htIn g)
    (by simp [Keys.htIn])).symm, hT, rfl, rfl⟩
  case hc st x c => exact .pure ⟨rfl, hT, rfl, rfl⟩
  case hide st x => exact .of_map _ _ _ fun d _ => ⟨rfl, hT, rfl, rfl⟩
  all_goals exact .pure ⟨rfl, hT, rfl, rfl⟩

theorem world_upd (q : IQ S u) (a : Side S u RR × GS S u M) :
    ∀ o ∈ (compose (gworld K G Z H) (gAt X) q a).support, o.2.2.1 = q.upd a.2.1 := by
  obtain ⟨⟨T, V⟩, r, ψ, η⟩ := a
  intro o ho
  cases q
  case reveal g a => rw [world_reveal, PMF.mem_support_pure_iff] at ho; subst ho; rfl
  all_goals simp only [compose, gworld, run_map, pure_def, run_pure, PMF.pure_map, run_coin,
    PMF.map_comp, PMF.mem_support_pure_iff, PMF.mem_support_map_iff] at ho
  case hide => obtain ⟨_, _, rfl⟩ := ho; rfl
  all_goals subst ho; rfl

include hX hP in
/-- **The real game with gates is R2.** -/
theorem gate_lawAt {α : Type} (B : Adv S u RR M α) :
    lawAt (Prod.fst <$> (gateProg K G Z H B).sim X.real []) η =
      gameAt K G Z true B (K.join η H) := by
  rw [lawAt, run_map, run_sim, gateProg, run_map, run_sim, gameAt]
  simp only [PMF.map_comp]
  refine run_fst_eq (h := compose (gstep K G Z H) (gAt X))
    (fun a b => a.1.1 = b.2.1 ∧ RevInv a.1.1 a.2.1 ∧
      SideRel K H η (b.1.emb (rt₀ S)) (a.1.2, a.2) b.2.2) ?_ B
    ⟨rfl, fun _ _ _ h => by simp at h, fun _ h => absurd rfl h, rfl, rfl⟩
  rintro x ⟨⟨s, T, V⟩, r, y⟩ ⟨φ, s', Tb⟩ ⟨h1, hI, hT, h2, h3⟩
  dsimp only at h1 hI hT h2 h3
  subst h1 h2 h3
  rcases x with (I | q) | q | q
  · simp only [compose, gstep, gcall, stepAt, opAt]
    erw [run_map, run_ask, gAt_act, born_onLeft, PMF.map_comp, PMF.map_comp, PMF.map_comp]
    exact .of_map _ _ _ fun o _ => ⟨rfl, rfl, hI, hT, rfl, rfl⟩
  · simp only [compose, gstep, run_map, stepAt, opAt, PMF.pure_map]
    erw [run_gquery K G Z H η X hX hP hT hI, PMF.pure_map, PMF.pure_map]
    exact .pure ⟨trivial, rfl, hI, hT, rfl, rfl⟩
  · simp only [compose, gstep, run_map, stepAt, calls, PMF.pure_map]
    erw [run_ghash K G Z H η X hX hP hT hI, PMF.pure_map, PMF.pure_map]
    exact .pure ⟨rfl, rfl, hI, hT, rfl, rfl⟩
  · simp only [compose, gstep, run_map, run_sim, stepAt, calls, PMF.map_comp]
    refine Lift.map_left (Lift.map_right ((run_lift_zero _ (world_step K G Z H η X) (server K q s)
      (s := ((T, V), r, φ.emb (rt₀ S), η)) ⟨hT, rfl, rfl⟩).mono_support ?_))
    intro o ho o' _ h
    have := Wp.sound (fun a => a.2.1) (world_upd K G Z H X) (wp_server K q hI) o ho
    exact ⟨congrArg Prod.fst h.1, congrArg Prod.snd h.1, this, h.2⟩

end Sylvanite.Suite.QPrf
