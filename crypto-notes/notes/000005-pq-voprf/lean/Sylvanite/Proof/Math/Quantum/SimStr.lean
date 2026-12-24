import Sylvanite.Proof.Math.Quantum.SimDefs
import Sylvanite.Proof.Math.Quantum.SimAnc
import Sylvanite.Proof.Math.Quantum.SeekMain
import Sylvanite.Proof.Math.Quantum.ThinExt
import Sylvanite.Proof.Math.Quantum.Nest
/-! The three steps of a query, on typed inputs and on strings. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.QPrf.TS
open Quantum Suite Suite.QPrf Seeding Bridge Function
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N) {u : ℕ}
  (E : (C.suite N).cl.Thin) {M : Reg Bytes} {K : Keys (C.suite N) u} {G : Syms (C.suite N) u}
  {Hc : ∀ q, (C.suite N).cl.R q} {H : ∀ q, R₂ C N q} {Hr : ∀ q, T.β.SideR q} {Z : Outs (C.suite N) u}

/-- The typed input that a string belongs to. -/
noncomputable def pointOf (b : Bytes) : Option (QV C N) :=
  (T.β.dec b).bind fun x => ((toV C N).dec x.1).map (·.1)

theorem at_queryF (q : Query (RB Bytes Block) M) (w) :
    (queryF T Hr q).at' w = (q.at' w).bind (pointOf T) := by
  change Option.bind (Option.bind (Option.bind (q.at' w) _) _) _ = _
  cases q.at' w with
  | none => rfl
  | some b =>
    simp only [Option.bind_some, Local.inr, toLocal, pointOf]
    cases T.β.dec b <;> rfl

theorem src_pointOf (b) : (pointOf T b).bind (E.carve (R₂ := R₂ C N)).src = (carve T.β E).src b := by
  simp only [pointOf, carve]
  cases T.β.dec b with
  | none => rfl
  | some x => obtain ⟨(q | q | q) | q, i⟩ := x <;> rfl

theorem tri_pointOf (b) : ((pointOf T b).bind Sum.getRight?).bind K.tri = triOf T K b := by
  simp only [pointOf, triOf, hashOf]
  cases T.β.dec b with
  | none => rfl
  | some x => obtain ⟨(q | q | q) | q, i⟩ := x <;> rfl

theorem tri_src {b t} (h : (carve T.β E).src b = some t) : triOf T K b = none := by
  simp only [triOf, hashOf, carve] at h ⊢
  cases e : T.β.dec b with
  | none => rfl
  | some x => obtain ⟨(q | q | q) | q, i⟩ := x <;> first | rfl | simp [e] at h

theorem typed_strOf (q) : (T.β.split q fun i => strOf T Hc H Hr (T.β.enc ⟨q, i⟩)).1 = zOf Hc H q := by
  have : (fun i => strOf T Hc H Hr (T.β.enc ⟨q, i⟩)) = (T.β.split q).symm (zOf Hc H q, Hr (.inl q)) :=
    funext fun i => by simp only [toLocal, strOf, T.β.dec_enc, Option.elim_some]
  rw [this, Equiv.apply_symm_apply]

theorem tag_pointOf {b p v} (h : triOf T K b = some (p, some v)) :
    tagVal T (strOf T Hc H Hr) b = H (K.htIn (p.1, p.2.1)) := by
  simp only [triOf, tagVal] at h ⊢
  obtain ⟨c, e, h⟩ := Option.bind_eq_some_iff.1 h
  rw [e]
  rcases c with (_ | _ | _ | _ | _ | ⟨kid, t, x, v⟩) | _ <;> try cases h
  · obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.1 h; cases h
  · obtain ⟨i, hi, h⟩ := Option.map_eq_some_iff.1 h
    cases h
    obtain rfl : K.kid i = kid := by simpa using List.find?_some hi
    exact typed_strOf T _

theorem hit_iff (s : Kept (N := N) u) (Ga : E.T → E.D) (η b) :
    HitS T E K G s (joinH Ga η) (outAt (strOf T Hc H Hr) Z) b ↔
      GateHit K G s.st.cor η (tagAt K H ((pointOf T b).bind Sum.getRight?))
        ((pointOf T b).bind Sum.getRight?) := by
  simp only [HitS, GateHit, tagAt, tri_pointOf]
  refine exists₂_congr fun p v => and_congr_right fun (e : triOf T K b = _) => ?_
  erw [tag_pointOf T e, e]; rfl

theorem unc_iff (cor b) : Unc K cor (hashOf T b) ↔ Unc K cor ((pointOf T b).bind Sum.getRight?) := by
  simp only [Unc, tri_pointOf]; rfl

/-- `Φ` changes H1, H2 and the check hash, each value from that value alone. -/
structure Edits (Φ : (∀ c, R₂ C N c) → ∀ c, R₂ C N c) : Prop where
  loc : ∀ F F' c, F c = F' c → Φ F c = Φ F' c
  plain : ∀ F c, Suite.QPrf.plain c → Φ F c = F c

theorem Edits.only {Φ} (h : Edits (C := C) (N := N) Φ) (q) :
    Φ (only q (H (.inl q))) (.inl q) = Φ H (.inl q) := h.loc _ _ _ (update_self ..)

variable {T} (h₁ : Singles T)
include h₁

theorem single_eq {q i} (hq : Suite.QPrf.plain (QR := QR C N) (.inl q) = false) (r t) :
    (fun _ => (T.β.split (.inl (.inl q))).symm (r, t) i) = (T.β.split _).symm (r, t) :=
  have := h₁ q hq; funext fun j => by rw [Subsingleton.elim i j]

theorem redo_strOf {Φ} (h : Edits Φ) (b) :
    redo T Φ b (strOf T Hc H Hr b) = strOf T Hc (Φ H) Hr b := by
  simp only [redo, toLocal, strOf]
  cases T.β.dec b with
  | none => rfl
  | some x =>
    obtain ⟨(q | q | q) | q, i⟩ := x
    · simp only [setIn, valIn, Option.elim_some, zOf]
      cases hq : Suite.QPrf.plain (QR := QR C N) (.inl q)
      · rw [single_eq h₁ hq, Equiv.apply_symm_apply, h.only]
      · rw [h.plain _ _ hq, h.plain _ _ hq, only, update_self, Prod.mk.eta, Equiv.symm_apply_apply]
    · rfl
    · simp only [Option.elim_some, zOf, h.plain _ (.inr (.inl q)) rfl]
    · simp only [Option.elim_some, zOf, h.plain _ (.inr (.inr q)) rfl]

omit h₁
theorem edits_over (z) : Edits (C := C) (N := N) (K.over z) where
  loc _ _ _ := over_congr K
  plain F c h := by rcases c with (_ | _ | _ | _ | _ | _) | _ <;> first | rfl | cases h

theorem edits_join (η) {L : Log (Q₂ C N) (R₂ C N)} (hL : ∀ q, Suite.QPrf.plain q → L.get q = none) :
    Edits (K.join η ∘ L.overlay) where
  loc _ _ _ h := join_congr K (by simp only [Log.overlay, h])
  plain F c h := by
    have : L.overlay F c = F c := by simp only [Log.overlay, hL c h, Option.getD_none]
    rcases c with (_ | _ | _ | _ | _ | _) | _ <;> first | exact this | cases h

variable (T M) in
noncomputable abbrev DA := (E.carve (R₂ := R₂ C N)).dom (regF T M)

variable (T M u) in
theorem splits : Splits (inD T u E M) (DA T E M) Finset.univ where
  l := Finset.inl_mem_disjSum.trans ((dom_F T ((carve T.β E).dom_dom M) _).trans
    (E.carve.dom_dom (regF T M) _).symm)
  r := Finset.inr_mem_disjSum

open Classical in
/-- One step of a query on the nested register is a step on strings. -/
theorem joint_layer (hs : Single T.β E) (hT) (s : Kept (N := N) u) (n) (q : Query (RB Bytes Block) M)
    (La) {qb : Query (R1 (C.suite N) u) (reg0 u (E.reg (R₂ C N) (regF T M)))}
    (p : (Tr C N u → (C.suite N).H.R1) → Option (Q₂ C N) → Prop) (F : _ → ∀ c, R₂ C N c)
    (hat : ∀ w, qb.at' w = if n = 2 then none else
      ((((E.mixedAt Hc (queryF T Hr q)).mid La).at' w).bind K.tri).map (·.1))
    (hσ : ∀ η, qb.σ η = ((E.mixedAt Hc (queryF T Hr q)).mid La).onPart (p η) (F η))
    (idle : ∀ η, p η none ↔ n = 1)
    (val : ∀ b Ga η, valS T E K G s n b (joinH Ga η) (outAt (strOf T Hc H Hr) Z) =
      if p η ((pointOf T b).bind Sum.getRight?) then
        some ((carve T.β E).join Ga (strOf T Hc (F η) Hr) b) else none) :
    Joint (M := regF T M) La (E.mixedAt Hc (queryF T Hr q)).any qb
      (((layer T E K G s hT n).multi (layer_dom T E K G s hT n) q).F (outAt (strOf T Hc H Hr) Z)) := by
  have a₁ : ∀ w, (E.mixedAt Hc (queryF T Hr q)).any.at' w = (q.at' w).bind (carve T.β E).src :=
    fun w => by
      change ((queryF T Hr q).at' w).bind _ = _
      rw [at_queryF, Option.bind_assoc]; simp only [src_pointOf]
  have a₀ : ∀ w, ((E.mixedAt Hc (queryF T Hr q)).mid La).at' w =
      (q.at' w.1).bind fun b => (pointOf T b).bind Sum.getRight? := fun w => by
    change ((queryF T Hr q).at' w.1).bind _ = _
    rw [at_queryF, Option.bind_assoc]
  have a₂ : ∀ w, qb.at' w = (q.at' w.1).bind fun b =>
      if n = 2 then none else (triOf T K b).map (·.1) := fun w => by
    rw [hat, a₀]
    cases q.at' w.1 with
    | none => simp
    | some b => simp only [Option.bind_some, tri_pointOf]
  refine ⟨fun w da x h => ?_, fun w da h => ?_, fun η w da => ?_⟩
  · rw [a₁] at h
    obtain ⟨b, e, h⟩ := Option.bind_eq_some_iff.1 h
    refine ⟨?_, by simp [a₂, e, tri_src T E h]⟩
    change (q.at' w).bind (innerOf T E K n) = _
    simp [e, innerOf, tri_src T E h, h]
  · rw [a₁] at h
    change (q.at' w).bind (innerOf T E K n) = _
    rw [a₂]
    cases e : q.at' w with
    | none => rfl
    | some b =>
      rw [e, Option.bind_some] at h
      simp only [Option.bind_some, innerOf, h, Option.map_none, Option.or_none]
      split_ifs
      · rfl
      · exact (Option.map_map ..).symm
  · rw [hσ]
    have σ₀ : ((E.mixedAt Hc (queryF T Hr q)).mid La).σ (F η) (w, da) =
        (q.σ ((carve T.β E).join (view La da).total (strOf T Hc (F η) Hr)) w, da) := by
      refine Prod.ext ?_ rfl
      have := congrArg (fun x => x.σ (view La da).total w)
        (mixed_queryF T ((carve T.β E).dom_dom M) Hc (F η) Hr hs q)
      exact this
    change (if p η (((E.mixedAt Hc (queryF T Hr q)).mid La).at' (w, da)) then
      ((E.mixedAt Hc (queryF T Hr q)).mid La).σ (F η) (w, da) else (w, da)) = (q.given (n = 1) (fun c => valS T E K G s n c
      (joinH (view La da).total η) (outAt (strOf T Hc H Hr) Z)) w, da)
    simp only [Query.given, Equiv.coe_fn_mk, a₀, σ₀, val]
    cases e : q.at' w with
    | none =>
      simp only [Option.bind_none, Option.elim_none, idle, decide_eq_true_eq]
      split_ifs
      · exact Prod.ext (q.reads _ _ w fun c h => by rw [e] at h; cases h) rfl
      · rfl
    | some b =>
      simp only [Option.bind_some, Option.elim_some]
      by_cases h : p η ((pointOf T b).bind Sum.getRight?)
      · simp only [h, if_true, Option.isSome_some]
        refine Prod.ext (q.reads _ _ w fun c h' => ?_) rfl
        obtain rfl : b = c := by simpa [e] using h'
        simp only [Part.total, h, if_true, Option.getD_some]
      · simp [h]

theorem join_tri {b p} (h : ((pointOf T b).bind Sum.getRight?).bind K.tri = some p) (Ga O) :
    (carve T.β E).join Ga O b = O b := by
  rw [tri_pointOf] at h
  cases e : (carve T.β E).src b with
  | none => simp only [Carve.join, e, Option.elim_none]
  | some t => rw [tri_src T E e] at h; cases h

theorem strOf_src {b t} (h : (carve T.β E).src b = some t) (H') :
    strOf T Hc H' Hr b = strOf T Hc H Hr b := by
  simp only [carve, toLocal, strOf] at h ⊢
  cases e : T.β.dec b with
  | none => rfl
  | some x => obtain ⟨(q | q | q) | q, i⟩ := x <;> first | rfl | simp [e] at h

/-- The open inputs are paid for, and the side table holds entries of H1, H2 and the check hash only. -/
structure Kept.Good (Z : Outs (C.suite N) u) (s : Kept (N := N) u) : Prop where
  paid : ∀ p, (s.look p).isSome → s.z p = some (Z p)
  tab : ∀ q, Suite.QPrf.plain q → s.side.1.get q = none

theorem Kept.Good.gated {s : Kept (N := N) u} (h : s.Good Z) :
    gated s.st s.z s.look = gated s.st (some ∘ Z) (lookIn s.op) := by
  funext p v
  rw [show lookIn s.op = s.look from rfl]
  unfold Suite.QPrf.gated
  split_ifs with e
  · obtain ⟨a, e, -⟩ := e; exact h.paid p (by rw [e]; rfl)
  · rfl

include h₁ in
/-- **A query.** -/
theorem query_unn (hs : Single T.β E) (hT) {s : Kept (N := N) u} (g : s.Good Z)
    (q : Query (RB Bytes Block) M) {La Lb} {L : Log (In E u) (InR E u)} (h : Quantum.Both La Lb L) (ψ) :
    let m := E.mixedAt Hc (queryF T Hr q)
    let F := fun n => ((layer T E K G s hT n).multi (layer_dom T E K G s hT n) q).F
      (outAt (strOf T Hc H Hr) Z)
    unn (M := regF T M) (splits T u E M) (inner (swapAt La m.any)
      (cquery Lb (gate0 K Z H (m.mid La) s.st s.op) (cquery Lb (rest0 K G H (m.mid La) s.st.cor s.side.1)
        (cquery Lb (hit0 K G Z H (m.mid La) s.st.cor) (inner (swapAt La m.any) ψ))))) =
    cquery L (F 2) (cquery L (F 1) (cquery L (F 0) (unn (M := regF T M) (splits T u E M) ψ))) := by
  intro m F
  have j₀ := joint_layer (Z := Z) (H := H) (G := G) E hs hT s 0 q La
    (qb := hit0 K G Z H (m.mid La) s.st.cor) (fun η c => GateHit K G s.st.cor η (tagAt K H c) c)
    (fun _ => K.over (fun p _ => some (Z p)) H) (fun _ => rfl) (fun _ => rfl) (fun _ => by simp [GateHit]) fun b Ga η => by
      rw [valS, if_pos rfl, hit_iff]
      split_ifs with c
      · obtain ⟨p, v, e, -⟩ := c
        rw [join_tri E e]; exact congrArg _ (redo_strOf h₁ (edits_over _) b)
      · rfl
  have j₁ := joint_layer (Z := Z) (H := H) (G := G) E hs hT s 1 q La
    (qb := rest0 K G H (m.mid La) s.st.cor s.side.1)
    (fun η c => ¬ GateHit K G s.st.cor η (tagAt K H c) c ∧ ¬ Unc K s.st.cor c)
    (fun η => K.join η (s.side.1.overlay H)) (fun _ => rfl) (fun _ => rfl) (fun _ => by simp [GateHit, Unc]) fun b Ga η => by
      rw [valS, if_neg (by decide), if_pos rfl]
      by_cases c : HitS T E K G s (joinH Ga η) (outAt (strOf T Hc H Hr) Z) b ∨ Unc K s.st.cor (hashOf T b)
      · rw [if_pos c, if_neg]; rwa [← not_or, not_not, ← hit_iff T E, ← unc_iff]
      rw [if_neg c, if_pos (by rwa [← not_or, ← hit_iff T E, ← unc_iff])]
      simp only [Carve.join]
      cases e : (carve T.β E).src b with
      | none => exact congrArg _ (redo_strOf h₁ (edits_join _ g.tab) b)
      | some t => exact congrArg (fun a => some ((carve T.β E).put b (Ga t) a)) (strOf_src E e _)
  have j₂ := joint_layer (Z := Z) (H := H) (G := G) E hs hT s 2 q La
    (qb := gate0 K Z H (m.mid La) s.st s.op) (fun _ => Unc K s.st.cor)
    (fun _ => K.over (gated s.st (some ∘ Z) (lookIn s.op)) H)
    (fun _ => rfl) (fun _ => rfl) (fun _ => by simp [Unc]) fun b Ga η => by
      rw [valS, if_neg (by decide), if_neg (by decide), g.gated]
      by_cases c : Unc K s.st.cor (hashOf T b)
      · rw [if_pos c, if_pos ((unc_iff T _ _).1 c)]
        obtain ⟨p, v, e, -⟩ := (unc_iff T _ _).1 c
        rw [join_tri E e]; exact congrArg _ (redo_strOf h₁ (edits_over _) b)
      · rw [if_neg c, if_neg (mt (unc_iff T _ _).2 c)]
  refine Eq.trans ?_ (congrArg _ (congrArg _ (j₀.cquery h)))
  refine Eq.trans ?_ (congrArg _ (j₁.cquery h))
  refine Eq.trans ?_ (j₂.cquery h)
  rw [inner_swapAt, inner_swapAt]

end Sylvanite.Final.QPrf.TS
