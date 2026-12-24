import Freshet.Dealing.Proof.RealLazy.Steps
import Freshet.Dealing.Proof.RealLazy.Read
/-! # The draws at first use, on any run

Each draw of the lazy game reads a hidden value, notes it in the state and writes the points of the own table that it
names. On any run these steps keep what `Ext` names; in particular a bad state stays bad, since a pending point that was
read makes the write at it clash. -/
noncomputable section
namespace Freshet.Dealing.RealLazy
open Common ShortLived Classical Finset Function

variable {G : Setting} {α β : Type}
/-! ## Nested updates -/
theorem upd2_apply {ι κ γ : Type} [DecidableEq ι] [DecidableEq κ] (f : ι → κ → γ) (a : ι) (b : κ) (v : γ) (a' : ι) (b' : κ) :
    update f a (update (f a) b v) a' b' = if a' = a ∧ b' = b then v else f a' b' := by
  by_cases ha : a' = a
  · subst ha
    by_cases hb : b' = b
    · subst hb; simp
    · simp [hb]
  · simp [ha]
theorem upd3_apply {ι κ μ γ : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] (f : ι → κ → μ → γ) (a : ι) (b : κ) (c : μ) (v : γ) (a' : ι) (b' : κ) (c' : μ) :
    update f a (update (f a) b (update (f a b) c v)) a' b' c' = if a' = a ∧ b' = b ∧ c' = c then v else f a' b' c' := by
  rw [upd2_apply]
  by_cases h : a' = a ∧ b' = b
  · obtain ⟨rfl, rfl⟩ := h
    by_cases hc : c' = c
    · subst hc; simp
    · simp [hc]
  · rw [if_neg h, if_neg fun e => h ⟨e.1, e.2.1⟩]

theorem forM_cons' {ι : Type} (f : ι → LM G Unit) (b : ι) (L : List ι) :
    (b :: L).forM f = f b >>= fun _ => L.forM f := rfl

/-! ## The state after each note -/
def setLot (st : LState G) (κ : Fin G.U) (i : Party G) (a : Lot G) (y : G.Bits × Op) : LState G :=
  { st with lots := update st.lots κ (update (st.lots κ) i (update (st.lots κ i) a (some y))) }
def setSeed (st : LState G) (κ : Fin G.U) (i : Party G) (a : Lot G) (σ : Op) : LState G :=
  { st with seeds := update st.seeds κ (update (st.seeds κ) i (update (st.seeds κ i) a (some σ))) }
def setMaster (st : LState G) (κ : Fin G.U) (i : Party G) (m : Op) : LState G :=
  { st with masters := update st.masters κ (update (st.masters κ) i (some m)) }
def setRows (st : LState G) (κ : Fin G.U) (i : Party G) (r : Fin G.V → Fin 4 → Row G) : LState G :=
  { st with rows := update st.rows κ (update (st.rows κ) i (some r)) }
def written (st : LState G) (z : Point G) (v : z.Ans) : LState G :=
  { st with own := update st.own z (some v), clash := st.clash || (st.own z).isSome }
theorem setLot_lots (st : LState G) (κ i a y κ' i' a') :
    (setLot st κ i a y).lots κ' i' a' = if κ' = κ ∧ i' = i ∧ a' = a then some y else st.lots κ' i' a' := upd3_apply ..
theorem setSeed_seeds (st : LState G) (κ i a σ κ' i' a') :
    (setSeed st κ i a σ).seeds κ' i' a' = if κ' = κ ∧ i' = i ∧ a' = a then some σ else st.seeds κ' i' a' := upd3_apply ..
theorem setMaster_masters (st : LState G) (κ i m κ' i') :
    (setMaster st κ i m).masters κ' i' = if κ' = κ ∧ i' = i then some m else st.masters κ' i' := upd2_apply ..
theorem setRows_rows (st : LState G) (κ i r κ' i') :
    (setRows st κ i r).rows κ' i' = if κ' = κ ∧ i' = i then some r else st.rows κ' i' := upd2_apply ..
theorem mem_run_lWrite {z : Point G} {v : z.Ans} {t : ET G} {r : Unit × ET G} :
    r ∈ (run (lWrite z v) t).support ↔ r = ((), written t.1 z v, t.2) := mem_run_modify

/-! ## Hidden values -/
/-- The table `T` holds the point of hidden value `i`, with the value `v`. -/
def HidAt (T : Tb G) : (i : HidIdx G) → i.Val → Prop
  | .lot κ i a, v => T (.draw (κ, i, a) 0) = some v
  | .seed κ i a, v => T (.list κ i 0 a) = some v
  | .master κ i, v => ∃ h : 0 < G.Λ, T (.list κ i 1 ⟨0, h⟩) = some v
  | .rows κ i, v => ∃ c', T (.coins κ i) = some c' ∧ v = fun v k => c'.rows v k 0
theorem knows_hidRead {T : Tb G} {i : HidIdx G} {v : i.Val} (h : HidAt T i v) : Knows Point.law T (hidRead i) v := by
  cases i with
  | lot κ i a => exact Knows.call h
  | seed κ i a => exact Knows.call h
  | master κ i => obtain ⟨h0, h⟩ := h; simp only [hidRead, dif_pos h0]; exact Knows.call h
  | rows κ i => obtain ⟨c', h, rfl⟩ := h; exact (Knows.call h).bind (Knows.pure _)
/-- A draw of a hidden value leaves the state alone, and gives the value in the table if it is there. -/
theorem mem_run_hid {i : HidIdx G} {t : ET G} {r : i.Val × ET G} (hr : r ∈ (run (hid i) t).support) :
    r.2.1 = t.1 ∧ Grows t.2 r.2.2 ∧ ((t.1.pre = fun _ => none) → ∀ v, HidAt t.2 i v → r = (v, t)) := by
  rcases hp : t.1.pre i with _ | v
  · have e : run (hid i) t = (lawWith orc (hidRead i) t.2).map fun r => (r.1, t.1, r.2) := by
      rw [← run_still]; unfold run; simp only [hid, hp]
    rw [e] at hr
    obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    refine ⟨rfl, grows_run _ _ x hx, fun _ v hv => ?_⟩
    rw [show lawWith orc (hidRead i) t.2 = _ from knows_hidRead hv] at hx
    obtain rfl : x = (v, t.2) := by simpa using hx
    rfl
  · have e : run (hid i) t = .pure (v, t) := by unfold run; simp only [hid, hp]; exact PMF.pure_map _ _
    rw [e] at hr
    obtain rfl : r = (v, t) := by simpa using hr
    exact ⟨rfl, Grows.refl _, fun h => by rw [h] at hp; cases hp⟩

/-! ## The draws, case by case -/
theorem mem_ensureRows {κ : Fin G.U} {i : Party G} {t : ET G} {r : Unit × ET G}
    (hr : r ∈ (run (ensureRows κ i) t).support) :
    (r.2 = t ∧ (t.1.sent κ i = none ∨ t.1.rows κ i ≠ none)) ∨ ∃ snt, t.1.sent κ i = some snt ∧
      ∃ x ∈ (run (hid (.rows κ i)) t).support,
        r.2 = (setRows t.1 κ i fun v k => rowThrough (x.1 v k) fun c => (snt.held c).rows v k, x.2.2) := by
  unfold ensureRows at hr
  rw [run_get_bind] at hr
  rcases hs : t.1.sent κ i with _ | snt
  · simp only [hs] at hr; exact Or.inl ⟨by rw [mem_run_pure.1 hr], Or.inl rfl⟩
  · rcases hl : t.1.rows κ i with _ | y
    · simp only [hs, hl] at hr
      obtain ⟨x, hx, hr⟩ := mem_run_bind.1 hr
      refine Or.inr ⟨snt, rfl, x, hx, ?_⟩
      rw [mem_run_modify.1 hr, (mem_run_hid hx).1]; rfl
    · simp only [hs, hl] at hr; exact Or.inl ⟨by rw [mem_run_pure.1 hr], Or.inr (by simp)⟩
theorem mem_ensureLot {κ : Fin G.U} {A : Mat} {i : Party G} {a : Lot G} {t : ET G} {r : Unit × ET G}
    (hr : r ∈ (run (ensureLot κ A i a) t).support) :
    (r.2 = t ∧ (t.1.sent κ i = none ∨ t.1.lots κ i a ≠ none)) ∨ ∃ snt, t.1.sent κ i = some snt ∧
      ∃ x ∈ (run (hid (.lot κ i a)) t).support, r.2 = (written (setLot t.1 κ i a x.1) (.commit (κ, i, a) x.1.2)
        (snt.cm a, snt.bodies a - RangeKeys.content (G := G.toSetting) A a (G.shape a x.1.1)), x.2.2) := by
  unfold ensureLot at hr
  rw [run_get_bind] at hr
  rcases hs : t.1.sent κ i with _ | snt
  · simp only [hs] at hr; exact Or.inl ⟨by rw [mem_run_pure.1 hr], Or.inl rfl⟩
  · rcases hl : t.1.lots κ i a with _ | y
    · simp only [hs, hl] at hr
      obtain ⟨x, hx, hr⟩ := mem_run_bind.1 hr
      refine Or.inr ⟨snt, rfl, x, hx, ?_⟩
      rw [run_modify_bind] at hr
      rw [mem_run_lWrite.1 hr, (mem_run_hid hx).1]; rfl
    · simp only [hs, hl] at hr; exact Or.inl ⟨by rw [mem_run_pure.1 hr], Or.inr (by simp)⟩
/-- One pass of the loop over a dealer's lots when its master `m` is drawn. -/
def masterPass (κ : Fin G.U) (A : Mat) (i : Party G) (snt : Sent G) (m : Op) (a : Lot G) : LM G Unit :=
  if a.val < G.ks then pure () else do
    ensureLot κ A i a
    let st ← get
    match st.lots κ i a with
    | some y => lWrite (.list κ i m a) (snt.listed a - y.2)
    | none => pure ()
theorem mem_ensureMaster {κ : Fin G.U} {A : Mat} {i : Party G} {t : ET G} {r : Unit × ET G}
    (hr : r ∈ (run (ensureMaster κ A i) t).support) :
    (r.2 = t ∧ (t.1.sent κ i = none ∨ t.1.masters κ i ≠ none)) ∨ ∃ snt, t.1.sent κ i = some snt ∧
      ∃ x ∈ (run (hid (.master κ i)) t).support,
        r ∈ (run ((List.finRange G.Λ).forM (masterPass κ A i snt x.1)) (setMaster t.1 κ i x.1, x.2.2)).support := by
  unfold ensureMaster at hr
  rw [run_get_bind] at hr
  rcases hs : t.1.sent κ i with _ | snt
  · simp only [hs] at hr; exact Or.inl ⟨by rw [mem_run_pure.1 hr], Or.inl rfl⟩
  · rcases hl : t.1.masters κ i with _ | y
    · simp only [hs, hl] at hr
      obtain ⟨x, hx, hr⟩ := mem_run_bind.1 hr
      refine Or.inr ⟨snt, rfl, x, hx, ?_⟩
      rw [run_modify_bind, (mem_run_hid hx).1] at hr
      exact hr
    · simp only [hs, hl] at hr; exact Or.inl ⟨by rw [mem_run_pure.1 hr], Or.inr (by simp)⟩
theorem mem_masterPass {κ : Fin G.U} {A : Mat} {i : Party G} {snt : Sent G} {m : Op} {a : Lot G} {t : ET G}
    {r : Unit × ET G} (hr : r ∈ (run (masterPass κ A i snt m a) t).support) :
    (a.val < G.ks ∧ r.2 = t) ∨ (¬ a.val < G.ks ∧ ∃ x ∈ (run (ensureLot κ A i a) t).support,
      (x.2.1.lots κ i a = none ∧ r.2 = x.2) ∨
        ∃ y, x.2.1.lots κ i a = some y ∧ r.2 = (written x.2.1 (.list κ i m a) (snt.listed a - y.2), x.2.2)) := by
  unfold masterPass at hr
  by_cases ha : a.val < G.ks
  · rw [if_pos ha] at hr; exact Or.inl ⟨ha, by rw [mem_run_pure.1 hr]⟩
  · rw [if_neg ha] at hr
    obtain ⟨x, hx, hr⟩ := mem_run_bind.1 hr
    refine Or.inr ⟨ha, x, hx, ?_⟩
    rw [run_get_bind] at hr
    rcases hl : x.2.1.lots κ i a with _ | y
    · simp only [hl] at hr; exact Or.inl ⟨rfl, by rw [mem_run_pure.1 hr]⟩
    · simp only [hl] at hr; exact Or.inr ⟨y, rfl, by rw [mem_run_lWrite.1 hr]⟩
theorem mem_showSpare {κ : Fin G.U} {a : Rho × Mat} {i : Party G} {b : Lot G}
    {acc : Party G → Lot G → Option (Pair × Op × Op)} {t : ET G} {r : _ × ET G}
    (hr : r ∈ (run (showSpare κ a i b acc) t).support) : ∃ x ∈ (run (ensureLot κ a.2 i b) t).support,
      (x.2.1.lots κ i b = none ∧ r = (acc, x.2)) ∨ ∃ y, x.2.1.lots κ i b = some y ∧
        ((∃ σ, x.2.1.seeds κ i b = some σ ∧ r = (update acc i (update (acc i) b (some (G.shape b y.1, y.2, σ))), x.2)) ∨
          ∃ w ∈ (run (hid (.seed κ i b)) x.2).support,
            r = (update acc i (update (acc i) b (some (G.shape b y.1, y.2, w.1))),
              written (setSeed x.2.1 κ i b w.1) (.draw (κ, i, b) w.1) y, w.2.2)) := by
  unfold showSpare at hr
  obtain ⟨x, hx, hr⟩ := mem_run_bind.1 hr
  refine ⟨x, hx, ?_⟩
  rw [run_get_bind] at hr
  rcases hl : x.2.1.lots κ i b with _ | y
  · simp only [hl] at hr; exact Or.inl ⟨rfl, mem_run_pure.1 hr⟩
  · refine Or.inr ⟨y, rfl, ?_⟩
    rcases hσ : x.2.1.seeds κ i b with _ | σ
    · simp only [hl, hσ, LawfulMonad.bind_assoc, pure_bind] at hr
      obtain ⟨w, hw, hr⟩ := mem_run_bind.1 hr
      refine Or.inr ⟨w, hw, ?_⟩
      rw [run_modify_bind] at hr
      obtain ⟨u, hu, hr⟩ := mem_run_bind.1 hr
      rw [mem_run_pure.1 hr, mem_run_lWrite.1 hu, (mem_run_hid hw).1]; rfl
    · simp only [hl, hσ, pure_bind] at hr
      exact Or.inl ⟨σ, rfl, mem_run_pure.1 hr⟩
end Freshet.Dealing.RealLazy
