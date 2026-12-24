import Freshet.Dealing.Proof.LazyViews.Procs
import Freshet.Proof.Views.Share
import Common.Tools.RingRot
/-! # What a finalize vote shows, on both sides

The row, the points of tags and pads, and the share of the response that a party computes in the lazy game are those that
the views game computes, with the reduction's repairs. Recording the vote keeps the relation. -/
noncomputable section
namespace Freshet.Dealing.LazyViews
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {G : Setting} {m : Marks G} {σ : Joint G} {κ : Fin G.U} {l : Party G}
namespace Finalize

theorem update_two {ι ι' β : Type} [DecidableEq ι] [DecidableEq ι'] (f : ι → ι' → β) (i : ι) (j : ι') (x : β) (i' : ι)
    (j' : ι') : update f i (update (f i) j x) i' j' = if i' = i ∧ j' = j then x else f i' j' := by
  by_cases hi : i' = i
  · subst hi
    by_cases hj : j' = j
    · subst hj; simp
    · simp [hj]
  · simp [hi]

/-- **Recording a finalize vote keeps the relation.** -/
theorem rel_v3 (hG : G.Valid) (h : Rel κ σ) (v : Fin G.V) (M : Bytes)
    (hk : (σ.L.s.proc κ l).keys (keyOf v) ≠ none) :
    Rel κ (σ.setS (σ.L.s.put κ l { σ.L.s.proc κ l with v3 := update (σ.L.s.proc κ l).v3 v (some M) })
      (σ.R.l.s.put κ l { σ.R.l.s.proc κ l with v3 := update (σ.R.l.s.proc κ l).v3 v (some M) })
      { σ.VS with v3 := update σ.VS.v3 l (update (σ.VS.v3 l) (G.index κ v) (some (Names.named κ M))) }) := by
  set p' : Process G := { σ.L.s.proc κ l with v3 := update (σ.L.s.proc κ l).v3 v (some M) } with hp'
  set q' : Process G := { σ.R.l.s.proc κ l with v3 := update (σ.R.l.s.proc κ l).v3 v (some M) } with hq'
  have eL : ∀ {β : Type} (f : Process G → β), f p' = f (σ.L.s.proc κ l) → ∀ l',
      f ((σ.L.s.put κ l p').proc κ l') = f (σ.L.s.proc κ l') := fun f e => put_cases f _ κ l p' e κ
  have eR : ∀ {β : Type} (f : Process G → β), f q' = f (σ.R.l.s.proc κ l) → ∀ l',
      f ((σ.R.l.s.put κ l q').proc κ l') = f (σ.R.l.s.proc κ l') := fun f e => put_cases f _ κ l q' e κ
  have deal := eL Process.deal rfl
  have keys := eL Process.keys rfl
  have table := eL Process.table rfl
  have I := h.link.inv
  have V := h.link.votes
  have sp := h.link.same.proc κ l
  refine h.setS (h.link.setS hG (h.link.same.put ?_ κ l) (fun τ e => by (constructor <;> intros <;> first | rfl | assumption | exact update_of_ne e _ _ | exact update_of_ne (key_index_ne e) _ _ | skip); exact (update_two _ _ _ _ _ _).trans (if_neg fun c => index_ne e c.2))
    (I.put (fun _ e => e) (fun _ e => e) (I.gotH l) (I.dealOk l) (I.planOk l) (I.tableOk l) fun v' e => ?_)
    (fun l' d e => (deal l').trans e) (fun l' π e => (eL Process.plan rfl l').trans e) rfl rfl ?_ ?_ ?_)
  · exact ⟨sp.deal, sp.plan, sp.keys, sp.table, sp.v1, by simp only [hp', hq', sp.v3], sp.gotC, sp.gotH, sp.inbox, sp.rows⟩
  · by_cases hv : v' = v
    · subst hv; exact hk
    · exact I.v3Keys l v' fun e' => e ((update_of_ne hv _ _).trans e')
  · refine ⟨fun l' v' hl' => ?_, fun l' v' hl' => ?_, fun l' k hl' => ?_, fun l' k t hl' e => ?_, fun l' hl' e => ?_⟩
    · exact (V.v1 l' v' hl').trans (congrArg (fun u => (u v').map (named1 κ)) (eL Process.v1 rfl l')).symm
    · refine (update_two σ.VS.v3 l (G.index κ v) (some (Names.named κ M)) l' (G.index κ v')).trans ?_
      show _ = (((σ.L.s.put κ l p').proc κ l').v3 v').map (Names.named κ)
      rw [put_proc]
      by_cases c : l' = l
      · subst c
        rw [if_pos (⟨rfl, rfl⟩ : κ = κ ∧ l' = l')]
        by_cases hv : v' = v
        · subst hv; exact (if_pos ⟨rfl, rfl⟩).trans (by simp [hp'])
        · exact (if_neg fun e => hv (index_inj e.2)).trans ((V.v3 l' v' hl').trans (congrArg _ (update_of_ne hv _ _).symm))
      · rw [if_neg fun e : κ = κ ∧ l' = l => c e.2]
        exact (if_neg fun e => c e.1).trans (V.v3 l' v' hl')
    · exact (V.tabs l' k hl').trans (by rw [← table l']; rfl)
    · exact V.keys l' k t hl' ((congrFun (keys l') k).symm.trans e)
    · exact V.tabled l' hl' fun e' => e ((table l').trans e')
  · intro hκ
    obtain ⟨d, φ, ρ, w⟩ := h.link.sd hκ
    exact ⟨d, φ, ρ, w.setS rfl deal (fun l' b _ => congrFun (eL Process.got rfl l') b)
      (fun l' => ⟨eL Process.inbox rfl l', eR Process.inbox rfl l'⟩)
      fun l' => ⟨eL Process.rows rfl l', eR Process.rows rfl l'⟩⟩
  · intro hκ
    exact (h.link.sf hκ).setS rfl (eL Process.inbox rfl) (eL Process.rows rfl)

/-- A party's share of a lot that is no target is the same on both sides. -/
theorem packed_same (h : Link κ m σ) (hs : Synced κ σ.L) (hs' : Synced κ σ.R.l) {e : Party G × Lot G}
    (ht : ¬ Target σ.L.s κ e) : (σ.L.s.proc κ l).packed e.1 e.2 = (σ.R.l.s.proc κ l).packed e.1 e.2 := by
  unfold Process.packed
  by_cases hc : e.1 ∈ G.C
  · simp [hc]
  rw [if_neg hc, if_neg hc]
  have g := (h.same.proc κ l).gotH e.1
  rcases h1 : (σ.L.s.proc κ l).got e.1 with _ | t <;> rcases h2 : (σ.R.l.s.proc κ l).got e.1 with _ | t' <;>
    rw [h1, h2] at g
  · simp at g
  · simp at g
  · simp only [Option.map_some, Option.getD_some]
    rw [hs l e.1 t hc h1, hs' l e.1 t' hc h2]
    unfold holdingAt
    rw [← h.draws.sent]
    rcases σ.L.sent κ e.1 with _ | snt
    · rfl
    · simp only [h.draws.lotEq κ e.1 e.2 ht]

/-- **The shares of a key's or nonce's lots**: the views game's share of the target, with the reduction's repair. -/
theorem packed_repair (hG : G.Valid) (h : Link κ m σ) (hs : Synced κ σ.L) (hs' : Synced κ σ.R.l) {π : Plan G}
    (hp : (σ.L.s.proc κ l).plan = some π) (hπ : heldPlan σ.L.s κ = some π) {w : Fin G.K ⊕ Fin G.V} (hw : π.Uses w)
    {i0 : Fin G.D} (hi : firstHonest π w = some i0) {y : G.Bits × Op}
    (hy : σ.L.lots κ (π.place w i0).1 (π.place w i0).2 = some y) (co : G.C → Share G) (turn : Fin G.D → ZMod 512) :
    ∑ i, rot (turn i) ((σ.L.s.proc κ l).packed (π.place w i).1 (π.place w i).2) =
      rot (turn i0) (Views.shareOf (St := G.views) (modq (G.shape (π.place w i0).2 y.1).1) co l) +
        repair σ.R.l κ π l w co turn := by
  have I := h.inv
  obtain ⟨hd, ok⟩ := I.planOk l π hp
  obtain ⟨dok, hgot⟩ := I.dealOk l π.deal hd.1
  have hc := firstHonest_honest hi
  obtain ⟨t, ht, -⟩ := hgot _ ((layout G hG π ok dok w hw).2 i0).1
  obtain ⟨snt, hsnt, -⟩ := I.gotH l _ t hc ht
  have at0 : (σ.L.s.proc κ l).packed (π.place w i0).1 (π.place w i0).2 =
      Views.shareOf (St := G.views) (modq (G.shape (π.place w i0).2 y.1).1) co l +
        Views.shareOf (St := G.views) 0 (fun c => (snt.held c).packed (π.place w i0).2 - co c) l := by
    refine Eq.trans ?_ (Views.shareOf_add (St := G.views) _ _ co (fun c => (snt.held c).packed (π.place w i0).2 - co c) l)
    unfold Process.packed
    rw [if_neg hc, ht]
    simp only [Option.map_some, Option.getD_some]
    rw [hs l _ t hc ht]
    unfold holdingAt
    rw [hsnt]
    simp only [hy, Option.map_some, Option.getD_some, add_zero, add_sub_cancel]
  unfold repair
  have each : ∀ i, rot (turn i) ((σ.L.s.proc κ l).packed (π.place w i).1 (π.place w i).2) =
      (if i = i0 then rot (turn i0) (Views.shareOf (St := G.views) (modq (G.shape (π.place w i0).2 y.1).1) co l) else 0) +
      (if firstHonest π w = some i then
        rot (turn i) (Views.shareOf (St := G.views) 0 (fun c =>
          ((σ.R.l.sent κ (π.place w i).1).map fun snt => (snt.held c).packed (π.place w i).2).getD 0 - co c) l)
      else rot (turn i) ((σ.R.l.s.proc κ l).packed (π.place w i).1 (π.place w i).2)) := by
    intro i
    by_cases e : i = i0
    · subst e
      rw [if_pos rfl, if_pos hi, at0, rot_add, ← h.draws.sent, hsnt]
      rfl
    · have ne : ¬ firstHonest π w = some i := fun e' => e (Option.some.inj (e'.symm.trans hi))
      rw [if_neg e, if_neg ne, zero_add, packed_same h hs hs' fun t => ne ((target_iff hG I hπ hw i).1 t)]
  rw [sum_congr rfl fun i _ => each i, sum_add_distrib]
  simp

/-- **The row of a vote**: the views game's row at the party's point, with the reduction's shift. -/
theorem row_shown (hG : G.Valid) (h : Link κ m σ) (hl : l ∉ G.C) {d : Deal G} {φ : Free G}
    {ρ : Party G → Fin G.V → Fin 4 → Row G} (w : SessWith σ κ d φ ρ) (v : Fin G.V) (k : Fin 4) {r : Row G}
    (hr : (if l ∈ d.base then some (((σ.L.rows κ l).getD fun _ _ _ => 0) v k)
      else ((σ.L.s.proc κ l).rows).map fun r => r v k) = some r) (y : G.F) :
    Locks.evalRow r y = Locks.dealt G.x d.base (fun b => ρ b v k) (G.x l) y +
      Locks.evalRow (rowShift σ.R.l κ d v k l) y := by
  unfold rowShift
  by_cases hb : l ∈ d.base
  · rw [if_pos hb] at hr ⊢
    rw [(w.honest l hb hl).1] at hr
    obtain rfl : ρ l v k = r := by simpa using hr
    rw [Locks.evalRow_zero, add_zero]
    exact (Locks.dealt_at_base G.x (x_inj hG) G.f d.base (fun b => ρ b v k) l hb y).symm
  · rw [if_neg hb] at hr ⊢
    have e := (h.same.proc κ l).rows
    rcases h1 : (σ.L.s.proc κ l).rows with _ | rL
    · simp [h1] at hr
    rcases h2 : (σ.R.l.s.proc κ l).rows with _ | rR
    · simp [h1, h2] at e
    obtain rfl : rL v k = r := by simpa [h1] using hr
    have e1 := w.rows l rL rR h1 h2 v k y
    have e2 := Locks.evalRow_rowAt G.x d.base (baseRow σ.R.l κ d v k) (G.x l) y
    have e3 : (fun τ => rR v k τ - ∑ b ∈ d.base, Locks.lag G.x d.base b (G.x l) * baseRow σ.R.l κ d v k b τ) =
        rR v k - Locks.rowAt G.x d.base (baseRow σ.R.l κ d v k) (G.x l) := rfl
    simp only []
    rw [e3, Locks.evalRow_sub, e2, dealt_baseRow hG h w, e1]
    ring
end Finalize
end Freshet.Dealing.LazyViews
