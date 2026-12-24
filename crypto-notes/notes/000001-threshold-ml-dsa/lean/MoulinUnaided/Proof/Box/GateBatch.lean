import MoulinUnaided.Proof.Box.GateBatchState
noncomputable section
namespace MoulinUnaided.Box.Gate
open Classical Finset Function Shared.Games Common
open Moulin.Proof.Box (Ora)
open scoped ENNReal
variable {G : Setup} {O : Table} {D : Duo G} {P : Finset (Party G)} {key : StoredShare} {nb : ℕ} {x : Script G} {h : Party G}
  {o : Batch (Sh G)}

abbrev IdleB := (Fin 127 → Auth Moulin.Fp) × (Fin 127 → Vec 5 Fq) × (Ln → Moulin.F) × Moulin.F × (Tn → Moulin.F)
def freeBatch (κ : Auth Moulin.Fp) (w : (Fin 8 → Drawn) → Tn → Fin 256 → Fin 3 → Moulin.Fp) (c : Pads G) :
    (Fin 8 → Drawn) × Pads G × OwnB × Rest ≃ (FreeB × Pads G) × IdleB where
  toFun a := let y := a.2.2.2
    (((κ - a.2.2.1.1, y.2.2.2.1, a.1, fun i => (w a.1 i - a.2.2.1.2 i, (y.2.2.2.2.2 i).1)), a.2.1 + c),
      y.1, y.2.1, y.2.2.1, y.2.2.2.2.1, fun i => (y.2.2.2.2.2 i).2)
  invFun a := let v := a.1.1
    (v.2.2.1, a.1.2 - c, (κ - v.1, fun i => w v.2.2.1 i - (v.2.2.2 i).1), a.2.1, a.2.2.1, a.2.2.2.1, v.2.1, a.2.2.2.2.1,
      fun i => ((v.2.2.2 i).2, a.2.2.2.2.2 i))
  left_inv a := by simp only [Prod.mk.eta, sub_sub_cancel, add_sub_cancel_right]
  right_inv a := by simp only [Prod.mk.eta, sub_sub_cancel, sub_add_cancel]
theorem batch_point (hI : Inverts) (hU : Untied) (f : D.Facts O) (hc : D.1.s.canBatch P key nb x = some (h, o)) (n : Noises G)
    {κ : Auth Moulin.Fp} (hκ : κ = whole (G.cls key.home).row (D.holder key.of).s (nth n key.of).1) {c : Party G → Auth Moulin.Fp}
    {c' : Party G → Vec 5 Fq} (h3 : ∀ j, (D.plus O n).sh key j = D.1.s.sh key j + c j ∧ (D.plus O n).sq key j = D.1.s.sq key j + c' j)
    (h4 : ∑ j ∈ P \ G.C, weight Moulin.Fp P j • c j = κ) (h5 : ∑ j ∈ P \ G.C, weight Fq P j • c' j = modq (D.holder key.of).s.1)
    (d dth b) (π : Pads G) (v : OwnB) (y : Rest) :
    let row := (G.cls key.home).row; let A := O (.a key.rho); let a := bothBatch O D P key nb h o b d π dth v
    realBatch (D.plus O n) P key A (drawnBatch row P h o (κ - v.1, y.2.2.2.1, b,
      fun i => (shiftW row A (o.map (stand P h)) b d i - v.2 i, (y.2.2.2.2.2 i).1)))
      (π.1 + fan h fun j => weight Moulin.Fp P j • c j, π.2 + fan h fun j => weight Fq P j • c' j) (update dth h (uncurry d)) =
      (a.1, a.2.plus O (setRest n D.1.s.runs.length y)) := by
  intro row A a
  obtain ⟨h1, ho, h2, ht, -⟩ := canBatch_some hc
  have hh := mem_sdiff.1 (lead_mem h1)
  have hk := (has_key f h1 ht).lt
  have hr : D.1.s.runs.length < G.runs := by have := f.counts; unfold Setup.runs; omega
  have hb (i : Tn) (z : Attempt Moulin.Fp) (hz : (o.map (stand P h)).attempts i = some z) : i.1.val < nb := by
    obtain ⟨z', hz', -⟩ := Option.map_eq_some_iff.1 hz
    exact (((hU G x).1 _ _ _ ho).2 i z' hz').1
  obtain ⟨k1, k2, k3⟩ := known_batch (O := O) (P := P) (nb := nb) (h := h) (o := o) b d π dth v hk n _
    (setRest_tk n (r := D.1.s.runs.length) y)
  have hy := setRest_rest n hr y
  refine Prod.ext (congrArg some (funext fun j => if_ctx_congr Iff.rfl
      (fun hj => congrArg some (congrArg₂ (First.mk · · 0) ?_ (funext fun i => ?_))) fun _ => rfl))
    ((grows_batch b d π dth v f hk n y).plus (fun _ hr => update_of_ne hr _ _) (fun _ _ => rfl) (fun j => ?_) fun j => ?_)
  · rw [State.entry, State.entry, (h3 j).1, padded h1 h4 π.1 _ hj]
    simp only [drawnBatch]
    split_ifs
    · simp only [Loading.plus]; abel
    · rw [add_zero]
  · by_cases hj : j = h
    · subst hj
      cases hz : (o.map (stand P j)).attempts i with
      | none => simp only [drawnBatch, if_true, hz, Option.map_none]
      | some z =>
        simp only [drawnBatch, if_true, hz, Option.map_some, update_self, if_pos (hb i z hz)]
        exact congrArg (fun t : Third => some (t.sent, t.e)) (third_ruled row A b d hI hz _ v.2 fun i => (y.2.2.2.2.2 i).1)
    · simp only [drawnBatch, if_neg hj, update_of_ne hj]
      rfl
  · refine (congrFun (update_self _ _ _) j).trans ?_
    have e1 : a.2.1.s.place D.1.s.runs.length j = _ := congrFun (update_self _ _ _) j
    rw [e1, show lead (Run.batch P key).parties = some h from h1, member_rest _ (v := (0, y)) hy]
    by_cases hj : j = h
    · subst hj
      simp only [drawnBatch, if_true, if_neg hh.2, if_pos hh.1, update_self]
      rw [(h3 j).2, padded h1 h5 π.2 _ (lead_mem h1), if_pos rfl, ← k1, hκ, ← k2]
      exact (entered_lead hI _ (0, y) _ _ A _ b d v.2 (fun i z hz => try_batch b d π dth v f hk (hb i z hz)) k3).symm
    · simp only [drawnBatch, if_neg hj, Option.some.injEq, if_neg (Ne.symm hj), update_of_ne hj]
      split_ifs with h6 h7
      · rfl
      · rw [(h3 j).2, padded h1 h5 π.2 _ (mem_sdiff.2 ⟨h7, h6⟩), if_neg hj, add_zero]
      · rfl
  · exact (Duo.plus_held_none O n (List.getElem?_eq_none le_rfl) j).trans (add_zero _).symm
theorem order_batch {α β γ δ ε ζ : Type} (p : PMF α) (p' : PMF β) (p'' : PMF γ) (q' : PMF δ) (r : PMF ε) (s : PMF ζ)
    (g : α → β → γ → δ → ε → ζ → ℝ≥0∞) :
    (avg p fun a => avg p' fun b => avg p'' fun c => avg q' fun d => avg r fun e => avg s fun x => g a b c d e x) =
      avg s fun x => avg p fun a => avg p' fun b => avg p'' fun c => avg q' fun d => avg r fun e => g a b c d e x := by
  simp only [mean_comm _ s]
end MoulinUnaided.Box.Gate

namespace MoulinUnaided.Box
open MoulinUnaided.Box.Gate Shared.Games Common
theorem couplesBatch (hB : BatchGives) (hU : Untied) (hC : Curves) (hI : Inverts) : CouplesBatch :=
    fun G O D hG f P key nb x F _ => by
  refine le_add_right (le_of_eq ?_)
  cases hc : D.1.s.canBatch P key nb x with
  | none => rw [both_batch_none hc]; exact congrArg _ (funext fun n => answer_batch_none (s := D.plus O n) hc F)
  | some z =>
    obtain ⟨h, o⟩ := z
    obtain ⟨h1, -, h2, ht, -⟩ := canBatch_some hc
    have hr : D.1.s.runs.length < G.runs := by have := f.counts; unfold Setup.runs; omega
    refine Eq.trans ?_ (congrArg (avg _) (funext fun r => redraw_rest hr _)).symm
    rw [both_batch f hc, order_batch]
    refine congrArg _ (funext fun n => ?_)
    obtain ⟨ψ, ψq, hs⟩ := record_shares (has_key f h1 ht) n
    rw [answer_batch (s := D.plus O n) hB hc]
    refine congrArg _ (funext fun d => congrArg _ (funext fun dth => ?_))
    simp only [mean_join]
    exact mean_via (freeBatch _ (fun b => shiftW (G.cls key.home).row (O (.a key.rho)) (o.map (stand P h)) b d) (_, _))
      fun a => congrArg F (batch_point hI hU f hc n rfl hs ((hC.1 G key.home _ hG).2.2 _ ψ P ht.1 ht.2.1)
        ((hC.2 G key.home _ hG).2.2 _ ψq P ht.1 ht.2.1) d dth _ _ _ _)
end MoulinUnaided.Box
