import Freshet.Dealing.Proof.RealLazy.Prep
import Freshet.Dealing.Proof.RealLazy.Take
/-! # Spares (`SparesStep`)

The real game shows each spare lot of an honest counted dealer from its coins and `G_draw`, all read at the deal. The lazy
game draws the lot and a seed from their hidden points, which hold the same values. -/
noncomputable section
namespace Freshet.Dealing.RealLazy
open Common ShortLived Classical Finset Function

variable {G : Setting}
theorem foldl_inner {ι κ γ : Type} [DecidableEq ι] [DecidableEq κ] (c : κ → Prop) [DecidablePred c] (v : κ → γ) (i : ι)
    (L : List κ) (acc : ι → κ → γ) :
    L.foldl (fun acc b => if c b then update acc i (update (acc i) b (v b)) else acc) acc =
      fun i' b => if i' = i ∧ b ∈ L ∧ c b then v b else acc i' b := by
  induction L generalizing acc with
  | nil => simp
  | cons b L ih =>
    rw [List.foldl_cons, ih]
    funext i' b'
    by_cases h : i' = i ∧ b' ∈ L ∧ c b'
    · rw [if_pos h, if_pos ⟨h.1, List.mem_cons_of_mem _ h.2.1, h.2.2⟩]
    · rw [if_neg h]
      by_cases hb : c b
      · rw [if_pos hb, upd2_apply]
        by_cases e : i' = i ∧ b' = b
        · obtain ⟨rfl, rfl⟩ := e; simp [hb]
        · rw [if_neg e, if_neg]
          rintro ⟨h1, h2, h3⟩
          exact (List.mem_cons.1 h2).elim (fun h2 => e ⟨h1, h2⟩) fun h2 => h ⟨h1, h2, h3⟩
      · rw [if_neg hb, if_neg]
        rintro ⟨h1, h2, h3⟩
        exact (List.mem_cons.1 h2).elim (fun h2 => hb (h2 ▸ h3)) fun h2 => h ⟨h1, h2, h3⟩
theorem foldl_outer {ι κ γ : Type} [DecidableEq ι] (c : ι → κ → Prop) [∀ i, DecidablePred (c i)] (v : ι → κ → γ)
    (L : List ι) (acc : ι → κ → γ) :
    L.foldl (fun acc i => fun i' b => if i' = i ∧ c i b then v i b else acc i' b) acc =
      fun i b => if i ∈ L ∧ c i b then v i b else acc i b := by
  induction L generalizing acc with
  | nil => simp
  | cons j L ih =>
    rw [List.foldl_cons, ih]
    funext i b
    by_cases h : i ∈ L ∧ c i b
    · rw [if_pos h, if_pos ⟨List.mem_cons_of_mem _ h.1, h.2⟩]
    · rw [if_neg h]
      by_cases e : i = j ∧ c j b
      · obtain ⟨rfl, e⟩ := e; simp [e]
      · rw [if_neg e, if_neg]
        rintro ⟨h1, h2⟩
        exact (List.mem_cons.1 h1).elim (fun h1 => e ⟨h1, h1 ▸ h2⟩) fun h1 => h ⟨h1, h2⟩

/-- The reply of spares under deal `d`, from the records. -/
def sparesOf (W : Fin G.U → Party G → Rec G) (κ : Fin G.U) (d : Deal G) (i : Party G) (b : Lot G) :
    Option (Pair × Op × Op) := if i ∉ G.C ∧ d.Spare i b then some (spareOf (W κ i) b) else none
/-- The lazy game's loop over the spares shows the records' values. -/
theorem keep_spares (a : Rho × Mat) {W T} (κ : Fin G.U) (d : Deal G) :
    Keep a.2 W T (fun st => ∀ i ∈ d.counted, i ∉ G.C → st.sent κ i ≠ none)
      ((List.finRange G.N).foldlM (fun acc i => (List.finRange G.Λ).foldlM (fun acc b =>
        if i ∉ G.C ∧ d.Spare i b then showSpare κ a i b acc else pure acc) acc) fun _ _ => none)
      fun v _ => v = sparesOf W κ d := by
  have hL : Lasts fun st : LState G => ∀ i ∈ d.counted, i ∉ G.C → st.sent κ i ≠ none :=
    fun _ _ a h i hi hc => by rw [a.sent]; exact h i hi hc
  refine (Keep.foldlM (g := fun acc i => fun i' b => if i' = i ∧ (i ∉ G.C ∧ d.Spare i b) then
    some (spareOf (W κ i) b) else acc i' b) hL (fun acc i => ?_) _ _).mono (fun _ e => e) hL fun v _ _ e => ?_
  · refine (Keep.foldlM (g := fun acc b => if i ∉ G.C ∧ d.Spare i b then
      update acc i (update (acc i) b (some (spareOf (W κ i) b))) else acc) hL (fun acc b => ?_) _ _).mono (fun _ e => e) hL
      fun v _ _ e => ?_
    · split_ifs with hc
      · exact fun t ht hp r hr => relE_showSpare ht (hp i hc.2.1 hc.1) hr
      · exact Keep.pure fun _ _ _ => rfl
    · rw [e, foldl_inner]; simp only [List.mem_finRange, true_and]
  · rw [e, foldl_outer (fun i b => i ∉ G.C ∧ d.Spare i b)]
    funext i b; simp only [List.mem_finRange, true_and, sparesOf]

/-- **Spares** give one reply in both games and keep the relation. -/
theorem sparesStep (hG : G.Valid) : SparesStep G := by
  intro a W u t κ l h hl
  obtain ⟨H, hH⟩ := h.state
  have sent : ∀ d, (u.1.proc κ l).deal = some d → ∀ i ∈ d.counted, i ∉ G.C → t.1.sent κ i ≠ none := fun d hd i hi hc => by
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (h.inv.took κ l d hd i hi)
    exact (h.dealt κ i).1 (h.got κ l i x hc hx).1
  let v : Option (Party G → Lot G → Option (Pair × Op × Op)) := match (u.1.proc κ l).deal with
    | some d => if u.1.HoldsDeal κ l d then some (sparesOf W κ d) else none
    | none => none
  have real : Knows Point.law u.2 (act u.1 κ l a .spares) (v, u.1) := by
    simp only [act, v]
    cases hd : (u.1.proc κ l).deal with
    | none => exact Knows.pure _
    | some d =>
      dsimp only
      split_ifs
      · refine (Knows.each fun i => Knows.each fun b => ?_).bind (Knows.pure _)
        unfold sparesOf
        split_ifs with hc
        · obtain ⟨snt, hs⟩ := Option.ne_none_iff_exists'.1 (sent d hd i hc.2.1 hc.1)
          obtain ⟨-, -, hR, -⟩ := h.tabs.dealt κ i snt hs
          exact (Knows.call hR.coins).bind ((hR.knows_lot b).bind (Knows.pure _))
        · exact Knows.pure _
      · exact Knows.pure _
  have lazy : Keep a.2 W u.2 (Adv t.1) (lazyAct κ a l .spares) fun r _ => r = v := by
    refine (keep_ensureSession hG κ).bind (lasts_adv _) fun _ => Keep.get_bind fun st0 ⟨e, _⟩ => ?_
    have hs : st0.s = u.1.reHold H := e.s.trans hH
    have hd : (st0.s.proc κ l).deal = (u.1.proc κ l).deal := by rw [hs]; rfl
    simp only [v]
    rw [hd]
    cases hd' : (u.1.proc κ l).deal with
    | none => exact Keep.pure fun _ _ _ => rfl
    | some d =>
      dsimp only
      rw [hs, reHold_holdsDeal]
      split_ifs
      · refine Keep.bind ((keep_spares a κ d).mono (fun st e' i hi hc => ?_) (lasts_adv _) fun _ _ _ e => e) (lasts_adv _)
          fun w => Keep.pure fun _ _ e => by rw [e.2]
        rw [e'.sent, e.sent]; exact sent d hd' i hi hc
      · exact Keep.pure fun _ _ _ => rfl
  rw [show lawWith orc _ _ = _ from real]
  refine Cp.pure_left fun r hr => Or.inr ?_
  obtain ⟨h1, h2, h3⟩ := lazy t h.tabs (Adv.refl _) r hr
  exact ⟨h3.symm, h1, h2.s ▸ h.state, h2.sent ▸ h.dealt, h.inv, h.got⟩
end Freshet.Dealing.RealLazy
