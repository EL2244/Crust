import MoulinTables.Proof.Wire.Ends.Defs
import MoulinCores.Proof.Wire.Relay.Sem
import Common.Ladder.Proof.Each

/-! # Tools for the step to the real board: draws made ahead, shares, and what a message reads -/
noncomputable section
namespace MoulinTables.Wire.Ends.Real
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores (Chal)
open scoped ENNReal

/-! ## Draws made ahead -/
section Ahead
variable {Q α υ τ : Type} {A : Q → Type}
/-- If each answer of `G`, completed by `κ`, is an answer of `H` on a completed state, then so are whole runs. -/
theorem ahead {G : (x : Q) → υ → PMF (A x × υ)} {H : (x : Q) → τ → PMF (A x × τ)} {κ : υ → PMF τ} {I : υ → Prop}
    (keep : ∀ x u, I u → ∀ r ∈ (G x u).support, I r.2)
    (h : ∀ x u, I u → ∀ F : A x × τ → ℝ≥0∞, mean (G x u) (fun r => mean (κ r.2) fun t => F (r.1, t)) = mean (κ u) fun t => mean (H x t) F)
    (φ : α × τ → ℝ≥0∞) (D : Prog Q A α) (u : υ) (i : I u) :
    mean (lawWith G D u) (fun r => mean (κ r.2) fun t => φ (r.1, t)) = mean (κ u) fun t => mean (lawWith H D t) φ := by
  induction D generalizing u with
  | ret a => simp only [lawWith, mean_pure]
  | draw p k ih =>
    simp only [lawWith, mean_bind]
    rw [mean_comm (κ u) p]
    exact mean_congr _ fun b _ => ih b u i
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    exact (mean_congr _ fun r hr => ih r.1 r.2 (keep x u i r hr)).trans (h x u i fun y => mean (lawWith H (k y.1) y.2) φ)

variable {β : Type}
/-- Draws the entries of `y` that `L` names from `ν`. -/
def fill (ν : ℕ → PMF β) (y : ℕ → β) : List ℕ → PMF (ℕ → β)
  | [] => .pure y
  | a :: L => (fill ν y L).bind fun z => (ν a).map (update z a)
theorem fill_congr {ν ν' : ℕ → PMF β} {y : ℕ → β} {L : List ℕ} (h : ∀ a ∈ L, ν a = ν' a) : fill ν y L = fill ν' y L := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [fill, fill, ih fun b hb => h b (List.mem_cons_of_mem _ hb), h a List.mem_cons_self]
theorem fill_update (ν : ℕ → PMF β) (y : ℕ → β) (a : ℕ) (v : β) {L : List ℕ} (h : a ∉ L) :
    fill ν (update y a v) L = (fill ν y L).map (update · a v) := by
  induction L with
  | nil => simp [fill, PMF.pure_map]
  | cons b L ih =>
    have ne : b ≠ a := fun e => h (e ▸ List.mem_cons_self)
    rw [fill, fill, ih fun e => h (List.mem_cons_of_mem _ e), PMF.bind_map, PMF.map_bind]
    refine congrArg _ (funext fun z => ?_)
    simp only [comp_apply, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun w => update_comm ne.symm ..)
/-- A named entry may be drawn last. -/
theorem fill_last (ν : ℕ → PMF β) (y : ℕ → β) {a : ℕ} {L : List ℕ} (n : L.Nodup) (h : a ∈ L) :
    fill ν y L = (fill ν y (L.erase a)).bind fun z => (ν a).map (update z a) := by
  induction L with
  | nil => cases h
  | cons b L ih =>
    by_cases e : b = a
    · subst e; rw [List.erase_cons_head]; rfl
    · rw [List.erase_cons_tail (by simpa using e), fill, fill, ih (List.nodup_cons.1 n).2 ((List.mem_cons.1 h).resolve_left (Ne.symm e)),
        PMF.bind_bind, PMF.bind_bind]
      refine congrArg _ (funext fun z => ?_)
      simp only [PMF.bind_map, ← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind, comp_def]
      rw [PMF.bind_comm]
      exact congrArg _ (funext fun u => congrArg _ (funext fun w => by rw [update_comm e]))
end Ahead

variable {p : Profile} {R : Rings p} (C C' : Finset p.Party)

/-! ## Shares and noise -/
theorem share_eq {V P : Type} [CommRing V] [CommRing P] (π : Points p.Party P) (up : V →+* P) (pr : P →+ V)
    (lin : ∀ c y, pr (up c * y) = c * pr y) (s w : P) (k : ℕ) (x : ℤ) (y : p.Party → P) (j : p.Party) :
    pr (w * k * π.fill s C' x y j) = pr (w * π.phi s C' (π.x j)) * k * x + pr (w * k * π.fill s C' ((0 : ℤ) : P) y j) := by
  have : w * k * π.fill s C' x y j = up (k * x) * (w * π.phi s C' (π.x j)) + w * k * π.fill s C' ((0 : ℤ) : P) y j := by
    simp only [Points.fill, map_mul, map_natCast, map_intCast, Int.cast_zero]; ring
  rw [this, map_add, lin]; ring
/-- The entries on the panels of `j`. -/
def cut (a : Name) (j : p.Party) (y : Pair) : Pair :=
  (fun i => if j ∈ p.wide a i then y.1 i else 0, fun i => if j ∈ p.narrow a i then y.2 i else 0)
theorem each_cut {n : ℕ} (P : Fin n → Prop) [DecidablePred P] (f : Fin n → PMF ℤ) :
    each n (fun i => if P i then f i else pure 0) = (each n f).map fun v i => if P i then v i else 0 := by
  rw [← Ladder.each_map n f fun i v => if P i then v else 0]
  refine congrArg _ (funext fun i => ?_)
  split
  · exact (PMF.map_id _).symm
  · exact (PMF.map_const _ _).symm
theorem noise_cut {ε : ℝ} (hR : R.Ok ε) (m : Named R) (a : Name) (x : Pair) (j : p.Party) :
    (m.split C' a).noise a x j = (m.noise C' a x j).map (cut a j) := by
  have e₁ (i) : (m.split C' a).unit₁ j i * Row.three.k₁ * x.1 i + (m.split C' a).base₁ j i = m.share₁ C' a x.1 j i :=
    (share_eq C' R.pts₁ R.up₁ R.pr₁ hR.linear.1 ..).symm
  have e₂ (i) : (m.split C' a).unit₂ j i * Row.three.k₂ * x.2 i + (m.split C' a).base₂ j i = m.share₂ C' a x.2 j i :=
    (share_eq C' R.pts₂ R.up₂ R.pr₂ hR.linear.2.2.1 ..).symm
  simp only [Split.noise, Named.noise, indep₂, e₁, e₂, each_cut]
  simp only [bind, pure, PMF.map_bind, PMF.bind_map, PMF.pure_map, comp_def]
  rfl

/-! ## What a message reads -/
theorem send_cut (σ : Setting R) (o : Values R) (y : Pair) (j a) :
    send C C' σ o (cut a j y) j (.commit a) = send C C' σ o y j (.commit a) := by
  have e (s) (pads : Sym2 p.Party → Label.Msg R (.commit a)) : (Label.gather j (.commit a) fun O => term C' σ o (cut a j y) s j (.commit a) O + ∑ i ∈ (O \ C).erase j, signed j i (pads s(j, i))) =
      Label.gather j (.commit a) fun O => term C' σ o y s j (.commit a) O + ∑ i ∈ (O \ C).erase j, signed j i (pads s(j, i)) := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp only [Label.gather] <;> refine if_ctx_congr Iff.rfl (fun h => ?_) fun _ => rfl
    all_goals simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.sub_apply, term, cut, modq, if_pos h]
  simp only [send]
  exact congrArg _ (funext fun s => congrArg _ (funext fun pads => by rw [e]))
theorem send_commit (key : Key) (W : Desk R) (V : Vault p) (y : p.Party → Pair) (j a) :
    send C C' (commitJob W V y a).setting (commitJob W V y a).values (y j) j (.commit a) =
      send C C' (W.setting []) (values key V) (y j) j (.commit a) := by
  simp only [send, term, commitJob, if_true, Desk.setting, values, locked, streams]
theorem send_list (key : Key) (W : Desk R) (V : Vault p) (j) (l : Listing p) (chals) :
    send C C' (listJob key W V l chals).setting (listJob key W V l chals).values 0 j (.list l) =
      send C C' (W.setting chals) (values key V) 0 j (.list l) := by
  simp only [send, term, listJob, Names, true_or, if_true, Desk.setting, locked, streams]
theorem names_at {v : View p} {i : ℕ} (h : i < v.list.positions.length) :
    Names v.list (.attempt (position v i).attempt) ∧ Names v.list (.kit (position v i).kit) := by
  have m : position v i ∈ v.list.positions := by rw [position, List.getD_eq_getElem _ _ h]; exact List.getElem_mem _
  exact ⟨.inr (List.mem_flatMap.2 ⟨_, m, by simp⟩), .inr (List.mem_flatMap.2 ⟨_, m, by simp⟩)⟩
theorem sum_dropLast_le (l : List ℕ) : l.dropLast.sum ≤ l.sum := (List.dropLast_sublist l).sum_le_sum fun _ _ => Nat.zero_le _
theorem done_le (v : View p) : done v ≤ (v.steps.map (·.2)).sum := by rw [done, List.map_dropLast]; exact sum_dropLast_le _
theorem starts_lt (l : List ℕ) : ∀ s, ∀ n ∈ starts s l, n < s + l.sum := by
  induction l with
  | nil => intro s n h; cases h
  | cons a l ih =>
    intro s n h
    rw [starts, List.mem_append] at h
    rw [List.sum_cons]
    rcases h with h | h
    · split at h
      · cases h
      · have := List.mem_singleton.1 h; omega
    · have := ih _ n h; omega
theorem send_step (key : Key) (W : Desk R) (V : Vault p) (j) (v : View p) (chals) (h : (v.steps.map (·.2)).sum ≤ v.list.positions.length) :
    send C C' (listJob key W V v.list chals).setting (listJob key W V v.list chals).values 0 j (.step v) =
      send C C' (W.setting chals) (values key V) 0 j (.step v) := by
  set J := listJob key W V v.list chals
  set σ := W.setting chals
  have d := done_le v
  have coin : J.setting.coin v = σ.coin v := if_pos (.inl rfl)
  have toss : J.values.toss v.list.coin = (values key V).toss v.list.coin := if_pos rfl
  have kit {i} (hi : i < v.list.positions.length) : J.setting.kit v i = σ.kit v i := if_pos (names_at hi).2
  have att {i} (hi : i < v.list.positions.length) : J.setting.attempt v i = σ.attempt v i := if_pos (names_at hi).1
  have msk {i} (hi : i < v.list.positions.length) (l) : J.setting.masked C' v J.values i l = σ.masked C' v (values key V) i l := by
    simp only [Setting.masked, kit hi, att hi]
    simp only [J, σ, listJob, if_pos (names_at hi).1, if_pos (names_at hi).2, Desk.setting]
  have bit {i} (hi : i < v.list.positions.length) : J.values.bit (position v i).kit = (values key V).bit (position v i).kit :=
    if_pos (names_at hi).2
  have rsp {i} (hi : i < v.list.positions.length) : J.setting.response C' v J.values i j = σ.response C' v (values key V) i j := by
    simp only [Setting.response, att hi]
    simp only [J, σ, listJob, if_pos (names_at hi).1, Desk.setting]
  have chain (s) {i : Fin 16} (hi : Released v i) : J.setting.chain C' v s i j = σ.chain C' v s i j := by
    have := hi.2
    simp only [Setting.chain, coin]
    refine congrArg _ (congrArg₂ _ (if_congr Iff.rfl (List.map_congr_left fun n hn => ?_) rfl) (List.map_congr_left fun n hn => ?_))
    · have := starts_lt _ _ n hn
      rw [kit (by rw [done] at d; omega)]
    · rw [kit (by have := List.mem_range.1 hn; omega)]
  have e (s) (pads : Sym2 p.Party → Label.Msg R (.step v)) :
      (Label.gather j (.step v) fun O => term C' J.setting J.values 0 s j (.step v) O + ∑ i ∈ (O \ C).erase j, signed j i (pads s(j, i))) =
      Label.gather j (.step v) fun O => term C' σ (values key V) 0 s j (.step v) O + ∑ i ∈ (O \ C).erase j, signed j i (pads s(j, i)) := by
    simp only [Label.gather]
    refine Prod.ext (funext fun l => ?_) (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun l => ?_) (funext₂ fun i l => ?_))) <;>
      dsimp only <;> split <;> try rfl
    all_goals rename_i hh; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, term]
    · rw [coin, toss]
    · rw [msk (hh.2.trans_le h)]
    · rw [kit (by omega), sum_congr rfl fun i hi => ?_]
      have := (mem_filter.1 hi).2.2
      rw [kit (by omega), msk (by omega)]
    · have := hh.1.2
      rw [kit (by omega), bit (by omega)]
  have lk (s) : locked (Q := Bytes) (A := fun _ => Out) C' J.setting J.values s j (.step v) = locked C' σ (values key V) s j (.step v) := by
    simp only [locked]
    refine congrArg _ (funext fun i => if_ctx_congr Iff.rfl (fun hi => ?_) fun _ => rfl)
    have := hi.2; rw [rsp (by omega), kit (by omega)]
  have st (s) : streams (Q := Bytes) (A := fun _ => Out) C' J.setting s j (.step v) = streams C' σ s j (.step v) := by
    simp only [streams]
    refine congrArg _ (congrArg _ (funext fun i => if_ctx_congr Iff.rfl (fun hi => ?_) fun _ => rfl))
    rw [chain s hi]
  simp only [send]
  exact congrArg _ (funext fun s => congrArg _ (funext fun pads => by rw [e, lk, st]))

end MoulinTables.Wire.Ends.Real
