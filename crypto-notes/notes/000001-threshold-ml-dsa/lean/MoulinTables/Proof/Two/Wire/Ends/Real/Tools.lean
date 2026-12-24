import MoulinTables.Proof.Two.Wire.Ends.Defs
import MoulinTables.Proof.Wire.Ends.Real

/-! # Tools for the step to the real board in two rounds: shares, and what a message reads -/
noncomputable section
namespace MoulinTables.Two.Wire.Ends.Real
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores (Chal)
open MoulinTables.Wire.Ends.Real (share_eq each_cut sum_dropLast_le)
open scoped ENNReal
variable {p : Profile} {R : Rings p} (C C' : Finset p.Party)

/-! ## Shares and noise -/
/-- The entries on the panels of `j`. -/
def cut (a : Name) (j : p.Party) (y : Pair) : Pair :=
  (fun i => if j ∈ p.wide a i then y.1 i else 0, fun i => if j ∈ p.narrow a i then y.2 i else 0)
theorem noise_cut {ε : ℝ} (hR : R.Ok ε) (m : Named R) (a : Name) (x : Pair) (j : p.Party) :
    (m.split C' a).noise a x j = (m.noise C' a x j).map (cut a j) := by
  have e₁ (i) : (m.split C' a).unit₁ j i * p.row.k₁ * x.1 i + (m.split C' a).base₁ j i = m.share₁ C' a x.1 j i :=
    (share_eq (p := p.toProfile) C' R.pts₁ R.up₁ R.pr₁ hR.linear.1 ..).symm
  have e₂ (i) : (m.split C' a).unit₂ j i * p.row.k₂ * x.2 i + (m.split C' a).base₂ j i = m.share₂ C' a x.2 j i :=
    (share_eq (p := p.toProfile) C' R.pts₂ R.up₂ R.pr₂ hR.linear.2.2.1 ..).symm
  simp only [Split.noise, Named.noise, indep₂, e₁, e₂, each_cut]
  simp only [bind, pure, PMF.map_bind, PMF.bind_map, PMF.pure_map, comp_def]
  rfl

/-! ## What a message reads -/
theorem send_cut (σ : Setting R) (o : Values R) (y : Pair) (j a) :
    send C C' σ o (cut a j y) j (.commit a) = send C C' σ o y j (.commit a) := by
  have e (s) (pads : Sym2 p.Party → Label.Msg R (.commit a)) : (Label.gather j (.commit a) fun O => term C' σ o (cut a j y) s j (.commit a) O + ∑ i ∈ (O \ C).erase j, signed j i (pads s(j, i))) =
      Label.gather j (.commit a) fun O => term C' σ o y s j (.commit a) O + ∑ i ∈ (O \ C).erase j, signed j i (pads s(j, i)) := by
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) rfl) <;> simp only [Label.gather] <;>
      refine if_ctx_congr Iff.rfl (fun h => ?_) fun _ => rfl
    all_goals simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.sub_apply, term, cut, modq, if_pos h]
  simp only [send]
  exact congrArg _ (funext fun s => congrArg _ (funext fun pads => by rw [e]))
theorem send_commit (key : Key) (W : Desk R) (V : Vault p) (y : p.Party → Pair) (j a) :
    send C C' (commitJob key W V y a).setting (commitJob key W V y a).values (y j) j (.commit a) =
      send C C' (W.setting []) (values key V) (y j) j (.commit a) := by
  simp only [send, term, commitJob, only, if_true, Desk.setting, bare, streams]
theorem send_list (key : Key) (W : Desk R) (V : Vault p) (j) (l : Listing p) (chals) :
    send C C' (listJob key W V l chals).setting (listJob key W V l chals).values 0 j (.list l) =
      send C C' (W.setting chals) (values key V) 0 j (.list l) := by
  simp only [send, term, listJob, only, Names, true_or, if_true, Desk.setting, bare, streams]
theorem names_at {v : View p} {i : ℕ} (h : i < v.list.positions.length) : Names v.list (.attempt (attemptAt v i)) := by
  refine .inr ⟨_, ?_, rfl⟩
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem _
theorem send_step (key : Key) (W : Desk R) (V : Vault p) (j) (v : View p) (chals) (h : v.steps.sum ≤ v.list.positions.length) :
    send C C' (listJob key W V v.list chals).setting (listJob key W V v.list chals).values 0 j (.step v) =
      send C C' (W.setting chals) (values key V) 0 j (.step v) := by
  set J := listJob key W V v.list chals
  set σ := W.setting chals
  have coin : J.setting.coin v = σ.coin v := if_pos (.inl rfl)
  have toss : J.values.toss v.list.coin = (values key V).toss v.list.coin := if_pos (.inl rfl)
  have ch : J.setting.chals = σ.chals := rfl
  have att {i} (hi : i < v.list.positions.length) : J.setting.attempt v i = σ.attempt v i := if_pos (names_at hi)
  have sec {i} (hi : i < v.list.positions.length) : J.values.second (attemptAt v i) = (values key V).second (attemptAt v i) := if_pos (names_at hi)
  have grm {i} (hi : i < v.list.positions.length) : J.values.gram (attemptAt v i) = (values key V).gram (attemptAt v i) := if_pos (names_at hi)
  have msk {i} (hi : i < v.list.positions.length) : J.values.mask (attemptAt v i) = (values key V).mask (attemptAt v i) := if_pos (names_at hi)
  have rsp {i} (hi : i < v.list.positions.length) : J.setting.response C' v J.values i j = σ.response C' v (values key V) i j := by
    simp only [Setting.response, att hi]
    simp only [J, σ, listJob, only, if_pos (names_at hi), Desk.setting]
  have bun (s) {i} (hi : i < v.list.positions.length) (b) : J.setting.bunch C C' v s i j b = σ.bunch C C' v s i j b := by
    simp only [Setting.bunch, att hi]
  have chain (s) {i : Fin 16} (hi : Released v i) : J.setting.chain C C' v s i j = σ.chain C C' v s i j := by
    have := hi.2
    simp only [Setting.chain, coin]
    exact congrArg _ (List.map_congr_left fun n hn => bun s (by have := List.mem_range.1 hn; omega) _)
  have e (s) (pads : Sym2 p.Party → Label.Msg R (.step v)) :
      (Label.gather j (.step v) fun O => term C' J.setting J.values 0 s j (.step v) O + ∑ i ∈ (O \ C).erase j, signed j i (pads s(j, i))) =
      Label.gather j (.step v) fun O => term C' σ (values key V) 0 s j (.step v) O + ∑ i ∈ (O \ C).erase j, signed j i (pads s(j, i)) := by
    simp only [Label.gather]
    refine Prod.ext (funext fun l => ?_) (funext fun i => ?_) <;> dsimp only <;> split <;> try rfl
    all_goals rename_i hh; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, term]
    · rw [coin, toss]
    · have lt := hh.2.trans_le h
      rw [att lt, sec lt, grm lt, msk lt, ch]
  have lk (s) : bare (Q := Bytes) (A := fun _ => Out) C C' J.setting J.values s j (.step v) = bare C C' σ (values key V) s j (.step v) := by
    simp only [bare]
    refine congrArg _ (congrArg _ (funext fun i => if_ctx_congr Iff.rfl (fun hi => ?_) fun _ => rfl))
    have lt := hi.2.trans_le h
    rw [rsp lt, bun s lt]
  have st (s) : streams (Q := Bytes) (A := fun _ => Out) C C' J.setting s j (.step v) = streams C C' σ s j (.step v) := by
    simp only [streams]
    refine congrArg _ (congrArg _ (funext fun i => if_ctx_congr Iff.rfl (fun hi => ?_) fun _ => rfl))
    rw [chain s hi]
  simp only [send]
  exact congrArg _ (funext fun s => congrArg _ (funext fun pads => by rw [e, lk, st]))

end MoulinTables.Two.Wire.Ends.Real
