import RobustTables.Proof.Luck.Base

/-! # The errors of a dispute stand once the items of its list are named -/
noncomputable section
namespace RobustTables.Luck.Row
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open Firm
open scoped ENNReal
variable {p : Profile} {X : Firm p}

variable (C' : Finset p.Party)
/-- Two settings with values that agree on all that a list reads. -/
structure Alike (l : Listing p) (σ σ' : Setting X.R) (o o' : Values X.R) : Prop where
  key : σ.key = σ'.key
  chals : σ.chals = σ'.chals
  gram : o.gram = o'.gram
  coin : σ.named (.coin l.coin) = σ'.named (.coin l.coin)
  toss : o.toss l.coin = o'.toss l.coin
  attempt : ∀ x ∈ l.positions, σ.named (.attempt x.attempt) = σ'.named (.attempt x.attempt) ∧ o.second x.attempt = o'.second x.attempt
  kit : ∀ x ∈ l.positions, σ.named (.kit x.kit) = σ'.named (.kit x.kit) ∧ o.mask x.kit = o'.mask x.kit ∧ o.bit x.kit = o'.bit x.kit
theorem position_mem {v : View p} {i : ℕ} (h : i < v.list.positions.length) : position v i ∈ v.list.positions := by
  unfold position; rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h
theorem done_le (v : View p) : done v ≤ (v.steps.map (·.2)).sum :=
  ((List.dropLast_sublist _).map _).sum_le_sum fun _ _ => Nat.zero_le _
theorem proper_upTo {v : View p} (h : Proper v) (n : ℕ) : Proper (upTo v n) :=
  le_trans (((List.take_sublist _ _).map _).sum_le_sum fun _ _ => Nat.zero_le _) h
variable {σ σ' : Setting X.R} {o o' : Values X.R}
theorem masked_eq {v : View p} (h : Alike v.list σ σ' o o') {i : ℕ} (hi : i < v.list.positions.length) (j : p.Party) :
    σ.masked C' v o i j = σ'.masked C' v o' i j := by
  have a := h.attempt _ (position_mem hi); have k := h.kit _ (position_mem hi)
  simp only [Setting.masked, Setting.attempt, Setting.kit, h.key, h.chals, h.gram, a.1, a.2, k.1, k.2.1]
theorem step_eq {v : View p} (h : Alike v.list σ σ' o o') (hv : Proper v) (s : Secrets X.R) (j : p.Party) :
    (Label.step v).gather j (term C' σ o 0 s j (.step v)) = (Label.step v).gather j (term C' σ' o' 0 s j (.step v)) := by
  have d : done v ≤ v.list.positions.length := (done_le v).trans hv
  have kit {i : ℕ} (hi : i < v.list.positions.length) : σ.kit v i = σ'.kit v i := (h.kit _ (position_mem hi)).1
  refine Prod.ext (funext fun l => ?_) (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun l => ?_) (funext fun i => funext fun l => ?_)))
  · simp only [Label.gather, term, Setting.coin, h.coin, h.toss]
  · simp only [Label.gather, term]
    split
    next m => rw [masked_eq C' h (m.2.trans_le hv)]
    next => rfl
  · simp only [Label.gather, term]
    split
    next m =>
      rw [kit (m.1.trans_le d)]
      refine congrArg _ (congrArg _ (sum_congr rfl fun i hi => ?_))
      have r : i.val < v.list.positions.length := (mem_filter.1 hi).2.2.trans_le d
      rw [kit r, masked_eq C' h r]
    next => rfl
  · simp only [Label.gather, term]
    split
    next m => have r : i.val < v.list.positions.length := m.1.2.trans_le d; rw [kit r, (h.kit _ (position_mem r)).2.2]
    next => rfl
theorem gathered_eq {v : View p} (h : Alike v.list σ σ' o o') (hv : Proper v) (s : Secrets X.R) (j : p.Party) :
    gathered j v (term C' σ o 0 s j) = gathered j v (term C' σ' o' 0 s j) := by
  unfold gathered trail
  simp only [List.map_cons, List.map_map]
  congr 2
  · simp only [Label.gather, term, h.coin, h.toss]
  · refine List.map_congr_left fun n _ => ?_
    exact congrArg (spread (.step (upTo v n))) (step_eq C' (v := upTo v n) h (proper_upTo hv n) s j)
theorem errors_eq {C : Finset p.Party} {key : Key} {s t : X.State} (hs : Sane C key s) (l : Later s t) {d : X.Dispute} (hd : s.1.Set d.view.list)
    (hv : Proper d.view) (u : Secrets X.R) : errors C' key t.1 t.2.2 u d = errors C' key s.1 s.2.2 u d := by
  have names {y} (h : s.1.names y ≠ none) : t.1.names y = s.1.names y := by
    obtain ⟨m, e⟩ := Option.ne_none_iff_exists'.1 h; rw [e, l.names y m e]
  have at' {y} (h : s.1.names y ≠ none) : (t.1.desk key).at' y = (s.1.desk key).at' y := by simp only [Desk.at', Front.desk, names h]
  have att (x) (hx : x ∈ d.view.list.positions) : s.1.names (some (.attempt x.attempt)) ≠ none :=
    hd.2 _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨x, hx, by simp⟩))
  have kit (x) (hx : x ∈ d.view.list.positions) : s.1.names (some (.kit x.kit)) ≠ none :=
    hd.2 _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨x, hx, by simp⟩))
  have coin := hd.2 _ List.mem_cons_self
  have a : Alike d.view.list ((t.1.desk key).setting d.chals) ((s.1.desk key).setting d.chals) (values key t.2.2) (values key s.2.2) :=
    ⟨at' hd.1, rfl, rfl, at' coin, by simp only [values, l.coins _ (hs.named _ coin)],
      fun x hx => ⟨at' (att x hx), by simp only [values, l.nonces _ (hs.named _ (att x hx))]⟩,
      fun x hx => ⟨at' (kit x hx), by simp only [values, l.kits _ (hs.named _ (kit x hx))], by simp only [values, l.kits _ (hs.named _ (kit x hx))]⟩⟩
  simp only [errors, terms, gathered_eq C' a hv]
theorem set_later {s t : X.State} (l : Later s t) {L : Listing p} (h : s.1.Set L) : t.1.Set L := by
  have names {y} (h : s.1.names y ≠ none) : t.1.names y ≠ none := by
    obtain ⟨m, e⟩ := Option.ne_none_iff_exists'.1 h; rw [l.names y m e]; simp
  exact ⟨names h.1, fun y hy => names (h.2 y hy)⟩

end RobustTables.Luck.Row
