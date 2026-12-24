import Model.AB.Gen
/-! The vault over its runs as one program over H. -/
namespace E2E.AB.Fl
open MM Fields Classical Skel Skel.Dist Skel.Prog E2E.AD E2E.AL
open E2E.PB (PH Tb lz ex ofD kept ex_ret ex_ask ex_coin ex_map ex_ofD ex_mono kept_kinds E_iid_det)
attribute [local irreducible] unifT actV startV LR.corruption form stored shut
variable {α β : Type} {X : Explain} {N : Nat × Nat} {τ : Tb} {c : Nat}

abbrev LS := Tb × List (Option VS)
noncomputable def lowS (X : Explain) : Step LS LQA LAA := fun s q => match q with
  | .inl x => ((lz s.1 x).map fun r => ((.inl r.1 : LAA), r.2)).map fun r => (r.1, (r.2, s.2))
  | .inr q => ((vecStep (stV X) s.2 q).map fun r => ((.inr r.1 : LAA), r.2)).map fun r => (r.1, (s.1, r.2))
theorem low_eq (n : Nat) : (lowA (engV X) n).step = lowS X := funext fun _ => funext fun q => by cases q <;> rfl
def emb (c : Nat) (l : List VS) : List (Option VS) := l.map some ++ List.replicate c none
theorem emb_some {l : List VS} {n : Nat} {r} (e : l[n]? = some r) : (emb c l)[n]? = some (some r) := by
  rw [emb, List.getElem?_append_left (by rw [List.length_map]; exact (List.getElem?_eq_some_iff.1 e).1), List.getElem?_map, e]; rfl
theorem emb_none {l : List VS} {n : Nat} (e : l[n]? = none) : (emb c l)[n]? = none ∨ (emb c l)[n]? = some none := by
  rw [emb, List.getElem?_append_right (by rw [List.length_map]; exact List.getElem?_eq_none_iff.1 e), List.getElem?_replicate]
  split
  · exact .inr rfl
  · exact .inl rfl
theorem emb_set {l : List VS} {n : Nat} {r} (e : l[n]? = some r) (y : VS) : (emb c l).set n (some y) = emb c (l.set n y) := by
  rw [emb, emb, List.map_set, List.set_append_left _ _ (by rw [List.length_map]; exact (List.getElem?_eq_some_iff.1 e).1)]
theorem E_low (L : List (Option VS)) (n : Nat) (q : NQ) (G : LAA × LS → Rat) : (lowS X (τ, L) (.inr (n, q))).E G =
    match L[n]? with | none => 0 | some e => (stV X e q).E fun r => G (.inr r.1, (τ, L.set n r.2)) := by
  simp only [lowS, E_map, vecStep]
  cases L[n]? with
  | none => exact E_zero_dist _
  | some e => exact E_map _ _ _

theorem E_hash (P : PH α) (φ : α → β) (L : List (Option VS)) (G : β × LS → Rat) :
    ((liftE N ((liftL P).map φ)).run (lowS X) (τ, L)).E G = ex P τ fun x τ' => G (φ x, (τ', L)) := by
  induction P generalizing τ with
  | ret x => rw [ex_ret]; exact E_pure _ _
  | ask x k ih =>
    rw [ex_ask]; simp only [liftL, Prog.map, Prog.bind, liftE, upQ, run, lowS, E_bind, E_map]
    exact E_congr _ fun r => ih r.1
  | coin d k ih => rw [ex_coin]; simp only [liftL, Prog.map, Prog.bind, liftE, run, E_bind]; exact E_congr _ fun b => ih b
theorem E_act (j : Nat) (s : S1) (n : Nat) (x : RunIn) (G : (VA × VSt) × LS → Rat) :
    ((liftE N (callRun s.v n (Par.actor x) (.act x))).run (lowS X) (τ, emb c s.runs)).E G =
      (act1 none j s n x).E fun r => G ((r.1, r.2.v), (τ, emb c r.2.runs)) := by
  simp only [callRun, liftE, upQ, run, E_bind, E_low, act1]
  cases e : s.runs[n]? with
  | none => rcases emb_none (c := c) e with z | z <;> rw [z] <;> simp only [stV, E_zero_dist]
  | some r =>
    rw [emb_some e]
    simp only [stV, E_map, emb_set e]
    refine E_congr _ fun y => ?_
    obtain ⟨o, y⟩ := y
    cases o <;> exact E_pure _ _
theorem act_len {k j} {s : S1} {n x r} (h : (act1 k j s n x).Supp r) : r.2.v.kinds = s.v.kinds ∧ r.2.runs.length = s.runs.length := by
  unfold act1 at h
  split at h
  · exact (PB.supp_zero h).elim
  · obtain ⟨y, _, rfl⟩ := supp_map h
    exact ⟨kept_kinds .., List.length_set⟩
theorem E_corruption (pl : List (Nat × Id)) (l : List VS) (G : List Om × LS → Rat) (h0 : ∀ r, 0 ≤ G r) :
    ((corruptionAll pl).run (lowS X) (τ, emb c l)).E G ≤ G ((moves X trueT pl l).1, (τ, emb c (moves X trueT pl l).2)) := by
  induction pl generalizing l G with
  | nil => exact le_of_eq' (E_pure _ _)
  | cons x pl ih =>
    simp only [corruptionAll, run, E_bind, E_low]
    cases e : l[x.1]? with
    | none => rcases emb_none (c := c) e with z | z <;> rw [z] <;> simp only [stV, E_zero_dist] <;> exact h0 _
    | some r =>
      rw [emb_some e]
      simp only [stV]
      split
      · simp only [E_pure, E_run_map, emb_set e, moves, e]
        exact ih _ (fun u => G (_ :: u.1, u.2)) fun _ => h0 _
      · rw [E_zero_dist]; exact h0 _
theorem moves_len (T) (pl : List (Nat × Id)) (l : List VS) : (moves X T pl l).2.length = l.length := by
  induction pl generalizing l with
  | nil => rfl
  | cons x pl ih =>
    unfold moves; split
    · exact (ih _).trans List.length_set
    · exact ih _

def Rel (a : VSt × LS) (s : S1) (τ : Tb) : Prop := a.1 = s.v ∧ a.2.1 = τ ∧ (∃ c, a.2.2 = emb c s.runs) ∧ s.v.kinds.length = s.runs.length
theorem core_step (G : End) (E : Env) (j : Nat) {a : VSt × LS} {s : S1} (h : Rel a s τ) (q : VQA) (f : (VAA × VSt) × LS → Rat)
    (f' : VAA × S1 → Tb → Rat) (hf : ∀ y v u s' τ', Rel (v, u) s' τ' → f ((y, v), u) ≤ f' (y, s') τ') (h0 : ∀ r, 0 ≤ f r)
    (h0' : ∀ r τ, 0 ≤ f' r τ) : ((vaultA G E a.1 q).run (lowS X) a.2).E f ≤ ex (core1 X G E none j s q) τ f' := by
  obtain ⟨v, τ', L⟩ := a
  obtain ⟨e1, e2, ⟨c, e3⟩, hk⟩ := h
  dsimp only at e1 e2 e3
  subst e1 e2 e3
  have same : ∀ y (s' : S1) t, s'.runs = s.runs → s'.v.kinds = s.v.kinds → f ((y, s'.v), (t, emb c s.runs)) ≤ f' (y, s') t :=
    fun y s' t a b => hf _ _ _ _ _ ⟨rfl, rfl, ⟨c, by rw [a]⟩, by rw [a, b]; exact hk⟩
  have act : ∀ (s' : S1) N n x, s'.runs = s.runs → s'.v.kinds = s.v.kinds →
      ((liftE N (callRun s'.v n (Par.actor x) (.act x))).run (lowS X) (τ', emb c s.runs)).E (fun r => f ((.a r.1.1, r.1.2), r.2)) ≤
        (act1 none j s' n x).E fun r => f' (.a r.1, r.2) τ' := fun s' N n x a b => by
    rw [← a, E_act j]
    exact E_mono_supp fun r hr => hf _ _ _ _ _ ⟨rfl, rfl, ⟨c, rfl⟩, by rw [(act_len hr).1, (act_len hr).2, a, b]; exact hk⟩
  cases q with
  | corruption pl ps =>
    simp only [vaultA, core1, E_run_map, ex_ret]
    exact Rat.le_trans (E_corruption pl s.runs (fun r => f ((.opened r.1 (ps.map s.v.disk), s.v), r.2)) fun _ => h0 _)
      (hf _ _ _ _ _ ⟨rfl, rfl, ⟨c, rfl⟩, hk.trans (moves_len ..).symm⟩)
  | q x N =>
    simp only [vaultA, core1, E_run_map, ex_map]
    cases x with
    | hash x => simp only [vaultN, vault, coreQ, E_hash, ex_map]; exact ex_mono _ _ fun _ _ => same _ s _ rfl rfl
    | encResp n i I x => simp only [vaultN, vault, coreQ, E_hash, ex_map]; exact ex_mono _ _ fun _ _ => same _ s _ rfl rfl
    | forge n k M σ => simp only [vaultN, coreQ, E_hash, ex_map]; exact ex_mono _ _ fun _ _ => same _ s _ rfl rfl
    | form n i w => simp only [vaultN, vault, coreQ, liftE, run, E_pure, ex_ret]; exact same _ s _ rfl rfl
    | guess n p g => simp only [vaultN, vault, coreQ, liftE, run, E_pure, ex_ret]; exact same _ s _ rfl rfl
    | store n i p k d => simp only [vaultN, vault, coreQ, liftE, run, E_pure, ex_ret]; exact same _ (s.store n i p d) _ rfl rfl
    | reply n i x => simp only [coreQ, ex_ofD]; exact act s N n (.reply i x) rfl rfl
    | fin n i => simp only [coreQ, ex_ofD]; exact act s N n (.fin i) rfl rfl
    | peek n i l kn => simp only [coreQ, ex_ofD]; exact act s N n (.peek i ⟨l, kn, .nil⟩) rfl rfl
    | join n i l kn src => simp only [coreQ, ex_ofD]; exact act (s.join n i src) N n (.join i ⟨l, kn, s.src src⟩) rfl rfl
    | new R =>
      simp only [vaultN, vault, coreQ, ex_ofD, new1, callRun, liftE, upQ, run, E_bind, E_low, E_map]
      cases c with
      | zero =>
        rw [show (emb 0 s.runs)[s.v.kinds.length]? = none from List.getElem?_eq_none (by simp [emb, hk])]
        exact E_nonneg _ fun _ => h0' _ _
      | succ c =>
        rw [show (emb (c + 1) s.runs)[s.v.kinds.length]? = some none by
          rw [emb, List.getElem?_append_right (by simp [hk])]; simp [hk]]
        simp only [stV, E_map, liftE, run, E_pure]
        refine E_mono _ fun r => hf _ _ _ _ _ ⟨rfl, rfl, ⟨c, ?_⟩, by simp [hk]⟩
        show List.set _ _ _ = _
        rw [hk, emb, List.set_append_right _ _ (by simp)]
        simp [emb, List.replicate_succ]

variable (X) (G : End) (E : Env) (nC : Nat) (cap : Caps) (j : Nat)
noncomputable def gS : Step (VHA × (VSt × LS)) VQA VAA := (guardA G E nC cap (vaultSysA G E (engV X) cap.run)).step
theorem E_gS (s : VHA × (VSt × LS)) (q : VQA) (f : VAA × (VHA × (VSt × LS)) → Rat) : (gS X G E nC cap s q).E f =
    if LegalA G E nC cap s.1 q then ((vaultA G E s.2.1 q).run (lowS X) s.2.2).E fun r => f (r.1.1, ((q, r.1.1) :: s.1, (r.1.2, r.2)))
    else 0 := by
  have e : gS X G E nC cap s q = if LegalA G E nC cap s.1 q then
      (((vaultA G E s.2.1 q).run (lowS X) s.2.2).map fun r => (r.1.1, (r.1.2, r.2))).map fun r => (r.1, ((q, r.1) :: s.1, r.2))
      else .zero := by rw [← low_eq cap.run]; rfl
  rw [e]; split
  · simp only [E_map]
  · exact E_zero_dist _
theorem run_le (g : α → VHA → VSt → Rat) (h0 : ∀ a h v, 0 ≤ g a h v) (T : Prog VQA VAA α) (h : VHA) (a : VSt × LS) (s : S1) (τ : Tb)
    (r : Rel a s τ) : (T.run (gS X G E nC cap) (h, a)).E (fun r => g r.1 r.2.1 r.2.2.1) ≤
      ex (T.via (guarded G E nC cap (core1 X G E none j)) (h, s)) τ fun r _ => g r.1 r.2.1 r.2.2.v := by
  induction T generalizing h a s τ with
  | ret x => simp only [run, via, E_pure, ex_ret, r.1]; exact Rat.le_refl
  | coin d k ih => simp only [run, via, E_bind, ex_coin]; exact E_mono _ fun b => ih b h a s τ r
  | ask q k ih =>
    simp only [run, via, E_bind, PB.ex_bind, E_gS, ex_guarded]
    split
    · exact core_step G E j r q _ (fun y τ' => ex ((k y.1).via _ ((q, y.1) :: h, y.2)) τ' _) (fun y v u s' τ' z => ih y _ (v, u) s' τ' z)
        (fun _ => E_nonneg _ fun _ => h0 ..) fun _ _ => E_nonneg _ fun _ => h0 ..
    · exact Rat.le_refl
/-- For payoffs on output, history and vault. -/
theorem _root_.E2E.AB.flat_gen (g : α → VHA → VSt → Rat) (h0 : ∀ a h v, 0 ≤ g a h v) (T : Prog VQA VAA α) :
    ((guardA G E nC cap (vaultSysA G E (engV X) cap.run)).init.E fun s =>
      (T.run (guardA G E nC cap (vaultSysA G E (engV X) cap.run)).step s).E fun r => g r.1 r.2.1 r.2.2.1) ≤
      ((T.via (guarded G E nC cap (core1 X G E none j)) ([], {})).run lz []).E fun r => g r.1.1 r.1.2.1 r.1.2.2.v := by
  have i0 : ∀ F : VHA × (VSt × LS) → Rat, (guardA G E nC cap (vaultSysA G E (engV X) cap.run)).init.E F
      = F ([], (.init, ([], List.replicate cap.run none))) := fun F =>
    ((E_map _ _ _).trans (E_map _ _ _)).trans (((E_bind _ _ _).trans (E_pure _ _)).trans
      ((E_map _ _ _).trans (E_iid_det (d := (engV X).init) (x := none) (fun G => E_pure _ G) _ _)))
  exact Rat.le_trans (le_of_eq' (i0 _)) (run_le X G E nC cap j g h0 T [] _ {} [] ⟨rfl, rfl, ⟨cap.run, rfl⟩, rfl⟩)

end E2E.AB.Fl
