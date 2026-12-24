import RobustTables.Proof.Ends.Real.Defs

/-! # The noises of an attempt may be drawn at its first Commit, for any law of noise -/
noncomputable section
namespace RobustTables.Ends.Real.Early
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical
open MoulinTables.Wire.Ends (State Inv Keeps goes_stepped)
open MoulinTables.Wire.Ends.Real (low Both Noises hostBy commitBy plain wireHost Good Listed fill fill_congr fill_update fill_last law_booked
  goes_still note_facts commit_book)
open Firm
open scoped ENNReal
variable {p : Profile} {X : Firm p} {g : Bytes → Out} (N : Drawing X.R) {C C' : Finset p.Party} {Q : ℕ} {key : Key}

/-- Each party draws as it sends. The values and the list of committed attempts are noted. -/
def late (j : p.Party) (a : Name) (s : Both X.R) (z : Noises p × List Name) : PMF (Pair × Noises p × List Name) :=
  (drawOf N s a j).map fun y => (y, update z.1 a (update (z.1 a) j y), if a ∈ s.1.book.committed then z.2 else a :: z.2)
/-- No Commit was sent, and the laws of the noises stand. -/
def Still (s s' : Both X.R) : Prop := s'.1.committed = s.1.committed ∧ s'.1.book.committed = s.1.book.committed ∧
  ∀ a ∈ s.1.book.committed, drawOf N s' a = drawOf N s a
variable {N}
theorem plain_keeps (K : Keeps (R := X.R) C C' Q g key) {x} (hx : ∀ j a, x ≠ .inr (.commit j a)) {u : Both X.R × Cells X} (h : Good g C key u.1) :
    ∀ r ∈ (plain g C C' Q key x u).support, Good g C key r.2.1 ∧ Still N u.1 r.2.1 := by
  obtain ⟨⟨W, V⟩, t⟩ := u
  have same : Good g C key (W, V) ∧ Still N (W, V) (W, V) := ⟨h, rfl, rfl, fun _ _ => rfl⟩
  obtain ⟨y, b, B, i⟩ := h
  intro r hr
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  clear hr
  rcases x with z | x
  · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hw; exact same
  cases x with
  | hash z => obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hw; exact same
  | commit j a => exact (hx j a rfl).elim
  | «show» j n k c =>
    simp only [wireHost, Wire.move] at hw
    cases e : W.kitAt j n k with
    | none => rw [e] at hw; rw [mem_lawWith_pure.1 hw]; exact same
    | some κ =>
      rw [e, Option.elim] at hw
      obtain ⟨s, -, hw⟩ := mem_lawWith_seq.1 hw
      split at hw
      · obtain ⟨o, ho, rfl⟩ := mem_lawWith_map.1 hw
        rw [law_booked] at ho
        obtain ⟨o', ho', rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
        obtain ⟨v, -, -, -, -, -, -, z⟩ := K.shows _ B j n k κ i e
        exact ⟨⟨y, b, B, z o' ho'⟩, rfl, (goes_still (goes_stepped i.1.keyed _ _ ho') fun _ _ => nofun).1, fun _ _ => rfl⟩
      · rw [mem_lawWith_pure.1 hw]; exact same
  | call x named =>
    simp only [wireHost, Wire.move] at hw
    split at hw
    swap
    · rw [mem_lawWith_pure.1 hw]; exact same
    rename_i ad
    obtain ⟨o', ho', hw⟩ := mem_lawWith_seq.1 hw
    rw [law_booked] at ho'
    obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho'
    have c := K.call _ B x named i ad o ho
    have s := goes_still (goes_stepped i.1.keyed _ _ ho) fun a s e => by subst e; exact ad
    have n := note_facts W named o.1.2 x o.1.1
    have still : Still N (W, V) ((W.note named o.1.2 x o.1.1).1, o.2) := ⟨n.2.1, by rw [n.1]; exact s.1, fun a ha => by
      have := Wire.Ends.Real.Kept.held i.1 ha
      have e₁ := n.2.2 _ this.2
      have e₂ : o.2.nonces a = V.nonces a := s.2 a this.1
      funext j
      simp only [drawOf, Desk.at', e₁, e₂]⟩
    dsimp only at c hw
    generalize W.note named o.1.2 x o.1.1 = m at c hw still
    obtain ⟨W', _ | ⟨j, l, chals⟩⟩ := m
    · rw [mem_lawWith_pure.1 hw]; exact ⟨⟨y, b, B, c⟩, still⟩
    · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hw
      exact ⟨⟨y, _, _, c.2 { who := update B.who l (insert j (B.who l)) } rfl⟩, still⟩

/-! ## From late to early draws -/
variable (N C) in
/-- The law of the noises of an attempt, given those that were sent. -/
def pending (s : Both X.R) (y : Noises p) (a : Name) : PMF (p.Party → Pair) :=
  each p.N fun j => if (j, a) ∈ s.1.committed then pure (y a j) else if j ∈ C then pure 0 else drawOf N s a j
variable (N C) in
def complete (u : (Both X.R × Cells X) × Noises p × List Name) : PMF ((Both X.R × Cells X) × Noises p) :=
  (fill (pending N C u.1.1 u.2.1) u.2.1 u.2.2).map (u.1, ·)
theorem late_keeps (K : Keeps (R := X.R) C C' Q g key) (x : Bytes ⊕ Wire.Move X.R) (u) (h : Listed g C key u) :
    ∀ r ∈ (hostBy g C C' Q key (late N) x u).support, Listed g C key r.2 := by
  have rest (hx : ∀ j a, x ≠ .inr (.commit j a)) :
      ∀ r ∈ ((plain g C C' Q key x u.1).map fun r => (r.1, r.2, u.2)).support, Listed g C key r.2 := fun r hr => by
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    have := plain_keeps (N := N) K hx h.1 w hw
    exact ⟨this.1, h.2.1, fun a => by rw [this.2.2.1]; exact h.2.2 a⟩
  rcases x with x | x
  · exact rest fun _ _ => nofun
  cases x with
  | commit j a =>
    intro r hr
    simp only [hostBy, commitBy] at hr
    split at hr
    swap
    · rw [(PMF.mem_support_pure_iff ..).1 hr]; exact h
    rename_i w
    obtain ⟨o, ho, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    split at hr
    swap
    · rw [(PMF.mem_support_pure_iff ..).1 hr]; exact h
    rename_i ha
    obtain ⟨z, hz, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨m, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hz
    obtain ⟨⟨y, b, B, i⟩, n, l⟩ := h
    have c := commit_book i.1 ho ha
    refine ⟨⟨y, b, _, (K.commit _ B j a i w o ho ha y (.inl rfl)).2 { who := update B.who _ (insert j (B.who _)) } rfl⟩, ?_, fun b => ?_⟩ <;>
      dsimp only at c ⊢
    · split
      · exact n
      · rename_i e; exact List.nodup_cons.2 ⟨fun m => e ((l a).1 m), n⟩
    · rw [c]; split
      · exact l b
      · rw [List.mem_cons, Set.mem_insert_iff, l b]
  | _ => exact rest fun _ _ => nofun

/-- The noise of the sender, and then all others, or all noises first. -/
theorem late_soon {s : Both X.R} {y : Noises p} {L : List Name} {j a} {B : Book p} (hj : j ∉ C) (new : (j, a) ∉ s.1.committed) (n : L.Nodup)
    (l : ∀ a, a ∈ L ↔ a ∈ s.1.book.committed) (sent : ∀ i, (i, a) ∈ s.1.committed → a ∈ s.1.book.committed) :
    ((late N j a s (y, L)).bind fun z => (fill (pending N C ({ s.1 with book := B, committed := insert (j, a) s.1.committed }, s.2) z.2.1)
      z.2.1 z.2.2).map (z.1, ·)) = (fill (pending N C s y) y L).bind (soonBy N C j a s) := by
  set s' : Both X.R := ({ s.1 with book := B, committed := insert (j, a) s.1.committed }, s.2)
  have other (z) {b} (e : b ≠ a) : pending N C s' (update y a z) b = pending N C s y b := by
    simp only [pending, s', Set.mem_insert_iff, Prod.mk.injEq, e, and_false, false_or, update_of_ne e]; rfl
  let f (i : p.Party) : PMF Pair := if (i, a) ∈ s.1.committed then pure (y a i) else if i ∈ C then pure 0 else drawOf N s a i
  have fj : f j = drawOf N s a j := by simp only [f, if_neg new, if_neg hj]
  have here (z) : pending N C s' (update y a (update (y a) j z)) a = (each p.N f).map (update · j z) := by
    rw [← Ladder.each_update_pure]
    refine congrArg _ (funext fun i => ?_)
    by_cases e : i = j
    · subst e; simp [s']
    · simp only [s', Set.mem_insert_iff, Prod.mk.injEq, e, false_and, false_or, update_self, update_of_ne e, f]; rfl
  have key (M : List Name) (hM : a ∉ M) : ((drawOf N s a j).bind fun z =>
      ((fill (pending N C s' (update y a (update (y a) j z))) (update y a (update (y a) j z)) M).bind fun w =>
        (pending N C s' (update y a (update (y a) j z)) a).map (update w a)).map (z, ·)) =
      (fill (pending N C s y) y M).bind fun w => (each p.N f).map fun v => (v j, update w a v) := by
    have e (z) : fill (pending N C s' (update y a (update (y a) j z))) (update y a (update (y a) j z)) M =
        (fill (pending N C s y) y M).map (update · a (update (y a) j z)) := by
      rw [fill_update _ _ _ _ hM, fill_congr fun b hb => other _ fun u => hM (u ▸ hb)]
    simp only [e, here, PMF.bind_map, PMF.map_bind, PMF.map_comp]
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun w => ?_)
    conv_rhs => rw [Ladder.each_resample f j, fj, PMF.map_bind]
    refine congrArg _ (funext fun z => ?_)
    simp only [comp_apply, PMF.map_comp]
    congr 1
    exact funext fun v => by simp
  rw [late, PMF.bind_map]
  by_cases h : a ∈ s.1.book.committed
  · have m := (l a).2 h
    simp only [comp_def, if_pos h, soonBy, PMF.pure_map, fill_last _ _ n m]
    rw [key _ n.not_mem_erase, PMF.bind_bind]
    refine congrArg _ (funext fun w => ?_)
    rw [PMF.bind_map, ← PMF.bind_pure_comp]
    exact congrArg _ (funext fun v => by simp [soonBy, h, PMF.pure_map])
  · simp only [comp_def, if_neg h, Wire.Ends.Real.fill]
    rw [key _ fun m => h ((l a).1 m)]
    refine congrArg _ (funext fun w => ?_)
    rw [soonBy, if_neg h, PMF.map_comp]
    refine congrArg₂ _ (funext fun v => by simp) (congrArg _ (funext fun i => ?_))
    simp only [f, if_neg fun e => h (sent i e)]

theorem late_step (K : Keeps (R := X.R) C C' Q g key) (x : Bytes ⊕ Wire.Move X.R) (u) (h : Listed g C key u) (F : _ → ℝ≥0∞) :
    mean (hostBy g C C' Q key (late N) x u) (fun r => mean (complete N C r.2) fun t => F (r.1, t)) =
      mean (complete N C u) fun t => mean (hostBy g C C' Q key (soonBy N C) x t) F := by
  obtain ⟨⟨s, t⟩, y, L⟩ := u
  have rest (hx : ∀ j a, x ≠ .inr (.commit j a)) :
      mean ((plain g C C' Q key x (s, t)).map fun r => (r.1, r.2, y, L)) (fun r => mean (complete N C r.2) fun t => F (r.1, t)) =
      mean (complete N C ((s, t), y, L)) fun t => mean ((plain g C C' Q key x t.1).map fun r => (r.1, r.2, t.2)) F := by
    simp only [complete, mean_map]
    rw [mean_comm]
    refine mean_congr _ fun r hr => ?_
    have st := (plain_keeps (N := N) K hx h.1 r hr).2
    rw [fill_congr (ν' := pending N C s y) fun a ha => by simp only [pending, st.1, st.2.2 a ((h.2.2 a).1 ha)]]
  rcases x with x | x
  · exact rest fun _ _ => nofun
  cases x with
  | commit j a =>
    simp only [hostBy, complete, mean_map, commitBy]
    split
    swap
    · simp only [mean_pure]
    rename_i w
    simp only [mean_bind]
    rw [mean_comm]
    refine mean_congr _ fun o _ => ?_
    split
    swap
    · simp only [mean_pure]
    obtain ⟨⟨y₀, b, B, i⟩, n, l⟩ := h
    have e := late_soon (N := N) (y := y) (B := o.1.2) (mem_sdiff.1 (i.1.marks j _ (by rw [w.1]; nofun)).1).2 w.2 n l
      fun k hk => (i.1.committed.1 k a hk).1
    rw [← mean_bind, ← PMF.bind_bind, ← e]
    simp only [mean_bind, mean_map]
    exact mean_congr _ fun z _ => mean_comm ..
  | _ => exact rest fun _ _ => nofun

end RobustTables.Ends.Real.Early
