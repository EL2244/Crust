import RobustTables.Proof.Ahead.Modes

/-! # A Commit may be formed when it leaves -/
noncomputable section
namespace RobustTables.Ahead
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Modes
open scoped ENNReal
namespace Late
variable {p : Profile} {X : Firm p} {ν : Shares → PMF Pair} {C C' : Finset p.Party} {Q : ℕ} {g : Values X} {τ : Type}
  {h : (x : Bytes) → τ → PMF (Out × τ)} {key : Key}

/-- The record with no Commits. -/
abbrev bare : X.Grove → X.Grove := dress (fun _ => 0) id
variable (C C' g key) in
/-- Each member that has locked holds the Commit on the cells. -/
def Inv (G : X.Grove) (W : X.Held) (V : Vault p) : Prop := Base C G.front W ∧
  ∀ j a, Busy (G.front.stage j (X.batch (.attempt a))) → j ∈ members a → (G.front.formed j a).2 = formAt C' g key G.front V a j

theorem law_rows (F F' : X.Front) (V : Vault p) (j : p.Party) (l : List Name) (S : Side X) :
    lawWith (cellsOn ν C g true false) (l.mapM fun a => row C' key F' V j a .late) S =
      (lawWith (cellsOn ν C g true false) (l.mapM fun a => row C' key F V j a .early) S).map fun r => (r.1.map fun x => (x.1, 0, x.2.2), r.2) := by
  induction l generalizing S with
  | nil => exact pure_dressed rfl
  | cons a l ih =>
    have e (m : Sent) : cellsOn ν C g true false (.fresh j a m) S = (unif Dig).map (·, S) := by
      simp only [cellsOn, onCells, Bool.false_eq_true, if_false, fixed_map, fixed_sample]
    rw [List.mapM_cons, List.mapM_cons, lawWith_seq, lawWith_seq, row, row, lawWith_seq, law_form, PMF.pure_bind, lawWith_map, lawWith_map, law_op,
      law_op, e, e, PMF.map_comp, PMF.map_comp, PMF.bind_map, PMF.bind_map, PMF.map_bind]
    refine congrArg _ (funext fun L => ?_)
    simp only [comp_def]
    rw [lawWith_seq, lawWith_seq, ih, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun r => pure_dressed (k := cellsOn ν C g true false) rfl)
theorem rows_form (F : X.Front) (V : Vault p) (j : p.Party) (l : List Name) (S : Side X) :
    ∀ r ∈ (lawWith (cellsOn ν C g true false) (l.mapM fun a => row C' key F V j a .early) S).support,
      r.1.map (·.1) = l ∧ ∀ x ∈ r.1, x.2.1 = formAt C' g key F V x.1 j := by
  induction l generalizing S with
  | nil => intro r hr; cases mem_lawWith_pure.1 hr; exact ⟨rfl, nofun⟩
  | cons a l ih =>
    intro r hr
    rw [List.mapM_cons] at hr
    obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
    cases mem_lawWith_pure.1 hr
    rw [row, lawWith_seq, law_form, PMF.pure_bind] at hx
    obtain ⟨z, -, rfl⟩ := mem_lawWith_map.1 hx
    obtain ⟨e, f⟩ := ih _ y hy
    exact ⟨congrArg (a :: ·) e, fun w m => (List.mem_cons.1 m).elim (fun c => c ▸ rfl) (f w)⟩

theorem law (x : X.Move) (s : St X τ) (S : Side X) (i : Inv C C' g key s.1 s.2.1 s.2.2.1) :
    lawWith (cellsOn ν C g true false) (host C C' Q h .late key x (bare s.1, s.2)) S =
      (lawWith (cellsOn ν C g true false) (host C C' Q h .early key x s) S).map (dressed bare) := by
  by_cases hx : Plain x
  · exact law_plain hx s S
  obtain ⟨G, W, V, t⟩ := s
  cases x with
  | ask z => simp only [host, lawWith_map, PMF.map_comp]; rfl
  | lock j b =>
    have e : (bare G).front.MayLock C j b = G.front.MayLock C j b := rfl
    simp only [host, e]; split_ifs
    swap
    · exact pure_dressed rfl
    rw [lawWith_seq, lawWith_seq, law_rows G.front, PMF.bind_map, PMF.map_bind]
    refine congrArg _ (funext fun r => ?_)
    have e₁ : (r.1.map fun x : Name × Sent × Dig => (x.1, (0 : Sent), x.2.2)).map (·.2.2) = r.1.map (·.2.2) := List.map_map
    simp only [comp_def]
    rw [e₁, lawWith_seq, lawWith_seq, law_ask, PMF.pure_bind, PMF.pure_bind]
    refine pure_dressed ?_
    have z : update (0 : p.Party → Name → Salt × Sent) j (r.1.foldl (fun f x => update f x.1 ((0 : Salt), (0 : Sent))) 0) = 0 := by
      rw [update_eq_self_iff]; funext a
      rw [foldl_at (fun x : Name × Sent × Dig => x.1) (fun _ => ((0 : Salt), (0 : Sent))) (fun _ => 0) _ fun _ _ => rfl]; split_ifs <;> rfl
    simp only [dressed, dress, Front.move, id, List.foldl_map, Pi.zero_apply, z]
  | commit j a =>
    have e : (bare G).front.MayHold j (.attempt a) = G.front.MayHold j (.attempt a) := rfl
    simp only [host, e]; split_ifs with c m
    · rw [lawWith_seq, lawWith_seq, PMF.map_bind]
      refine congrArg _ (funext fun r => ?_)
      split_ifs
      swap
      · exact pure_dressed rfl
      rw [lawWith_seq, lawWith_seq, law_feign, lawWith_pure, PMF.pure_bind, PMF.pure_bind, i.2 j a (busy_of_passed c.1.1) m]
      rw [lawWith_map, lawWith_map, law_leave, law_leave, PMF.pure_map, PMF.pure_map, PMF.pure_map]; rfl
    · rw [lawWith_seq, lawWith_seq, PMF.map_bind]
      refine congrArg _ (funext fun r => ?_)
      split_ifs <;> exact pure_dressed rfl
    · exact pure_dressed rfl
  | audit j a =>
    have e : (bare G).front.Audits j a = G.front.Audits j a := rfl
    simp only [host, e]; split_ifs with c
    swap
    · exact pure_dressed rfl
    rw [lawWith_seq, lawWith_seq, PMF.map_bind]
    refine congrArg _ (funext fun r => ?_)
    rw [lawWith_seq, lawWith_seq, law_form, lawWith_pure, PMF.pure_bind, PMF.pure_bind, i.2 j a (busy_of_passed c.1.1) c.2]
    rw [lawWith_map, lawWith_map, law_leave, law_leave, PMF.pure_map, PMF.pure_map, PMF.pure_map]; rfl
  | _ => exact absurd trivial hx

theorem keep (k : Keeps) {ε : ℝ} (F : X.Fine C C' ε) (x : X.Move) (s : St X τ) (S : Side X) (i : Inv C C' g key s.1 s.2.1 s.2.2.1) :
    ∀ r ∈ (lawWith (cellsOn ν C g true false) (host C C' Q h .early key x s) S).support, Inv C C' g key r.1.2.1 r.1.2.2.1 r.1.2.2.2.1 := by
  intro r hr
  obtain ⟨b, w⟩ := (k p X C C' Q ε τ h .early key x s F i.1).law _ S r hr
  refine ⟨b, fun j a y m => ?_⟩
  have named (n : s.1.front.names (some (.attempt a)) ≠ none) :
      formAt C' g key r.1.2.1.front r.1.2.2.2.1 a j = formAt C' g key s.1.front s.2.2.1 a j := by
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 n
    exact formAt_congr j ((w.names _ v hv).trans hv.symm) (w.nonces a (i.1.made _ n))
  have item : Item.attempt a ∈ X.items (X.batch (.attempt a)) := ((F.ok.items _).2 _).2 rfl
  rcases w.busy j _ y with z | ⟨rfl, z⟩
  · rw [(w.formed j a (.inr fun c => by rw [c] at z; rcases z with z | z | z <;> cases z)).1, named ((i.1.locked j _ z).2.2 _ item)]
    exact i.2 j a z m
  · rw [named (z.2.2.2 _ item)]
    obtain ⟨G, W, V, t⟩ := s
    simp only [host, if_pos z] at hr
    obtain ⟨u, hu, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨v, -, hr⟩ := mem_lawWith_seq.1 hr
    cases mem_lawWith_pure.1 hr
    obtain ⟨e, f⟩ := rows_form _ _ _ _ _ u hu
    simp only [update_self]
    rw [foldl_at (fun x : Name × Sent × Dig => x.1) (fun x => ((0 : Salt), x.2.1)) (fun a => (0, formAt C' g key G.front V a j)) _
      (fun x hx => by rw [f x hx]), e, if_pos (mem_leaves F.ok m)]
end Late

theorem later_of (k : Keeps) : Later := fun p X C C' Q ε ν key α A test τ h t F =>
  (good_dress A test t Late.bare rfl (fun g G W V _ => Late.Inv C C' g key G W V)
    (fun _ => ⟨base_start, fun _ _ b => by rcases b with b | b | b <;> cases b⟩) (fun _ x s S i => Late.law x s S i)
    fun _ x s S i => Late.keep k F x s S i).ge

end RobustTables.Ahead
