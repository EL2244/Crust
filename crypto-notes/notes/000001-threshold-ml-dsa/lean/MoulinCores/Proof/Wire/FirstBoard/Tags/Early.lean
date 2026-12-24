import MoulinCores.Proof.Wire.FirstBoard.Tags.EarlyRel

/-! # Tags: a test before all have sent passes only by a guess on the kept entry -/
noncomputable section
namespace MoulinCores.Wire.First.Mid.Tagged
open Common Common.KeyOnly SeedEngine MoulinCores.Wire.Guess Finset Function Classical
open scoped ENNReal
variable {p : Profile} {R : Rings p} {panel : p.Crew → Finset p.Party} {C C' : Finset p.Party} {ε : ℝ}

variable (panel C) in
/-- The reads of a kept entry at its message, and of the tag keys at an early test. -/
def touchEarly : Bytes ⊕ Post R → Board R → Run R Unit
  | .inr (.send j (.stage a s v) J), B => if B.1.Allows panel C B.2.1.who (.send j (.stage a s v) J) ∧ s = p.last ∧
      ¬ Done C B.2.1 J j (.stage a p.last v) then (fun _ => ()) <$> cell (.own a v j) else pure ()
  | .inr (.test a j v reply), B => if B.1.Allows panel C B.2.1.who (.test a j v reply) ∧ ¬ ∃ v₀ J, Closed C B a j v₀ J then
      (fun _ => ()) <$> look .tagKeys else pure ()
  | _, _ => pure ()
variable (C C') in
/-- The guess at an early test. -/
def soon : Bytes ⊕ Post R → Board R → Run R Prop
  | .inr (.test a j v reply), B => if ∃ v₀ J, Closed C B a j v₀ J then pure False else match B.1.last a j with
    | some v₀ => (look .tagKeys : Run R (p.Party → R.Weights)) >>= fun K =>
      (fun x : Tag R => reply + x = toldTag B a v (tagKey C' (B.1.named a j) K j)) <$> cell (.own a v₀ j)
    | none => pure False
  | _, _ => pure False
theorem tag_rare (F : Fine (R := R) panel C C' ε) (y c : Tag R) : mean (unif (Tag R)) (fun x => ind (y + x = c)) ≤ .ofReal ε := by
  rw [mean_unif_prod, mean_comm]
  refine mean_le _ fun b _ => (mean_ind_mono _ (E' := fun x => x = c.1 - y.1) fun x _ e => by rw [← e]; simp).trans ?_
  rw [mean_ind, show {a | a = c.1 - y.1} = {c.1 - y.1} from rfl, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply]
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (F.rings.large .low))
  rw [one_div, ENNReal.ofReal_inv_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_natCast]
theorem reads_readOwn (a v) (L : List p.Party) : Reads (fun z : Z R => NoOwn z ∨ ∃ i, z = ownAt a v i) (readOwn a v L) := by
  induction L with
  | nil => trivial
  | cons i L ih => exact (Reads.call (.inr ⟨i, rfl⟩)).bind fun _ => ih.map _
/-- In the second form kept entries are drawn at complete labels alone. -/
theorem one_keeps (x : Bytes ⊕ Post R) {B : Board R} {T : Tab (V R)} (own : ∀ a v j, T (ownAt a v j) ≠ none → Full C B.1 B.2.1.who a v) :
    ∀ r ∈ (lawWith (ro (ν R)) (mid panel C C' 1 0 x B) T).support, ∀ a v j, r.2 (ownAt a v j) ≠ none → Full C r.1.2.1 r.1.2.2.1.who a v := by
  intro r hr a' v' i o
  have plain (q : Reads NoOwn (mid panel C C' 1 0 x B)) : Full C r.1.2.1 r.1.2.2.1.who a' v' :=
    mid_full 1 x (own a' v' i (reads_off q T r hr _ (not_noOwn a' v' i) ▸ o)) T r hr
  rcases x with z | x
  · exact plain (((quiet_hash z).mono fun _ => And.left).map _)
  rcases cases_post x with o | ⟨j, a, s, v, J, rfl⟩ | ⟨a, j, v, y, rfl⟩
  · exact plain (by rw [mid_other _ o]; exact Reads.ite (((reads_other _ _).mono fun _ => And.left).map _) trivial)
  swap
  · exact plain (by rw [mid_test]; exact Reads.ite ((reads_test (.inl rfl) ..).map _) trivial)
  by_cases ok : B.1.Allows panel C B.2.1.who (.send j (.stage a s v) J)
  swap
  · exact plain (by rw [mid_stage, if_neg ok]; trivial)
  by_cases d : s = p.last ∧ Done C B.2.1 J j (.stage a p.last v)
  swap
  · exact plain (by rw [mid_stage, if_pos ok, stage_early 1 d]; exact ((Reads.sample _).map _).map _)
  obtain ⟨rfl, d⟩ := d
  by_cases b : a' = a ∧ v' = v
  · obtain ⟨rfl, rfl⟩ := b
    rw [mid_stage, if_pos ok] at hr
    obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 hr
    refine ⟨J, by dsimp only; rw [note_jobs, update_self], ?_⟩
    show _ ⊆ update B.2.1.who _ _ _
    rw [update_self]; exact subset_insert_iff.2 d
  · have q : Reads (fun z : Z R => NoOwn z ∨ ∃ i, z = ownAt a v i) (mid panel C C' 1 0 (.inr (.send j (.stage a p.last v) J)) B) := by
      rw [mid_stage, if_pos ok, stage_last 1 d]
      exact Reads.map _ ((Reads.sample _).bind fun _ => Reads.map _
        ((reads_keys.mono fun _ => .inl).bind fun _ => (reads_readOwn a v _).bind fun _ => trivial))
    refine mid_full 1 _ (own a' v' i ?_) T r hr
    rwa [reads_off q T r hr _ fun k => k.elim (not_noOwn a' v' i) fun ⟨_, e⟩ => b (by cases e; exact ⟨rfl, rfl⟩)] at o

variable (panel C C') in
/-- One step of the first form beside one of the second with its reads. -/
def Step (x : Bytes ⊕ Post R) (B B' : Board R) (T T' : Tab (V R)) (L : List ((Bytes ⊕ Post R) × Board R)) : Prop :=
  Coupled (fun r r' => Hit (ν R) (soon C C') ((x, B') :: L) r'.2 ∨ r.1.1 = r'.1.1 ∧ Tied panel C C' (r.1.2, r.2) r'.1.2 r'.2) 1 0
    (lawWith (ro (ν R)) (mid panel C C' 0 0 x B) T)
    (lawWith (ro (ν R)) (touchEarly panel C x B' >>= fun _ => mid panel C C' 1 0 x B') T')
variable {B B' : Board R} {T T' : Tab (V R)} (h : Tied panel C C' (B, T) B' T') (L : List ((Bytes ⊕ Post R) × Board R))
include h
theorem step_other {x : Post R} (o : Other x) : Step panel C C' (.inr x) B B' T T' L := by
  have hr : B.1 = B'.1 := h.record
  have hw : B.2.1.who = B'.2.1.who := h.near.who
  have tab : ∀ z, NoOwn z → T z = T' z := h.tab
  have al : B'.1.Allows panel C B'.2.1.who x ↔ B.1.Allows panel C B.2.1.who x := by rw [hr, hw]
  unfold Step
  have t : touchEarly panel C (.inr x) B' = pure () := by
    rcases x with _ | _ | ⟨_, l, _⟩ | _ | _ <;> first | rfl | exact o.elim | (cases l <;> first | rfl | exact o.elim)
  rw [t, pure_bind, mid_other _ o, mid_other _ o, ← other_near h.near]
  by_cases ok : B.1.Allows panel C B.2.1.who x
  swap
  · rw [if_neg ok, if_neg (al.not.2 ok)]; exact Coupled.pure (.inr ⟨rfl, h⟩)
  rw [if_pos ok, if_pos (al.2 ok), lawWith_map, lawWith_map]
  refine Coupled.map ((coupled_and (reads_coupled ((reads_other x B.2.1).mono fun _ => And.left) tab)
    (other_fit o B.2.1 T')).mono ?_ le_rfl le_rfl)
  rintro ⟨r, U⟩ ⟨_, U'⟩ ⟨⟨⟨⟩, k⟩, f⟩
  refine .inr ⟨rfl, ?_⟩
  have snd : Sound C (B.1.note x r.1) (wrote B.2.1 x r.2).who := by rw [wrote_who f]; exact h.sound.note ok _
  rcases x with _ | _ | ⟨j, l, J⟩ | _ | _
  case send =>
    obtain ⟨m, e⟩ := f
    have ne (a v) : Label.stage (R := R) a p.last v ≠ l := by rintro rfl; exact o
    dsimp only at e snd ⊢
    rw [e] at snd ⊢
    refine h.quiet k (hr ▸ rfl) (h.near.noted j l rfl) snd (fun a v => ?_) (fun a v => ?_) (fun a v => ?_) ?_ fun _ _ _ => rfl
    · dsimp only; rw [note_jobs, update_of_ne (ne a v)]
    · exact update_of_ne (ne a v) _ _
    · exact update_of_ne (ne a v) _ _
    · dsimp only; rw [note_last]; cases l <;> first | rfl | exact o.elim
  case test => exact o.elim
  all_goals exact h.quiet k (hr ▸ rfl) h.near snd (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl fun _ _ _ => rfl
theorem step_done {j a v J} (ok : B.1.Allows panel C B.2.1.who (.send j (.stage a p.last v) J)) (d : Done C B.2.1 J j (.stage a p.last v)) :
    Step panel C C' (.inr (.send j (.stage a p.last v) J)) B B' T T' L := by
  have hr : B.1 = B'.1 := h.record
  have hw : B.2.1.who = B'.2.1.who := h.near.who
  have tab : ∀ z, NoOwn z → T z = T' z := h.tab
  have al : B'.1.Allows panel C B'.2.1.who (.send j (.stage a p.last v) J) ↔ B.1.Allows panel C B.2.1.who (.send j (.stage a p.last v) J) := by rw [hr, hw]
  unfold Step
  rw [mid_stage, mid_stage, if_pos ok, if_pos (al.2 ok)]
  have dn : Done C B'.2.1 J j (.stage a p.last v) ↔ Done C B.2.1 J j (.stage a p.last v) := by rw [Done, Done, hw]
  have nf : ¬ Full C B.1 B.2.1.who a v := fun ⟨J', e₁, e₂⟩ => by
    rcases ok.2.2.2.1 with z | z <;> rw [z] at e₁ <;> cases e₁
    exact ok.2.1 (e₂ ok.1)
  rw [touchEarly, if_neg fun k => k.2.2 (dn.2 d), pure_bind, stage_last 0 d, stage_last 1 (dn.2 d)]
  simp only [toHonest, map_bind, map_pure, bind_pure_comp, Functor.map_map]
  rw [lawWith_sample_seq, lawWith_sample_seq]
  refine coupled_binds _ fun u _ => ?_
  rw [lawWith_map, lawWith_seq, PMF.map]
  refine coupled_seq (coupled_and (reads_coupled reads_keys tab) fun r hr => keys_has (T := T') (r := r) hr) ?_
  rintro ⟨K, U⟩ ⟨_, U'⟩ ⟨⟨⟨⟩, k⟩, has⟩
  dsimp only at k has ⊢
  have rd := read_drawn a v ((crowd C J).erase j).toList (fun i => (B.2.1.sent (.stage a p.last v) i).2.2 i) U' fun i m =>
    (k.right _ (not_noOwn a v i)).trans (h.held a v i nf (d (mem_toList.1 m)))
  rw [lawWith_map]
  erw [rd]
  rw [PMF.pure_map]
  refine Coupled.pure (.inr ?_)
  refine (fun e => ⟨e, h.last ok e k.same (fun _ => k.grow _ _) (fun a' v' i _ => k.right _ (not_noOwn a' v' i)) (fun n => (n d).elim)
    (fun _ => ⟨K, (k.same _ (noOwn_table _)).trans has, fun i hi => ?_⟩) _ _⟩) (built_near h.near rfl rfl (fun _ _ => rfl) fun i hi ne => ?_)
  · dsimp only
    rw [if_neg ne, if_pos (by simp [hi, ne]), rest_insert (i := i) (by simpa [crowd, ne] using hi), h.near.rest₃ (by simp)]
    abel
  · rw [built_tag _ _ hi, if_pos d]; abel
theorem step_kept {j a v J} (ok : B.1.Allows panel C B.2.1.who (.send j (.stage a p.last v) J)) (d : ¬ Done C B.2.1 J j (.stage a p.last v)) :
    Step panel C C' (.inr (.send j (.stage a p.last v) J)) B B' T T' L := by
  have hr : B.1 = B'.1 := h.record
  have hw : B.2.1.who = B'.2.1.who := h.near.who
  have tab : ∀ z, NoOwn z → T z = T' z := h.tab
  have al : B'.1.Allows panel C B'.2.1.who (.send j (.stage a p.last v) J) ↔ B.1.Allows panel C B.2.1.who (.send j (.stage a p.last v) J) := by rw [hr, hw]
  unfold Step
  rw [mid_stage, mid_stage, if_pos ok, if_pos (al.2 ok)]
  have dn : Done C B'.2.1 J j (.stage a p.last v) ↔ Done C B.2.1 J j (.stage a p.last v) := by rw [Done, Done, hw]
  rw [touchEarly, if_pos ⟨al.2 ok, rfl, fun k => d (dn.1 k)⟩, stage_early 0 fun k => d k.2, stage_early 1 fun k => d (dn.1 k.2)]
  simp only [Functor.map_map, bind_map_left, lawWith_map, lawWith_sample, PMF.map_comp, lawWith_seq]
  have fr : T' (ownAt a v j) = none := by_contra fun e => ok.2.1 (h.fresh a v j e)
  let f (x : (Label.stage (R := R) a p.last v).Msg × Tag R) : (Label.stage (R := R) a p.last v).Msg × Tag R :=
    ((x.1.1, x.1.2.1, update x.1.2.2 j x.2), x.1.2.2 j)
  have hf : Involutive f := fun x => by simp [f]
  have two : Coupled (fun (x : (Label.stage (R := R) a p.last v).Msg × Tag R) (r : (Tag R × Tab (V R)) × (Label.stage (R := R) a p.last v).Msg) =>
      x.1 = r.2 ∧ r.1.2 (ownAt a v j) = some x.2 ∧ ∀ y, y ≠ ownAt a v j → r.1.2 y = T' y) 1 0
      ((unif (Tag R)).bind fun b => (unif (Label.stage (R := R) a p.last v).Msg).map (·, b))
      ((lawWith (ro (ν R)) (cell (.own a v j)) T').bind fun r => (unif (Label.stage (R := R) a p.last v).Msg).map (r, ·)) := by
    rw [run_own, ← law_own a v j]
    exact coupled_seq (ro_fresh' (ν := ν R) fr) fun _ _ e => coupled_maps _ fun _ _ => ⟨rfl, e.2⟩
  have := ((coupled_invol' f hf).trans two).mono (fun _ _ e => e) (k' := 1) (ε' := 0) (by simp) (by simp)
  refine coupled_pairs' this ?_
  rintro ⟨x, U'⟩ _ _ ⟨⟨u', b⟩, rfl, rfl, e₁, e₂⟩
  dsimp only [Function.comp] at e₁ e₂ ⊢
  have e := built_near (panel := panel) (C := C) (C' := C') (J := J) h.near (j := j) (u := (f (u', b)).1) (u' := u') (t := (f (u', b)).1.2.2)
    (t' := u'.2.2) rfl rfl (fun i ne => update_of_ne ne _ _) fun i _ ne => update_of_ne ne _ _
  refine .inr ⟨e, h.last ok e (fun z hz => (tab z hz).trans (e₂ z (hz a v j)).symm) (fun _ e => e) (fun _ _ _ => e₂ _)
    (fun _ => ?_) (fun k => (d k).elim) _ _⟩
  rw [built_tag _ _ ok.1, if_neg d, e₁]; simp [f]
theorem step_stage (j a s v J) : Step panel C C' (.inr (.send j (.stage a s v) J)) B B' T T' L := by
  have hr : B.1 = B'.1 := h.record
  have hw : B.2.1.who = B'.2.1.who := h.near.who
  have tab : ∀ z, NoOwn z → T z = T' z := h.tab
  by_cases c : B.1.Allows panel C B.2.1.who (.send j (.stage a s v) J) ∧ s = p.last
  · obtain ⟨ok, rfl⟩ := c
    by_cases d : Done C B.2.1 J j (.stage a p.last v)
    exacts [step_done h L ok d, step_kept h L ok d]
  have al : B'.1.Allows panel C B'.2.1.who (.send j (.stage a s v) J) ↔ B.1.Allows panel C B.2.1.who (.send j (.stage a s v) J) := by rw [hr, hw]
  unfold Step
  rw [mid_stage, mid_stage]
  by_cases ok : B.1.Allows panel C B.2.1.who (.send j (.stage a s v) J)
  swap
  · rw [if_neg ok, if_neg (al.not.2 ok), touchEarly, if_neg fun k => ok (al.1 k.1), pure_bind]; exact Coupled.pure (.inr ⟨rfl, h⟩)
  rw [if_pos ok, if_pos (al.2 ok)]
  have l : s ≠ p.last := fun l => c ⟨ok, l⟩
  · rw [touchEarly, if_neg fun k => l k.2.1, pure_bind, stage_early 0 fun k => l k.1, stage_early 1 fun k => l k.1]
    simp only [Functor.map_map, lawWith_map, lawWith_sample, PMF.map_comp]
    refine coupled_maps _ fun u _ => ?_
    have e := built_near (panel := panel) (C := C) (C' := C') (J := J) h.near (j := j) (u := u) (u' := u) (t := u.2.2) (t' := u.2.2) rfl rfl
      (fun _ _ => rfl) fun _ _ _ => rfl
    have ne (a' v') : Label.stage (R := R) a' p.last v' ≠ .stage a s v := fun e => l (by cases e; rfl)
    refine .inr ⟨e, h.quiet (After.refl tab) (hr ▸ rfl) (h.near.noted j _ e) (h.sound.note ok (0 : (Label.stage (R := R) a s v).Msg))
      (fun a v => ?_) (fun a v => update_of_ne (ne a v) _ _) (fun a v => update_of_ne (ne a v) _ _) ?_ fun a' i o => ?_⟩
    · dsimp only [Function.comp]; rw [note_jobs, update_of_ne (ne a v)]
    · dsimp only [Function.comp]; rw [note_last]; exact if_neg l
    · dsimp only [Function.comp, keep]
      by_cases c : a' = a
      · subst c; rw [update_self, update_of_ne (by rintro rfl; exact o ok.2.2.2.2.2)]
      · rw [update_of_ne c]
theorem step_test (a j v y) : Step panel C C' (.inr (.test a j v y)) B B' T T' L := by
  have hr : B.1 = B'.1 := h.record
  have hw : B.2.1.who = B'.2.1.who := h.near.who
  have tab : ∀ z, NoOwn z → T z = T' z := h.tab
  have al : B'.1.Allows panel C B'.2.1.who (.test a j v y) ↔ B.1.Allows panel C B.2.1.who (.test a j v y) := by rw [hr, hw]
  unfold Step
  rw [mid_test, mid_test]
  by_cases ok : B.1.Allows panel C B.2.1.who (.test a j v y)
  swap
  · rw [if_neg ok, if_neg (al.not.2 ok), touchEarly, if_neg fun k => ok (al.1 k.1), pure_bind]; exact Coupled.pure (.inr ⟨rfl, h⟩)
  rw [if_pos ok, if_pos (al.2 ok)]
  have after {U U'} (k : After NoOwn T T' U U') (q : Prop) :
      Tied panel C C' ((B.1.note (.test a j v y) q, B.2), U) (B'.1.note (.test a j v y) q, B'.2) U' :=
    h.quiet k (hr ▸ rfl) h.near (h.sound.note ok q) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl fun _ _ _ => rfl
  have told (K) : toldTag B' a v K = toldTag B a v K := by rw [toldTag, toldTag, hr]
  have left : test panel C C' 0 B a j v y = (fun K : p.Party → R.Weights => y + B.2.2 a j =
      toldTag B a v (tagKey C' (B.1.named a j) K j)) <$> look .tagKeys := rfl
  obtain ⟨-, v₀, lst, -⟩ := id ok
  have mem := h.sound.last a j v₀ lst
  have kept : B.2.2 a j = _ := h.kept a j v₀ lst
  by_cases c : ∃ v₀ J, Closed C B' a j v₀ J
  · obtain ⟨v₁, J, c⟩ := c
    obtain rfl : v₁ = v₀ := Option.some.inj (c.1.symm.trans (hr ▸ lst))
    rw [touchEarly, if_neg fun k => k.2 ⟨_, J, c⟩, pure_bind, lawWith_map, lawWith_map, test_closed (.inl rfl) c, left, lawWith_map,
      lawWith_map, PMF.map_comp, PMF.map_comp]
    refine Coupled.map ((coupled_and (reads_coupled reads_keys tab) fun r hr => keys_has (T := T') (r := r) hr).mono ?_ le_rfl le_rfl)
    rintro ⟨K, U⟩ ⟨_, U'⟩ ⟨⟨⟨⟩, k⟩, has⟩
    obtain ⟨K', a₁, a₂⟩ := h.full a v₁ J (hr ▸ c.2.1) (hw ▸ c.2.2)
    obtain rfl : K' = K := Option.some.inj ((k.grow _ _ a₁).symm.trans ((k.same _ (noOwn_table _)).trans has))
    obtain ⟨J', b₁, b₂⟩ := h.sound.sent _ j mem
    obtain rfl : J' = J := Option.some.inj (b₁.symm.trans (hr ▸ c.2.1))
    have e : excess panel C C' B' a j v₁ J' y + trueTag J' v₁.chal (tagKey C' J'.named.tagKey K' j) = y + B.2.2 a j := by
      rw [excess, ← a₂ j b₂, rest_insert (X := ∅) (i := j) (by simpa [crowd] using b₂), insert_empty, ← h.near.rest₃ (by simp), kept]
      dsimp only; abel
    dsimp only [Function.comp]
    rw [e, told, show B.1.named a j = J'.named.tagKey from hr ▸ c.named]
    exact .inr ⟨rfl, after k _⟩
  · rw [touchEarly, if_pos ⟨al.2 ok, c⟩, test_open (.inl rfl) c, left]
    simp only [map_pure, bind_pure_comp, Functor.map_map, lawWith_map]
    refine Coupled.map ((coupled_and (reads_coupled reads_keys tab) fun r hr => keys_has (T := T') (r := r) hr).mono ?_ le_rfl le_rfl)
    rintro ⟨K, U⟩ ⟨_, U'⟩ ⟨⟨⟨⟩, k⟩, has⟩
    dsimp only at k has ⊢
    by_cases w : y + B.2.2 a j = toldTag B a v (tagKey C' (B.1.named a j) K j)
    · refine .inl ⟨_, List.mem_cons_self, ?_⟩
      have nf : ¬ Full C B.1 B.2.1.who a v₀ := fun ⟨J, e₁, e₂⟩ => c ⟨v₀, J, hr ▸ lst, hr ▸ e₁, hw ▸ e₂⟩
      have own : U' (ownAt a v₀ j) = some (B.2.2 a j) := (k.right _ (not_noOwn a v₀ j)).trans (kept ▸ h.held a v₀ j nf mem)
      simp only [soon, if_neg c, ← hr, lst]
      rw [odds_seq, look_keys, ro_some (ν R) (z := keysAt) has, mean_pure]
      have w' : y + B.2.2 a j = toldTag B' a v (tagKey C' (B.1.named a j) K j) := w.trans (told _).symm
      exact (odds_drawn (ν := ν R) (z := ownAt a v₀ j) own fun x : Tag R => y + x = toldTag B' a v (tagKey C' (B.1.named a j) K j)).trans (ind_pos w')
    · rw [eq_false w]
      exact .inr ⟨rfl, after k _⟩
theorem early_step (x : Bytes ⊕ Post R) :
    Coupled (fun r r' => Hit (ν R) (soon C C') ((x, B') :: L) r'.2 ∨ r.1 = r'.1.1 ∧ Tied panel C C' r.2 r'.1.2 r'.2) 1 0
      (under (ro (ν R)) (mid panel C C' 0 0) x (B, T))
      (lawWith (ro (ν R)) (touchEarly panel C x B' >>= fun _ => mid panel C C' 1 0 x B') T') := by
  rw [under, ← PMF.map_id (lawWith _ (touchEarly panel C x B' >>= _) T')]
  refine Coupled.map (?_ : Step panel C C' x B B' T T' L)
  rcases x with z | x
  · unfold Step
    rw [show touchEarly panel C (.inl z) B' = pure () from rfl, pure_bind, mid_hash, mid_hash, lawWith_map, lawWith_map]
    refine Coupled.map ((reads_coupled ((quiet_hash z).mono fun _ => And.left) h.tab).mono (fun r r' e => .inr ⟨e.1, ?_⟩) le_rfl le_rfl)
    exact h.quiet e.2 h.record h.near h.sound (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl fun _ _ _ => rfl
  rcases cases_post x with o | ⟨j, a, s, v, J, rfl⟩ | ⟨a, j, v, y, rfl⟩
  exacts [step_other h L o, step_stage h L j a s v J, step_test h L a j v y]
omit h

theorem early (F : Fine (R := R) panel C C' ε) : Within R ε (isGuess R) (mid panel C C' 0 0) (mid panel C C' 1 0) := fun D n hD => by
  refine hop (soon C C') (k₁ := fun x B => touchEarly panel C x B >>= fun _ => mid panel C C' 1 0 x B)
    (Rel := fun u B _ T => Tied panel C C' u B T) (Inv := fun B T => ∀ a v j, T (ownAt a v j) ≠ none → Full C B.1 B.2.1.who a v)
    (fun x u B L T h _ => early_step h L x) (fun _ _ => Blur.drop _ _) (fun x B T i => one_keeps x i) ?_ D hD
    ⟨rfl, .refl _, sound_start, fun _ _ => rfl, fun _ _ _ e => (e rfl).elim, fun _ _ _ _ e => absurd e (notMem_empty _), nofun, nofun⟩
    fun _ _ _ e => (e rfl).elim
  intro x B T i
  have none : odds (ν R) (pure False : Run R Prop) T ≤ (isGuess R x).toNat * ENNReal.ofReal ε := by rw [odds_pure, ind_neg id]; exact zero_le
  rcases x with z | _ | _ | _ | _ | ⟨a, j, v, y⟩
  iterate 5 exact none
  rw [soon]
  split_ifs with c
  · exact none
  rcases lst : B.1.last a j with _ | v₀
  · exact none
  have fr : T (ownAt a v₀ j) = Option.none := by_contra fun e => by
    obtain ⟨J, e₁, e₂⟩ := i a v₀ j e
    exact c ⟨v₀, J, lst, e₁, e₂⟩
  dsimp only
  rw [odds_seq]
  refine mean_le _ fun r hr => ?_
  refine (odds_fresh (ν := ν R) (z := ownAt a v₀ j) ((reads_off reads_keys T r hr _ (not_noOwn a v₀ j)).trans fr) _).le.trans ?_
  rw [law_own]
  exact (tag_rare F _ _).trans (by simp [isGuess])

end Tagged
/-- **Tags.** -/
theorem tags {p : Profile} {R : Rings p} {panel : p.Crew → Finset p.Party} {C C' : Finset p.Party} {ε : ℝ}
    (F : Fine (R := R) panel C C' ε) : Tags (R := R) panel C C' ε := ⟨Tagged.early F, Tagged.late, Tagged.lies F⟩

end MoulinCores.Wire.First.Mid
