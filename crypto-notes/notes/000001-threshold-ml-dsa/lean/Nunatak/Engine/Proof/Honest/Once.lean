import Nunatak.Engine.Proof.Honest.Fresh
/-! # The test of a signer's proof on a fresh value, along a run -/
noncomputable section
namespace Nunatak.Engine.Honest
open Classical Finset Function Common Nunatak.Protocol Tools Hosts Inputs
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option maxRecDepth 20000
variable {F : Field₂} {M : EtaMac}

theorem accepts_vh {vh vh' : Inputs F M → RunState F M → (ℕ → F.E) → PMF F.E} {I : Inputs F M} {st : RunState F M}
    (h : (levelsIn st).length = 4 → vh I st = vh' I st) (J : Inputs F M) (P Q : Part F M) (b : Body F) :
    (tested vh).accepts I J P Q st b = (tested vh').accepts I J P Q st b := by
  simp only [Play.shifted]
  by_cases hl : b.level.isSome ∧ (levelsIn st).length = 4
  · rw [h hl.2]
  · simp only [if_neg hl]
theorem takeAfter_vh {W : World} {Q : Type} {R : Q → Type} {σ : Type} (hk : Hook F M W Q R σ) (A : Mat) (c : Corruption)
    {vh vh' : Inputs F M → RunState F M → (ℕ → F.E) → PMF F.E} {v : Piece → Sid → Seed F M} (v') (i : ℕ) {r : Run F M}
    {rq : Request} {sd : Sid} (h : (levelsIn r.st).length = 4 → vh (Run.inputs F M A r rq sd v) r.st = vh' (Run.inputs F M A r rq sd v) r.st)
    (P : Part F M) (b : Body F) (z : RState F M) (s : σ) :
    (tested vh).takeAfter hk A c v v' i r rq sd P b z s = (tested vh').takeAfter hk A c v v' i r rq sd P b z s := by
  unfold Play.takeAfter Play.take
  simp only [accepts_vh h]; rfl
theorem mix_take (d : PMF F.E) (I J : Inputs F M) (P Q : Part F M) (st : RunState F M) (b : Body F) (T : Table F M) (G) :
    mean (lr ((tested fun _ _ _ => d).take I J P Q st b) T) G =
      mean d fun v => mean (lr ((tested fun _ _ _ => PMF.pure v).take I J P Q st b) T) G := by
  unfold Play.take
  simp only [lr, mean_lawWith_seq]
  generalize hG : (fun r : Prop × Table F M => mean (lawWith _ _ r.2) G) = G'
  have (v : F.E) : (fun r : Prop × Table F M => mean (lawWith (ro (ν F M)) (if r.1 then
      if (st.mine.filterMap (·.fin)) ≠ [] then pure (some (none, decide (RunState.delivered { st with theirs := st.theirs ++ [b] })),
        { st with theirs := st.theirs ++ [b] })
      else (tested fun _ _ _ => PMF.pure v).send I P { st with theirs := st.theirs ++ [b] } >>= fun x =>
        if x.1 = ⟨none, [], none, none, none⟩ ∧ ¬ x.2.delivered then pure (none, { st with theirs := st.theirs ++ [b], failed := true })
        else pure (some (some x.1, decide x.2.delivered), x.2)
      else pure (none, { st with failed := true })) r.2) G) = G' := hG
  refine Eq.trans ?_ (mean_congr _ fun v _ => congrArg _ (this v).symm)
  simp only [Play.shifted, mean_lawWith_seq]
  rw [mean_comm d]; refine congrArg _ (funext fun _ => ?_)
  rw [mean_comm d]; refine congrArg _ (funext fun _ => ?_)
  split_ifs
  · simp only [mean_lawWith_seq, mean_lawWith_sample, mean_pure]
    rw [mean_comm d]
  · rw [mean_const]

namespace Setup
variable [EarlyRule] {S : Setup F M} {Θ Θ' : SeedTable F M} {z : RState F M} {st : EagerState F M}
  {T : Table F M} {g : SlipKind → ℝ≥0∞}
/-- A step either does not read the value of the test, or is the relay of a body to a run that holds four levels. -/
theorem step_cases (x : FCall S.W F M) (z : RState F M) (st : EagerState F M) :
    (∀ Θ vh vh', engineWith S.c (S.ops Θ (tested vh)) x (z, st) = engineWith S.c (S.ops Θ (tested vh')) x (z, st)) ∨
    ∃ i r rq sd P b, x = .inr (.relay i) ∧ z.runs[i]? = some r ∧ r.request = some rq ∧ r.sid = some sd ∧
      r.st.failed = false ∧ BothHonest S.c r.plan.roles ∧ (levelsIn r.st).length = 4 ∧
      ∀ Θ vh, engineWith S.c (S.ops Θ (tested vh)) (.inr (.relay i)) (z, st) =
        (tested vh).takeAfter (S.hook Θ) S.a.2 S.c (S.seeds Θ rq sd) (S.seeds Θ rq sd) i r rq sd P b (S.readZ Θ rq sd z st)
          (st.fetch S.c Θ rq sd) := by
  have tk (i : ℕ) (r : Run F M) (b : Body F) (h : ¬ (BothHonest S.c r.plan.roles ∧ (levelsIn r.st).length = 4)) (Θ vh vh') :
      (S.ops Θ (tested vh)).take i r b (z, st) = (S.ops Θ (tested vh')).take i r b (z, st) := by
    simp only [ops, Ops.play]
    by_cases hb : BothHonest S.c r.plan.roles
    · simp only [pick_both _ hb]
      split
      · split_ifs
        · exact congrArg _ (funext fun _ => takeAfter_vh _ _ _ _ _ (fun h' => absurd ⟨hb, h'⟩ h) ..)
        · rfl
      · rfl
    · simp only [pick_not _ hb]
  have pt (Θ vh vh') : (S.ops Θ (tested vh)).part = (S.ops Θ (tested vh')).part := by
    funext i r rq sd x mac u
    simp only [ops, Ops.play]
    by_cases hb : BothHonest S.c r.plan.roles
    · simp only [pick_both _ hb]; rfl
    · simp only [pick_not _ hb]
  rcases x with y | x
  · exact .inl fun _ _ _ => rfl
  cases x with
  | part i x mac => exact .inl fun Θ vh vh' => by simp only [engineWith, pt Θ vh vh']
  | body i b =>
    refine .inl fun Θ vh vh' => ?_
    simp only [engineWith]
    split
    · split
      · rename_i r _ _ rq hq
        split_ifs with hc
        · exact tk _ _ _ (fun h => both_other h.1 _ ((Run.request_some hq).1 ▸ hc)) ..
        · rfl
      · rfl
    · rfl
  | relay i =>
    simp only [engineWith]
    rcases hr : z.runs[i]? with _ | r
    · exact .inl fun _ _ _ => rfl
    by_cases h : BothHonest S.c r.plan.roles ∧ (levelsIn r.st).length = 4
    swap; · exact .inl fun Θ vh vh' => by simp only [tk _ r _ h Θ vh vh']
    rcases hq : r.request with _ | rq
    · exact .inl fun _ _ _ => by simp only [hq]
    rcases hs : r.sid with _ | sd
    · exact .inl fun _ _ _ => by simp only [hq, hs]
    by_cases hc : S.c.At rq.plan.roles (roleOf (1 - r.me))
    · exact .inl fun _ _ _ => by simp only [hq, hs, if_pos hc]
    rcases hr' : z.runs.find? (fun r' => r'.me = 1 - r.me ∧ r'.sid = some sd) with _ | r'
    · exact .inl fun _ _ _ => by simp only [hq, hs, hr']
    rcases hb : r'.st.mine[r.st.theirs.length]? with _ | b
    · exact .inl fun _ _ _ => by simp only [hq, hs, hr', hb]
    by_cases hg : r'.gs = r.gs
    swap; · exact .inl fun _ _ _ => by simp only [hq, hs, hr', hb, if_neg hg]
    rcases hP : r.st.part with _ | P
    · exact .inl fun _ _ _ => by simp only [hq, hs, hr', hb, ops, Ops.play, hP]
    by_cases hd : ¬ r.st.failed ∧ ¬ r.done
    swap; · exact .inl fun _ _ _ => by simp only [hq, hs, hr', hb, ops, Ops.play, hP, if_neg hd]
    refine .inr ⟨i, r, rq, sd, P, b, rfl, hr, hq, hs, by simpa using hd.1, h.1, h.2, fun Θ vh => ?_⟩
    simp only [hr, hq, hs, if_neg hc, hr', hb, if_pos hg, ops, Ops.play, hP, if_pos hd, pick_both _ h.1]
    rw [seedsZ_eq, pure_bind]; rfl
  | sign x => exact .inl fun _ _ _ => by cases x <;> rfl
  | _ => exact .inl fun _ _ _ => rfl

theorem local_tested (hκ : S.κ.Reads S.c) (hc : S.c.active) (d : PMF F.E) (x : FCall S.W F M) (u : U F M)
    (hz : u.1.1.Good S.c) (hl : first u = none) (h : Differ S.c (fun sd _ => DNamed S.c u.1.1 sd) Θ Θ')
    (Φ : FReply S.W F M x × U F M → ℝ≥0∞) (hΦ : Marked first g Φ) :
    mean (S.host Θ (tested fun _ _ _ => d) x u) Φ = mean (S.host Θ' (tested fun _ _ _ => d) x u) Φ := by
  obtain ⟨⟨z, st⟩, T⟩ := u
  have := frame_step (z := z) (st := st) (T := T) (Off := fun _ => False) h.1 hz (first_none.1 hl) False.elim (agrees_tables hκ hc h.1 hz (fun _ _ _ => d)
    (fun rq sd hd => ?_) fun _ _ _ _ => .inl rfl) x ⟨hΦ, fun _ h => h.elim⟩
  · simpa only [abs_keepAll] using this
  by_cases hn : DNamed S.c z sd
  · obtain ⟨rq', a₁, a₂⟩ := hn
    have ne : rq' ≠ rq := by rintro rfl; exact hd a₂
    refine .inr (.inl ⟨fun hl => ?_, fun hm => ne (hz.names.one _ a₁ _ hm rfl)⟩)
    exact ne ((hz.named rq sd hl).names.one _ (named_sub _ _ _ a₁) _ (RState.named_names ..) rfl)
  · exact .inl fun j => h.2 sd j hn

/-- **The value of the test is a fresh draw**, in the mean over a uniform table. -/
theorem run_fresh (hκ : S.κ.Reads S.c) (hc : S.c.active) {α : Type} (p : Common.Prog (FCall S.W F M) (FReply S.W F M) α)
    (f : α × Log → ℝ≥0∞) :
    (mean (unif (SeedTable F M)) fun Θ => mean (lawWith (S.host Θ mid) p startEager) (final f g)) =
      mean (unif (SeedTable F M)) fun Θ => mean (lawWith (S.host Θ fresh) p startEager) (final f g) := by
  have hd (vh) : Decodes (tested vh : Play F M) := decodes_shifted _ _ _ _
  have named {π : Play F M} {Θ x u y} (hy : y ∈ (S.host Θ π x u).support) {Θ₁ Θ₂ : SeedTable F M}
      (h : Differ S.c (fun sd _ => DNamed S.c u.1.1 sd) Θ₁ Θ₂) : Differ S.c (fun sd _ => DNamed S.c y.2.1.1 sd) Θ₁ Θ₂ :=
    ⟨h.1, fun sd j hn => h.2 sd j fun ⟨rq, a, b⟩ => hn ⟨rq, (moves_step x u hy).names a, b⟩⟩
  have := once (unif (SeedTable F M)) (h := fun Θ => S.host Θ mid) (h' := fun Θ => S.host Θ fresh) (hd := first) (g := g)
    (Inv := fun u => u.1.1.Good S.c) (Fr := fun u => Differ S.c (Unread S.c u))
    (Gn := fun u => Differ S.c (fun sd _ => DNamed S.c u.1.1 sd)) (sticks _) (sticks _)
    (fun _ _ _ hu _ _ hy hl => good_step (hd _) hu hy hl) (fun _ _ _ hu _ _ hy hl => good_step (hd _) hu hy hl)
    (fun Θ x u hu _ y hy hl Θ₁ Θ₂ h => ⟨h.1, fun sd j hn => h.2 sd j fun h' => hn ⟨fun ⟨rq, a, b⟩ =>
      h'.1 ⟨rq, (moves_step x u hy).names a, b⟩, fun hk => h'.2 ((moves_step x u hy).checked (hd _) (first_none.1 hl) hu hk)⟩⟩)
    (fun x ⟨⟨z, st⟩, T⟩ hu hl y hly Θ Θ' h => ?_) (fun _ _ _ _ _ _ hy _ _ _ h => named hy h)
    (fun x u hu hl _ _ h Φ hΦ => local_tested hκ hc _ x u hu hl h Φ hΦ) (fun x ⟨⟨z, st⟩, T⟩ hu hl w hw B hB hB' => ?_)
    p startEager (RState.good_init _) rfl (fun _ => 1) (fun _ _ _ => rfl) (final f g) (marked_final f)
  · simpa only [one_mul] using this
  · have := frame_step (z := z) (st := st) (T := T) (g := 0) (Off := fun u => ¬ Differ S.c (Unread S.c u) Θ Θ') h.1 hu (first_none.1 hl) False.elim
      (agrees_tables hκ hc h.1 hu (fun I st w => PMF.pure (vhat I st w)) (fun rq sd hd => ?_) fun r rq sd hd => ?_) x
      (Φ := fun r => ind (r = y)) ⟨fun r k hk => ind_neg (by rintro rfl; simp [hly] at hk), fun r hr => ind_neg (by
        rintro rfl; exact hr h)⟩
    · simp only [abs_keepAll, mean_ind_eq] at this; exact this
    · by_cases e : ∀ j, (Θ (S.c.party, sd)).proof j = (Θ' (S.c.party, sd)).proof j
      · exact .inl e
      · exact .inr (.inr fun u hn h' => e fun j => h'.2 sd j fun hu => hu.1 ⟨rq, hn, hd⟩)
    · by_cases e : (Θ (S.c.party, sd)).proof (1 - r.me) = (Θ' (S.c.party, sd)).proof (1 - r.me)
      · refine .inl (funext fun w => congrArg PMF.pure ?_)
        have hI := strip_inputs h.1 r rq sd
        unfold vhat
        rw [strip_secondTables hI, strip_coins hI]
        simp only [Run.inputs, Inputs.other, seedC_eq hd, e]
      · exact .inr fun u hn h' => e (h'.2 sd _ fun hu => hu.2 hn)
  · rcases step_cases x z st with hx | ⟨i, r, rq, sd, P, b, rfl, hi, hq, hs, hf, hb, h4, hx⟩
    · exact mean_congr _ fun Θ _ => by simp only [host, hostPlay, under, mid, fresh]; rw [hx Θ]
    have hm := List.mem_of_getElem? hi
    have hn := named_of_run hu hm hq hs
    have hp := (Run.request_some hq).1
    have hdl : S.c.At rq.plan.roles 0 := hp ▸ dealer_of_both hc hb
    set G : SeedTable F M → F.E → ℝ≥0∞ := fun Θ v =>
      mean (S.host Θ (tested fun _ _ _ => PMF.pure v) (.inr (.relay i)) ((z, st), T)) (B Θ) with hG
    have hfresh (Θ : SeedTable F M) : mean (S.host Θ fresh (.inr (.relay i)) ((z, st), T)) (B Θ) = mean (unif F.E) (G Θ) := by
      simp only [hG, host, hostPlay, under, mean_map, fresh, hx Θ]
      unfold Play.takeAfter
      simp only [mean_run_seq]
      exact mix_take ..
    have hun : Unread S.c ((z, st), T) sd (1 - r.me) := by
      refine ⟨fun ⟨rq', a₁, a₂⟩ => a₂ ((show rq = rq' from hu.names.one _ hn _ a₁ rfl) ▸ hdl), fun ⟨r', a₁, a₂, a₃, a₄⟩ => ?_⟩
      obtain rfl : r' = r := hu.unique a₁ hm (by simpa using a₃) a₂ hs
      simp [hf, h4] at a₄
    have hGput (Θ : SeedTable F M) (τ : Stream F) (v : F.E) : G (put S.c sd (1 - r.me) Θ τ) v = G Θ v := by
      have hdf : Differ S.c (fun sd _ => DNamed S.c z sd) Θ (put S.c sd (1 - r.me) Θ τ) := differ_put hc ⟨rq, hn, hdl⟩ Θ τ
      simp only [hG]
      rw [← local_tested hκ hc _ _ ((z, st), T) hu hl hdf _ (hB _)]
      refine mean_congr _ fun y hy => ?_
      rcases e : first y.2 with _ | k
      · exact (hB' y (good_step (hd _) hu hy e) e _ _ (named hy hdf)).symm
      · rw [hB _ y k e, hB _ y k e]
    rw [mean_put S.c sd (1 - r.me)]
    refine mean_congr _ fun Θ _ => ?_
    obtain ⟨e, he⟩ := vhat_eq (Run.inputs F M S.a.2 r rq sd (S.seeds Θ rq sd)) (hp ▸ (hu.honest r hm).2.2) r.st
    have hmid (τ : Stream F) : mean (S.host (put S.c sd (1 - r.me) Θ τ) mid (.inr (.relay i)) ((z, st), T))
        (B (put S.c sd (1 - r.me) Θ τ)) = G Θ (e (τ 0)) := by
      rw [← hGput Θ τ]
      simp only [hG, host, hostPlay, under, mean_map, mid, hx]
      rw [takeAfter_vh (vh' := fun _ _ _ => PMF.pure (e (τ 0)))]
      refine fun _ => funext fun w => congrArg PMF.pure ?_
      rw [he _ (strip_inputs (differ_put (A := fun _ _ => True) hc trivial Θ τ).1 r rq sd).symm]
      simp only [Run.inputs, Inputs.other, seedC_eq hdl, put, update_self]
    simp only [hmid, ← hw _ _ (differ_put hc hun Θ _)]
    rw [mean_mul, hfresh, mean_unif_update (0 : Fin 512)]
    simp only [update_self, mean_const]
    rw [mean_unif_equiv e]
end Setup
end Nunatak.Engine.Honest
