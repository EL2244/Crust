import MoulinCores.Proof.Wire.FirstBoard.Tags.False

/-! # Tags: the kept entries are drawn at the last message, which makes the entries toward honest signers uniform -/
noncomputable section
namespace MoulinCores.Wire.First.Mid.Tagged
open Common Common.KeyOnly SeedEngine MoulinCores.Wire.Guess Finset Function Classical
open scoped ENNReal
variable {p : Profile} {R : Rings p} {panel : p.Crew → Finset p.Party} {C C' : Finset p.Party} {ε : ℝ}

/-! ## Reading the kept entries of several signers -/
def readOwn (a : Name) (v : View) (L : List p.Party) : Run R (p.Party → Tag R) :=
  L.foldr (fun i k => do let x : Tag R ← cell (.own a v i); (update · i x) <$> k) (pure 0)
theorem run_own (a v i) (T : Tab (V R)) : lawWith (ro (ν R)) (cell (.own a v i)) T = ro (ν R) (ownAt a v i) T := lawWith_call ..
theorem law_own (a v i) : ν R (ownAt a v i) = unif (Tag R) := congrArg (fun i => @unif _ i _) (Subsingleton.elim _ _)
theorem ownAt_ne {a v} {i k : p.Party} (h : k ≠ i) : ownAt (R := R) a v k ≠ ownAt a v i := fun e => h (by cases e; rfl)
theorem read_drawn (a v) (L : List p.Party) (x : p.Party → Tag R) (T : Tab (V R)) (h : ∀ i ∈ L, T (ownAt a v i) = some (x i)) :
    lawWith (ro (ν R)) (readOwn a v L) T = .pure (fun i => if i ∈ L then x i else 0, T) := by
  induction L with
  | nil => exact congrArg PMF.pure (Prod.ext (funext fun i => by simp) rfl)
  | cons i L ih =>
    have := ih fun k m => h k (List.mem_cons_of_mem _ m)
    unfold readOwn at this ⊢
    rw [List.foldr, lawWith_seq, run_own, ro_some (ν R) (z := ownAt a v i) (h i List.mem_cons_self), PMF.pure_bind, lawWith_map, this, PMF.pure_map]
    refine congrArg PMF.pure (Prod.ext (funext fun k => ?_) rfl)
    by_cases e : k = i
    · subst e; simp
    · simp [update_of_ne e, e]
theorem read_fresh (a v) (L : List p.Party) (nd : L.Nodup) (T : Tab (V R)) (h : ∀ i ∈ L, T (ownAt a v i) = none) :
    Coupled (fun r ω => (∀ i ∈ L, r.1 i = ω i) ∧ ∀ z, (∀ i ∈ L, z ≠ ownAt a v i) → r.2 z = T z) 1 0
      (lawWith (ro (ν R)) (readOwn a v L) T) (unif (p.Party → Tag R)) := by
  induction L generalizing T with
  | nil =>
    have := coupled_right (Rel := fun (r : (p.Party → Tag R) × Tab (V R)) ω => (∀ i ∈ ([] : List p.Party), r.1 i = ω i) ∧
      ∀ z, (∀ i ∈ ([] : List p.Party), z ≠ ownAt a v i) → r.2 z = T z) (unif (p.Party → Tag R)) (f := .pure (0, T)) (g := .pure)
      fun _ _ => Coupled.pure ⟨nofun, fun _ _ => rfl⟩
    rwa [PMF.bind_pure] at this
  | cons i L ih =>
    unfold readOwn at ih ⊢
    rw [List.foldr, lawWith_seq]
    rw [unif_update i, run_own, ← law_own a v i]
    refine coupled_seq (ro_fresh (ν := ν R) (z := ownAt a v i) (h i List.mem_cons_self)) ?_
    rintro ⟨x, U⟩ _ ⟨rfl, -, hU⟩
    have ni := (List.nodup_cons.1 nd).1
    rw [lawWith_map]
    refine Coupled.map ((ih (List.nodup_cons.1 nd).2 U fun k m => (hU _ (ownAt_ne (by rintro rfl; exact ni m))).trans
      (h k (List.mem_cons_of_mem _ m))).mono ?_ le_rfl le_rfl)
    rintro r ω ⟨h₁, h₂⟩
    refine ⟨fun k m => ?_, fun z hz => (h₂ z fun k m => hz k (List.mem_cons_of_mem _ m)).trans (hU z (hz i List.mem_cons_self))⟩
    by_cases e : k = i
    · subst e; simp
    · simp only [update_of_ne e]; exact h₁ k ((List.mem_cons.1 m).resolve_left e)

/-! ## The hop -/
variable (panel C) in
/-- The read of the tag keys at the last message of a last stage. -/
def touchLast : Bytes ⊕ Post R → Board R → Run R Unit
  | .inr (.send j (.stage a s v) J), B => if B.1.Allows panel C B.2.1.who (.send j (.stage a s v) J) ∧ s = p.last ∧
      Done C B.2.1 J j (.stage a p.last v) then (fun _ => ()) <$> look .tagKeys else pure ()
  | _, _ => pure ()
theorem reads_keys : Reads NoOwn (look .tagKeys : Run R (p.Party → R.Weights)) := Reads.call (noOwn_table _)
theorem reads_test {τ : ℕ} (hτ : τ = 1 ∨ τ = 2) (B : Board R) (a j v y) : Reads NoOwn (test panel C C' τ B a j v y) := by
  rcases hτ with rfl | rfl <;>
  · simp only [test]; split_ifs
    exacts [reads_keys.bind fun _ => reads_keys.map _, trivial]
/-- A message of a stage from the uniform value `u` and the entries `t` toward honest signers. -/
def built (panel : p.Crew → Finset p.Party) (C C' : Finset p.Party) (M : Notes R) (j : p.Party) (a : Name) (s : ℕ) (v : View) (J : Job R)
    (u : (Label.stage (R := R) a s v).Msg) (t : p.Party → Tag R) : (Label.stage (R := R) a s v).Msg :=
  (Label.stage a s v).gather J.crew j fun O => if (O \ C).erase j ⊆ M.who (.stage a s v) then
    let r := rest panel C C' M J (.stage a s v) O {j}
    (J.base.low v.chal - r.1, J.base.masked v.chal - r.2.1, fun i => if i ∈ C then trueTag J v.chal (J.named.tagKey i) - r.2.2 i else t i)
    else u
theorem stage_eq (τ : ℕ) (M : Notes R) (j a s v J) : stage panel C C' τ M j a s v J = sample (unif (Label.stage (R := R) a s v).Msg) >>= fun u =>
    built panel C C' M j a s v J u <$>
      (if s = p.last ∧ Done C M J j (.stage a p.last v) then toHonest panel C C' τ M j a v J u.2.2 else pure u.2.2) := rfl
theorem stage_early (τ : ℕ) {M : Notes R} {j a s v J} (h : ¬ (s = p.last ∧ Done C M J j (.stage a p.last v))) :
    stage panel C C' τ M j a s v J = (fun u => built panel C C' M j a s v J u u.2.2) <$> sample (unif (Label.stage (R := R) a s v).Msg) := by
  simp only [stage_eq, if_neg h, map_pure, bind_pure_comp]
theorem stage_last (τ : ℕ) {M : Notes R} {j a v J} (d : Done C M J j (.stage a p.last v)) :
    stage panel C C' τ M j a p.last v J = sample (unif (Label.stage (R := R) a p.last v).Msg) >>= fun u =>
      built panel C C' M j a p.last v J u <$> toHonest panel C C' τ M j a v J u.2.2 := by
  simp only [stage_eq, d, and_self, if_true]
theorem late_core (a v) (L : List p.Party) (nd : L.Nodup) (U : Tab (V R)) (fresh : ∀ i, U (ownAt a v i) = none) (c : p.Party → Tag R) :
    Coupled (fun x u => x.1.1 = u.1 ∧ (∀ i ∈ L, u.2.2 i = c i - x.2.1 i) ∧ (∀ i ∉ L, u.2.2 i = x.1.2.2 i) ∧
        ∀ z, (∀ i, z ≠ ownAt a v i) → x.2.2 z = U z) 1 0
      ((unif (Label.stage (R := R) a p.last v).Msg).bind fun u => (lawWith (ro (ν R)) (readOwn a v L) U).map (u, ·))
      (unif (Label.stage (R := R) a p.last v).Msg) := by
  let f (x : (Label.stage (R := R) a p.last v).Msg × (p.Party → Tag R)) : (Label.stage (R := R) a p.last v).Msg × (p.Party → Tag R) :=
    ((x.1.1, x.1.2.1, fun i => if i ∈ L then c i - x.2 i else x.1.2.2 i), fun i => if i ∈ L then c i - x.1.2.2 i else x.2 i)
  have hf : Involutive f := fun x => by
    refine Prod.ext (Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))) (funext fun i => ?_) <;> simp only [f] <;> split_ifs <;> simp
  have one : Coupled (fun x y => x.1 = y.1 ∧ (∀ i ∈ L, x.2.1 i = y.2 i) ∧ ∀ z, (∀ i ∈ L, z ≠ ownAt a v i) → x.2.2 z = U z) 1 0
      ((unif (Label.stage (R := R) a p.last v).Msg).bind fun u => (lawWith (ro (ν R)) (readOwn a v L) U).map (u, ·))
      ((unif (Label.stage (R := R) a p.last v).Msg).bind fun u => (unif (p.Party → Tag R)).map (u, ·)) :=
    coupled_binds _ fun u _ => Coupled.map ((read_fresh a v L nd U fun i _ => fresh i).mono (fun _ _ h => ⟨rfl, h⟩) le_rfl le_rfl)
  refine (one.trans (coupled_invol f hf)).mono ?_ (by simp) (by simp)
  rintro x _ ⟨y, ⟨e₁, e₂, e₃⟩, rfl⟩
  exact ⟨by rw [e₁], fun i m => by simp only [f, if_pos m, e₂ i m], fun i m => by simp only [f, if_neg m, e₁],
    fun z hz => e₃ z fun i _ => hz i⟩
/-- At the last message only the entries toward signers count. -/
theorem built_congr {M : Notes R} {j a v J} (d : Done C M J j (.stage a p.last v)) {u u' : (Label.stage (R := R) a p.last v).Msg} {t t'}
    (h₁ : u.1 = u'.1) (h : ∀ i ∈ crowd C J, t i = t' i) : built panel C C' M j a p.last v J u t = built panel C C' M j a p.last v J u' t' := by
  have d' : (p.signers J.crew \ C).erase j ⊆ M.who (.stage a p.last v) := d
  simp only [built, Label.gather, if_true, if_pos d']
  refine Prod.ext (funext fun i => ?_) (Prod.ext rfl (funext fun i => ?_))
  · dsimp only; split_ifs <;> simp only [h₁]
  · dsimp only; split_ifs with a b
    exacts [rfl, h i (mem_sdiff.2 ⟨a, b⟩), rfl]
/-- The tables agree but for kept entries, which are drawn at complete labels alone. -/
structure Lagged (C : Finset p.Party) (u u' : Board R × Tab (V R)) : Prop where
  eq : u.1 = u'.1
  sound : Sound C u.1.1 u.1.2.1.who
  tab : ∀ z, NoOwn z → u.2 z = u'.2 z
  own : ∀ a v j, u.2 (ownAt a v j) ≠ none → Full C u.1.1 u.1.2.1.who a v
theorem not_noOwn (a v j) : ¬ NoOwn (ownAt (R := R) a v j) := fun h => h a v j rfl

theorem late_sim : Sim (Lagged C) (under (ro (ν R)) (mid panel C C' 1 0))
    (under (ro (ν R)) fun x B => touchLast panel C x B >>= fun _ => mid panel C C' 2 0 x B) := by
  rintro x ⟨B, T⟩ ⟨_, T'⟩ ⟨⟨⟩, h, tab, own⟩
  dsimp only at h tab own
  refine Coupled.map ?_
  dsimp only
  have same (e : mid panel C C' 1 0 x B = mid panel C C' 2 0 x B) (t : touchLast panel C x B = pure ())
      (q : Reads NoOwn (mid panel C C' 2 0 x B)) :
      Coupled (fun r r' => r.1.1 = r'.1.1 ∧ Lagged C (r.1.2, r.2) (r'.1.2, r'.2)) 1 0 (lawWith (ro (ν R)) (mid panel C C' 1 0 x B) T)
        (lawWith (ro (ν R)) (touchLast panel C x B >>= fun _ => mid panel C C' 2 0 x B) T') := by
    rw [t, pure_bind, e]
    refine (coupled_and (reads_coupled q tab) (P := fun r => Sound C r.1.2.1 r.1.2.2.1.who ∧ ∀ a v, Full C B.1 B.2.1.who a v →
      Full C r.1.2.1 r.1.2.2.1.who a v) fun r hr => ⟨mid_sound 2 x h T' r hr, fun _ _ f => mid_full 2 x f T' r hr⟩).mono ?_ le_rfl le_rfl
    rintro ⟨r, U⟩ ⟨_, U'⟩ ⟨⟨⟨⟩, k⟩, s, f⟩
    exact ⟨rfl, rfl, s, k.same, fun a v j e => f a v (own a v j (k.left _ (not_noOwn a v j) ▸ e))⟩
  rcases x with z | x
  · exact same rfl rfl (((quiet_hash z).mono fun _ => And.left).map _)
  rcases cases_post x with o | ⟨j, a, s, v, J, rfl⟩ | ⟨a, j, v, y, rfl⟩
  · refine same (by rw [mid_other _ o, mid_other _ o]) ?_ ?_
    · rcases x with _ | _ | ⟨_, l, _⟩ | _ | _ <;> try rfl
      cases l <;> first | rfl | exact o.elim
    · rw [mid_other _ o]; exact Reads.ite (((reads_other _ _).mono fun _ => And.left).map _) trivial
  swap
  · exact same rfl rfl (by rw [mid_test]; exact Reads.ite ((reads_test (.inr rfl) ..).map _) trivial)
  have q : Reads NoOwn (mid panel C C' 2 0 (.inr (.send j (.stage a s v) J)) B) := by
    rw [mid_stage]; exact Reads.ite (((reads_stage (τ := 2) le_rfl B.2.1 j a s v J).mono fun _ => And.left).map _) trivial
  by_cases ok : B.1.Allows panel C B.2.1.who (.send j (.stage a s v) J)
  swap
  · exact same (by rw [mid_stage, mid_stage, if_neg ok, if_neg ok]) (if_neg fun k => ok k.1) q
  by_cases d : s = p.last ∧ Done C B.2.1 J j (.stage a p.last v)
  swap
  · exact same (by rw [mid_stage, mid_stage, stage_early 1 d, stage_early 2 d]) (if_neg fun k => d k.2) q
  obtain ⟨rfl, d⟩ := d
  let L := ((crowd C J).erase j).toList
  have fresh (i) : T (ownAt a v i) = none := by
    by_contra e
    obtain ⟨J', e₁, e₂⟩ := own a v i e
    rcases ok.2.2.2.1 with z | z <;> rw [z] at e₁ <;> cases e₁
    exact ok.2.1 (e₂ ok.1)
  rw [mid_stage, mid_stage, if_pos ok, if_pos ok, stage_last 1 d, stage_last 2 d, touchLast, if_pos ⟨ok, rfl, d⟩]
  simp only [toHonest, map_bind, map_pure, bind_pure_comp, Functor.map_map, bind_map_left]
  rw [lawWith_sample_seq]
  simp only [lawWith_seq]
  rw [PMF.bind_comm]
  refine coupled_seq (reads_coupled reads_keys tab) ?_
  rintro ⟨K, U⟩ ⟨_, U'⟩ ⟨⟨⟩, k⟩
  dsimp only at k ⊢
  have := late_core a v L (nodup_toList _) U (fun i => (k.left _ (not_noOwn a v i)).trans (fresh i))
    fun i => trueTag J v.chal (tagKey C' J.named.tagKey K i) - (rest panel C C' B.2.1 J (.stage a p.last v) (p.signers J.crew) {i, j}).2.2 i
  simp only [lawWith_map, lawWith_sample, PMF.map_comp]
  refine coupled_pairs this fun u₀ x u ⟨e₁, e₂, e₃, e₄⟩ => ?_
  have e : built panel C C' B.2.1 j a p.last v J u₀ (fun i => if i = j then u₀.2.2 i else trueTag J v.chal (tagKey C' J.named.tagKey K i) - x.1 i -
      (rest panel C C' B.2.1 J (.stage a p.last v) (p.signers J.crew) {i, j}).2.2 i) = built panel C C' B.2.1 j a p.last v J u u.2.2 := by
    refine built_congr d e₁ fun i hi => ?_
    split_ifs with b
    · exact (e₃ i (by simp [L, b])).symm
    · rw [e₂ i (by simp [L, b, hi])]; abel
  dsimp only [Function.comp]
  rw [e]
  refine ⟨rfl, rfl, h.note ok (0 : (Label.stage (R := R) a p.last v).Msg), fun z hz => (e₄ z fun i => hz a v i).trans (k.same z hz), fun a' v' i o => ?_⟩
  by_cases b : a' = a ∧ v' = v
  · obtain ⟨rfl, rfl⟩ := b
    refine ⟨J, by dsimp only; rw [note_jobs, update_self], ?_⟩
    show _ ⊆ update B.2.1.who _ _ _
    rw [update_self]; exact subset_insert_iff.2 d
  · refine (own a' v' i ?_).note ok (0 : (Label.stage (R := R) a p.last v).Msg)
    dsimp only at o
    rwa [e₄ _ fun i e => b (by cases e; exact ⟨rfl, rfl⟩), k.left _ (not_noOwn a' v' i)] at o

theorem late : Exact R (mid panel C C' 1 0) (mid panel C C' 2 0) := fun D =>
  ((late_sim.under ⟨rfl, sound_start, fun _ _ => rfl, fun _ _ _ e => (e rfl).elim⟩).trans
    (Blur.run (fun _ _ => Blur.drop _ _) _ _)) Prop D ind ind_le_one

end MoulinCores.Wire.First.Mid.Tagged
