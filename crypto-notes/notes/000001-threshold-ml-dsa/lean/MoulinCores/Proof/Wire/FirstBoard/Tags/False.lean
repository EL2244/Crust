import MoulinCores.Proof.Wire.FirstBoard.Tags.Base

/-! # Tags: a test on false values passes only by a guess on the tag keys -/
noncomputable section
namespace MoulinCores.Wire.First.Mid.Tagged
open Common Common.KeyOnly SeedEngine MoulinCores.Wire.Guess Finset Function Classical
open scoped ENNReal
variable {p : Profile} {R : Rings p} {panel : p.Crew → Finset p.Party} {C C' : Finset p.Party} {ε : ℝ}

theorem mid_shape (τ : ℕ) (x : Bytes ⊕ Post R) (B : Board R) (T : Tab (V R)) :
    ∀ r ∈ (lawWith (ro (ν R)) (mid panel C C' τ 0 x B) T).support, r.1.2 = B ∨
      ∃ y s, B.1.Allows panel C B.2.1.who y ∧ r.1.2.1 = B.1.note y s ∧ r.1.2.2.1.who = whoAfter B.2.1.who y := by
  intro r hr
  rcases x with z | x
  · rw [mid_hash, mem_lawWith_map] at hr
    obtain ⟨_, -, rfl⟩ := hr; exact .inl rfl
  rcases cases_post x with o | ⟨j, a, s, v, J, rfl⟩ | ⟨a, j, v, y, rfl⟩
  · rw [mid_other τ o] at hr
    split_ifs at hr with ok
    · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
      exact .inr ⟨x, _, ok, rfl, wrote_who (other_fit o _ _ y hy)⟩
    · rw [mem_lawWith_pure.1 hr]; exact .inl rfl
  · rw [mid_stage] at hr
    split_ifs at hr with ok
    · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
      exact .inr ⟨_, (Label.stage a s v).shown j y.1, ok, rfl, rfl⟩
    · rw [mem_lawWith_pure.1 hr]; exact .inl rfl
  · rw [mid_test] at hr
    split_ifs at hr with ok
    · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
      exact .inr ⟨_, y.1, ok, rfl, rfl⟩
    · rw [mem_lawWith_pure.1 hr]; exact .inl rfl
theorem mid_full (τ : ℕ) (x : Bytes ⊕ Post R) {B : Board R} {a v} (h : Full C B.1 B.2.1.who a v) (T : Tab (V R)) :
    ∀ r ∈ (lawWith (ro (ν R)) (mid panel C C' τ 0 x B) T).support, Full C r.1.2.1 r.1.2.2.1.who a v := fun r hr => by
  rcases mid_shape τ x B T r hr with e | ⟨y, s, ok, e, e'⟩
  · rwa [e]
  · rw [e, e']; exact h.note ok s
/-- Each step keeps the record sound. -/
theorem mid_sound (τ : ℕ) (x : Bytes ⊕ Post R) {B : Board R} (h : Sound C B.1 B.2.1.who) (T : Tab (V R)) :
    ∀ r ∈ (lawWith (ro (ν R)) (mid panel C C' τ 0 x B) T).support, Sound C r.1.2.1 r.1.2.2.1.who := fun r hr => by
  rcases mid_shape τ x B T r hr with e | ⟨y, s, ok, e, e'⟩
  · rwa [e]
  · rw [e, e']; exact h.note ok s
theorem closed_unique {B : Board R} {a j v v' J J'} (h : Closed C B a j v J) (h' : Closed C B a j v' J') : v = v' ∧ J = J' := by
  obtain rfl : v = v' := Option.some.inj (h.1.symm.trans h'.1)
  exact ⟨rfl, Option.some.inj (h.2.1.symm.trans h'.2.1)⟩
theorem _root_.MoulinCores.Wire.First.Mid.Closed.named {B : Board R} {a j v J} (h : Closed C B a j v J) :
    B.1.named a j = J.named.tagKey := by simp only [Record.named, h.1, Option.bind_some, h.2.1, Option.map_some, Option.getD_some]
/-- The tags of the reported values. -/
def toldTag (B : Board R) (a : Name) (v : View) (K : R.Weights) : Tag R :=
  tagOf K (fun e => R.upTop (R.digitsOf (((B.1.fixed a).map (·.lead)).getD 0) v.top e)) fun i => R.upLow (v.low i)
theorem look_keys (T : Tab (V R)) : lawWith (ro (ν R)) (look .tagKeys : Run R (p.Party → R.Weights)) T = ro (ν R) keysAt T := lawWith_call ..
theorem keys_has {T : Tab (V R)} {r : (p.Party → R.Weights) × Tab (V R)} (hr : r ∈ (lawWith (ro (ν R)) (look .tagKeys : Run R (p.Party → R.Weights)) T).support) : r.2 keysAt = some r.1 :=
  ro_has (ν := ν R) (z := keysAt) (T := T) ((congrArg (r ∈ PMF.support ·) (look_keys T)).mp hr)
theorem test_closed {τ : ℕ} (hτ : τ = 1 ∨ τ = 2) {B : Board R} {a j v₀ J} (h : Closed C B a j v₀ J) (v reply) (T : Tab (V R)) :
    lawWith (ro (ν R)) (test panel C C' τ B a j v reply) T = lawWith (ro (ν R)) ((fun K : p.Party → R.Weights =>
      excess panel C C' B a j v₀ J reply + trueTag J v₀.chal (tagKey C' J.named.tagKey K j) = toldTag B a v (tagKey C' J.named.tagKey K j)) <$> (look .tagKeys : Run R (p.Party → R.Weights))) T := by
  have e : ∃ x : View × Job R, Closed C B a j x.1 x.2 := ⟨(v₀, J), h⟩
  obtain ⟨e₁, e₂⟩ := closed_unique e.choose_spec h
  rcases hτ with rfl | rfl <;>
  · simp only [test, dif_pos e, e₁, e₂, trueTest, h.named]
    exact call_twice (ν := ν R) (V := V R) keysAt (fun K K' : p.Party → R.Weights => excess panel C C' B a j v₀ J reply +
      trueTag J v₀.chal (tagKey C' J.named.tagKey K j) = toldTag B a v (tagKey C' J.named.tagKey K' j)) T
theorem test_open {τ : ℕ} (hτ : τ = 1 ∨ τ = 2) {B : Board R} {a j} (h : ¬ ∃ v₀ J, Closed C B a j v₀ J) (v reply) :
    test panel C C' τ B a j v reply = pure False := by
  have e : ¬ ∃ x : View × Job R, Closed C B a j x.1 x.2 := fun ⟨x, k⟩ => h ⟨_, _, k⟩
  rcases hτ with rfl | rfl <;> simp only [test, dif_neg e]

variable (panel C C') in
/-- The guess at a test on false values. -/
def lie : Bytes ⊕ Post R → Board R → Run R Prop
  | .inr (.test a j v reply), B => if h : ∃ x : View × Job R, Closed C B a j x.1 x.2 ∧ j ∉ C' ∧
      ¬ (v.top = x.2.fixed.arc ∧ v.low = x.2.base.low x.1.chal) then
      (fun K : p.Party → R.Weights => excess panel C C' B a j h.choose.1 h.choose.2 reply + trueTag h.choose.2 h.choose.1.chal (K j) =
        toldTag B a v (K j)) <$> look .tagKeys
    else pure False
  | _, _ => pure False
variable (panel C) in
/-- The read of the tag keys at a test after all have sent. -/
def touchKeys : Bytes ⊕ Post R → Board R → Run R Unit
  | .inr (.test a j v reply), B => if B.1.Allows panel C B.2.1.who (.test a j v reply) ∧ ∃ v₀ J, Closed C B a j v₀ J then
      (fun _ => ()) <$> look .tagKeys else pure ()
  | _, _ => pure ()
theorem component {W : Type} [Fintype W] [Nonempty W] (j : p.Party) (g : W → ℝ≥0∞) :
    mean (unif (p.Party → W)) (fun K => g (K j)) = mean (unif W) g := by
  let e : Equiv.Perm (W × (p.Party → W)) := Involutive.toPerm (fun x => (x.2 j, update x.2 j x.1)) fun x => by simp
  have h := mean_unif_equiv e fun x => g x.1
  rw [mean_unif_prod, mean_unif_prod] at h
  simp only [mean_const] at h
  exact (mean_const (unif W) _).symm.trans h
theorem lie_rare (F : Fine (R := R) panel C C' ε) {B : Board R} (h : Sound C B.1 B.2.1.who) {a j v v₀ J} (c : Closed C B a j v₀ J)
    (f : ¬ (v.top = J.fixed.arc ∧ v.low = J.base.low v₀.chal)) (y : Tag R) :
    mean (unif (p.Party → R.Weights)) (fun K => ind (y + trueTag J v₀.chal (K j) = toldTag B a v (K j))) ≤ .ofReal ε := by
  rw [component j fun K => ind (y + trueTag J v₀.chal K = toldTag B a v K)]
  have fx : B.1.fixed a = some J.fixed := h.fixed _ J c.2.1
  by_cases t : v.top = J.fixed.arc
  · refine (mean_ind_mono _ fun K _ e => ?_).trans
      (F.rings.low (v.low - J.base.low v₀.chal) (fun e => f ⟨t, sub_eq_zero.1 e⟩) y.1)
    have := congrArg Prod.fst e
    simp only [trueTag, toldTag, tagOf, Prod.fst_add] at this
    simp only [Pi.sub_apply, map_sub, mul_sub, sum_sub_distrib, ← this]; ring
  · refine (mean_ind_mono _ fun K _ e => ?_).trans
      (F.rings.top (R.digitsOf J.fixed.lead v.top) (R.digitsOf J.fixed.lead J.fixed.arc) (fun e => t (funext fun i => ?_)) y.2)
    · have := congrArg Prod.snd e
      simp only [trueTag, toldTag, tagOf, Prod.snd_add, fx, Option.map_some, Option.getD_some] at this
      simp only [mul_sub, sum_sub_distrib, ← this]; ring
    · have : R.split (v.top i - J.fixed.lead i) = R.split (J.fixed.arc i - J.fixed.lead i) := funext fun d => congrFun e (i, d)
      exact sub_left_injective (F.rings.split this)
theorem reads_stage {τ : ℕ} (hτ : 2 ≤ τ) (M : Notes R) (j a s v J) : Reads Quiet (stage panel C C' τ M j a s v J) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hτ
  exact (Reads.sample _).bind fun _ => Reads.bind (Reads.ite trivial trivial) fun _ => trivial
theorem reads_three (x : Bytes ⊕ Post R) (B : Board R) : Reads Quiet (mid panel C C' 3 0 x B) := by
  rcases x with z | x
  · exact (quiet_hash z).map _
  rcases cases_post x with o | ⟨j, a, s, v, J, rfl⟩ | ⟨a, j, v, y, rfl⟩
  · rw [mid_other _ o]; exact Reads.ite ((reads_other _ _).map _) trivial
  · rw [mid_stage]; exact Reads.ite ((reads_stage (τ := 3) (by omega) B.2.1 j a s v J).map _) trivial
  · rw [mid_test]; exact Reads.ite trivial trivial

theorem lies (F : Fine (R := R) panel C C' ε) : Within R ε (isGuess R) (mid panel C C' 2 0) (mid panel C C' 3 0) := fun D n hD => by
  refine hop (lie panel C C') (k₁ := fun x B => touchKeys panel C x B >>= fun _ => mid panel C C' 3 0 x B)
    (Rel := fun u B _ T => u = (B, T) ∧ Sound C B.1 B.2.1.who) (Inv := fun B T => T keysAt = none ∧ Sound C B.1 B.2.1.who)
    ?_ (fun _ _ => Blur.drop _ _) (fun x B T i r hr => ⟨?_, mid_sound 3 x i.2 T r hr⟩) ?_ D hD ⟨rfl, sound_start⟩ ⟨rfl, sound_start⟩
  · rintro x _ B L T ⟨rfl, h⟩ -
    have same (e : mid panel C C' 2 0 x B = mid panel C C' 3 0 x B) (t : touchKeys panel C x B = pure ()) :
        Coupled (fun r r' => Hit (ν R) (lie panel C C') ((x, B) :: L) r'.2 ∨ r.1 = r'.1.1 ∧ r.2 = (r'.1.2, r'.2) ∧ Sound C r'.1.2.1 r'.1.2.2.1.who) 1 0
          (under (ro (ν R)) (mid panel C C' 2 0) x (B, T))
          (lawWith (ro (ν R)) (touchKeys panel C x B >>= fun _ => mid panel C C' 3 0 x B) T) := by
      rw [t, pure_bind, under, e]
      have := coupled_maps (Rel := fun r r' => Hit (ν R) (lie panel C C') ((x, B) :: L) r'.2 ∨
          r.1 = r'.1.1 ∧ r.2 = (r'.1.2, r'.2) ∧ Sound C r'.1.2.1 r'.1.2.2.1.who) (lawWith (ro (ν R)) (mid panel C C' 3 0 x B) T)
        (f := fun r => (r.1.1, r.1.2, r.2)) (g := id) fun r hr => .inr ⟨rfl, rfl, mid_sound 3 x h T r hr⟩
      rwa [PMF.map_id] at this
    rcases x with z | x
    · exact same rfl rfl
    rcases cases_post x with o | ⟨j, a, s, v, J, rfl⟩ | ⟨a, j, v, y, rfl⟩
    · refine same (by rw [mid_other _ o, mid_other _ o]) ?_
      rcases x with _ | _ | _ | _ | _ <;> first | rfl | exact o.elim
    · exact same rfl rfl
    by_cases ok : B.1.Allows panel C B.2.1.who (.test a j v y)
    swap
    · exact same (by rw [mid_test, mid_test, if_neg ok, if_neg ok]) (if_neg fun k => ok k.1)
    by_cases c : ∃ v₀ J, Closed C B a j v₀ J
    swap
    · refine same ?_ (if_neg fun k => c k.2)
      rw [mid_test, mid_test, test_open (.inr rfl) c]
      have e : (∃ v₀ J, Closed C B a j v₀ J ∧ Verified C' J j v₀ v (excess panel C C' B a j v₀ J y)) = False :=
        eq_false fun ⟨v₀, J, k, _⟩ => c ⟨v₀, J, k⟩
      simp only [test, e]
    obtain ⟨v₀, J, c⟩ := c
    rw [under, mid_test, mid_test, if_pos ok, if_pos ok, touchKeys, if_pos ⟨ok, v₀, J, c⟩, lawWith_map, test_closed (.inr rfl) c]
    simp only [test, map_pure, bind_pure_comp, Functor.map_map, lawWith_map, PMF.map_comp, look_keys]
    refine coupled_maps _ fun r hr => ?_
    dsimp only [Function.comp]
    have fx : B.1.fixed a = some J.fixed := h.fixed _ J c.2.1
    have one : (∃ v₀ J, Closed C B a j v₀ J ∧ Verified C' J j v₀ v (excess panel C C' B a j v₀ J y)) =
        Verified C' J j v₀ v (excess panel C C' B a j v₀ J y) :=
      propext ⟨fun ⟨v', J', c', e⟩ => by obtain ⟨rfl, rfl⟩ := closed_unique c c'; exact e, fun e => ⟨v₀, J, c, e⟩⟩
    rw [one, Verified, tagKey]
    by_cases m : j ∈ C'
    · have t (K) : toldTag B a v K = tagOf K (fun e => R.upTop (R.digitsOf J.fixed.lead v.top e)) fun i => R.upLow (v.low i) := by
        simp only [toldTag, fx, Option.map_some, Option.getD_some]
      rw [if_pos m, if_pos m, t, propext eq_sub_iff_add_eq]
      exact .inr ⟨rfl, rfl, h.note ok _⟩
    rw [if_neg m, if_neg m]
    by_cases f : v.top = J.fixed.arc ∧ v.low = J.base.low v₀.chal
    · have e : (excess panel C C' B a j v₀ J y + trueTag J v₀.chal (r.1 j) = toldTag B a v (r.1 j)) =
          (v.top = J.fixed.arc ∧ v.low = J.base.low v₀.chal ∧ excess panel C C' B a j v₀ J y = 0) := by
        have t : toldTag B a v (r.1 j) = trueTag J v₀.chal (r.1 j) := by simp only [toldTag, trueTag, fx, f.1, f.2, Option.map_some, Option.getD_some]
        rw [t, add_eq_right]
        exact propext ⟨fun e => ⟨f.1, f.2, e⟩, fun e => e.2.2⟩
      rw [e]
      exact .inr ⟨rfl, rfl, h.note ok _⟩
    · have e : (v.top = J.fixed.arc ∧ v.low = J.base.low v₀.chal ∧ excess panel C C' B a j v₀ J y = 0) = False :=
        eq_false fun ⟨a₁, a₂, _⟩ => f ⟨a₁, a₂⟩
      rw [e]
      by_cases w : excess panel C C' B a j v₀ J y + trueTag J v₀.chal (r.1 j) = toldTag B a v (r.1 j)
      · refine .inl ⟨_, List.mem_cons_self, ?_⟩
        have g : ∃ x : View × Job R, Closed C B a j x.1 x.2 ∧ j ∉ C' ∧ ¬ (v.top = x.2.fixed.arc ∧ v.low = x.2.base.low x.1.chal) :=
          ⟨(v₀, J), c, m, f⟩
        obtain ⟨e₁, e₂⟩ := closed_unique g.choose_spec.1 c
        simp only [lie, dif_pos g, e₁, e₂]
        have k : r.2 keysAt = some r.1 := keys_has (T := T) (r := r) hr
        exact (odds_drawn (ν := ν R) (z := keysAt) k _).trans (ind_pos w)
      · rw [eq_false w]
        exact .inr ⟨rfl, rfl, h.note ok _⟩
  · exact (reads_off (reads_three x B) T r hr _ fun k => k.2 rfl).trans i.1
  · rintro x B T ⟨t, h⟩
    have none : odds (ν R) (pure False : Run R Prop) T ≤ (isGuess R x).toNat * ENNReal.ofReal ε := by rw [odds_pure, ind_neg id]; exact zero_le
    rcases x with z | _ | _ | _ | _ | ⟨a, j, v, y⟩
    iterate 5 exact none
    rw [lie]
    split_ifs with g
    · refine (odds_fresh (z := keysAt) t _).le.trans ((lie_rare F h g.choose_spec.1 g.choose_spec.2.2 _).trans ?_)
      simp [isGuess]
    · exact none

end MoulinCores.Wire.First.Mid.Tagged
