import MoulinTables.Proof.Late.Mid

/-! # Nonces are drawn late -/
noncomputable section
namespace MoulinTables.Late
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal)
open scoped ENNReal
variable {p : Profile} {N : Counts} {ball : Seed → Out} (key : Key)

def liveNonce (s : Seen₃ p) (a : Name) : Prop := s.covers a ≠ none ∧ ¬ Tested s a
/-- The mask `μ`, before and after Commit. -/
def maskLaw (y : Option (Moves × Vec 5 Fq × Vec 6 Fq)) (x : Pair) : PMF (Vec 5 Fq) :=
  y.elim (unif _) fun y => (noise key y.1 x (y.2.2 + key.1.2.app y.2.1)).map fun z => modq z.1 - y.2.1
def postNonce (s : Seen₃ p) (a : Name) : PMF (Nonce p.seeds) := Row.three.table.bind fun x =>
  (maskLaw key (s.commits a) x).map fun μ => ⟨s.cover a, x, hid key (s.cover a) x, μ⟩
instance : Inhabited (Nonce p.seeds) := ⟨⟨⟨0, 0⟩, 0, 0, 0⟩⟩
variable {key}
abbrev NonceStep (ball : Seed → Out) (key : Key) (x : Ask p) (s : Seen₃ p) : Prop := Step (last ball key) (mid ball key) liveNonce (postNonce key) x s

theorem others_nonce {x : Ask p} {s : Seen₃ p} (al : s.Allows N x.use) (a : Option Name)
    (same : ∀ y o b, some b ≠ a → (s.note x.use y o).covers b = s.covers b ∧ (s.note x.use y o).commits b = s.commits b) :
    Others (last ball key) liveNonce (postNonce key) x s a := by
  intro r hr t ht b hb l
  obtain ⟨y, o, rfl⟩ := last_next hr ht
  obtain ⟨e, e'⟩ := same y o b hb
  exact ⟨⟨e ▸ l.1, fun t => l.2 (t.note al.1 y o)⟩, by simp only [postNonce, Seen.cover, e, e']⟩
theorem idle_nonce {x : Ask p} {s : Seen₃ p} (al : s.Allows N x.use)
    (e : ∀ m, mid ball key x (s, m) = (last ball key x s).map fun r => (r.1, r.2.map (·, m)))
    (same : ∀ y o b, (s.note x.use y o).covers b = s.covers b ∧ (s.note x.use y o).commits b = s.commits b) : NonceStep ball key x s :=
  .idle e (others_nonce al none fun y o b _ => same y o b)

theorem step_nonce {s : Seen₃ p} (h : Sound s) {a v} (al : s.Allows N (Ask.nonce a v).use) : NonceStep ball key (.nonce a v) s := by
  have c0 : s.commits a = none := by_contra fun c => by
    obtain ⟨y, c⟩ := Option.ne_none_iff_exists'.1 c
    exact (h.covered a y c).1 al.1
  refine .cell a (fun _ => Row.three.table.bind fun x => (unif (Fin 256 → Short)).bind fun r => (unif (Vec 5 Fq)).map fun μ =>
      let e := (fun i => (product x key.2 i : Short)) - ∑ U, v U - r
      ((e, []), some (s.note (.nonce a v) ⟨v, e⟩, ⟨⟨v, e⟩, x, r, μ⟩))) (fun _ t => postNonce key t a) (fun m => ?_) (.inr fun _ => ?_)
    (fun _ _ _ _ _ => rfl) (others_nonce al _ fun y o b hb => ⟨update_of_ne (by simpa using hb) _ _, rfl⟩)
  · simp only [mid, PMF.map_bind, PMF.map_comp, comp_def, Option.map_some]; congr!
  · have L : last ball key (.nonce a v) s = (unif (Fin 256 → Short)).map fun e => ((e, []), some (s.note (.nonce a v) ⟨v, e⟩)) :=
      (PMF.map_comp ..).trans (PMF.map_comp ..)
    have P (e) : postNonce key (s.note (.nonce a v) ⟨v, e⟩) a =
        Row.three.table.bind fun x => (unif (Vec 5 Fq)).map fun μ => ⟨⟨v, e⟩, x, hid key ⟨v, e⟩ x, μ⟩ := by
      simp [postNonce, Seen.note, Seen.after, Seen.cover, c0, maskLaw]
    refine ext_mean fun φ => ?_
    simp only [thenCell, L, mean_bind, mean_map, Option.elim_some, P]
    rw [mean_comm (unif _) Row.three.table]
    refine mean_congr _ fun x _ => ?_
    rw [← mean_unif_equiv (Equiv.subLeft ((fun i => (product x key.2 i : Short)) - ∑ U, v U))]
    simp only [Equiv.subLeft_apply, sub_sub_cancel, hid]

theorem step_commit {s : Seen₃ p} (h : Sound s) {a C split} (al : s.Allows N (Ask.commit a C split).use) :
    NonceStep ball key (.commit a C split) s := by
  have c0 : s.commits a = none := al.1.2.1
  refine .cell a (fun n => (unif (Vec 5 Fq)).bind fun e => (unif (Vec 6 Fq)).bind fun Ω => (noise key (split.moves C a) n.x Ω).map fun y =>
      (((e, Ω - key.1.2.app e), []), some (s.note (.commit a (split.moves C a)) (e, Ω - key.1.2.app e), { n with mask := modq y.1 - e })))
    (fun _ t => postNonce key t a) (fun m => ?_) (.inl ⟨⟨al.1.1, h.fresh_untested c0⟩, ?_⟩)
    (fun _ _ _ _ _ => rfl) (others_nonce al _ fun y o b hb => ⟨rfl, update_of_ne (by simpa using hb) _ _⟩)
  · simp only [mid, PMF.map_bind, PMF.map_comp, comp_def, Option.map_some]; congr!
  · have L : last ball key (.commit a C split) s = (unif (Vec 5 Fq)).bind fun e => (unif (Vec 6 Fq)).map fun Ω =>
        (((e, Ω - key.1.2.app e), []), some (s.note (.commit a (split.moves C a)) (e, Ω - key.1.2.app e))) := by
      refine (PMF.map_comp ..).trans ((PMF.map_bind ..).trans (congrArg _ (funext fun e => (PMF.map_bind ..).trans ?_)))
      exact congrArg _ (funext fun Ω => PMF.pure_map ..)
    have P (e Ω) : postNonce key (s.note (.commit a (split.moves C a)) (e, Ω - key.1.2.app e)) a = Row.three.table.bind fun x =>
        (noise key (split.moves C a) x Ω).map fun y => ⟨s.cover a, x, hid key (s.cover a) x, modq y.1 - e⟩ := by
      simp only [postNonce, Seen.note, Seen.after, update_self, maskLaw, Option.elim_some, sub_add_cancel, PMF.map_comp]; rfl
    refine ext_mean fun φ => ?_
    simp only [thenCell, L, mean_bind, mean_map, Option.elim_some, P]
    simp only [postNonce, c0, maskLaw, Option.elim_none, mean_bind, mean_map, mean_const]
    rw [mean_comm Row.three.table]
    exact mean_congr _ fun e _ => mean_comm ..

theorem step_verdict {s : Seen₃ p} (h : Sound s) {a κ c D} (al : s.Allows N (Ask.verdict a κ c D).use) :
    NonceStep ball key (.verdict a κ c D) s := by
  obtain ⟨y, cy⟩ := Option.ne_none_iff_exists'.1 (h.masked κ a c D al.1.1)
  obtain ⟨cov, wide⟩ := h.covered a y cy
  refine .last a (fun n => (biased (passes key n (s.face κ) c D)).map fun b : Bool =>
      ((shown key n c b, []), some (s.note (.verdict a κ c D) (shown key n c b), n))) (fun m => ?_) ⟨cov, h.not_tested al.1⟩ ?_
    (fun r hr t ht l => ?_) (others_nonce al _ fun _ _ _ _ => ⟨rfl, rfl⟩)
  · simp only [mid, PMF.map_comp, comp_def, Option.map_some, update_eq_self]
  · have cm : s.commit a = y := by simp [Seen.commit, cy]
    have L : last ball key (.verdict a κ c D) s = ((keyed _ key.2 (s.cover a) (s.face κ) c D y.1).bind (s.finish key.pub a c)).map fun z =>
        ((z, []), some (s.note (.verdict a κ c D) z)) := cm ▸ PMF.map_comp ..
    have T : keyed (three p.seeds) key.2 (s.cover a) (s.face κ) c D y.1 = Row.three.table.bind fun x =>
        (biased (passes key ⟨s.cover a, x, hid key (s.cover a) x, 0⟩ (s.face κ) c D)).bind fun b =>
          if b then (smoothed .three y.1.offset x).map fun z => some (z + shift c key.2) else .pure none := by
      refine (PMF.map_bind ..).trans (congrArg _ (funext fun x => (PMF.map_bind ..).trans (congrArg _ (funext fun b => ?_))))
      cases b
      · rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]; exact PMF.pure_map ..
      · rw [if_pos rfl, if_pos rfl]; exact PMF.map_comp ..
    refine ext_mean fun φ => ?_
    simp only [L, T, postNonce, cy, maskLaw, Option.elim_some, mean_bind, mean_map, noise, Option.map_some]
    refine mean_congr _ fun x _ => ?_
    have e (μ) : passes key ⟨s.cover a, x, hid key (s.cover a) x, μ⟩ (s.face κ) c D =
      passes key ⟨s.cover a, x, hid key (s.cover a) x, 0⟩ (s.face κ) c D := rfl
    simp only [e]
    refine (mean_congr _ fun z _ => mean_comm ..).trans ((mean_comm ..).trans (mean_congr _ fun b _ => ?_))
    cases b
    · simp only [shown, Bool.false_eq_true, if_false, mean_const, mean_pure]
      exact Eq.symm ((mean_pure ..).trans rfl)
    · simp only [shown, if_true, mean_map]
      refine mean_congr _ fun z _ => ?_
      have : s.finish key.pub a c (some (z + shift c key.2)) = (given (y.1.rest .three z) (image key.1.2 · = y.2.2 + key.1.2.app y.2.1)).map
          fun Z => some (modq Z.1 - y.2.1 + modq (scale c key.2.1)) := by
        simp only [Seen.finish, cm]
        refine (congrArg (PMF.map _) (coset_shift wide key.1.2 key.2 z c _)).trans ((PMF.map_comp ..).trans (congrArg (PMF.map · _) (funext fun Z => ?_)))
        simp only [comp_apply, Prod.fst_add, modq_add, shift, add_sub_right_comm]
      rw [this, mean_map]
  · obtain ⟨z, o, rfl⟩ := last_next hr ht
    exact l.2 (tested_verdict al.1 z o)

theorem nonce_step {s : Seen₃ p} (h : Sound s) (x : Ask p) (al : s.Allows N x.use) : NonceStep ball key x s := by
  cases x with
  | nonce a v => exact step_nonce h al
  | commit a C split => exact step_commit h al
  | verdict a κ c D => exact step_verdict h al
  | key | coin =>
    refine idle_nonce al (fun m => ?_) fun _ _ _ => ⟨rfl, rfl⟩
    exact Eq.symm ((PMF.map_comp ..).trans ((PMF.map_comp ..).trans ((PMF.pure_map ..).trans rfl)))
  | plus | mask =>
    refine idle_nonce al (fun m => ?_) fun _ _ _ => ⟨rfl, rfl⟩
    exact Eq.symm ((PMF.map_comp ..).trans ((PMF.map_comp ..).trans rfl))
  | kit =>
    refine idle_nonce al (fun m => ?_) fun _ _ _ => ⟨rfl, rfl⟩
    exact Eq.symm ((PMF.map_comp ..).trans ((PMF.map_comp ..).trans ((PMF.map_comp ..).trans rfl)))
  | complete l =>
    refine idle_nonce al (fun m => ?_) fun _ _ _ => ⟨rfl, rfl⟩
    refine Eq.symm ((PMF.map_comp ..).trans ((PMF.map_bind ..).trans (congrArg (PMF.bind _) (funext fun κ => ?_))))
    split_ifs
    · exact (PMF.pure_map ..).trans rfl
    · exact (PMF.map_comp ..).trans rfl

theorem nonces_late (D : Prog (Ask p) Ask.Shown Prop) (m : Nonces p) :
    val (guarded (fun x (t : Seen₃ p × Nonces p) => t.1.Allows N x.use) (fun x => (x.refuse, [])) (mid ball key)) D (some ({}, m)) =
      val (guarded (fun (x : Ask p) (s : Seen₃ p) => s.Allows N x.use) (fun x => (x.refuse, [])) (last ball key)) D (some {}) :=
  val_late_start (ok := fun (x : Ask p) (s : Seen₃ p) => s.Allows N x.use) Sound
    (fun x u hu al r hr t ht => by obtain ⟨y, o, rfl⟩ := last_next hr ht; exact hu.note al.1 y o)
    (fun x u hu al => nonce_step hu x al) D {} m sound_start fun _ l => l.1 rfl

end MoulinTables.Late
