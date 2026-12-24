import Graupel.Witness.LastMessage.Claims
import Graupel.Witness.OneMore.Spec
/-! # Graupel: the count of answered attempts decides in both directions -/
noncomputable section
namespace Graupel.Control
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} {F : Primitives E} {T N n : ℕ} {C : Finset Party} {g : (z : Oracle) → z.Ans} {pk : PK} {msg : Bytes}
  {pub : Table} {cmd : Party → ℕ → Command types → Prop}

theorem plays_repeated (k) (w : Conf F T N) : Plays g (repeated F T N k pk msg) w fun y =>
    y.1 = (⟨pk, committee T N⟩, msg, List.replicate k (forged T N g pk msg).sig) ∧ y.2 = w :=
  Plays.map (Sure.mono (plays_breaker w) (by rintro _ ⟨e, e'⟩; exact ⟨by rw [e]; rfl, e'⟩))
/-- One signature wins if no attempt on the message is answered. -/
theorem one_wins {w : Conf F T N} (h : Shape pub C n cmd w.log) (few : #C < T) (opens : ∃ s, Opens pub.pk s)
    (no : ∀ i r k new aux, ¬ cmd i r (.reshare k new aux))
    (left : ∀ y r, (∃ i run, w.log.Started i run (.sign r)) → ∃ j ∈ r.signers, j ∉ C ∧ ¬ Finished F T N w.log y j r) :
    Sure g ((model F T N).oneMore (answered F T N) (⟨pub.pk, committee T N⟩, msg, [(forged T N g pub.pk msg).sig]) w) id := by
  refine sure_bind.2 (sure_bind.2 ((forged_accepted opens).mono fun _ v => sure_pure.2 ⟨fun _ m => List.mem_singleton.1 m ▸ v, List.nodup_singleton _,
    ⟨.inl (h.pub ▸ rfl), fun k l => ?_⟩, ?_⟩))
  · rw [reach_eq h few no l]
    exact (card_le_card fun c m => not_not.1 ((honest_iff h ..).not.1 (mem_filter.1 m).2)).trans_lt few
  · refine (congrArg Set.ncard (Set.eq_empty_of_forall_notMem ?_)).trans_lt (by simp)
    rintro x ⟨y, r, I, -, -, -, -, enough, all⟩
    by_cases some : ∃ i run, w.log.Started i run (.sign r)
    · obtain ⟨j, m, good, miss⟩ := left y r some
      exact miss (all j m ((honest_iff h ..).2 good))
    · refine (few.trans_le (enough.trans (card_le_card fun c m => ?_))).false
      rcases (mem_filter.1 m).2 with ⟨-, run, _, _, s, -⟩ | bad
      exacts [(some ⟨c, run, s⟩).elim, not_not.1 ((honest_iff h ..).not.1 bad)]
theorem wonMore : WonMore := fun _ F T N C msg few => by
  refine ⟨chance_one _ fun _ => sure_game fun D _ opens => Sure.mono (plays_repeated 1 _) ?_,
    chance_zero _ fun _ => sure_game fun D _ _ => Sure.mono (plays_repeated 0 _) ?_,
    chance_zero _ fun _ => sure_game fun D _ _ => Sure.mono (plays_repeated 2 _) ?_⟩ <;> rintro _ ⟨e, e'⟩ <;> rw [e, e']
  · exact one_wins (shape_start D) few opens (fun _ _ _ _ _ => id) fun _ _ ⟨_, _, s⟩ => ((shape_start D).started _ _ _ s).elim
  · exact sure_bind.2 (sure_all _ fun _ u => Nat.not_lt_zero _ u.2.2.2)
  · exact sure_bind.2 (sure_all _ fun _ u => by simpa using u.2.1)
theorem countsAttempts : CountsAttempts := fun E F T N C t I msg few many good any has passes lie => by
  have start (D : Dealt) (l) : ∀ e ∈ (D.start F C : Conf F T N).log.events, Placed l e := fun e m => by
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; trivial
  have run (g D l sub) := (plays_stopped (g := g) (msg := msg) (lie := lie) D (fun _ => passes ..) few many good any has l sub).and
    (plays_within (within_stopped D.table.pk l) _ (start D l))
  refine ⟨fun j m => chance_one _ fun g => sure_game fun D _ opens => Plays.bind (run g D _ (erase_subset ..)) ?_,
    chance_zero _ fun g => sure_game fun D _ _ => Plays.bind (run g D _ (Subset.refl _)) ?_⟩
  · rintro ⟨c, w⟩ ⟨⟨rid, -, -, -, sh, -⟩, placed⟩
    refine Sure.mono (plays_repeated 1 _) ?_
    rintro _ ⟨e, e'⟩
    rw [e, e']
    refine one_wins sh few opens (by rintro _ _ _ _ _ (⟨-, u⟩ | ⟨-, u⟩) <;> cases u) ?_
    rintro y r ⟨i, run, s⟩
    obtain ⟨-, u⟩ | ⟨-, u⟩ := sh.started _ _ _ s <;> cases u
    exact ⟨j, m, (good j m).2, fun ⟨_, _, _, _, _, _, _, ev⟩ => notMem_erase j _ (placed _ ev)⟩
  · rintro ⟨c, w⟩ ⟨⟨rid, view, o, v', sh, picks, h⟩, placed⟩
    refine Plays.map (Sure.mono (plays_repeated 1 _) ?_)
    rintro _ ⟨e, e'⟩
    rw [e, e']
    refine sure_map.2 (sure_bind.2 (sure_all _ fun _ ⟨u, a, pick⟩ => ?_))
    have did (i) (n : i ∈ t.signers) : Finished F T N w.log (view, o, v') i (request T N D.table.pk t rid I msg) := by
      obtain ⟨⟨_, rfl, run, ⟨_, _, s⟩, noted⟩, ⟨z, second⟩, z', third⟩ := h i n
      obtain rfl : run = 1 := placed _ s
      exact ⟨⟨a, picks a pick⟩, 1, z, z', ⟨_, _, s⟩, noted, second, third⟩
    refine u.2.2.2.not_ge ((Set.ncard_pos (Set.toFinite _)).2 ⟨(rid, a), (view, o, v'), request T N D.table.pk t rid I msg, I, rfl, rfl, rfl,
      picks a pick, many.trans (card_le_card fun i n => mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, (good i n).1⟩, .inl (did i n)⟩),
      fun i n _ => did i n⟩)

/-! ## More signatures than attempts -/
theorem small_sub {u v : Fq} {b : ℕ} (h : ((u.val : ℤ) - v.val).natAbs ≤ b) : (u - v).valMinAbs.natAbs ≤ b :=
  (ZMod.natAbs_min_of_le_div_two _ _ ((u.val : ℤ) - v.val) (by simp) (ZMod.natAbs_valMinAbs_le _)).trans h
theorem crowded {α β : Type} [Fintype α] [Fintype β] (f : α → β) {n : ℕ} (h : Fintype.card β * n < Fintype.card α) :
    ∃ y, ∃ x : Fin (n + 1) ↪ α, ∀ i, f (x i) = y := by
  obtain ⟨y, hy⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card f h
  obtain ⟨s, sub, size⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hy)
  exact ⟨y, (s.equivFinOfCardEq size).symm.toEmbedding.trans (.subtype _), fun i =>
    (mem_filter.1 (sub ((s.equivFinOfCardEq size).symm i).2)).2⟩
theorem kernel (A : Mat) : ∃ l, Kernel A l := by
  let up (x : Vec 5 (Fin 262144)) : Vec 5 Fq := fun i => ((x i).val : Fq)
  have val (x i) : (up x i).val = x i := ZMod.val_natCast_of_lt ((x i).2.trans (by decide))
  let box (x : Vec 5 (Fin 262144)) : Vec 6 (Fin 1024) := fun k => ⟨(A.app (up x) k).val / 16000, by
    have : (A.app (up x) k).val < 8380417 := ZMod.val_lt _
    omega⟩
  have many : Fintype.card (Vec 6 (Fin 1024)) * 56 < Fintype.card (Vec 5 (Fin 262144)) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    rw [show 1024 = 2 ^ 10 from rfl, show 262144 = 2 ^ 18 from rfl, ← pow_mul, ← pow_mul]
    refine ((Nat.mul_lt_mul_left (by positivity)).2 (show 56 < 2 ^ 6 by decide)).trans_le ?_
    rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by decide)
  obtain ⟨y, x, hx⟩ := crowded box many
  refine ⟨fun i => up (x i) - up (x 0), fun i j e => x.injective (funext fun k => Fin.ext ?_), fun i =>
    ⟨size_le_iff.2 fun k => small_sub ?_, size_le_iff.2 fun k => ?_⟩⟩
  · rw [← val, ← val, congrFun (sub_left_injective e) k]
  · rw [val, val]; have := (x i k).2; have := (x 0 k).2; omega
  · rw [app_sub]
    have := congrArg (fun b => (b k).val) ((hx i).trans (hx 0).symm)
    exact small_sub (by simp only [box] at this; omega)
theorem high_zero' {r : Fq} (h : r.valMinAbs.natAbs ≤ 261000) : useHint false r = 0 := by
  have lt : r.val < 8380417 := ZMod.val_lt r
  have e : (decompose r).1 = 0 := by
    rw [ZMod.valMinAbs_def_pos] at h
    simp only [decompose_form, modpm, q] at h ⊢
    split_ifs at h ⊢ <;> first | rfl | omega
  simp [useHint_form, e]
theorem moved_accepted (h : ∃ s, Opens pk s) {δ : Vec 5 Fq} (a : size (centred δ) ≤ 262144) (b : size (centred (pk.A.app δ)) ≤ 16000) :
    Sure g (accepts (fun x => call (Oracle.H x)) 55 pk msg
      { (forged T N g pk msg).sig with z := (forged T N g pk msg).sig.z + δ }) id := by
  have o := epsilon_spec h
  have short (u : Out) : size (centred (scale (sampleInBall u) (epsilon (Opens pk)) + δ)) < 524288 - 196 :=
    (size_add ..).trans_lt ((add_le_add (size_scale_challenge u o.1) a).trans_lt (by decide))
  refine sure_bind.2 ((sure_verify { (forged T N g pk msg).sig with z := (forged T N g pk msg).sig.z + δ }
    (short (g (.H (forged T N g pk msg).sig.ct))) (congrArg (fun v => take 48 (g (.H (digestOf g pk msg ++ w1Encode v)))) (funext fun i => (high_zero' ?_).symm))).mono
    fun _ v => sure_pure.2 ⟨v, by simp [forged, weight]⟩)
  simp only [forged]
  have add (x : Vec 5 Fq) : pk.A.app (x + δ) = pk.A.app x + pk.A.app δ :=
    eq_add_of_sub_eq ((app_sub ..).symm.trans (by rw [add_sub_cancel_right]))
  rw [add, add_sub_right_comm, app_scale, ← scale_sub]
  exact size_le_iff.1 ((size_add ..).trans (add_le_add (size_scale_challenge _ o.2) b)) i
theorem sure_every {ι : Type} {f : ι → Prog Oracle Oracle.Ans Prop} (l : List ι) (h : ∀ i ∈ l, Sure g (f i) id) :
    Sure g (l.mapM f) fun v => ∀ b ∈ v, b := by
  induction l with
  | nil => exact nofun
  | cons i l ih =>
    rw [List.mapM_cons]
    exact (h i (.head _)).bind fun _ e => (ih fun j m => h j (.tail _ m)).bind fun _ e' => List.forall_mem_cons.2 ⟨e, e'⟩
theorem plays_spread (w : Conf F T N) (opens : ∃ s, Opens pk s) : Plays g (spread F T N pk msg) w fun y => ∃ l,
    (y.1 = (⟨pk, committee T N⟩, msg, l) ∧ y.2 = w) ∧ (∀ s ∈ l, Sure g (accepts (fun x => call (Oracle.H x)) 55 pk msg s) id) ∧
      l.Nodup ∧ l.length = 57 := by
  have k := epsilon_spec (kernel pk.A)
  refine Plays.map (Sure.mono (plays_breaker w) ?_)
  rintro _ ⟨e, e'⟩
  refine ⟨_, ⟨by rw [e]; rfl, e'⟩, fun s m => ?_, List.nodup_ofFn.2 fun i j e => k.1 (add_left_cancel (congrArg (·.z) e)),
    List.length_ofFn⟩
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 m
  exact moved_accepted opens (k.2 i).1 (k.2 i).2
theorem beyond : Beyond := fun E F T N C t I msg few many good any has passes lie => by
  refine chance_one _ fun g => sure_game fun D _ opens => Plays.bind
    (plays_stopped (g := g) (msg := msg) (lie := lie) D (fun _ => passes ..) few many good any has _ (Subset.refl _)) ?_
  rintro ⟨c, w⟩ ⟨rid, -, -, -, sh, -⟩
  refine Sure.mono (plays_spread _ opens) ?_
  rintro _ ⟨l, ⟨e, e'⟩, all, once, len⟩
  rw [e, e']
  refine sure_bind.2 ((sure_every l all).mono fun _ v => sure_pure.2 ⟨v, once, ⟨.inl (sh.pub ▸ rfl), fun k l => ?_⟩, ?_⟩)
  · rw [reach_eq sh few (by rintro _ _ _ _ _ (⟨-, u⟩ | ⟨-, u⟩) <;> cases u) l]
    exact (card_le_card fun c m => not_not.1 ((honest_iff sh ..).not.1 (mem_filter.1 m).2)).trans_lt few
  · rw [len]
    refine (Set.ncard_le_ncard (t := (fun a : Attempt => (rid, a)) '' Set.univ) ?_ (Set.toFinite _)).trans_lt
      ((Set.ncard_image_le (Set.toFinite _)).trans_lt (by simp))
    rintro ⟨d, a⟩ ⟨y, r, I', -, -, aux, -, enough, -⟩
    obtain ⟨i, run, s⟩ : ∃ i run, w.log.Started i run (.sign r) := by_contra fun some => by
      refine (few.trans_le (enough.trans (card_le_card fun c m => ?_))).false
      rcases (mem_filter.1 m).2 with ⟨-, run, _, _, s, -⟩ | bad
      exacts [(some ⟨c, run, s⟩).elim, not_not.1 ((honest_iff sh ..).not.1 bad)]
    obtain ⟨-, u⟩ | ⟨-, u⟩ := sh.started _ _ _ s <;> cases u
    cases aux
    exact ⟨a, trivial, rfl⟩
end Graupel.Control
