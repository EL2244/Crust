import Common.Threshold.Proof.Rounds.VotesRounds
import Common.Threshold.Proof.MldsaUsual
/-! # The votes beside obedient cheaters, over ML-DSA-65, and under a bad key -/
noncomputable section
namespace Common.Threshold.Rounds.Votes
open Classical Finset Function Common Common.Threshold.Witness Common.Threshold.Witness.GiveUp Sigs
variable {Q : Type} {R : Q → Type} {N : ℕ} {Γ : SigScheme Q R} {code : Ballot N → Bytes} {π : Policy N Γ}
variable {g : (x : Q) → R x} {a : Fin N × ℕ} {L name n : ℕ} {C D : Finset (Fin N)}
variable {next : (Fin N → Γ.PK) → List (Record (votes code π)) → Task (VoteTypes N Γ)}

abbrev free : Model (votes (Γ := Γ) code π) := ruled fun _ _ _ _ => True
theorem free_open (s) : Open (free (code := code) (π := π)) s := ⟨fun _ _ _ _ _ => trivial, fun _ _ h => Nat.zero_lt_of_lt h.1⟩
def Keeps (ks : Fin N → Γ.PK × Γ.SK) (i : Fin N) (d : Desk N Γ) : Prop := d.sk = (ks i).2
variable (g code π) in
def Says (ks : Fin N → Γ.PK × Γ.SK) (i : Fin N) (x : Input (votes code π)) (o : (votes code π).Out) : Prop :=
  (∀ r, x.2 = .inl (.sign r) → i ∈ r.signers → Sound r →
    ∃ s ∈ (fixed g (Γ.sign (ks i).2 (code (ballotOf r)))).support, o = s.map fun s => (r.aux, i, ballotOf r, s)) ∧
  ∀ w, o = some w → ∃ m, some w.2.2.2 ∈ (fixed g (Γ.sign (ks i).2 m)).support
variable (g) in
def Drawn (ks : Fin N → Γ.PK × Γ.SK) (pub : Fin N → Γ.PK) : Prop := ∀ i, ks i ∈ (fixed g Γ.keygen).support ∧ pub i = (ks i).1
theorem stepwise (ks) : Stepwise (S := votes code π) g (Keeps ks) (Says code π g ks) := by
  intro i run x d bad z _ hv k _ y hy
  refine ⟨(leaves_support g _ (leaves_served _ _ (step_sk i run x d) z) y hy).trans hv, ?_⟩
  by_cases h : ∃ r, x = .inl (.sign r) ∧ i ∈ r.signers ∧ Sound r
  · obtain ⟨r, rfl, h⟩ := h
    simp only [if_pos h] at hy
    rw [serve_onOracles, fixed_map, PMF.mem_support_map_iff, show d.sk = _ from hv] at hy
    obtain ⟨s, hs, rfl⟩ := hy
    refine ⟨fun r' e _ _ => by cases e; exact ⟨s, hs, rfl⟩, fun w e => ?_⟩
    obtain ⟨v, rfl, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨_, hs⟩
  · refine ⟨fun r e a b => (h ⟨r, e, a, b⟩).elim, fun w e => ?_⟩
    have : Leaves (fun y => y.1.1 = none) ((votes code π).step i run x k d) := by
      rcases x with (_ | _ | r | _ | _) | _ | v
      any_goals exact rfl
      · simp only [if_neg fun q => h ⟨r, rfl, q⟩]; exact rfl
      · exact leaves_map _ _ (leaves_all _ fun _ => rfl)
    rw [show y.1.1.1 = none from leaves_support g _ (leaves_served _ _ this z) y hy] at e; cases e
theorem collect_sends (pub s r) (n k : ℕ) (got) : (collect code π pub s r n k got).Calls sends 0 := by
  induction n generalizing k got with
  | zero => trivial
  | succ n ih =>
    rw [collect]
    refine Prog.Calls.ite trivial (Prog.Calls.bind_le (round_sends fun c x e => ?_) (b := 0) (fun o => ?_) le_rfl)
    · split_ifs at e; cases e; rfl
    · exact Prog.Calls.bind_le (oracles_sends _) (fun _ => ih _ _) le_rfl
theorem ends (hD : DetVerifier Γ) (signs : ∀ pub l, ∃ h P m, next pub l = .sign h P m) :
    ∀ y ∈ (fixed g (free.play C ((coordinator code π a L).beside (obedient name next) n))).support, y.1.length = n ∧
      ∃ ks m b u, Drawn g ks y.2.log.pub ∧ Inv g a L name m u y.1 y.2 ∧
        Meek (coordinator code π a L) (Keeps ks) (Says code π g ks) name C b (y.1.flatMap (·.frames)) u y.2 ∧
        ∀ r l, r :: l <:+ y.1 → r.task = next y.2.log.pub l :=
  obedient_ends stepwise inferInstance (fun _ _ t _ => Prog.Calls.map (by
    cases t with
    | sign => exact Prog.Calls.ite (collect_sends ..).map trivial
    | _ => trivial)) (fun _ _ _ _ _ => trivial) _ (fun r hr => by
    obtain ⟨ks, hk, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 (fixed_map g _ _ ▸ hr)
    exact ⟨.start C _, bijective_id, ks, fun i => ⟨mem_support_each g _ ks hk i, rfl⟩, fun _ => rfl⟩) signs
    fun _ _ _ _ t h => h.session hD (free_open _) t
theorem fitting {ks b past u} {c : Config (votes code π)} (mk : Meek (coordinator code π a L) (Keeps ks) (Says code π g ks) name C b past u c)
    {k : ℕ × Finset (Fin N)} (hk : #(k.2 ∩ C) < k.1) : free.Fitting c.log ⟨k.1, k.2, ()⟩ := by
  have : ∀ X : Finset (Fin N), (∀ x, x ∈ X ↔ x ∈ k.2 ∧ ¬ c.log.Clean x) → #X < k.1 ∧ #X ≤ k.1 - 1 := fun X h => by
    rw [show X = k.2 ∩ C from Finset.ext fun x => by rw [h, mem_inter, show c.log.Clean x ↔ _ from mk.clean x, not_not]]
    omega
  exact this _ fun x => mem_filter
theorem keys_none {m u l} {c : Config (votes code π)} (I : Inv g a L name m u l c) : ∀ q ∈ l, q.verdict.key = none := fun q hq => by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hq
  exact (I.shows q l₂ (List.suffix_append _ _)).key
/-- All sessions are served, or in one of them a member outside `D` gave no valid vote in any round. -/
theorem served_or (pk : Picks C D next) {ks m b u l} {c : Config (votes code π)} (hl : 0 < l.length) (I : Inv g a L name m u l c)
    (mk : Meek (coordinator code π a L) (Keeps ks) (Says code π g ks) name C b (l.flatMap (·.frames)) u c)
    (tasks : ∀ r l', r :: l' <:+ l → r.task = next c.log.pub l') :
    Sure g ((coordinator code π a L).served free {} name l c) ∨ ∃ r l', r :: l' <:+ l ∧ ∃ q j, j ∉ D ∧ j ∈ q.signers ∧ Sound q ∧
      ∀ i < L, Lacks g c.log.pub q (Nat.pair name (l'.length * L + i)) j r.frames := by
  refine or_iff_not_imp_right.2 fun no => ?_
  have each : ∀ r l', r :: l' <:+ l → ∃ (k : ℕ × Finset (Fin N)) (msg : Bytes), r.task = .sign ⟨k, k.1, k.2, ()⟩ k.2 msg ∧ (#(k.2 ∩ C) < k.1 ∧ k.1 ≤ #k.2) ∧
      ∃ got, r.verdict = { sig := some got } ∧ Sure g ((votes code π).verify c.log.pub k msg got) := by
    intro r l' q
    obtain ⟨k, msg, e, h₁, h₂⟩ := pk c.log.pub l'
    have sh := I.shows r l' q
    have et := (tasks r l' q).trans e
    simp only [Shows, et] at sh
    rw [if_pos (sound_iff.2 rfl)] at sh
    obtain ⟨got, val, sh⟩ := sh
    refine ⟨k, msg, et, ⟨h₁, h₂.trans (card_le_card sdiff_subset)⟩, got, ?_⟩
    split_ifs at sh with en
    · exact ⟨sh, votes_verify (π := π) _ _ got val.1 inter_subset_right en⟩
    · refine (en (h₂.trans (card_le_card fun j hj => ?_))).elim
      have hs : j ∈ k.2 ∩ k.2 := by simpa using (mem_sdiff.1 hj).1
      exact mem_filter.2 ⟨hs, Option.isSome_iff_ne_none.2 fun z =>
        no ⟨r, l', q, _, j, (mem_sdiff.1 hj).2, hs, sound_iff.2 rfl, sh.2 j hs z⟩⟩
  obtain ⟨r, l', rfl⟩ := List.exists_cons_of_length_pos hl
  obtain ⟨k, msg, et, hk, got, ev, ok⟩ := each r l' List.suffix_rfl
  refine goal_sure (et ▸ safe_sign mk.cards.1 id rfl (fitting mk hk.1) mk.still) False.elim fun d hd b hb => ?_
  simp only [Coordinator.done, et, ev, Option.elim_some] at hd
  simp only [Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hb
  subst hb
  refine ⟨fun _ _ _ x => x.elim, ⟨fun x hx => ?_, fun x hx => ?_, ?_⟩, et ▸ has_whole hk.2, ok d hd, ⟨_, msg, et⟩, fun q hq => ?_,
    fun j _ => ⟨⟨j, rfl, trivial⟩, fun cl => ⟨cl, fun x hx _ => ?_, fun h => h.2⟩⟩⟩
  · rw [et] at hx; cases hx; exact subset_rfl
  · rw [et] at hx; cases hx
  · rw [et]; exact trivial
  · obtain ⟨l₁, l₂, e⟩ := List.append_of_mem hq
    obtain ⟨_, _, _, _, _, e', -⟩ := each q l₂ (e ▸ List.suffix_append _ _)
    rw [e']
  · rw [et] at hx; cases hx
    simp only [Record.Had, et]
    exact (holds_given (fun q hq => keys_none I q (List.mem_cons_of_mem _ hq)) _ _).2 rfl
theorem sub_frames {r : Record (votes code π)} {l' l} (q : r :: l' <:+ l) : ∀ f ∈ r.frames, f ∈ l.flatMap (·.frames) :=
  fun _ hf => List.mem_flatMap.2 ⟨r, q.subset List.mem_cons_self, hf⟩
theorem Picks.signs (pk : Picks C D next) (pub l) : ∃ h P m, next pub l = .sign h P m := by
  obtain ⟨k, m, e, -⟩ := pk pub l
  exact ⟨_, k.2, m, e⟩
theorem unserved_le (hD : DetVerifier Γ) (pk : Picks C C next) (hn : 0 < n) (g) :
    let K := coordinator code π a L; let A := K.beside (obedient name next) n
    (Env.fixed g).Pr (Not <$> free.game C (K.served free {} name) A) ≤
      ∑ x ∈ range n ×ˢ univ, free.adv (.fixed g) C ((signer code π x.2).slip (block name L x.1)) A := by
  intro K A
  refine one_le_game (M := free) (range n ×ˢ univ) (K.served free {} name) (fun x => (signer code π x.2).slip (block name L x.1)) A C
    fun y hy => ?_
  obtain ⟨e, ks, m, b, u, -, I, mk, tasks⟩ := ends hD pk.signs y hy
  refine (served_or pk (by rwa [e]) I mk tasks).imp_right fun ⟨r, l', q, rq, j, hj, hs, sd, miss⟩ => ?_
  have cl : y.2.log.Clean j := (mk.clean j).2 hj
  have sl := slipped I.sane (sub_frames q) cl (fun ⟨f, hf, e, n⟩ => n ((mk.frames f (sub_frames q f hf)).2 (e ▸ cl))) hs sd miss
  refine ⟨(l'.length, j), mem_product.2 ⟨mem_range.2 (by rw [← e]; exact q.length_le), mem_univ _⟩, fun b hb => ?_⟩
  rw [Signer.slip_fixed hD, PMF.support_pure, Set.mem_singleton_iff] at hb; exact hb ▸ sl
theorem sum_pairs {f : ℕ × Fin N → ℝ} {e : ℝ} (h : ∀ x, f x ≤ e) : ∑ x ∈ range n ×ˢ univ, f x ≤ n * (N * e) := by
  simpa [mul_assoc] using sum_le_card_nsmul (range n ×ˢ univ) f e fun j _ => h j
theorem serve_sure (hD : DetVerifier Γ) (hL : 0 < L) (hn : 0 < n) (g) (sg : Signs Γ g) (pk : Picks C ∅ next) :
    let K := coordinator code π a L; K.adv (obedient name next) free (.fixed g) C n (K.served free {}) = 1 := by
  intro K
  have := one_le_game (g := g) (M := free) (∅ : Finset Unit) (K.served free {} name) (fun _ => K.served free {} name)
    (K.beside (obedient name next) n) C fun y hy => by
    obtain ⟨e, ks, m, b, u, dr, I, mk, tasks⟩ := ends hD pk.signs y hy
    refine .inl ((served_or pk (e ▸ hn) I mk tasks).resolve_right fun ⟨r, l', q, rq, j, _, hs, sd, miss⟩ => ?_)
    obtain ⟨f, hf, rfl, ei, no⟩ := miss 0 hL
    obtain ⟨o, i, ho, rfl, w⟩ := (mk.frames f (sub_frames q f hf)).1
    obtain ⟨s, hs', rfl⟩ := w.1 rq (by rw [ei]) hs sd
    obtain ⟨s, rfl, v⟩ := signs_some g sg _ _ (dr _).1 s hs'
    exact no (rq.aux, f.card, ballotOf rq, s) (by rw [ho]; rfl) (by rw [(dr _).2]; exact v)
  rw [sum_empty, Env.pr_not] at this
  exact le_antisymm (Env.pr_le_one _ _) (sub_nonpos.1 this)
theorem serve_honest (hD : DetVerifier Γ) (hn : 0 < n) {G ε δ} (δ0 : 0 ≤ δ) (pk : Picks C C next) :
    let K := coordinator code π a L; let B := obedient name next
    (∀ g, RareOutside Γ (.fixed g) G ε → SignsUnder Γ g G δ → 1 - n * (N * (ε + δ ^ L)) ≤ K.adv B free (.fixed g) C n (K.served free {})) ∧
    ∀ [∀ x, Countable (R x)] ν s h c, Costs Γ c → RareOutside Γ (.random ν) G ε →
      SignsUnderRandom Γ ν G (h + c * (N + 2 * s)) δ → Spends (K.beside B n) s h →
      1 - n * (N * (ε + δ ^ L)) ≤ K.adv B free (.random ν) C n (K.served free {}) := by
  intro K B
  refine ⟨fun g hε hδ => ?_, fun ν s h c hc hε hδ sp => ?_⟩
  · have := (unserved_le (a := a) (L := L) (name := name) hD pk hn g).trans
      (sum_pairs fun x => (slip_fixed_le g hD δ0 hε hδ).trans_eq (by rw [card_block]))
    rw [Env.pr_not] at this
    exact sub_le_comm.1 this
  · have := (random_le_sum ν _ _ _ (unserved_le (a := a) (L := L) (name := name) hD pk hn)).trans
      (sum_pairs fun x => (slip_random_le ν hD hc δ0 hε hδ sp (Witness.answer_calls free hc)).trans_eq (by rw [card_block]))
    rw [Env.pr_not] at this
    exact sub_le_comm.1 this
set_option exponentiation.threshold 5000 in
theorem mldsa : Mldsa := by
  refine ⟨fun full p N code π a L B M C n s h => ?_, by norm_num, ?_⟩
  · intro K hn op sp
    obtain ⟨c, r, u⟩ := mldsa_signs_under_usual full p (h + (2 * p + 4) * (N + 2 * s)) (by nlinarith)
    have := @meet_random Bytes (fun _ => Out) (fun _ => inferInstance) N _ code π a L (fun _ => unif Out) (Usual full) _ _ s h _
      (mldsa_plain full Stock.key p 55) c (by positivity) r u B M C n op sp
    rwa [← pow_mul] at this
  · have : (0.98 : ℝ) ^ (814 * 6) < 1 / 2 ^ 142 := by norm_num
    have : (100 : ℝ) * (1 / 2 ^ 204 + 1 / 2 ^ 142) < 1 / 2 ^ 135 := by norm_num
    linarith
theorem bad_key_loses : BadKeyLoses := by
  intro code π L name m K M B
  let g : (x : Empty) → Unit := fun _ => ()
  have hD : DetVerifier moody := fun _ _ _ => trivial
  have good : M.adv (.fixed g) ∅ (fun _ c => pure ((c.state 0).sk = true)) (K.beside B 1) ≤ 3 / 4 := by
    rw [Model.adv, Env.Pr_fixed, ← mean_ind_true, Model.game, Model.play, fixed_bind, mean_bind, fixed_bind, mean_bind,
      (signer code π 0).setup, fixed_map, mean_map]
    refine ENNReal.toReal_le_of_le_ofReal (by norm_num) (le_trans (mean_mono _ (g' := fun ks => ind ((ks 0).2 = true)) fun ks _ =>
      mean_le _ fun y hy => ?_) ?_)
    · have := leaves_support g _ (leaves_serve M.answer (fun c => (c.state 0).sk = (ks 0).2)
        (fun x c h => leaves_mono _ (answer_key (signer code π 0) M x c) fun r e => e.trans h) _ _ rfl) y hy
      simp only [Pg.pure_eq, fixed_ret, mean_pure]; rw [this]
    · refine (mean_each g (fun _ => moody.keygen) 0 fun k => ind (k.2 = true)).le.trans ?_
      show mean (fixed g moody.keygen) (fun k => ind (k.2 = true)) ≤ _
      rw [fixed_map, mean_map, show fixed g (sample (unif (Fin 4))) = unif (Fin 4) from PMF.bind_pure _, mean_unif]
      simp [Fin.sum_univ_four, ind]
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
  have key : ∀ P : Log _ → Record _ → List _ → Prop → Prop, (∀ w r, r.task = .sign (soloRequest m).share univ m →
      r.verdict = { found := silent univ } → K.Able name w r [] 0 ∧ ¬ K.Late r [] 0 → P w r [] False) →
      1 / 4 ≤ K.adv B M .closed ∅ 1 fun s => K.goal s M fun w r l d => pure (P w r l d) := by
    intro P hP
    have := one_le_game (g := g) (M := M) {()} (K.goal name M fun w r l d => pure (P w r l d))
      (fun _ _ c => pure ((c.state 0).sk = true)) (K.beside B 1) ∅ fun y hy => by
      obtain ⟨e, ks, k, b, u, dr, I, mk, tasks⟩ := ends hD (fun _ _ => ⟨_, _, _, rfl⟩) y hy
      obtain ⟨l, c⟩ := y
      obtain ⟨r, rfl⟩ := List.length_eq_one_iff.1 e
      have cl : c.log.Clean 0 := (mk.clean 0).2 (by simp)
      have st : (c.state 0).sk = (ks 0).2 := by
        have := mk.states 0
        rwa [(mk.held 0).2 fun q => cl.2 ⟨0, rfl, q⟩] at this
      cases hk : (ks 0).2 with
      | true => exact .inr ⟨(), mem_singleton_self _, fun b hb => by simp at hb; rw [hb, st, hk]⟩
      | false =>
        have et := tasks r [] List.suffix_rfl
        have sh := I.shows r [] List.suffix_rfl
        simp only [Shows, et, soloRequest] at sh
        rw [if_pos (sound_iff.2 rfl)] at sh
        obtain ⟨got, val, sh⟩ := sh
        have none : ∀ j, got j = none := fun j => Option.eq_none_iff_forall_ne_some.2 fun v e => by
          obtain ⟨f, hf, -, w, hw⟩ := val.2 j v e
          obtain ⟨o, i, ho, -, sy⟩ := (mk.frames f (by simpa using hf)).1
          obtain ⟨msg, hs⟩ := sy.2 w (Option.some.inj (ho.symm.trans hw))
          rw [Subsingleton.elim i 0, hk] at hs
          obtain ⟨coin, -, e⟩ := (PMF.mem_support_map_iff _ _ _).1 (fixed_map g _ _ ▸ hs)
          simp at e
        rw [if_neg (by simp [Enough, none])] at sh
        have ev : r.verdict = { found := silent univ } := by rw [sh.1]; simp [none]
        refine .inl (goal_sure (et ▸ safe_sign mk.cards.1 id rfl (fitting mk (k := (1, univ)) (by simp)) mk.still) False.elim
          fun d hd b hb => ?_)
        simp only [Coordinator.done, et, ev, Option.elim_none, Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hd hb
        subst hd hb
        refine hP _ r et ev ⟨⟨cl, fun x hx _ => ?_, fun h => h.2⟩, fun h => h.elim (fun ⟨f, hf, e, n⟩ => ?_) fun h => h.1⟩
        · rw [et] at hx; cases hx
          simp only [Record.Had, et]; exact rfl
        · exact n ((mk.frames f (by simpa using hf)).2 (e ▸ cl))
    rw [sum_singleton, Env.pr_not] at this
    show 1 / 4 ≤ (Env.fixed g).Pr (M.game ∅ (K.goal name M fun w r l d => pure (P w r l d)) (K.beside B 1))
    unfold Model.adv at good this
    linarith
  have due : ∀ (w : Log (votes (Γ := moody) code π)) (r : Record (votes (Γ := moody) code π)), r.task = .sign (soloRequest m).share univ m → K.Due w.pub r.task := fun w r et =>
    ⟨fun x hx => by rw [et] at hx; cases hx; exact subset_rfl, fun x hx => (by rw [et] at hx; cases hx),
      by rw [et]; exact trivial⟩
  have has : ∀ (r : Record (votes (Γ := moody) code π)) (P : Fin 1 → Prop), r.task = .sign (soloRequest m).share univ m → P 0 →
      r.task.Has {} P := fun r P et h => by
    rw [et]
    refine ⟨fun x hx => ?_, nofun⟩
    cases hx
    exact card_pos.2 ⟨0, mem_filter.2 ⟨mem_univ _, h⟩⟩
  have falls : ∀ w (r : Record _), K.Able name w r [] 0 ∧ ¬ K.Late r [] 0 → ∀ f ∈ silent univ, ¬ K.Stands name w r [] 1 f := by
    intro w r ok f hf ⟨_, _, c, hc, h⟩
    obtain rfl := Subsingleton.elim c 0
    exact h.elim (· ok.1.1) fun h => h.2 ok
  exact ⟨free_open _, key _ fun w r et _ ok => ⟨due w r et, has r _ et ok, id⟩,
    key _ fun w r et ev ok => ⟨⟨{0}, true⟩, by rw [ev]; exact mem_silent.2 ⟨0, mem_univ _, rfl⟩,
      falls w r ok _ (mem_silent.2 ⟨0, mem_univ _, rfl⟩)⟩,
    key _ fun w r et ev ok => ⟨due w r et, has r _ et trivial, id, by rw [ev]; exact falls w r ok⟩⟩
end Common.Threshold.Rounds.Votes
