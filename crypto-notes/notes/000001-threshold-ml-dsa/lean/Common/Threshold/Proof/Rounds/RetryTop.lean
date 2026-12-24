import Common.Threshold.Proof.Rounds.RetryLife
import Common.Threshold.Proof.Rounds.RetryEver
import Common.Tools.Calls
/-! # Proofs of the claims on the coordinator that tries again -/
noncomputable section
namespace Common.Threshold.Rounds
open Classical Finset Function Common Common.Threshold.Witness
open scoped ENNReal
variable {τ : Types} {O α β : Type} {RO : O → Type} {S : Scheme τ O RO}
variable {g : (x : O) → RO x} {K : Coordinator S} {M : Model S} {B : Cheaters S} {need : Need τ} {s R : ℕ}

/-! ## A goal as a property of the log -/
variable (g K s M) in
/-- The goal with the condition `P` is won at fixed oracles. -/
def Won (P : Log S → Record S → List (Record S) → Prop → Prop) (w : Log S) : List (Record S) → Prop
  | [] => False
  | r :: l => r.task.Safe M w ∧ (K.authentic → Authentic w (r :: l)) ∧ P w r l (Sure g (K.done s M w r l))
section
variable (det : ∀ pub k m σ, NoDraw (S.verify pub k m σ)) {P : Log S → Record S → List (Record S) → Prop → Prop}
include det
theorem done_noDraw (r : Record S) (w : Log S) (l) : NoDraw (K.done s M w r l) := by
  unfold Coordinator.done
  split
  · cases r.verdict.sig; exacts [trivial, det ..]
  all_goals trivial
theorem won_of_true {l c} (h : True ∈ (fixed g (K.goal s M (fun w r l d => pure (P w r l d)) l c)).support) :
    Won g K M s P c.log l := by
  cases l with
  | nil => simp [Coordinator.goal] at h
  | cons r l =>
    simp only [Coordinator.goal] at h
    rw [mem_support_fixed_bind] at h
    obtain ⟨d, hd, h⟩ := h
    simp only [Pg.pure_eq, Pg.ret_bind, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at h
    rw [propext (sure_iff g (done_noDraw det r _ _) hd)] at h
    exact of_eq_true h.symm
theorem Won.sure {l} {c : Config S} (h : Won g K M s P c.log l) : Sure g (K.goal s M (fun w r l d => pure (P w r l d)) l c) := by
  cases l with
  | nil => exact h.elim
  | cons r l =>
    refine goal_sure h.1 h.2.1 fun d hd b hb => ?_
    simp only [Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hb
    rw [hb, propext (sure_iff g (done_noDraw det r _ _) hd)]; exact h.2.2
omit det in
theorem only_true {Q : Task τ → Prop} {win : ℕ → Goal S (List (Record S))} {l c} (h : True ∈ (fixed g (only Q win s l c)).support) :
    True ∈ (fixed g (win s l c)).support ∧ ∃ r ∈ l.head?, Q r.task := by
  rw [only, fixed_map, PMF.mem_support_map_iff] at h
  obtain ⟨b, hb, e⟩ := h
  obtain ⟨x, y⟩ := of_eq_true e
  exact ⟨eq_true x ▸ hb, y⟩
omit det in
theorem only_sure {Q : Task τ → Prop} {win : ℕ → Goal S (List (Record S))} {l c} (h : Sure g (win s l c))
    (q : ∃ r ∈ l.head?, Q r.task) : Sure g (only Q win s l c) := by
  intro b hb
  rw [only, fixed_map, PMF.mem_support_map_iff] at hb
  obtain ⟨x, hx, rfl⟩ := hb
  exact ⟨h x hx, q⟩
theorem ever_pad {Q : Task τ → Prop} {P : ℕ → Log S → Record S → List (Record S) → Prop → Prop} {s l l'} {c c' : Config S}
    (a : l <:+ l') (e : c'.log = c.log) :
    fixed g (ever (only Q fun s => K.goal s M fun w r l d => pure (P s w r l d)) s l c) True ≤
      fixed g (ever (only Q fun s => K.goal s M fun w r l d => pure (P s w r l d)) s l' c') True := chance_le fun h => by
  obtain ⟨l₀, b, w⟩ := ever_true h
  obtain ⟨w, q⟩ := only_true w
  rw [fixed_true_of_support g (ever_sure (b.trans a) (only_sure (Won.sure det (e ▸ won_of_true det w)) q))]
end

/-! ## Blame gives robustness -/
theorem mem_named {v : Verdict τ} {c} : c ∈ v.named ↔ ∃ f ∈ v.found, #f.who ≤ 1 ∧ c ∈ f.who := by
  unfold Verdict.named
  induction v.found with
  | nil => simp
  | cons f l ih => by_cases q : #f.who ≤ 1 <;> simp [q, ih]
theorem holds_keyed {w : Log S} {l : List (Record S)} {h c} : Holds w (keyed l) h c ↔ Holds w l h c := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    unfold keyed at ih ⊢
    rw [List.filter_cons]
    split_ifs with q
    · simp only [Holds, ih]
    · have : ∀ h D, ¬ r.Made w h D := fun h D ⟨⟨P, a, _⟩, _⟩ => by
        cases e : r.task <;> simp [e, Task.isSign, Task.new] at q a
      simp only [Holds, ih, this, false_and, exists_false, false_or, false_imp_iff, implies_true, true_and]
theorem again_none (det : ∀ pub k m σ, NoDraw (S.verify pub k m σ)) {pub v h P m}
    (e : fixed g (again S need R pub v (.sign h P m)) = .pure none) (no : ¬ Sure g (v.sig.elim (pure False) (S.verify pub h.key m))) :
    Disjoint P v.named ∨ #(P \ v.named) < need.old h.com ∨ need.old h.com + R ≤ #P := by
  have : none ∈ (fixed g (again S need R pub v (.sign h P m))).support := by simp [e]
  rw [again, fixed_map, PMF.mem_support_map_iff] at this
  obtain ⟨b, hb, q⟩ := this
  split_ifs at q with c
  refine c.resolve_left fun t => no ((sure_iff g ?_ hb).1 t)
  cases v.sig; exacts [trivial, det ..]

theorem ends_le (rep : K.Repeatable) {L : ℕ} (s : ℕ) (lR lK) (c : Config S) (h : LivesEnd g need R c.log.pub lR lK)
    (_ : lK.length ≤ L) : fixed g (only (·.Small need R) ((K.retry need R).stalled M need) s lR c) True ≤
      fixed g (ever (only (·.isSign) (K.framed M 1)) s lK c) True +
        fixed g (ever (only (·.isSign) (K.unexplained M need 1)) s lK c) True := by
  refine chance_le fun won => ?_
  obtain ⟨won, small⟩ := only_true won
  replace won := won_of_true rep.verify won
  obtain _ | ⟨⟨t, rs, v⟩, l⟩ := lR
  · exact won.elim
  obtain ⟨_, ⟨⟩, small⟩ := small
  obtain ⟨safe, links, due, has, no⟩ := won
  cases t with
  | keygen | reshare | adopt => exact due.2.2.elim
  | prepare => exact absurd (fun b hb => by simpa [Coordinator.done] using hb) no
  | sign h₀ P m => ?_
  replace safe : ∀ P', (Task.sign h₀ P' m).Safe M c.log := fun _ => ⟨safe.1, nofun, by rintro _ ⟨⟩; exact safe.2.2 (h₀, P) rfl⟩
  obtain ⟨r', l', P', rfl, tried, ev, ag, sub, chain⟩ := h.last _ _ _ _ _ rfl rfl
  have auth : ∀ {l₁}, l₁ <:+ r' :: l' → K.authentic → Authentic c.log l₁ := fun a q f hf =>
    links q f (h.frames f (by
      obtain ⟨x, hx, hf⟩ := List.mem_flatMap.1 hf
      exact List.mem_flatMap.2 ⟨x, a.subset hx, hf⟩))
  let Good (d : τ.Card) := (K.retry need R).Ready s c.log ⟨.sign h₀ P m, rs, v⟩ l d
  by_cases hit : ∃ d, Good d ∧ ∃ r₁ l₁ P₁, r₁ :: l₁ <:+ r' :: l' ∧ P₁ ⊆ P ∧ Tried h₀ m rs l P₁ r₁ l₁ ∧ d ∈ P₁ ∧ d ∈ r₁.verdict.named
  · obtain ⟨d, ⟨able, late⟩, r₁, l₁, P₁, a, b, ⟨e, fr, ke⟩, p, q⟩ := hit
    obtain ⟨f, hf, one, df⟩ := mem_named.1 q
    refine le_add_right (fixed_true_of_support g (ever_sure a ?_)).ge
    refine only_sure (Won.sure rep.verify ?_) ⟨_, rfl, by rw [e]; rfl⟩
    refine ⟨by rw [e]; exact safe _, auth a, f, hf, ?_⟩
    rintro ⟨-, -, d', hd', bad⟩
    obtain rfl : d' = d := card_le_one.1 one _ hd' _ df
    refine bad.elim (absurd able.1) fun bad => bad.2 ⟨⟨able.1, fun x hx _ => ?_, fun x => able.2.2
      ⟨x.1, rep.excuses _ _ _ _ _ _ _ _ _ rfl e b x.2⟩⟩, fun n => late ?_⟩
    · rw [e] at hx; cases hx
      have := able.2.1 _ rfl (b p)
      simp only [Record.Had, e] at this ⊢
      rw [← holds_keyed, ke, holds_keyed]; exact this
    · rcases n with ⟨f, hf, n⟩ | ⟨rem, x, hx, f, hf, n⟩
      · exact .inl ⟨f, fr f hf, n⟩
      · have := h.frames f (List.mem_flatMap.2 ⟨x, a.subset (List.mem_cons_of_mem _ hx), hf⟩)
        obtain ⟨y, hy, hf⟩ := List.mem_flatMap.1 this
        rcases List.mem_cons.1 hy with rfl | hy
        exacts [.inl ⟨f, hf, n⟩, .inr ⟨rem, y, hy, f, hf, n⟩]
  have left : need.old h₀.com ≤ #(P' \ v.named) := (has.1 _ rfl).trans (card_le_card fun d hd => by
    obtain ⟨p, good⟩ : d ∈ P ∧ Good d := by simpa only [mem_filter] using hd
    have i : d ∈ P' := not_not.1 fun n => hit ⟨d, good, chain d p n⟩
    exact mem_sdiff.2 ⟨i, fun n => hit ⟨d, good, _, _, _, List.suffix_rfl, sub, tried, i, ev ▸ n⟩⟩)
  obtain ⟨t', rs', v'⟩ := r'
  obtain rfl : t' = .sign h₀ P' m := tried.1
  obtain rfl : v' = v := ev
  have apart := (again_none rep.verify ag no).resolve_right (not_or.2 ⟨not_lt.2 left, not_le.2 ((card_le_card sub).trans_lt small)⟩)
  refine le_add_left (fixed_true_of_support g (ever_sure List.suffix_rfl ?_)).ge
  refine only_sure (Won.sure rep.verify ?_) ⟨_, rfl, rfl⟩
  refine ⟨safe _, auth List.suffix_rfl, ⟨?_, nofun, due.2.2⟩, ⟨?_, nofun⟩, no, fun f hf ⟨a, b, d, hd, _⟩ => ?_⟩
  · rintro _ ⟨⟩; exact sub.trans (due.1 _ rfl)
  · rintro _ ⟨⟩; exact left.trans (card_le_card fun d hd => by simpa using (mem_sdiff.1 hd).1)
  · exact disjoint_left.1 apart (by simpa [Task.parties, Task.old, Task.new] using a hd) (mem_named.2 ⟨f, hf, b, hd⟩)

theorem rest_add {φ φ' : List (Record S) → Config S → ℝ≥0∞} (n m b u l c) :
    rest g K M B (fun l c => φ l c + φ' l c) n m b u l c = rest g K M B φ n m b u l c + rest g K M B φ' n m b u l c := mean_add ..
theorem retry_fixed (C : Finset τ.Id) (n R : ℕ) (rep : K.Repeatable) (small : 0 < R) :
    (K.retry need R).adv B M (.fixed g) C n (only (·.Small need R) ((K.retry need R).stalled M need)) ≤
      K.adv (K.inner B need R n) M (.fixed g) C (n * R) (ever (only (·.isSign) (K.framed M 1))) +
        K.adv (K.inner B need R n) M (.fixed g) C (n * R) (ever (only (·.isSign) (K.unexplained M need 1))) := by
  simp only [adv_rest]
  refine toReal_le_add (mean_ne_top _ fun _ => mean_le_one _ fun _ => PMF.coe_le_one _ _)
    (mean_ne_top _ fun _ => mean_le_one _ fun _ => PMF.coe_le_one _ _) ?_
  rw [← mean_add]
  refine mean_mono _ fun r _ => le_trans ?_ (rest_add ..).le
  refine life_le (n := n) (L := n * R) rep small (fun c => le_antisymm (chance_le fun h => by simpa using (only_true h).2) zero_le) (ends_le rep B.name)
    (fun l l' c c' a e => add_le_add (ever_pad rep.verify a e) (ever_pad rep.verify a e)) n _ _ _ _ _ _ _ _ (start C r) _
    ⟨⟨rfl, rfl, rfl, rfl⟩, .inl ⟨rfl, rfl, rfl, rfl⟩, ⟨fun _ _ => id, nofun⟩, fun _ _ => .rfl, fun _ _ => id, nofun,
      nofun, rfl, nofun⟩ le_rfl (by simp)
theorem retry_robust : RetryRobust := fun K B M need C n R rep small =>
  (fixedAndRandom_le_sum (univ : Finset Bool) (M.game C _ _) (fun j => M.game C
    (bif j then ever (only (·.isSign) (K.framed M 1)) B.name else ever (only (·.isSign) (K.unexplained M need 1)) B.name) (K.beside (K.inner B need R n) (n * R)))
    fun g => by rw [Fintype.sum_bool]; exact retry_fixed C n R rep small).imp fun E h => by
      rw [Fintype.sum_bool] at h; exact h

/-! ## From some session to the last one -/
section
variable {w w' : Log S} (hk : Unkeyed w) (la : Later w w')
include la
theorem Later.corrupt (i) : w'.Corrupt i ↔ w.Corrupt i := by
  obtain ⟨-, es, e, q⟩ := la
  simp only [Log.Corrupt, e, List.mem_append]
  exact or_iff_right fun a => by obtain ⟨_, _, _, _, _, e', -⟩ := q _ a; cases e'
theorem Later.mem {e} (h : e ∈ w.events) : e ∈ w'.events := by
  obtain ⟨-, es, e, -⟩ := la
  exact e ▸ List.mem_append_right _ h
theorem Later.clean : w'.Clean = w.Clean := funext fun c => by
  simp only [Log.Clean, Log.Party, la.1, la.corrupt]
theorem Later.fit (still : ¬ M.mobile) (h) : M.Fit w' h ↔ M.Fit w h := by
  simp only [Model.Fit, Model.Honest, Log.Party, la.1, la.corrupt, still, false_and]
theorem Later.reach {h₀ h} (r : M.Reach w false h₀ h) : M.Reach w' false h₀ h := by
  induction r with
  | first => exact .first
  | next _ a ih =>
    obtain ⟨x, c, hc, i, e, run, o, n, q⟩ := a
    exact .next ih ⟨x, c, hc, i, la.1 ▸ e, run, o, n, la.mem q⟩
theorem Later.excuses (keep : ∀ s w e r c, K.excuses s w r c → K.excuses s (w.add e) r c) {s r c} (h : K.excuses s w r c) :
    K.excuses s w' r c := by
  obtain ⟨p, es, e, -⟩ := la
  obtain ⟨_, _⟩ := w'
  cases p; cases e
  induction es with
  | nil => exact h
  | cons a es ih => exact keep _ _ a _ _ ih
include hk
theorem Later.safe (still : ¬ M.mobile) {t : Task τ} (h : t.Safe M w') : t.Safe M w := by
  refine ⟨la.1 ▸ h.1, fun x hx => by simpa only [Model.Fitting, la.clean] using h.2.1 x hx, fun x hx => ?_⟩
  obtain ⟨a, ⟨h₀, e, born, fit⟩, b⟩ := h.2.2 x hx
  refine ⟨by simpa only [Model.Fitting, la.clean] using a, ⟨h₀, e, ?_, fun h' r => (la.fit still _).1 (fit _ (la.reach r))⟩,
    fun i run h' c a ⟨o, n, q⟩ e => (la.fit still _).1 (b i run h' c a ⟨o, n, la.mem q⟩ e)⟩
  exact born.elim (fun q => .inl (la.1 ▸ q)) fun ⟨_, _, _, _, _, _, _, q⟩ => absurd q (hk.later la _ _ _)
omit la in
theorem Unkeyed.took (r : Record S) (h c) : ¬ r.Took w h c := by
  unfold Record.Took; split <;> exact fun ⟨_, _, _, _, _, _, q, _⟩ => hk _ _ _ q
theorem Later.made (r : Record S) : r.Made w' = r.Made w := by
  funext h D; simp only [Record.Made, hk.took, (hk.later la).took, la.clean]
theorem Later.holds (l : List (Record S)) (h c) : Holds w' l h c ↔ Holds w l h c := by
  induction l with
  | nil => simp only [Holds, la.1]
  | cons r l ih => simp only [Holds, la.made hk, ih]
theorem Later.ready (keep : ∀ s w e r c, K.excuses s w r c → K.excuses s (w.add e) r c) {s r l c} (h : K.Ready s w' r l c) :
    K.Ready s w r l c := by
  refine ⟨⟨la.clean ▸ h.1.1, fun x hx hc => ?_,
    fun ⟨⟨i, run, x, o, m, p, p'⟩, y⟩ => h.1.2.2 ⟨⟨i, run, x, o, m, p, la.mem p'⟩, la.excuses keep y⟩⟩, h.2⟩
  simpa only [Record.Had, hk.took, (hk.later la).took, false_and, la.made hk, la.holds hk] using h.1.2.1 x hx hc
theorem Later.done (still : ¬ M.mobile) (keep : ∀ s w e r c, K.excuses s w r c → K.excuses s (w.add e) r c) {r : Record S} {l}
    (h : Sure g (K.done s M w r l)) : Sure g (K.done s M w' r l) := by
  have key : (∃ h D, K.Whole s w r l h D ∧ (M.mobile → ∀ x ∈ r.task.old, x.1 ≠ h → ∀ c ∈ x.2, K.Ready s w r l c →
      w.Party c fun i => ∃ run, w.Noted i run (.erased x.1))) → ∃ h D, K.Whole s w' r l h D ∧ (M.mobile → ∀ x ∈ r.task.old,
      x.1 ≠ h → ∀ c ∈ x.2, K.Ready s w' r l c → w'.Party c fun i => ∃ run, w'.Noted i run (.erased x.1)) :=
    fun ⟨h, D, ⟨a, b⟩, _⟩ => ⟨h, D, ⟨la.made hk r ▸ a, fun c hc q => absurd (b c hc (la.ready hk keep q)).2 (hk.took _ _ _)⟩,
      fun q => absurd q still⟩
  unfold Coordinator.done at h ⊢
  rw [la.1]
  split at h
  · exact h
  · exact h
  · intro b hb
    simp only [Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hb
    exact hb ▸ key (h _ (by simp))
theorem Later.stands (keep : ∀ s w e r c, K.excuses s w r c → K.excuses s (w.add e) r c) {s r l k f} (h : K.Stands s w r l k f) :
    K.Stands s w' r l k f := by
  obtain ⟨a, b, d, hd, q⟩ := h
  exact ⟨a, b, d, hd, q.imp (la.clean ▸ id) fun q => ⟨q.1, mt (la.ready hk keep) q.2⟩⟩
theorem Later.won (still : ¬ M.mobile) (keep : ∀ s w e r c, K.excuses s w r c → K.excuses s (w.add e) r c)
    {P : Log S → Record S → List (Record S) → Prop → Prop}
    (i : ∀ r l d d', (d → d') → P w' r l d' → P w r l d) {l} (h : Won g K M s P w' l) : Won g K M s P w l := by
  cases l with
  | nil => exact h
  | cons r l => exact ⟨la.safe hk still h.1, fun q => by simpa only [Authentic, la.clean] using h.2.1 q,
      i _ _ _ _ (la.done hk still keep) h.2.2⟩
end
theorem ever_to_last : EverToLast := fun K B M need C n k P dealt static still det keep =>
  ((fixedAndRandom_le_sum _ (M.game C _ _) (fun j => M.game C _ (K.beside B j)) fun g => adv_ever_le dealt static
    (win := only P (K.framed M k)) (fun l c c' hk la h => only_sure (Won.sure det (la.won hk still keep
      (fun r l d _ _ ⟨f, hf, n⟩ => ⟨f, hf, mt (la.stands hk keep) n⟩) (won_of_true det (only_true h).1))) (only_true h).2)
    (fun c h => by simpa using (only_true h).2) C n).and
  (fixedAndRandom_le_sum _ (M.game C _ _) (fun j => M.game C _ (K.beside B j)) fun g => adv_ever_le dealt static
    (win := only P (K.unexplained M need k)) (fun l c c' hk la h => only_sure (Won.sure det (la.won hk still keep
      (fun r l d _ q ⟨a, b, e, n⟩ => ⟨la.1 ▸ a, b, mt q e, fun f hf => mt (la.stands hk keep) (n f hf)⟩)
      (won_of_true det (only_true h).1))) (only_true h).2) (fun c h => by simpa using (only_true h).2) C n)).imp
    fun E h win hw => by
      rcases List.mem_pair.1 hw with rfl | rfl
      exacts [h.1, h.2]
theorem retry_robust_sum : RetryRobustSum := fun K B M need C n R rep small dealt static still keep =>
  ((retry_robust K B M need C n R rep small).and
    (ever_to_last K (K.inner B need R n) M need C (n * R) 1 (·.isSign) dealt static still rep.verify keep)).imp fun E h => by
      rw [sum_add_distrib]; linarith [h.1, h.2 _ (List.mem_pair.2 (.inl rfl)), h.2 _ (List.mem_pair.2 (.inr rfl))]

/-! ## Rounds -/
theorem within_calls {s t past} {p : Prog (Act S) Act.Reply α} {a} (h : p.Calls Act.isRound a) (mine) :
    (p.serve (K.within s t past) mine).Calls Act.isRound a := by
  induction p generalizing a mine with
  | ret => trivial
  | draw q k ih => exact fun b => ih b (h b) mine
  | ask x k ih => cases x <;> exact ⟨h.1, fun r => ih _ (h.2 _) _⟩
theorem code_calls (p : Prog O RO α) : (p.via fun x => (call (Act.oracle x) : Prog (Act S) Act.Reply (RO x))).Calls Act.isRound 0 := by
  induction p with
  | ret => trivial
  | draw q k ih => exact ih
  | ask x k ih => exact ⟨le_rfl, ih⟩
theorem retry_rounds : RetryRounds := fun K need R a h pub s t z => by
  suffices ∀ j t z, (K.tries need R pub s j t z).Calls Act.isRound (j * a) from this ..
  intro j t z
  induction j generalizing t z with
  | zero => trivial
  | succ j ih =>
    rw [Coordinator.tries, Nat.succ_mul, add_comm]
    refine (within_calls (h ..) _).bind fun x => ?_
    rw [← zero_add (j * a)]
    refine (code_calls _).bind fun y => ?_
    cases y; exacts [trivial, ih ..]
end Common.Threshold.Rounds
