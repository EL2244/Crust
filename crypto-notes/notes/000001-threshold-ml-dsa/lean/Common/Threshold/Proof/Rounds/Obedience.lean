import Common.Threshold.Proof.Rounds.ObedienceLogs
/-! # Obedient corrupt parties change nothing: the claims -/
noncomputable section
namespace Common.Threshold.Rounds
open Classical Finset Function Common Common.Threshold.Witness
variable {τ : Types} {O α β : Type} {RO : O → Type} {S : Scheme τ O RO}
variable {K : Coordinator S} {s : ℕ} {M : Model S} {C : Finset τ.Id} {next : τ.Pub → List (Record S) → Task τ}

theorem obeying_changes_nothing : ObeyingChangesNothing := fun S K M name next n C ev free out =>
  ((twin_play (K := K) (C := C) ev free out n).map fun a b ⟨x, y, _⟩ => by
    rw [x, y]; simp only [List.map_map, comp_def, bare_mask]; rfl).eq

theorem below_const (P : Prop) (q : Prog O RO α) {k : α → Prog O RO Prop} (h : ∀ a, (pure P : Prog O RO Prop).Below (k a)) :
    (pure P : Prog O RO Prop).Below (q >>= k) := fun σ g s => by
  rw [mean_lawWith_seq]
  exact (mean_lawWith_pure g _ P s).trans_le (le_mean _ fun r _ => (mean_lawWith_pure g _ P r.2).symm.trans_le (h r.1 σ g r.2))
theorem leaves_law (E : Env O RO) {P : α → Prop} {p : Prog O RO α} (h : Leaves P p) : ∀ a ∈ (E.law p).support, P a := by
  intro a ha
  obtain ⟨s, -, ha⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha
  exact lawWith_leaves h s r hr
/-- With nobody corrupt, the links are authentic and a clean party misses no round. -/
theorem Still.kept {l : List (Record S)} {c : Config S} (h : Still K s c.log.pub next l c) {f} (hf : f ∈ l.flatMap (·.frames))
    (q : c.log.Clean f.card) : f.Kept := by
  obtain ⟨u, h⟩ := h.1
  refine (h.kept f hf).resolve_left fun e => ?_
  obtain ⟨i, e', -⟩ := q.1
  simp [machine, show ∃ i, S.card c.log.pub i = f.card from ⟨i, e'⟩] at e
theorem Still.timely {r : Record S} {l} {c : Config S} (h : Still K s c.log.pub next (r :: l) c) {d} (q : c.log.Clean d) :
    ¬ K.Late r l d := by
  have : ∀ x ∈ r :: l, ¬ x.Missed d := fun x hx ⟨f, hf, e, n⟩ => n (h.kept (List.mem_flatMap.2 ⟨x, hx, hf⟩) (e ▸ q))
  rintro (m | ⟨-, x, hx, m⟩)
  exacts [this r List.mem_cons_self m, this x (List.mem_cons_of_mem _ hx) m]

theorem obeying_is_not_named : ObeyingIsNotNamed := by
  intro τ O RO S K M E name next n k C ev free out
  have tw := twin_play (K := K) (M := M) (C := C) ev free out n
  have same : ∀ (pub) (l : List (Record S)), (∃ r ∈ (l.map (maskRecord pub C)).head?, r.verdict.found ≠ []) ↔
      ∃ r ∈ l.head?, r.verdict.found ≠ [] := fun pub l => by cases l <;> simp [maskRecord]
  refine ⟨le_antisymm ((tw.le fun a b h => ?_).pr E) ((tw.flip.le fun b a h => ?_).pr E), ?_⟩
  · exact .pure fun q => (same _ _).1 (h.1 ▸ q)
  · exact .pure fun q => h.1 ▸ (same _ _).2 q
  · let F (y : List (Record S) × Config S) : Prop := ∃ r l, y.1 = r :: l ∧ r.task.Safe M y.2.log ∧ Authentic y.2.log (r :: l) ∧
      ∃ f ∈ r.verdict.found, ¬ K.Stands name y.2.log r l k f
    let U (y : List (Record S) × Config S) : Prop := ∃ r l, y.1 = r :: l ∧
      (¬ r.task.Safe M y.2.log ∨ ∃ f ∈ r.verdict.found, ∃ c ∈ f.who, ¬ K.Able name y.2.log r l c)
    refine (Env.pr_le_add_of_imp E (M.play ∅ (K.beside (obedient name next) n)) (A := fun y => ∃ r ∈ y.1.head?, r.verdict.found ≠ [])
      (B := F) (C := U) fun y hy ⟨r, hr, ne⟩ => ?_).trans (add_le_add ((Prog.Below.right _ fun y => ?_).pr E)
        ((Prog.Below.right _ fun y => ?_).pr E))
    · obtain ⟨_, -, -, st⟩ := leaves_law E tw.leaves y hy
      obtain ⟨_ | ⟨r', l⟩, c⟩ := y
      · cases hr
      cases hr
      by_contra n
      obtain ⟨nf, nu⟩ := not_or.1 n
      obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ ne
      have able : ∀ d ∈ f.who, K.Able name c.log r l d := fun d hd => not_not.1 fun q => nu ⟨r, l, rfl, .inr ⟨f, hf, d, hd, q⟩⟩
      refine nf ⟨r, l, rfl, not_not.1 fun q => nu ⟨r, l, rfl, .inl q⟩, fun f hf q => .inl (st.kept hf q), f, hf, ?_⟩
      rintro ⟨-, -, d, hd, q | ⟨-, q⟩⟩
      exacts [q (able d hd).1, q ⟨able d hd, st.timely (able d hd).1⟩]
    · obtain ⟨_ | ⟨r, l⟩, c⟩ := y
      · exact .pure fun ⟨_, _, e, _⟩ => nomatch e
      · exact below_const _ _ fun _ => .pure fun ⟨_, _, e, a, b, d⟩ => by cases e; exact ⟨a, fun _ => b, d⟩
    · obtain ⟨_ | ⟨r, l⟩, c⟩ := y
      · exact .pure fun ⟨_, _, e, _⟩ => nomatch e
      · exact .pure fun ⟨_, _, e, a⟩ => by cases e; exact a

/-- What `served` asks, apart from a safe task and authentic links. -/
def Serves (K : Coordinator S) (need : Need τ) (s : ℕ) (w : Log S) (r : Record S) (l : List (Record S)) (done : Prop) : Prop :=
  Impartial S ∧ K.Due w.pub r.task ∧ r.task.Has need ∧ done ∧ (∃ h m, r.task = .sign h h.com.parties m) ∧ (∀ q ∈ r :: l, q.verdict.found = []) ∧
    ∀ c ∈ r.task.parties, w.Party c (fun _ => True) ∧ (w.Clean c → K.Able s w r l c)
theorem served_mask (small : ∀ c B, M.tolerates c B → #B < c.T) (bears : Bears M next C)
    (na : ∀ pub l h P x, next pub l ≠ .adopt h P x) {r : Record S} {l} {c : Config S} (st : Still K s c.log.pub next (r :: l) c)
    (o : Orderly c.log (r :: l)) (safe : r.task.Safe M c.log) {d need} (p : Serves K need s c.log r l d) :
    let w := maskLog C c.log; let r' := maskRecord c.log.pub C r; let l' := l.map (maskRecord c.log.pub C)
    r'.task.Safe M w ∧ (K.authentic → Authentic w (r' :: l')) ∧ Serves K need s w r' l' d := by
  obtain ⟨⟨u, Q⟩, tasks⟩ := id st
  have h := Q.clean
  have fitting : ∀ l₀ x, (∃ y ∈ (next c.log.pub l₀).old, y.1.com = x) ∨ (∃ y ∈ (next c.log.pub l₀).new, y.1 = x) →
      M.Fitting (maskLog C c.log) x := fun l₀ x hx => by
    rw [Model.Fitting, unclean_mask h]; exact (bears _ l₀ x safe.1 hx).2
  have fit : ∀ {k : Holding τ}, M.Fitting (maskLog C c.log) k.com → M.Fit (maskLog C c.log) k := fun q => by
    simpa only [Model.Fit, Model.Fitting, honest_mask h] using q
  have fits : ∀ q ∈ r :: l, (∀ x ∈ q.task.old, M.Fitting (maskLog C c.log) x.1.com) ∧
      ∀ x ∈ q.task.new, M.Fitting (maskLog C c.log) x.1 := fun q hq => by
    obtain ⟨l₀, e⟩ := tasks q hq
    exact ⟨fun x hx => fitting l₀ _ (.inl ⟨x, e ▸ hx, rfl⟩), fun x hx => fitting l₀ _ (.inr ⟨x, e ▸ hx, rfl⟩)⟩
  have na' : ∀ q ∈ l, ∀ h P x, q.task ≠ .adopt h P x := fun q hq k P x => by
    obtain ⟨l₀, e⟩ := tasks q (List.mem_cons_of_mem _ hq)
    exact e ▸ na _ _ _ _ _
  have moved : ∀ {i run k c' a}, c.log.Started i run (.reshare k c' a) →
      M.Fitting (maskLog C c.log) k.com ∧ M.Fitting (maskLog C c.log) c' := fun q => by
    obtain ⟨l₀, cov⟩ := (Q.started _ _ _ q).2
    have := fitting l₀
    generalize next c.log.pub l₀ = t at cov this
    cases t <;> first | exact cov.elim | skip
    obtain ⟨rfl, rfl⟩ := cov
    exact ⟨this _ (.inl ⟨_, rfl, rfl⟩), this _ (.inr ⟨_, rfl, rfl⟩)⟩
  obtain ⟨ev, due, has, dn, ⟨k, m, et⟩, nf, all⟩ := p
  have old : r.task.old = some (k, k.com.parties) := by rw [et]; rfl
  have par : r.task.parties = k.com.parties := by simp [et, Task.parties, Task.old, Task.new]
  have holds : ∀ x ∈ k.com.parties, Holds c.log l k x := fun x hx => by
    have := (all x (par ▸ hx))
    have := (this.2 ⟨this.1, fun ⟨i, _, b⟩ => h i b⟩).2.1 _ old hx
    rwa [Record.Had, et] at this
  have hk := (fits r List.mem_cons_self).1 _ old
  refine ⟨⟨safe.1, (fits r List.mem_cons_self).2, fun x hx => ?_⟩, fun _ f hf q => ?_, ev, due, has, dn, ⟨k, m, et⟩,
    fun q hq => ?_, fun x hx => ⟨(all x hx).1, fun q => ⟨q, fun y hy hx => ?_, ?_⟩⟩⟩
  · obtain rfl : x = (k, k.com.parties) := Option.some.inj ((Option.mem_def.1 hx).symm.trans old)
    refine ⟨hk, ?_, fun i run k' c' a q _ => fit (moved (mask_started.1 q).1).1⟩
    obtain ⟨l₀, e⟩ := tasks r List.mem_cons_self
    obtain ⟨x, hx⟩ := Finset.card_pos.1 ((Nat.zero_lt_of_lt (small _ _ hk)).trans_le (bears _ l₀ _ safe.1 (.inl ⟨_, e ▸ old, rfl⟩)).1)
    obtain ⟨k₀, e₀, born, f₀⟩ := born_mask h small na' o.2 (fun q hq => fits q (List.mem_cons_of_mem _ hq)) hk
      (known_of_holds (holds x hx))
    refine ⟨k₀, e₀, born, fun k' q => fit ?_⟩
    rcases reach_mask q with rfl | ⟨i, run, k'', a, q⟩
    exacts [f₀, (moved q).2]
  · rw [← List.map_cons, flatMap_mask] at hf
    exact .inl (st.kept ((mem_mask (not_hid h q)).1 hf) (clean_of_mask h q))
  · rw [← List.map_cons] at hq
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    exact nf q' hq'
  · obtain rfl : y = (k, k.com.parties) := Option.some.inj ((Option.mem_def.1 hy).symm.trans old)
    have := holds_mask (C := C) h na' o.2 (holds x hx)
    unfold Record.Had
    rw [show (maskRecord c.log.pub C r).task = _ from et]
    exact this
  · rintro ⟨⟨i, run, x, o, n, a, b⟩, -⟩
    exact a (Q.own _ _ _ _ _ (mask_step.1 b).1)
theorem orderly_of_none {w : Log S} {l : List (Record S)} (h : ∀ r ∈ l, r.task.new = none) : Orderly w l := by
  induction l with
  | nil => trivial
  | cons r l ih => exact ⟨fun n => absurd (h r List.mem_cons_self) n, ih fun q hq => h q (List.mem_cons_of_mem _ hq)⟩

theorem served_beside_corrupt : ServedBesideCorrupt := by
  intro τ O RO S K M E name next n C need ev free out small bears na
  have tw := (twin_play (K := K) (M := M) (C := C) ev free out n).flip
  have key : ∀ b a : List (Record S) × Config S, a.1 = b.1.map (maskRecord b.2.log.pub C) → a.2.log = maskLog C b.2.log →
      Still K name b.2.log.pub next b.1 b.2 → (K.servedInOrder M need name b.1 b.2).Below (K.served M need name a.1 a.2) := by
    rintro ⟨_ | ⟨r, l⟩, c⟩ ⟨_, c'⟩ rfl e st
    · exact .pure And.left
    dsimp only at e st
    by_cases sg : ∃ h P m, r.task = .sign h P m
    · have dn : K.done name M c'.log (maskRecord c.log.pub C r) (l.map (maskRecord c.log.pub C)) = K.done name M c.log r l := by
        obtain ⟨h, P, m, et⟩ := sg
        unfold Coordinator.done
        rw [show (maskRecord c.log.pub C r).task = _ from et, et, e]; rfl
      show Prog.Below (_ <$> (K.done name M c.log r l >>= _)) (K.done name M c'.log (maskRecord c.log.pub C r) _ >>= _)
      rw [dn, map_bind]
      exact .right _ fun d => .pure fun ⟨⟨a, _, p⟩, o⟩ => e ▸ served_mask small bears na st o a p
    · refine Prog.Below.trans (p' := pure False) (fun σ g z => ?_) (below_const _ _ fun _ => .pure False.elim)
      rw [mean_lawWith_pure, ind_neg not_false]
      refine ((mean_ind_eq_zero _ _).2 fun y hy => lawWith_leaves (P := fun v => ¬ v) ?_ z y hy).le
      exact leaves_map _ _ (leaves_bind _ _ (leaves_all _ fun d ⟨⟨_, _, _, _, _, _, ⟨h, m, et⟩, _⟩, _⟩ => sg ⟨h, _, m, et⟩))
  refine ⟨(tw.le fun b a h => key b a h.1 h.2.1 h.2.2).pr E, fun nn => (tw.le fun b a h => ?_).pr E⟩
  refine Prog.Below.trans ?_ (key b a h.1 h.2.1 h.2.2)
  have o : Orderly b.2.log b.1 := orderly_of_none fun r hr => by obtain ⟨l₀, e⟩ := h.2.2.2 r hr; exact e ▸ nn _ _
  have := Prog.Below.map (K.served M need name b.1 b.2) (A := fun v => v) (B := (· ∧ Orderly b.2.log b.1)) fun _ v => ⟨v, o⟩
  rwa [id_map'] at this
end Common.Threshold.Rounds
