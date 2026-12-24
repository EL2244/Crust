import MoulinTables.Proof.Two.Wire.Locks.Facts

/-! # The points at which values were set -/
noncomputable section
namespace MoulinTables.Two.Wire.Locks
open Common Common.KeyOnly SeedEngine Finset Function Classical
variable {p : Profile} {R : Rings p} (C C' : Finset p.Party) (ω : Kept R) (g : Stage)

/-- The spots whose values were set. -/
def Late (B : Board R) (S : Side R) : Spot p → Prop
  | .body .. => False
  | .lock v i j => g.late ∧ j ∈ v.list.signers ∧ ∃ J, Answered C B v J i ∧ J.Passes v i
  | .first a k i x => g.garbled ∧ .label a k i x ∈ S.opened
  | .last a k d => g.garbled ∧ .exit a k d ∈ S.opened
  | .bundle a k b => g.garbled ∧ .seed a k b ∈ S.opened
  | .row a k t o => g.garbled ∧ o ∈ R.garblers a ∧ .turn a k t ∈ S.opened
/-- Values were set at the true points of these spots, and nowhere else. -/
def Sets (B : Board R) (S : Side R) : Prop :=
  ∀ z, B.set z ≠ none ↔ (spotOf z).Mine R C' ∧ S.pointAt C C' ω (spotOf z) = z ∧ Late C g B S (spotOf z)
/-- The spots that one answer sets. -/
def Fresh (v : View p) (i : Fin 16) (x : Residues p) (b : Bool) : Spot p → Prop
  | .body .. => False
  | .lock v' i' j => g.late ∧ j ∈ v.list.signers ∧ v' = v ∧ i' = i ∧ b
  | .first a k n y => g.garbled ∧ (Key.label a k n y).Shown (R := R) (attemptAt v i) x b
  | .last a k d => g.garbled ∧ (Key.exit a k d).Shown (R := R) (attemptAt v i) x b
  | .bundle a k b' => g.garbled ∧ (Key.seed a k b').Shown (R := R) (attemptAt v i) x b
  | .row a k t o => g.garbled ∧ o ∈ R.garblers a ∧ (Key.turn a k t).Shown (R := R) (attemptAt v i) x b
variable {C C' ω g} {B : Board R} {S : Side R} {v : View p} {J : Job R} {j : p.Party}

theorem leaves_and {Q α : Type} {A : Q → Type} {P P' : α → Prop} {x : Prog Q A α} (h : Leaves P x) (h' : Leaves P' x) : Leaves (fun a => P a ∧ P' a) x := by
  induction x with
  | ret a => exact ⟨h, h'⟩
  | draw l k ih | ask z k ih => exact fun b => ih b (h b) (h' b)
theorem spotOf_point (y : Spot p) : spotOf (S.pointAt C C' ω y) = y := by cases y <;> rfl
theorem shaped_point (y : Spot p) : Shaped (S.pointAt C C' ω y) := by cases y <;> simp [Shaped, Side.pointAt]
theorem put_dom (M : Notes R) (y z : Hash R) (x) : (M.put y x).set z ≠ none ↔ M.set z ≠ none ∨ z = y := by
  by_cases e : z = y
  · subst e; simp [Notes.put]
  · simp [Notes.put, update_of_ne e, e]
theorem foldl_dom {β : Type} {f : Notes R → β → Notes R} {P : β → Hash R → Prop} {l : List β}
    (h : ∀ M, ∀ b ∈ l, ∀ z, (f M b).set z ≠ none ↔ M.set z ≠ none ∨ P b z) (M : Notes R) (z) :
    (l.foldl f M).set z ≠ none ↔ M.set z ≠ none ∨ ∃ b ∈ l, P b z := by
  induction l generalizing M with
  | nil => simp
  | cons b l ih => rw [List.foldl_cons, ih fun M b hb => h M b (List.mem_cons_of_mem _ hb), h M b List.mem_cons_self]; simp [or_assoc]
theorem label_val (m : Named R) {a : Name} {k : p.Party} (h : k ∉ C') (x : Residues p) (n : Fin 5) :
    m.labelAt C' (hid ω a) k x n = val C' ω (.label a k n (x n)) := by
  funext e; simp only [Named.labelAt, Named.labels, if_neg h]; rfl
theorem seed_val (m : Named R) {a : Name} {k : p.Party} (h : k ∉ C') (b : Bool) : m.seedAt C' (hid ω a) k b = val C' ω (.seed a k b) := by
  simp only [Named.seedAt, Named.seeds, if_neg h]; rfl
theorem path_dom (M : Notes R) (m : Named R) {a : Name} {k : p.Party} (h : k ∉ C') (x b y z) :
    (M.path C C' m (hid ω a) a x b k y).set z ≠ none ↔ M.set z ≠ none ∨ ((∃ n, z = S.pointAt C C' ω (.first a k n (x n))) ∨
      z = S.pointAt C C' ω (.last a k (∑ n, stride R n (x n))) ∨ z = S.pointAt C C' ω (.bundle a k b)) := by
  simp only [Notes.path, put_dom, seed_val m h]
  rw [foldl_dom (P := fun n z => z = S.pointAt C C' ω (.first a k n (x n))) fun M n _ z => by rw [put_dom, label_val m h]; rfl]
  simp only [List.mem_finRange, true_and, or_assoc]; rfl
theorem bunch_point {σ : Setting R} {i : Fin 16} (n : S.named (attemptAt v i) = some (σ.attempt v i)) (k : p.Party) (b : Bool) :
    σ.bunch C C' v (secs ω (.step v)) i k b = S.bunchAt C C' ω (attemptAt v i) k b := by
  simp only [Setting.bunch, Side.bunchAt, n, secs, Fin.ofNat_val_eq_self, Option.getD_some]
attribute [local irreducible] every lift Finset.toList List.finRange in
theorem unlock_dom (σ : Setting R) (i : Fin 16) (n : S.named (attemptAt v i) = some (σ.attempt v i)) (x y) (M : Notes R) :
    Leaves (fun N => ∀ z, N.set z ≠ none ↔ M.set z ≠ none ∨ (spotOf z).Mine R C' ∧ S.pointAt C C' ω (spotOf z) = z ∧
      Fresh (R := R) g v i (residues x) y.isSome (spotOf z)) ((unlockO C C' g σ v i x y M).via (still ω S)) := by
  simp only [unlockO, via_bind, still_secrets, pure_bind, via_pure]
  let G (z : Hash R) : Prop := (spotOf z).Mine R C' ∧ S.pointAt C C' ω (spotOf z) = z ∧ Fresh (R := R) { g with late := false } v i (residues x) y.isSome (spotOf z)
  refine leaves_bind (P := fun N => ∀ z, N.set z ≠ none ↔ M.set z ≠ none ∨ G z) ?_ fun N e => leaves_pure fun z => ?_
  · split_ifs with c
    · simp only [via_bind, via_pure]
      refine leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_pure fun z => ?_
      rw [foldl_dom (P := fun b z => z = S.pointAt C C' ω (.row (attemptAt v i) b.1 (cellAt R (∑ n, stride R n (residues x n))) b.2))
        fun M b _ z => put_dom .., foldl_dom fun M k hk z => path_dom (S := S) M _ (mem_sdiff.1 (mem_toList.1 hk)).2 .., or_assoc]
      refine or_congr_right ⟨?_, fun ⟨m, e, f⟩ => ?_⟩
      · rintro (⟨k, hk, ⟨n, rfl⟩ | rfl | rfl⟩ | ⟨⟨k, o⟩, hk, rfl⟩)
        · exact ⟨mem_toList.1 hk, rfl, c, rfl, rfl⟩
        · exact ⟨mem_toList.1 hk, rfl, c, rfl, rfl⟩
        · exact ⟨mem_toList.1 hk, rfl, c, rfl, rfl⟩
        · obtain ⟨a, b⟩ := mem_product.1 (mem_toList.1 hk); exact ⟨(mem_filter.1 a).2, rfl, c, b, rfl, rfl⟩
      · rw [← e]
        generalize spotOf z = s at m f
        cases s with
        | body => exact f.elim
        | lock => exact nomatch f.1
        | first a k n y => obtain ⟨-, rfl, rfl⟩ := f; exact .inl ⟨k, mem_toList.2 m, .inl ⟨n, rfl⟩⟩
        | last a k d => obtain ⟨-, rfl, rfl⟩ := f; exact .inl ⟨k, mem_toList.2 m, .inr (.inl rfl)⟩
        | bundle a k b => obtain ⟨-, rfl, rfl⟩ := f; exact .inl ⟨k, mem_toList.2 m, .inr (.inr rfl)⟩
        | row a k t o =>
          obtain ⟨-, ho, rfl, rfl⟩ := f
          exact .inr ⟨(k, o), mem_toList.2 (mem_product.2 ⟨mem_filter.2 ⟨(mem_sdiff.1 m.1).1, m⟩, ho⟩), rfl⟩
    · refine fun z => ⟨.inl, fun e => e.resolve_right fun ⟨_, _, f⟩ => ?_⟩
      generalize spotOf z = s at f
      cases s <;> first | exact f | exact c f.1 | exact nomatch f.1
  · have split : ((spotOf z).Mine R C' ∧ S.pointAt C C' ω (spotOf z) = z ∧ Fresh (R := R) g v i (residues x) y.isSome (spotOf z)) ↔
        G z ∨ g.late ∧ y.isSome ∧ ∃ k ∈ (v.list.signers \ C').toList, z = S.pointAt C C' ω (.lock v i k) := by
      refine ⟨fun ⟨m, q, f⟩ => ?_, fun h => h.elim (fun ⟨m, e, f⟩ => ⟨m, e, ?_⟩) ?_⟩
      · by_cases l : ∃ v' i' k, spotOf z = .lock v' i' k
        · obtain ⟨v', i', k, l⟩ := l
          rw [l] at m q f
          obtain ⟨f₁, f₂, f₄, f₅, f₃⟩ := f
          rw [f₄, f₅] at q
          exact .inr ⟨f₁, f₃, k, mem_toList.2 (mem_sdiff.2 ⟨f₂, m⟩), q.symm⟩
        · refine .inl ⟨m, q, ?_⟩
          generalize spotOf z = s at f l
          cases s <;> first | exact f | exact absurd ⟨_, _, _, rfl⟩ l
      · generalize spotOf z = s at f
        cases s <;> first | exact f | exact nomatch f.1
      · rintro ⟨a, b, k, hk, rfl⟩
        exact ⟨(mem_sdiff.1 (mem_toList.1 hk)).2, rfl, a, (mem_sdiff.1 (mem_toList.1 hk)).1, rfl, rfl, b⟩
    rw [split, ← or_assoc, ← e]
    cases y with
    | none => simp
    | some y =>
      simp only [Option.elim_some, Option.isSome_some, true_and]
      split_ifs with c
      · rw [foldl_dom (P := fun k z => z = S.pointAt C C' ω (.lock v i k)) fun M k _ z => by rw [put_dom, bunch_point n]; rfl]
        simp only [c, true_and]
      · simp only [c, Bool.false_eq_true, false_and, or_false]
attribute [local irreducible] unlockO in
theorem unlocks_dom (σ : Setting R) (N : Notes R) (n : ∀ i, N.answers v i ≠ none → S.named (attemptAt v i) = some (σ.attempt v i)) (L : List (Fin 16))
    {M : Notes R} (e : M.answers = N.answers) : Leaves (fun M' : Notes R => ∀ z, M'.set z ≠ none ↔ M.set z ≠ none ∨ ∃ i ∈ L, ∃ y ∈ N.answers v i,
      (spotOf z).Mine R C' ∧ S.pointAt C C' ω (spotOf z) = z ∧ Fresh (R := R) g v i (residues y.1) y.2.isSome (spotOf z))
      ((L.foldlM (fun (M : Notes R) i => (M.answers v i).elim (pure M) fun z => unlockO C C' g σ v i z.1 z.2 M) M).via (still ω S)) := by
  induction L generalizing M with
  | nil => exact fun z => by simp
  | cons i L ih =>
    rw [List.foldlM_cons, e, via_bind]
    rcases c : N.answers v i with _ | y
    · exact leaves_mono (ih e) fun M' x z => (x z).trans (by simp [c])
    · refine leaves_bind (leaves_and (unlock_dom σ i (n i (by rw [c]; nofun)) y.1 y.2 M) (leaves_via (unlock_leaves g σ v i y.1 y.2 (.refl M)) _))
        fun M₁ e₁ => leaves_mono (ih (e₁.2.answers.trans e)) fun M' x z => (x z).trans ?_
      simp only [e₁.1, List.mem_cons, exists_eq_or_imp, c, Option.mem_def, Option.some.injEq, exists_eq_left', or_assoc]

theorem Sets.start : Sets C C' ω g ({} : Board R) {} := fun z => ⟨fun h => absurd rfl h, fun ⟨_, _, f⟩ => by
  generalize spotOf z = s at f
  cases s <;> first | exact f.elim | exact nomatch f.2 | exact nomatch f.2.2 | (obtain ⟨-, -, _, c, -⟩ := f; exact nomatch c.1.1)⟩
theorem Sets.side (h : Sets C C' ω g B S) {S' : Side R} (n : S'.named = S.named) (o : S'.opened = S.opened) : Sets C C' ω g B S' := by
  cases S; cases S'; cases n; cases o; exact h
/-- The keys of a set point are open. -/
theorem Sets.opened (h : Sets C C' ω g B S) (i : Inv C B S) {z : Hash R} (s : B.set z ≠ none) : ∀ x ∈ guesses C' z, x.1 ∈ S.opened := by
  obtain ⟨-, -, f⟩ := (h z).1 s
  cases z with
  | body => exact f.elim
  | lock v n j k =>
    obtain ⟨-, -, J, a, ps⟩ := f
    exact fun x hx => by rw [List.mem_singleton.1 hx, tieGuess_key]; exact i.tie_iff.2 ⟨v, J, n, a, rfl, iff_of_true ps rfl⟩
  | row => exact fun x hx => List.mem_singleton.1 hx ▸ f.2.2
  | _ => exact fun x hx => List.mem_singleton.1 hx ▸ f.2
theorem complete_iff {l : Label p} (a : B.Allows C (.send j l J)) {M : Notes R} (hM : M.who = update B.who l (insert j (B.who l))) (v : View p) (I : Job R) :
    Complete C (B.note C M j l J) v I ↔ Complete C B v I ∨ l = .step v ∧ I = J ∧ Last C B j v := by
  have w : (B.note C M j l J).who = M.who := by cases l <;> rfl
  have jobs : (B.note C M j l J).jobs = update B.jobs l (some J) := by cases l <;> rfl
  simp only [Complete, w, hM, jobs]
  by_cases e : Label.step v = l
  · subst e
    simp only [update_self, last_iff, Option.some.injEq, true_and]
    refine ⟨fun x => .inr ⟨x.1.symm, x.2⟩, fun x => x.elim (fun x => ⟨?_, (erase_subset _ _).trans x.2⟩) fun x => ⟨x.1.symm, x.2⟩⟩
    exact a.2.2.1.elim (fun y => by rw [x.1] at y; cases y) fun y => Option.some.inj (y.symm.trans x.1)
  · simp [update_of_ne e, Ne.symm e]
/-- What was named stays. -/
theorem Inv.named_stays (h : Inv C B S) {l : Label p} (a : B.Allows C (.send j l J)) {n : Name} (e : S.named n ≠ none) :
    (S.naming J l).named n = S.named n := by
  rw [naming_named h a]; split_ifs with r
  · rw [h.named] at e ⊢; exact (a.2.2.2.2.1 n r).elim (fun z => by simp [z] at e) fun z => by rw [z]; rfl
  · rfl
theorem Inv.named_at (h : Inv C B S) {i : ℕ} (w : B.jobs (.step v) = some J) (r : i < v.steps.sum) :
    S.named (attemptAt v i) = some (J.setting.attempt v i) := by
  obtain ⟨⟨k, hk⟩, -, x⟩ := h.job _ _ w
  rw [h.named, x _ (attempt_mem (r.trans_le (At.facts h (.inl ⟨hk, w⟩)).1.fits))]; rfl
/-- A message keeps this, for any notes `M` whose values are set at the points of the new answers. -/
theorem Sets.send (h : Sets C C' ω g B S) (inv : Inv C B S) {l : Label p} (a : B.Allows C (.send j l J)) {M : Notes R} (hM : Leaving C B j l J M)
    (new : ∀ z, M.set z ≠ none ↔ B.set z ≠ none ∨ ∃ v, l = .step v ∧ ∃ i : Fin 16, J.Opens C B.toNotes j v i ∧ (spotOf z).Mine R C' ∧
      (S.naming J l).pointAt C C' ω (spotOf z) = z ∧ Fresh (R := R) g v i (residues (J.number v i)) (J.answer v i).isSome (spotOf z)) :
    Sets C C' ω g (B.note C M j l J) ((S.naming J l).closing C J M l) := fun z => by
  obtain ⟨op, nm, -⟩ := inv.closing a hM
  have st : (B.note C M j l J).set = M.set := by cases l <;> rfl
  have pt (y) : ((S.naming J l).closing C J M l).pointAt C C' ω y = (S.naming J l).pointAt C C' ω y := by
    cases y <;> simp only [Side.pointAt, Side.bunchAt, nm]
  have lk {v I} {i : Fin 16} (k) (x : Answered C B v I i) : (S.naming J l).pointAt C C' ω (.lock v i k) = S.pointAt C C' ω (.lock v i k) := by
    simp only [Side.pointAt, Side.bunchAt, inv.named_stays a (by rw [inv.named_at x.1.1 x.2.1.2]; nofun)]
  have key {c : Key p} (n : ∀ m l, c ≠ .gate m l) : c ∈ ((S.naming J l).closing C J M l).opened ↔ c ∈ S.opened ∨ ∃ v, l = .step v ∧ ∃ i : Fin 16,
      J.Opens C B.toNotes j v i ∧ c.Shown (R := R) (attemptAt v i) (residues (J.number v i)) (J.answer v i).isSome := by
    rw [op]
    refine or_congr_right ⟨fun ⟨v, e, x, s⟩ => ?_, fun ⟨v, e, i, o, s⟩ => ⟨v, e, o.2.1, .inr ⟨i, o.1, o.2.2, s⟩⟩⟩
    subst e
    obtain ⟨_, -, e, -⟩ | ⟨i, r, lv, s⟩ := s
    exacts [absurd e (n _ _), ⟨v, rfl, ⟨i, ((inv.formed a).1.lt r).2⟩, ⟨r, x, lv⟩, s⟩]
  rw [st, new, h, pt]
  generalize spotOf z = y
  cases y with
  | body => simp [Late, Fresh]
  | lock v i k =>
    simp only [Late, Fresh, Answered, complete_iff a hM.who]
    constructor
    · rintro (⟨m, e, f₁, f₂, I, x, ps⟩ | ⟨_, rfl, _, o, m, e, f₁, f₂, rfl, rfl, ps⟩)
      · exact ⟨m, (lk k x).trans e, f₁, f₂, I, ⟨.inl x.1, x.2⟩, ps⟩
      · exact ⟨m, e, f₁, f₂, J, ⟨.inr ⟨rfl, rfl, o.2.1⟩, o.1, o.2.2⟩, answer_isSome.1 ps⟩
    · rintro ⟨m, e, f₁, f₂, I, ⟨c | ⟨c, rfl, x⟩, r⟩, ps⟩
      · exact .inl ⟨m, (lk k ⟨c, r⟩).symm.trans e, f₁, f₂, I, ⟨c, r⟩, ps⟩
      · exact .inr ⟨v, c, i, ⟨r.1, x, r.2⟩, m, e, f₁, f₂, rfl, rfl, answer_isSome.2 ps⟩
  | row n k t o =>
    simp only [Late, Fresh, key (c := .turn n k t) nofun]
    exact ⟨fun x => x.elim (fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, .inl e⟩) fun ⟨v, e, i, o, a, b, c, d, s⟩ => ⟨a, b, c, d, .inr ⟨v, e, i, o, s⟩⟩,
      fun ⟨a, b, c, d, e⟩ => e.elim (fun e => .inl ⟨a, b, c, d, e⟩) fun ⟨v, e, i, o, s⟩ => .inr ⟨v, e, i, o, a, b, c, d, s⟩⟩
  | first n k i x | last n k x | bundle n k x =>
    simp only [Late, Fresh, fun a g i x => key (c := .label a g i x) nofun, fun a g d => key (c := .exit a g d) nofun,
      fun a g b => key (c := .seed a g b) nofun]
    exact ⟨fun x => x.elim (fun ⟨a, b, c, e⟩ => ⟨a, b, c, .inl e⟩) fun ⟨v, e, i, o, a, b, c, s⟩ => ⟨a, b, c, .inr ⟨v, e, i, o, s⟩⟩,
      fun ⟨a, b, c, e⟩ => e.elim (fun e => .inl ⟨a, b, c, e⟩) fun ⟨v, e, i, o, s⟩ => .inr ⟨v, e, i, o, a, b, c, s⟩⟩
/-- The points that a message sets. -/
theorem unlocks_set (inv : Inv C B S) {l : Label p} (a : B.Allows C (.send j l J)) (m z) :
    Leaves (fun M : Notes R => ∀ z, M.set z ≠ none ↔ B.set z ≠ none ∨ ∃ v, l = .step v ∧ ∃ i : Fin 16, J.Opens C B.toNotes j v i ∧ (spotOf z).Mine R C' ∧
      (S.naming J l).pointAt C C' ω (spotOf z) = z ∧ Fresh (R := R) g v i (residues (J.number v i)) (J.answer v i).isSome (spotOf z))
      ((unlocks C C' g J.setting (noted (opening C J B.toNotes j l) j l m z) l).via (still ω (S.naming J l))) := by
  cases l with
  | commit n | list n => exact fun z => ⟨.inl, fun x => x.resolve_right fun ⟨_, e, _⟩ => nomatch e⟩
  | step v =>
    set N := noted (opening C J B.toNotes j (.step v)) j (.step v) m z with hN
    have an (i : Fin 16) : N.answers v i = if J.Opens C B.toNotes j v i then some (J.number v i, J.answer v i) else none :=
      (opening_answers B.toNotes (.step v) v i).trans (if_pos rfl)
    refine leaves_mono (unlocks_dom J.setting N (fun i e => ?_) (List.finRange 16) rfl) fun M x z => (x z).trans (or_congr Iff.rfl ?_)
    · rw [an] at e
      have o : J.Opens C B.toNotes j v i := by_contra fun o => e (if_neg o)
      rw [naming_named inv a, if_pos (show (Label.step v).Reads _ from attempt_mem ((inv.formed a).1.lt o.1).1)]; rfl
    · refine ⟨fun ⟨i, _, y, e, s⟩ => ?_, fun ⟨_, e, i, o, s⟩ => ?_⟩
      · rw [Option.mem_def, an] at e; split_ifs at e with o; cases e; exact ⟨v, rfl, i, o, s⟩
      · cases e; exact ⟨i, List.mem_finRange _, _, by rw [Option.mem_def, an, if_pos o], s⟩
/-- Each call keeps this. -/
theorem Sets.full (h : Sets C C' ω g B S) (inv : Inv C B S) (x : Post R) :
    Leaves (fun r => Sets C C' ω g r.2.1 r.2.2) (full C C' ω g x (B, S)) := by
  by_cases c : B.Allows C x ∧ ¬ B.broken
  swap
  · rw [full_refuse c]; exact h
  cases x with
  | hash z =>
    rw [full_hash c.2]
    cases B.set z
    · refine leaves_bind (P := fun r => r.2.named = S.named ∧ r.2.opened = S.opened) ?_ fun r e => h.side e.1 e.2
      unfold hashC
      by_cases m : (spotOf z).Mine R C' ∧ Shaped z
      · rw [if_pos m]; split <;> exact leaves_map _ fun _ => ⟨rfl, rfl⟩
      · rw [if_neg m]; exact leaves_map _ fun _ => ⟨rfl, rfl⟩
    · exact h
  | «show» j a k =>
    rw [full_show c]
    refine leaves_pure ?_
    unfold testC; split_ifs
    exacts [h, h, h.side rfl rfl]
  | send j l J =>
    rw [full_send c, sendC]
    exact leaves_seq _ fun u => leaves_seq _ fun w => leaves_seq _ fun r => leaves_bind
      (leaves_and (leaves_via (unlocks_leave g inv c.1 _ _) _) (unlocks_set inv c.1 _ _)) fun M e => h.send inv c.1 e.1.1 e.2

end MoulinTables.Two.Wire.Locks
