import MoulinCores.Proof.Wire.PledgedBase

/-! # A rounding at the pledge: usual steps -/
noncomputable section
namespace MoulinCores.Wire.Pledges
open Common Common.KeyOnly Finset Function Classical Outer
variable {p : Profile} {R : Rings p} {C : Finset p.Party} {N : Counts} {key : Key} {ν : Vec 5 Short → PMF Pair} {π : Open p} {B B' : Book p} {V : Vault p}

/-! ## The book -/
theorem mark_held {j P s l y} (e : (B.mark j P s).held l y ≠ none) : l = j ∧ P y ∨ B.held l y ≠ none := by
  unfold Book.mark at e; dsimp only at e
  by_cases x : l = j
  · subst x; rw [update_self] at e; split_ifs at e with c
    exacts [.inl ⟨rfl, c⟩, .inr e]
  · rw [update_of_ne x] at e; exact .inr e
theorem close_held {j a l y} (e : (B.close j a).held l y ≠ none) : B.held l y ≠ none := (mark_held e).elim (by rintro ⟨rfl, c⟩; simp [c]) id
theorem close_phase (j a l b) (e : (B.close j a).phase l b ≠ none) : B.phase l b ≠ none := set_phase (B := B) (.inr rfl) l b e
/-- A step that changes no record of the batches. -/
theorem Tidy.calm (h : Tidy C B) (x : Call p) (r : x.Reply) (hd : ∀ j y, B'.held j y ≠ none → y ∈ B.made) (st : ∀ j n, B'.status j n ≠ .idle ↔ B.status j n ≠ .idle)
    (ph : ∀ j a, B'.phase j a ≠ none → a ∈ B.rounded) (se : ∀ a, sender x r = some a → a ∈ B.rounded)
    (e₁ : B'.key = B.key := by rfl) (e₂ : B'.keyed = B.keyed := by rfl) (e₃ : B'.requests = B.requests := by rfl) (e₄ : B'.started = B.started := by rfl)
    (e₅ : B'.made = B.made := by rfl) (e₆ : B'.entered = B.entered := by rfl) (e₇ : B'.rounded = B.rounded := by rfl) : Booked C B x (r, B') :=
  ⟨⟨by rw [e₁, e₂]; exact h.keyed, e₅ ▸ hd, by simp only [e₃, e₅, st]; exact h.status, by simp only [e₃, e₄, st]; exact h.started,
    by simp only [e₄, e₆, st]; exact h.entered, by rw [e₃, e₄, e₆, e₇]; exact h.rounded, e₇ ▸ ph⟩,
    ⟨e₁ ▸ id, fun _ _ => e₃ ▸ id, e₅.ge, ⟨e₄.ge, fun _ => e₄⟩, fun _ => e₆, fun _ _ => by rw [e₇]⟩, e₇ ▸ se⟩
theorem Tidy.make (h : Tidy C B) (x : Call p) (r : x.Reply) (y) (e : sender x r = none := by rfl) : Booked C B x (r, { B with made := insert y B.made }) :=
  ⟨{ h with
      held := fun j z m => .inr (h.held j z m)
      status := fun j n m => (h.status j n m).imp fun _ a => ⟨a.1, a.2.1, fun z c => .inr (a.2.2 z c)⟩ },
    ⟨id, fun _ _ => id, Set.subset_insert .., ⟨le_rfl, fun _ => rfl⟩, fun _ => rfl, fun _ _ => .rfl⟩, by rw [e]; nofun⟩
theorem status_iff {j n s} (a : B.status j n ≠ .idle) (b : s ≠ .idle) (l m) : update B.status j (update (B.status j) n s) l m ≠ .idle ↔ B.status l m ≠ .idle := by
  refine ⟨fun z => (set_status z).elim (by rintro ⟨rfl, rfl⟩; exact a) id, fun z => ?_⟩
  by_cases x : l = j
  · subst x; by_cases y : m = n <;> simp_all
  · rwa [update_of_ne x]
theorem ite_leaves {α : Type} {P : α → Prop} {c : Prop} {_ : Decidable c} {a b : Code p α} (ha : c → Common.Leaves P a) (hb : ¬ c → Common.Leaves P b) :
    Common.Leaves P (if c then a else b) := by
  split_ifs with h
  exacts [ha h, hb h]
theorem booked (h : Tidy C B) (x : Call p) : Common.Leaves (Booked C B x) (Book.step C N x B) := by
  have same (x : Call p) (r : x.Reply) (e : sender x r = none) : Booked C B x (r, B) := h.calm x r h.held (fun _ _ => .rfl) h.phase (by rw [e]; nofun)
  cases x with
  | key =>
    refine ite_leaves (fun _ => same .key _ rfl) fun c k => ⟨{ h with keyed := fun _ => trivial }, ?_, nofun⟩
    exact ⟨fun z => (c (h.keyed z)).elim, fun _ _ => id, le_rfl, ⟨le_rfl, fun _ => rfl⟩, fun _ => rfl, fun _ _ => .rfl⟩
  | propose r =>
    have more {n : ℕ} {r'} (e : B.requests[n]? = some r') : (B.requests ++ [r])[n]? = some r' := by
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1, e]
    exact ⟨{ h with
      status := fun j n m => (h.status j n m).imp fun _ a => ⟨more a.1, a.2⟩
      started := fun a m => (h.started a m).imp fun _ a => ⟨more a.1, a.2⟩
      rounded := fun a m => ⟨(h.rounded a m).1, (h.rounded a m).2.imp fun _ a => ⟨more a.1, a.2⟩⟩ },
      ⟨id, fun _ _ => more, le_rfl, ⟨le_rfl, fun _ => rfl⟩, fun _ => rfl, fun _ _ => .rfl⟩, nofun⟩
  | drop j y =>
    simp only [Book.step]
    split
    · rename_i a e
      exact h.calm (.drop j y) () (fun l z m => (mark_held m).elim (by rintro ⟨rfl, rfl⟩; exact h.held l _ (by simp [e])) fun m => h.held l z (close_held m))
        (fun _ _ => .rfl) (fun l b m => h.phase l b (close_phase j a l b m)) nofun
    · rename_i a _ e
      exact h.calm (.drop j y) () (fun l z m => (mark_held m).elim (by rintro ⟨rfl, rfl⟩; exact h.held l _ (by simp [e])) (h.held l z))
        (fun _ _ => .rfl) h.phase nofun
    · exact same (.drop j y) () rfl
  | restart j =>
    refine h.calm (.restart j) () (fun l y m => h.held l y ?_) (fun l n => ?_) (fun l a m => h.phase l a ?_) nofun
    all_goals by_cases z : l = j
    · subst z; simp at m
    · simpa only [update_of_ne z] using m
    · subst z; simp only [update_self]; split_ifs with c <;> simp [*]
    · simp only [update_of_ne z]
    · subst z; simp at m
    · simpa only [update_of_ne z] using m
  | act n x =>
    have no : Booked C B (.act n x) (none, B) := same (.act n x) none (by cases x <;> rfl)
    simp only [Book.step]
    split
    swap
    · exact no
    rename_i k r hk hr
    cases x with
    | join j =>
      refine ite_leaves (fun c => ?_) fun _ => no
      have car (y) (m : r.Carries y) : y ∈ B.made := h.held j y (by simp [(c.2.2.2 y m).1])
      have up (l m) (z : B.status l m ≠ .idle) : update B.status j (update (B.status j) n .joined) l m ≠ .idle := by
        by_cases x : l = j
        · subst x; by_cases y : m = n <;> simp_all
        · rwa [update_of_ne x]
      exact ⟨{ h with
        held := fun l y m => (mark_held m).elim (fun a => car y a.2) (h.held l y)
        status := fun l m z => (set_status (B := B) z).elim (by rintro ⟨rfl, rfl⟩; exact ⟨r, hr, c.1, car⟩) (h.status l m)
        started := fun a m => (h.started a m).imp fun _ a => ⟨a.1, a.2.1, a.2.2.1, fun l z => up _ _ (a.2.2.2 l z)⟩
        entered := fun a l m => ⟨(h.entered a l m).1, up _ _ (h.entered a l m).2⟩ },
        ⟨id, fun _ _ => id, le_rfl, ⟨le_rfl, fun _ => rfl⟩, fun _ => rfl, fun _ _ => .rfl⟩, nofun⟩
    | fail j =>
      exact ite_leaves (fun c => h.calm (.act n (.fail j)) (some ()) (fun l y m => h.held l y ((mark_held m).elim (by rintro ⟨rfl, e⟩; simp [e]) id))
        (status_iff (B := B) (by simp [c]) nofun) h.phase nofun) fun _ => no
    | pass j points =>
      refine ite_leaves (fun c => h.calm (.act n (.pass j points)) (some ()) (fun l y z => ?_) (status_iff (by simp [c.1]) nofun) (fun l a z => ?_) nofun) fun _ => no
      all_goals
        simp only [Book.pass] at z
        by_cases e : l = j
        swap
        · rw [update_of_ne e] at z; first | exact h.held l _ z | exact h.phase l _ z
        subst e; rw [update_self] at z
      · have old (m : r.New n y ∨ B.held l y = some (.locked n)) : y ∈ B.made := m.elim (c.2.2.2.1 y) fun m => h.held l y (by simp [m])
        split_ifs at z with w w'
        · obtain ⟨i, w₁, w₂⟩ := w; exact old (w₁.2.2 y w₂)
        · exact old w'
        · exact h.held l y z
      · split_ifs at z with w
        · obtain ⟨_, i⟩ := a
          obtain ⟨rfl, w₁, w₂, -⟩ := w
          exact c.2.2.2.2.1 w₁ i w₂
        · exact h.phase l a z
    | nonce i known => exact ite_leaves (fun _ o => h.make (.act n (.nonce i known)) (some o) _) fun _ => no
    | kit i known => exact ite_leaves (fun _ o => h.make (.act n (.kit i known)) (some o) _) fun _ => no
    | block i b v => exact ite_leaves (fun _ o => h.make (.act n (.block i b v)) (some o) _) fun _ => no
    | start i =>
      refine ite_leaves (fun c o => ⟨{ h with started := ?_, entered := fun a l m => ⟨.inr (h.entered a l m).1, (h.entered a l m).2⟩, rounded := ?_ }, ?_, nofun⟩) fun _ => no
      · rintro a (rfl | m)
        exacts [⟨r, hr, c.2.1, c.2.2.1, c.1⟩, h.started a m]
      · exact fun a m => ⟨.inr (h.rounded a m).1, (h.rounded a m).2⟩
      · exact ⟨id, fun _ _ => id, le_rfl, ⟨Set.subset_insert .., fun z => (z _ _ rfl).elim⟩, fun _ => rfl, fun _ _ => .rfl⟩
    | enter i j E δ =>
      refine ite_leaves (fun c o => ⟨{ h with entered := fun a l m => ?_, rounded := fun a m => ⟨(h.rounded a m).1, ?_⟩ }, ?_, nofun⟩) fun _ => no
      · by_cases z : a = (n, i)
        · subst z; simp only [update_self, mem_insert] at m
          exact m.elim (by rintro rfl; exact ⟨c.2.1, c.1⟩) (h.entered _ l)
        · simp only [update_of_ne z] at m; exact h.entered a l m
      · obtain ⟨r', a₁, a₂⟩ := (h.rounded a m).2
        refine ⟨r', a₁, (update_of_ne ?_ ..).trans a₂⟩
        rintro rfl
        obtain ⟨r'', u, v, -⟩ := h.status j n c.1
        cases u.symm.trans a₁
        exact c.2.2 (a₂ ▸ v)
      · exact ⟨id, fun _ _ => id, le_rfl, ⟨le_rfl, fun _ => rfl⟩, fun z => (z _ _ _ _ _ rfl).elim, fun _ _ => .rfl⟩
    | round i J υ v =>
      refine ite_leaves (fun c o => ⟨{ h with rounded := ?_, phase := fun l a m => .inr (h.phase l a m) }, ?_, nofun⟩) fun _ => no
      · rintro a (rfl | m)
        exacts [⟨c.1, r, hr, c.2.1⟩, h.rounded a m]
      · exact ⟨id, fun _ _ => id, le_rfl, ⟨le_rfl, fun _ => rfl⟩, fun _ => rfl, fun a z => ⟨fun m => m.resolve_left (by rintro rfl; exact z _ _ _ rfl), .inr⟩⟩
    | spoil => exact ite_leaves (fun _ => h.calm (.act n .spoil) (some ()) h.held (fun _ _ => .rfl) h.phase nofun) fun _ => no
    | showBlock i b => exact ite_leaves (fun _ o => h.calm (.act n (.showBlock i b)) (some o) h.held (fun _ _ => .rfl) h.phase nofun) fun _ => no
    | showDither i => exact ite_leaves (fun _ o => h.calm (.act n (.showDither i)) (some o) h.held (fun _ _ => .rfl) h.phase nofun) fun _ => no
    | top i j m =>
      simp only [Book.act]
      split_ifs with c
      any_goals exact no
      all_goals
        have ph : B.phase j (n, i) ≠ none := fun z => by simp [z] at c
        exact fun o => h.calm (.act n (.top i j m)) (some o) h.held (fun _ _ => .rfl) (fun l a z => h.phase l a (set_phase (.inl ph) l a z))
          fun a z => by cases z; exact h.phase _ _ ph
    | hear i j w =>
      simp only [Book.act]
      split
      swap
      · exact no
      rename_i v c
      intro _ _ _ _
      show Booked C B _ (some (), ite _ _ _)
      split_ifs
      exacts [h.calm (.act n (.hear i j w)) (some ()) h.held (fun _ _ => .rfl) (fun l a z => h.phase l a (set_phase (.inl (by simp [c])) l a z)) nofun,
        h.calm (.act n (.hear i j w)) (some ()) (fun l y z => h.held l y (close_held z)) (fun _ _ => .rfl) (fun l a z => h.phase l a (close_phase _ _ l a z)) nofun]
    | tell i j ψ D =>
      simp only [Book.act]
      split
      swap
      · exact no
      rename_i s v c
      show Booked C B _ (some (), ite _ _ _)
      refine (Classical.em (∀ l, p.stage (p.slot l) = s → p.Inside l (ψ l))).elim (fun z => ?_) fun z => ?_
      · rw [if_pos z]; exact h.calm (.act n (.tell i j ψ D)) (some ()) h.held (fun _ _ => .rfl) (fun l a z => h.phase l a (set_phase (.inl (by simp [c])) l a z)) nofun
      · rw [if_neg z]
        exact h.calm (.act n (.tell i j ψ D)) (some ()) (fun l y z => h.held l y (close_held z)) (fun _ _ => .rfl) (fun l a z => h.phase l a (close_phase _ _ l a z)) nofun
    | «open» i j kit =>
      simp only [Book.act]
      split
      swap
      · exact no
      rename_i s v c
      have ph : B.phase j (n, i) ≠ none := by simp [c]
      refine ite_leaves (fun d ψ => ?_) fun _ => no
      have all (o X Y) : Booked C B (.act n (.open i j kit)) (some o, { (B.mark j
          (fun y => (∃ b, p.stage b = s ∧ y = .block (r.blockAt n i b)) ∨ s = p.last ∧ y = .kit kit) .spent).setPhase j (n, i) X with opens := Y }) :=
        h.calm (.act n (.open i j kit)) (some o) (fun l y z => h.held l y ((mark_held z).elim (by
          rintro ⟨rfl, ⟨b, u, rfl⟩ | ⟨u, rfl⟩⟩
          exacts [by simp [d.1 b u], by simp [(d.2 u).1]]) id)) (fun _ _ => .rfl) (fun l a z => h.phase l a (set_phase (.inl ph) l a z))
          fun a z => by cases z; exact h.phase _ _ ph
      show Common.Leaves _ (_ <$> ite _ _ _)
      by_cases e : s = p.last ∧ ∀ l ∈ p.signers r.crew \ C, update (B.opens (n, i) s) j (some (if s = p.last then { v with kit } else v)) l =
          some (if s = p.last then { v with kit } else v)
      · rw [if_pos e]; exact fun _ _ => all ..
      · rw [if_neg e]; exact all ..
    | release i j =>
      simp only [Book.act]
      split
      swap
      · exact no
      rename_i v c
      have ph : B.phase j (n, i) ≠ none := by simp [c]
      refine ite_leaves (fun d => ?_) fun _ => no
      have all (o X Y) : Booked C B (.act n (.release i j)) (some o, { (B.mark j (· = .nonce (r.nonce i)) .spent).close j (n, i) with releases := X, agreed := Y }) :=
        h.calm (.act n (.release i j)) (some o) (fun l y z => h.held l y ((mark_held (close_held z)).elim (by rintro ⟨rfl, rfl⟩; simp [d]) id)) (fun _ _ => .rfl)
          (fun l a z => h.phase l a (set_phase (.inr rfl) l a z)) fun a z => by cases z; exact h.phase _ _ ph
      split_ifs
      · intro t
        show Booked C B (.act n (.release i j)) (some (some t), ite _ _ _)
        split_ifs <;> exact all ..
      · exact all ..
    | ask i =>
      simp only [Book.act]
      split
      · exact ite_leaves (fun _ o => h.calm (.act n (.ask i)) (some o) h.held (fun _ _ => .rfl) h.phase nofun) fun _ => no
      · exact no
    | close i j =>
      exact h.calm (.act n (.close i j)) (some ()) (fun l y z => h.held l y (close_held z)) (fun _ _ => .rfl) (fun l a z => h.phase l a (close_phase _ _ l a z)) nofun

/-! ## The vault -/
theorem pending_some {a} (h : pending π B a ≠ none) : π a ≠ none ∧ a ∉ B.rounded := by
  unfold pending at h; split_ifs at h with e
  exacts [(h rfl).elim, ⟨h, e⟩]
theorem pending_none {a} (h : π a = none ∨ a ∈ B.rounded) : pending π B a = none := by
  unfold pending; split_ifs with e
  exacts [rfl, h.resolve_right e]
theorem Inv.facts (h : Inv C π B V) {a} (m : a ∈ B.started) : ∃ r, B.requests[a.1]? = some r ∧ r.program = .attempts ∧ a.2 < r.size ∧
    (∀ j ∈ p.signers r.crew \ C, B.status j a.1 ≠ .idle) ∧ let t := V.tries a
    t.plan.honest = p.signers r.crew \ C ∧ t.plan.nonce = r.nonce a.2 ∧ t.entered = B.entered a ∧ ∀ i, .block (t.plan.block i) ∈ B.made :=
  let ⟨r, a₁, a₂, a₃, a₄⟩ := h.tidy.started a m; ⟨r, a₁, a₂, a₃, a₄, h.tied a m r a₁⟩
theorem Inv.tie (h : Inv C π B V) {x} {V' : Vault p} (g : Grew B B' x) {a} (m : a ∈ B.started) (e : (V'.tries a).plan = (V.tries a).plan) (e' : (V'.tries a).entered = B'.entered a) :
    ∀ r, B'.requests[a.1]? = some r → let t := V'.tries a
      t.plan.honest = p.signers r.crew \ C ∧ t.plan.nonce = r.nonce a.2 ∧ t.entered = B'.entered a ∧ ∀ i, .block (t.plan.block i) ∈ B'.made := fun r hr => by
  obtain ⟨r', a₁, -, -, -, b₁, b₂, -, b₄⟩ := h.facts m
  cases hr.symm.trans (g.requests _ _ a₁)
  exact ⟨e ▸ b₁, e ▸ b₂, e', fun i => g.made (e ▸ b₄ i)⟩
variable (C) in
/-- What a usual step leaves in the vault. -/
def Left (π : Open p) (B : Book p) (V : Vault p) (x : Call p) (o : x.Reply × Book p) (V' : Vault p) : Prop := (Grew B o.2 x → Tied C o.2 V') ∧ Still π V V'
theorem Inv.left (h : Inv C π B V) {x : Call p} {o} {V' : Vault p} (e₁ : ∀ n i, x ≠ .act n (.start i)) (e₂ : ∀ n i j E δ, x ≠ .act n (.enter i j E δ))
    (e : ∀ a, (V'.tries a).plan = (V.tries a).plan ∧ (V'.tries a).entered = (V.tries a).entered) (s : Still π V V') : Left C π B V x o V' :=
  ⟨fun g a m => by
    rw [g.started.2 e₁] at m
    obtain ⟨r, -, -, -, -, -, -, b, -⟩ := h.facts m
    exact h.tie g m (e a).1 (by rw [(e a).2, g.entered e₂, b]), s⟩
theorem Still.refl : Still π V V := fun _ _ => ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩
theorem Inv.refused (h : Inv C π B V) (x : Call p) (r) : Left C π B V x (r, B) V := ⟨fun _ => h.tied, .refl⟩
theorem Still.tries {a t} (h : π a = none) : Still π V { V with tries := update V.tries a t } := fun b m =>
  ⟨update_of_ne (by rintro rfl; exact m h) .., fun _ => rfl, fun _ _ => rfl⟩
variable {K : Patch p}
/-- The patch is that of the signers that are behind. -/
def Fits (K : Patch p) (π : Open p) (V : Vault p) : Prop := K.late = lag π V ∧ ∀ a, π a = none → K.off a = 0
theorem Fits.free (k : Fits K π V) {a} (h : π a = none) : K.late a = ∅ ∧ K.off a = 0 := ⟨by rw [k.1, lag, if_pos h], k.2 a h⟩
theorem both_update (k : Fits K π V) {a} (h : π a = none) (V' : Vault p) (t) : fore (pending π B) (grow K { V' with tries := update V'.tries a t }) =
    { fore (pending π B) (grow K V') with tries := update (fore (pending π B) (grow K V')).tries a t } := by
  rw [grow_update (k.free h)]; exact fore_update (pending_none (.inl h)) ..
theorem both_free (k : Fits K π V) {a} (h : π a = none) (V' : Vault p) : (fore (pending π B) (grow K V')).tries a = V'.tries a :=
  (fore_none (pending_none (.inl h)) _).trans (grown_none (k.free h) _)

theorem walks_enter (h : Inv C π B V) (k : Fits K π V) {n i j E δ} (u : j ∉ K.late (n, i)) : Walks (Vault.sampled ν key) (fun V => fore (pending π B) (grow K V))
    (Left C π B V (.act n (.enter i j E δ))) (Book.step C N (.act n (.enter i j E δ)) B) V := by
  have no := h.refused (.act n (.enter i j E δ)) none
  simp only [Book.step]
  split
  swap
  · exact no
  rename_i _ r _ hr
  simp only [Book.act, ite_iff, map_iff]
  refine ⟨fun c => ?_, fun _ => no⟩
  obtain ⟨r', a₁, -, -, -, b₁, -, b₃, -⟩ := h.facts c.2.1
  have free : π (n, i) = none := by_contra fun m => u (by
    obtain ⟨r'', x, y, -⟩ := h.tidy.status j n c.1
    cases x.symm.trans a₁
    rw [k.1, lag, if_neg m, b₁, b₃]; exact mem_sdiff.2 ⟨y, c.2.2⟩)
  refine Walks.ahead (x := .enter ..) rfl ?_ fun o ho => ?_
  · simp only [Vault.sampled, both_free k free, bind, pure, PMF.map_bind]
    refine congrArg₂ _ rfl (funext fun z => ?_)
    split_ifs <;> simp only [PMF.map_bind, PMF.pure_map, both_update k free] <;> rfl
  · obtain ⟨x, ho⟩ := mem_bind ho
    have : ∃ y d, o.2 = { V with tries := update V.tries (n, i) { V.tries (n, i) with entered := insert j (V.tries (n, i)).entered, noise := y, terms := d } } := by
      split_ifs at ho <;> obtain ⟨d, ho⟩ := mem_bind ho <;> exact ⟨_, _, by rw [mem_pure ho]⟩
    obtain ⟨y, d, e⟩ := this
    rw [e]
    refine ⟨fun g a m => ?_, .tries free⟩
    by_cases z : a = (n, i)
    · subst z; exact h.tie g m (by simp only [update_self]) (by simp only [update_self, b₃])
    · obtain ⟨_, -, -, -, -, -, -, b, -⟩ := h.facts m
      exact h.tie g m (by simp only [update_of_ne z]) (by simp only [update_of_ne z, b])

theorem walks (h : Inv C π B V) (k : Fits K π V) {x : Call p} (u : Usual π K.late B x) (e : ∀ n i j E δ, x ≠ .act n (.enter i j E δ)) (e' : ∀ n i, x ≠ .act n (.ask i)) :
    Walks (Vault.answer key) (fun V => fore (pending π B) (grow K V)) (Left C π B V x) (Book.step C N x B) V := by
  have calm (e₁ : ∀ n i, x ≠ .act n (.start i)) (o) : Left C π B V x o V := h.left e₁ e (fun _ => ⟨rfl, rfl⟩) .refl
  cases x with
  | key =>
    simp only [Book.step, ite_iff, map_iff]
    refine ⟨fun _ => calm nofun _, fun c => ?_⟩
    refine Walks.ahead (x := .key) rfl (by simp only [Vault.answer, pure, PMF.pure_map]) fun o ho => ?_
    rw [answer_key ho]; exact calm nofun _
  | propose | drop | restart => exact calm nofun _
  | act n x =>
    have no := h.refused (.act n x) none
    simp only [Book.step]
    split
    swap
    · exact no
    rename_i _ r hk hr
    cases x with
    | enter => exact (e _ _ _ _ _ rfl).elim
    | ask => exact (e' _ _ rfl).elim
    | join | fail | pass | spoil =>
      simp only [Book.act, ite_iff, map_iff, pure_iff]
      exact ⟨fun _ => calm nofun _, fun _ => no⟩
    | nonce i known =>
      simp only [Book.act, ite_iff, map_iff]
      refine ⟨fun c => ?_, fun _ => no⟩
      refine Walks.ahead (x := .nonce ..) rfl (by simp only [Vault.answer, bind, pure, PMF.map_bind, PMF.pure_map]; rfl) fun o ho => ?_
      obtain ⟨z, w⟩ := answer_nonce ho
      rw [w]
      refine h.left nofun e (fun _ => ⟨rfl, rfl⟩) fun a m => ⟨rfl, fun _ => rfl, fun j hj => update_of_ne (fun y => c.2.2 ?_) ..⟩
      obtain ⟨r', a₁, a₂, a₃, a₄, b₁, b₂, -⟩ := h.facts (h.pledged a m).2
      obtain ⟨r'', x, -, car⟩ := h.tidy.status j a.1 (a₄ j (b₁ ▸ hj))
      cases x.symm.trans a₁
      exact car _ ⟨a₂, a.2, a₃, .inl (by rw [← b₂, y])⟩
    | kit i known =>
      simp only [Book.act, ite_iff, map_iff]
      refine ⟨fun c => ?_, fun _ => no⟩
      refine Walks.ahead (x := .kit ..) rfl (by simp only [Vault.answer, bind, pure, PMF.map_bind, PMF.pure_map]; rfl) fun o ho => ?_
      obtain ⟨z, w⟩ := answer_kit ho
      rw [w]; exact h.left nofun e (fun _ => ⟨rfl, rfl⟩) .refl
    | block i b v =>
      simp only [Book.act, ite_iff, map_iff]
      refine ⟨fun c => ?_, fun _ => no⟩
      have apart (a) (m : π a ≠ none) (l) : (V.tries a).plan.block l ≠ ((n, i), b) := fun z =>
        let ⟨_, _, _, _, _, _, _, _, s⟩ := h.facts (h.pledged a m).2; c.2.2 (z ▸ s l)
      have fb (z) : fore (pending π B) (grow K { V with cores := update V.cores ((n, i), b) z }) =
          { fore (pending π B) (grow K V) with cores := update V.cores ((n, i), b) z } :=
        fore_block (V := grow K V) (fun a m => apart a (pending_some m).1) z
      refine Walks.ahead (x := .block ..) rfl (by simp only [Vault.answer, bind, pure, PMF.map_bind, PMF.pure_map, fb]; rfl) fun o ho => ?_
      obtain ⟨z, w⟩ := answer_block ho
      rw [w]; exact h.left nofun e (fun _ => ⟨rfl, rfl⟩) fun a m => ⟨rfl, fun l => update_of_ne (apart a m l) .., fun _ _ => rfl⟩
    | start i =>
      simp only [Book.act, ite_iff, map_iff]
      refine ⟨fun c => ?_, fun _ => no⟩
      have free : π (n, i) = none := by_contra fun m => c.2.2.2.1 (h.pledged _ m).2
      refine Walks.ahead (x := .start ..) rfl (by simp only [Vault.answer, bind, pure, PMF.map_bind, PMF.pure_map, both_update k free]) fun o ho => ?_
      obtain ⟨z, w⟩ := answer_start ho
      rw [w]
      refine ⟨fun g a m => ?_, .tries free⟩
      by_cases y : a = (n, i)
      · subst y
        intro r' hr'
        cases hr.symm.trans hr'
        simp only [update_self]
        exact ⟨trivial, trivial, (eq_empty_of_forall_notMem fun j m => c.2.2.2.1 (h.tidy.entered _ j m).1).symm, fun l => c.2.2.2.2.2 _⟩
      · obtain ⟨_, -, -, -, -, -, -, b, -⟩ := h.facts (m.resolve_left y)
        exact h.tie g (m.resolve_left y) (by simp only [update_of_ne y]) (by simp only [update_of_ne y, b])
    | round i J υ v =>
      simp only [Book.act, ite_iff, map_iff]
      refine ⟨fun c => ?_, fun _ => no⟩
      refine Walks.ahead (x := .round ..) rfl (by simp only [Vault.answer, pure, PMF.pure_map, both_update k u, both_free k u]; rfl) fun o ho => ?_
      obtain ⟨z, z', w⟩ := answer_round ho
      rw [w]
      refine h.left nofun e (fun a => ?_) (.tries u)
      by_cases y : a = (n, i)
      · subst y; simp only [update_self, and_self]
      · simp only [update_of_ne y, and_self]
    | showBlock i b =>
      simp only [Book.act, ite_iff, map_iff]
      refine ⟨fun c => ?_, fun _ => no⟩
      refine Walks.ahead (x := .spoilBlock _) rfl (by simp only [Vault.answer, pure, PMF.pure_map]; rfl) fun o ho => ?_
      rw [answer_spoilBlock ho]; exact calm nofun _
    | showDither i =>
      simp only [Book.act, ite_iff, map_iff]
      refine ⟨fun c => ?_, fun _ => no⟩
      obtain ⟨x, w, z⟩ := fore_tries (pending π B) (grow K V) (n, i)
      refine Walks.ahead (x := .spoilDither _) rfl (by simp only [Vault.answer, pure, PMF.pure_map, z]; rfl) fun o ho => ?_
      rw [answer_spoilDither ho]; exact calm nofun _
    | top i j m =>
      simp only [Book.act, ite_iff, map_iff]
      refine ⟨fun c => ?_, fun _ => no⟩
      exact ⟨fun _ => Walks.late (x := .settle ..) rfl (calm nofun _), fun _ => Walks.late (x := .top ..) rfl (calm nofun _)⟩
    | hear i j w =>
      simp only [Book.act]
      split
      swap
      · exact no
      simp only [digest, challengeOf, seq_iff, hash_iff, pure_iff]
      intro _ _ _ _
      exact calm nofun _
    | tell i j ψ D =>
      simp only [Book.act]
      split
      · exact calm nofun _
      · exact no
    | «open» i j kit =>
      simp only [Book.act]
      split
      swap
      · exact no
      simp only [ite_iff, map_iff, seq_iff, pure_iff]
      refine ⟨fun _ => .late rfl ⟨fun _ => .late rfl (.late rfl ?_), fun _ => ?_⟩, fun _ => no⟩ <;> exact calm nofun _
    | release i j =>
      simp only [Book.act]
      split
      swap
      · exact no
      simp only [ite_iff, map_iff, seq_iff, pure_iff]
      refine ⟨fun _ => ⟨fun _ => .late rfl ?_, fun _ => ?_⟩, fun _ => no⟩ <;> exact calm nofun _
    | close i j => exact calm nofun _

end MoulinCores.Wire.Pledges
