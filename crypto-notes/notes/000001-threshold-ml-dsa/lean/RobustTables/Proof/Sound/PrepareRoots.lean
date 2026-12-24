import RobustTables.Proof.Sound.PreparePlan

/-! # Progress: the roots are formed again, and the attempts are taken -/
noncomputable section
namespace RobustTables.Sound.Batch
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {g : X.Fixed} {Z : X.Cheats} {u u' : Both' Z} {b : Name} {s t : X.State}

theorem later_at (h : Later s t) {y} (n : s.1.names y ≠ none) : t.1.at' y = s.1.at' y := by
  obtain ⟨m, e⟩ := Option.ne_none_iff_exists'.1 n
  simp only [Front.at', e, h.names y m e]
theorem later_truth (h : Later s t) (i : Sane C key s) {a} (n : s.1.names (some (.attempt a)) ≠ none) (j) :
    g.truth C' t.1 t.2.2 a j = g.truth C' s.1 s.2.2 a j := by
  simp only [Fixed.truth, later_at h n, h.nonces a (i.named _ n)]
theorem later_honest (h : Later s t) (i : Sane C key s) {a} (n : s.1.names (some (.attempt a)) ≠ none) (j) :
    g.honest C' key t.1 t.2.2 a j = g.honest C' key s.1 s.2.2 a j := by
  simp only [Fixed.honest, later_truth h i n]
theorem mem_leaves {a : Name} {j : p.Party} : a ∈ X.leaves b j ↔ a ∈ X.attempts b ∧ j ∈ members a := by simp [Firm.leaves]
theorem members_crew {ε : ℝ} (ok : X.Ok ε) {a : Name} (h : a ∈ X.attempts b) : members a ⊆ X.crew b := by
  have := (ok.panels a).2.2
  rwa [Firm.makers, (batch_attempt ok).1 h] at this
theorem stocked_congr (A : Mat) (a : Name) {m m' : p.Party → Sent} (h : ∀ j ∈ members a, m j = m' j) : X.stocked A a m = X.stocked A a m' := by
  have e₁ : ∑ j ∈ p.wide a 0, (m j).1 = ∑ j ∈ p.wide a 0, (m' j).1 := sum_congr rfl fun j hj => by rw [h j (mem_union_left _ hj)]
  have e₂ (i) : ∑ j ∈ p.narrow a 0, (m j).2 i = ∑ j ∈ p.narrow a 0, (m' j).2 i := sum_congr rfl fun j hj => by rw [h j (mem_union_right _ hj)]
  simp only [stocked, e₁, e₂]

/-! ## Roots -/
variable (g) in
/-- The leaf that the openings give. -/
def leafOf (A : Mat) (K : Finset Name) (j : p.Party) (o : (Name → Salt × Sent) × (Name → Salt × X.Claimed)) (a : Name) : Dig :=
  if a ∈ K then g.early (.leaf a j (o.2 a).1 (g.remade A a j (o.2 a).2)) else g.early (.leaf a j (o.1 a).1 (o.1 a).2)
variable (C g) in
/-- The root `r` is formed from the openings, and neither it nor a leaf of a Commit meets a call of the cheaters. -/
def Again (T : X.Asked) (A : Mat) (b : Name) (K : Finset Name) (j : p.Party) (o : (Name → Salt × Sent) × (Name → Salt × X.Claimed)) (r : Dig) : Prop :=
  let l := (X.leaves b j).map (leafOf g A K j o)
  r = g.early (.root b j l) ∧ (∀ z y, T z = some y → ¬ Clash C (.root b j l) r z y) ∧
    ∀ a ∈ X.leaves b j, a ∉ K → ∀ z y, T z = some y → ¬ Clash C (.leaf a j (o.1 a).1 (o.1 a).2) (leafOf g A K j o a) z y
theorem runs_rootOf {A : Mat} {K j o r} (h : Runs C C' Q key g Z (rootOf A b K j o) u r u') : u' = u ∧ Again C g u.1.asked A b K j o r := by
  obtain ⟨l, w, h1, h2⟩ := path_bind.1 h
  obtain ⟨rfl, f⟩ := path_mapM (I := fun _ w => w = u) (P := fun a d => d = leafOf g A K j o a ∧
      (a ∉ K → ∀ z y, u.1.asked z = some y → ¬ Clash C (.leaf a j (o.1 a).1 (o.1 a).2) d z y)) (fun a _ s d t e hp => by
    subst e
    rcases path_ite.1 hp with ⟨c, hp⟩ | ⟨c, hp⟩
    · obtain ⟨m, w, h3, h4⟩ := path_bind.1 hp
      obtain ⟨rfl, rfl⟩ := runs_remake h3
      obtain ⟨rfl, e, -⟩ := runs_early h4
      exact ⟨rfl, by rw [leafOf, if_pos c]; exact e, fun n => (n c).elim⟩
    · obtain ⟨rfl, e, n⟩ := runs_early hp
      exact ⟨rfl, by rw [leafOf, if_neg c]; exact e, fun _ => n⟩) h1 rfl
  have e : l = (X.leaves b j).map (leafOf g A K j o) := forall₂_eq_map.1 (f.imp fun _ _ h => h.1)
  subst e
  obtain ⟨rfl, e, n⟩ := runs_early h2
  refine ⟨rfl, e, n, fun a ha => ?_⟩
  rw [List.forall₂_map_right_iff, List.forall₂_same] at f
  exact (f a ha).2
/-- The root of an honest party is formed again. -/
theorem again_honest {T K j o r r'} (h : Again C g T key.1.2 b K j o r) (h' : Rooted C' key g b j r' s)
    (ho : ∀ x ∈ X.leaves b j, if x ∈ K then o.2 x = ((s.1.formed j x).1, g.truth C' s.1 s.2.2 x j) else o.1 x = s.1.formed j x) : r = r' := by
  rw [h.1, h'.2]
  refine congrArg (fun l => (g.early (.root b j l) : Dig)) (List.map_congr_left fun a ha => ?_)
  have := ho a ha
  unfold leafOf
  split <;> rename_i c
  · rw [if_pos c] at this; rw [this, h'.1 a ha]; rfl
  · rw [if_neg c] at this; rw [this]
/-- The Commit of a cheater under a root that was known when the roots stood is the one that it opens. -/
theorem again_known {T T₀ : X.Asked} {A K j o r a leaves salt d m} (h : Again C g T A b K j o r) (hj : j ∈ C) (ha : a ∉ K) (hT : g.Holds T) (hT₀ : g.Holds T₀)
    (sub : ∀ z, T₀ z ≠ none → T z ≠ none) (h₁ : T₀ (.root b j leaves) = some r) (h₂ : (a, d) ∈ (X.leaves b j).zip leaves)
    (h₃ : T₀ (.leaf a j salt m) = some d) : (o.1 a).2 = m := by
  have now {z y} (e : T₀ z = some y) : T z = some y := by
    obtain ⟨y', e'⟩ := Option.ne_none_iff_exists'.1 (sub z (by rw [e]; exact Option.some_ne_none _))
    rw [e', hT z y' e', hT₀ z y e]
  have e : (X.leaves b j).map (leafOf g A K j o) = leaves := by
    by_contra n; exact h.2.1 _ _ (now h₁) ⟨hj, rfl, rfl, n, rfl⟩
  subst e
  rw [List.zip_map_right, List.mem_map] at h₂
  obtain ⟨⟨x, y⟩, hx, e⟩ := h₂
  rw [List.zip_eq_zipWith, List.zipWith_self, List.mem_map] at hx
  obtain ⟨x', hx, e'⟩ := hx
  cases e'; cases e
  by_contra n
  exact h.2.2 _ hx ha _ _ (now h₃) ⟨hj, rfl, rfl, fun e => n (congrArg Prod.snd e), rfl⟩

/-! ## Loops -/
theorem path_run_forM {Q β σ ε : Type} {R : Q → Type} {step : (x : Q) → σ → R x → σ → Prop} {f : β → ExceptT ε (Prog Q R) Unit} {l : List β} {I : σ → Prop}
    {E : ε → Prop} (h : ∀ x ∈ l, ∀ s r t, I s → Path step (f x).run s r t → I t ∧ ∀ e, r = .error e → E e) {s t : σ} {r}
    (hx : Path step (l.forM f).run s r t) (i : I s) : I t ∧ ∀ e, r = .error e → E e := by
  induction l generalizing s with
  | nil => obtain ⟨rfl, rfl⟩ := hx; exact ⟨i, fun _ e => by cases e⟩
  | cons x l ih =>
    rcases path_run_bind.1 (show Path step (f x >>= fun _ => l.forM f).run s r t from hx) with ⟨e, h1, rfl⟩ | ⟨a, w, h1, h2⟩
    · exact h x List.mem_cons_self _ _ _ i h1
    · exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) h2 (h x List.mem_cons_self _ _ _ i h1).1
/-- All listed attempts are taken. -/
theorem runs_takes (k : Keeps) (k' : KeepsNet) (tk : Takes) {ε : ℝ} (fine : X.Fine C C' ε) {f : Name → Stock} {l : List Name} (nd : l.Nodup)
    (sub : ∀ a ∈ l, a ∈ X.attempts b) (i : Firm.Set C key g Z u) (w : ∀ a ∈ l, Waiting C b a u.2.2.1) {r}
    (h : Runs C C' Q key g Z (l.mapM fun a => (do orders (.notice (X.crew b) (.take a (f a).w)); pure (f a) : X.Work Stock)).run u r u') :
    r = .ok (l.map f) ∧ Inside Z b u u' ∧ Same Z u u' ∧
      (∀ a ∈ l, ∀ j ∈ X.crew b \ C, u'.2.2.1.desk.book.mark j (.attempt a) = some .free ∧ u'.2.2.1.desk.book.took j a = (f a).w) ∧
      (∀ j y, (∀ a ∈ l, y ≠ .attempt a) → u'.2.2.1.desk.book.mark j y = u.2.2.1.desk.book.mark j y) ∧
      ∀ j x, x ∉ l → u'.2.2.1.desk.book.took j x = u.2.2.1.desk.book.took j x := by
  induction l generalizing u r with
  | nil => obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, .refl _ _, .refl _, by simp, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  | cons a l ih =>
    rw [List.nodup_cons] at nd
    simp only [List.mapM_cons, bind_assoc, pure_bind] at h
    obtain ⟨_, v, h1, h2⟩ := path_run_lift_bind.1 h
    obtain ⟨i₁, s₁, -, f₁, m₁, t₁, c₁, c₂⟩ := tk p X C C' Q ε key g Z fine b a _ u v i (sub a List.mem_cons_self) (w a List.mem_cons_self) h1
    have ne {x} (hx : x ∈ l) : x ≠ a := fun e => nd.1 (e ▸ hx)
    have step {r'} (h3) := ih (u := v) (r := r') nd.2 (fun x hx => sub x (List.mem_cons_of_mem _ hx)) (i.runs k k' fine h1).1 (fun x hx j hj => by
      have := w x (List.mem_cons_of_mem _ hx) j hj
      rwa [m₁ j _ (by simpa using ne hx), c₁, c₂]) h3
    rcases path_run_bind.1 h2 with ⟨e, h3, rfl⟩ | ⟨y, v', h3, rfl, rfl⟩
    · cases (step h3).1
    · obtain ⟨e, i₂, s₂, f₂, m₂, t₂⟩ := step h3
      cases e
      refine ⟨rfl, i₁.trans i₂, s₁.trans s₂, fun x hx j hj => ?_, fun j y hy => ?_, fun j x hx => ?_⟩
      · rcases List.mem_cons.1 hx with rfl | hx
        · rw [m₂ j _ fun y hy => by simpa using (ne hy).symm, t₂ j _ nd.1]; exact f₁ j hj
        · exact f₂ x hx j hj
      · rw [m₂ j y fun x hx => hy x (List.mem_cons_of_mem _ hx), m₁ j y (hy a List.mem_cons_self)]
      · rw [t₂ j x fun e => hx (List.mem_cons_of_mem _ e), t₁ j x fun e => hx (e ▸ List.mem_cons_self)]

end RobustTables.Sound.Batch
