import Ml87.Glaze.Joined.Proof.Argument.Pools
-- A copy of `Glaze.Joined.Proof.Argument.Steady` at the constants of ML-DSA-87.
/-! # With no unlucky draw the board agrees -/
noncomputable section
namespace Glaze.Game.Joined.Argument
open Common hiding Vec
open Common.Threshold Polynomial Function Classical
open Finset hiding image
open scoped ENNReal
open Glaze.Game.Argument (Tied Costs Leads Single anyOf_spec anyOf_none anyOf_some anyOf_eq bind_same walk_stays lawWith_each_still ind_exists_le mean_union ro_keeps mean_seed mean_some mean_given)
variable {Γ : Setting} {α β : Type} {C : Finset (Party Γ.ρ)}

/-! ## The board -/
theorem or_keeps {γ : Type} {P : Prop} [Decidable P] {a b : Option γ} {y} (h : a = some y) : (if P then a.or b else a) = some y := by subst h; split <;> rfl
theorem update_or_keeps {ι γ : Type} [DecidableEq ι] {f : ι → Option γ} {i j : ι} {b y} (h : f j = some y) : update f i ((f i).or b) j = some y := by
  by_cases e : j = i
  · subst e; rw [update_self, h]; rfl
  · rw [update_of_ne e, h]
theorem notes_bound (z : Board Γ) (r s radius) : (notes C z r s radius).bound = z.bound ∧ (notes C z r s radius).keyed = z.keyed ∧ (notes C z r s radius).tied = z.tied := by
  unfold notes; split <;> exact ⟨rfl, rfl, rfl⟩
theorem noting_keeps {z : Board Γ} {y} (r s radius) (h : z.proved y ≠ none) : (noting z r s radius).proved y ≠ none := by
  show update z.proved _ _ y ≠ none
  rw [update_apply]; split <;> simp [h]
theorem notes_keeps {z : Board Γ} {y} (r s radius) (h : z.proved y ≠ none) : (notes C z r s radius).proved y ≠ none := by
  unfold notes; split
  exacts [noting_keeps _ _ _ h, h]
theorem notes_takes {z : Board Γ} {r s radius} (h : Takes C z r s radius) : (notes C z r s radius).proved (r, s.shown) ≠ none := by
  rw [notes, if_pos h]; simp [noting]
theorem ties_bound (z : Board Γ) (c r s) : (ties C z c r s).bound = z.bound ∧ (ties C z c r s).keyed = z.keyed ∧ (ties C z c r s).proved = z.proved ∧ z.tied ⊆ (ties C z c r s).tied := by
  unfold ties; split
  exacts [⟨rfl, rfl, rfl, Set.subset_insert ..⟩, ⟨rfl, rfl, rfl, subset_rfl⟩]
theorem ties_takes {z : Board Γ} {c r s} (h : TakesKey C z c r s) : (r, s) ∈ (ties C z c r s).tied := by rw [ties, if_pos h]; exact .inl rfl

/-- The string is one of an honest pool. -/
def Rooted (g : Ghost Γ) (r : Node Γ) : Prop := ∃ x, g.faked (r.1, r.2.1) = some x ∧ x.1.listed.1[r.2.2.1]? = some r.2.2.2
def RootedKey (g : Ghost Γ) (r : KeyRoot Γ) : Prop := ∃ x, g.faked (r.1, r.2.1) = some x ∧ x.1.listed.2 = r.2.2
variable (C) in
/-- What holds of an honest pool. -/
structure Kept (n : Noted Γ) (z : Board Γ) (s : Lab Γ) (id : Sid) (i : Party Γ.ρ) (x : Faked × ((Fin 128 → ℤ) × Four) × Sheet) : Prop where
  honest : i ∉ C
  made : (id, i) ∈ n.committed
  size : n.size id = some x.1.K
  short : Short x.2.1.1 ∧ hat x.2.1.1 = x.2.2.hat ∧ ∀ k, ∀ l ∈ x.2.2.leaf k, l.entry.d = 1
  stands : Stands s id i x.1
  bound : ∀ b u, x.1.listed.1[b]? = some u → z.bound (id, i, b, u) = some (some (some i, x.2.2))
  keyed : z.keyed (id, i, x.1.listed.2) = some (some (some i, x.2.1))
  proved : ∀ b u c P, x.1.listed.1[b]? = some u → s.done (.block, id, i, b) = some (.inl c, P) → z.proved ((id, i, b, u), c) ≠ none
  tied : ∀ c P, s.done (.key, id, i, 0) = some (.inr c, P) → ((id, i, x.1.listed.2), c) ∈ z.tied
variable (C) in
/-- The invariant of the game. -/
structure Holds (n : Noted Γ) (g : Ghost Γ) (s : Lab Γ) : Prop where
  tidy : Tidy C s
  agrees : ¬ g.differs
  pools : ∀ id i x, g.faked (id, i) = some x → Kept C n g.board s id i x
  done : ∀ b x, s.done b = some x → b ∈ n.proved ∧ (b.2.1, b.2.2.1) ∈ n.committed
  seen : ∀ r y, g.board.bound r = some y → r.2.2.2 ∈ s.known ∧ (Rooted g r ∨ ∃ e, g.found r = some e ∧ y = e.map (none, ·))
  seenKey : ∀ r y, g.board.keyed r = some y → r.2.2 ∈ s.known ∧ (RootedKey g r ∨ ∃ e, y = e.map (none, ·) ∧ (r.2.1 ∈ C → e = pulledKey s r))
  found : ∀ r e, g.found r = some e → g.board.bound r ≠ none ∧ ∃ K, n.size r.1 = some K ∧ (r.2.1 ∈ C → e = pulled s r K)
  accepted : ∀ id l x, (id, l, x) ∈ n.accepted → (∀ b u, x.nodes[b]? = some u → g.found (id, l, b, u) ≠ none) ∧ g.board.keyed (id, l, x.key) ≠ none

theorem size_keeps {f : Sid → Option ℕ} {id id' : Sid} {K K' : ℕ} (h : ∀ K' ∈ f id, K' = K) (k : f id' = some K') : update f id (some K) id' = some K' := by
  by_cases e : id' = id
  · subst e; rw [update_self, h K' k]
  · rw [update_of_ne e, k]

variable {n n' : Noted Γ} {g : Ghost Γ} {s s' : Lab Γ} {cap : ℕ} {z z' : Board Γ}
/-- What is kept of a pool stays while notes, board and tables grow. -/
theorem Kept.grow {id i x} (h : Kept C n z s id i x) (made : n.committed ⊆ n'.committed) (size : ∀ id K, n.size id = some K → n'.size id = some K) (e : Extends C s s')
    (bound : ∀ r y, z.bound r = some y → z'.bound r = some y) (keyed : ∀ r y, z.keyed r = some y → z'.keyed r = some y)
    (proved : ∀ y, z.proved y ≠ none → z'.proved y ≠ none) (tied : z.tied ⊆ z'.tied)
    (d₁ : ∀ b u c P, x.1.listed.1[b]? = some u → s'.done (.block, id, i, b) = some (.inl c, P) → s.done (.block, id, i, b) = some (.inl c, P) ∨ z'.proved ((id, i, b, u), c) ≠ none)
    (d₂ : ∀ c P, s'.done (.key, id, i, 0) = some (.inr c, P) → s.done (.key, id, i, 0) = some (.inr c, P) ∨ ((id, i, x.1.listed.2), c) ∈ z'.tied) : Kept C n' z' s' id i x :=
  ⟨h.honest, made h.made, size _ _ h.size, h.short, e.stands h.stands, fun b u k => bound _ _ (h.bound b u k), keyed _ _ h.keyed,
    fun b u c P k w => (d₁ b u c P k w).elim (fun w => proved _ (h.proved b u c P k w)) fun w => w, fun c P w => (d₂ c P w).elim (fun w => tied (h.tied c P w)) fun w => w⟩
/-- The invariant stays when the tables grow, the board keeps what is bound, and each new proof is noted. -/
theorem Holds.move (hY : Stays) (h : Holds C n g s) (t : Tidy C s') (e : Extends C s s') {g' : Ghost Γ} (faked : g'.faked = g.faked) (found : g'.found = g.found)
    (bound : g'.board.bound = g.board.bound) (keyed : g'.board.keyed = g.board.keyed) (proved : ∀ y, g.board.proved y ≠ none → g'.board.proved y ≠ none)
    (tied : g.board.tied ⊆ g'.board.tied) (agrees : ¬ g'.differs) (made : n'.committed = n.committed) (size : n'.size = n.size) (acc : n'.accepted = n.accepted)
    (grown : n.proved ⊆ n'.proved) (d : ∀ b x, s'.done b = some x → s.done b = some x ∨ b ∈ n'.proved ∧ ∃ y, g.faked (b.2.1, b.2.2.1) = some y ∧
      (∀ u c, b.1 = .block → x.1 = .inl c → y.1.listed.1[b.2.2.2]? = some u → g'.board.proved ((b.2.1, b.2.2.1, b.2.2.2, u), c) ≠ none) ∧
      ∀ c, b.1 = .key → x.1 = .inr c → ((b.2.1, b.2.2.1, y.1.listed.2), c) ∈ g'.board.tied) : Holds C n' g' s' where
  tidy := t
  agrees := agrees
  pools id i x k := (h.pools id i x (faked ▸ k)).grow made.ge (size ▸ fun _ _ => fun w => w) e (bound ▸ fun _ _ => fun w => w) (keyed ▸ fun _ _ => fun w => w) proved tied
    (fun b u c P l w => (d _ _ w).imp_right fun ⟨_, y, a, p, _⟩ => by
      obtain rfl : x = y := Option.some.inj ((faked ▸ k : g.faked (id, i) = some x).symm.trans a); exact p u c rfl rfl l)
    fun c P w => (d _ _ w).imp_right fun ⟨_, y, a, _, p⟩ => by
      obtain rfl : x = y := Option.some.inj ((faked ▸ k : g.faked (id, i) = some x).symm.trans a); exact p c rfl rfl
  done b x k := (d b x k).elim (fun w => ⟨grown (h.done b x w).1, made ▸ (h.done b x w).2⟩) fun ⟨a, y, w, _⟩ => ⟨a, made ▸ (h.pools _ _ y w).made⟩
  seen r y k := ⟨e.known (h.seen r y (bound ▸ k)).1, by unfold Rooted; rw [faked, found]; exact (h.seen r y (bound ▸ k)).2⟩
  seenKey r y k := have o := h.seenKey r y (keyed ▸ k)
    ⟨e.known o.1, by
      unfold RootedKey; rw [faked]
      exact o.2.imp_right fun ⟨v, a, b⟩ => ⟨v, a, fun c => (b c).trans ((hY Γ C s s' h.tidy e).2 r c o.1).symm⟩⟩
  found r v k := by
    obtain ⟨a, K, b, c⟩ := h.found r v (found ▸ k)
    obtain ⟨y, w⟩ := Option.ne_none_iff_exists'.1 a
    exact ⟨bound ▸ a, K, size ▸ b, fun u => (c u).trans ((hY Γ C s s' h.tidy e).1 r K u (h.seen r y w).1).symm⟩
  accepted := acc ▸ found ▸ keyed ▸ h.accepted
theorem Holds.grow (hY : Stays) (h : Holds C n g s) (t : Tidy C s') (e : Extends C s s') (d : s'.done = s.done) : Holds C n g s' :=
  h.move hY t e rfl rfl rfl rfl (fun _ => fun w => w) subset_rfl h.agrees rfl rfl rfl subset_rfl fun _ _ w => .inl (d ▸ w)

theorem Holds.commit (hY : Stays) (hP : Pools) (h : Holds C n g s) {id i K B k e} (a : n.Allows C cap (.commit id i K B k e))
    {y} (go : Goes s (runLow C n (.commit id i K B k e) g) y s') : Holds C (n.after (.commit id i K B k e)) y.2 s' := by
  replace go := goes_map.1 go; obtain ⟨m, go, rfl⟩ := go
  obtain ⟨honest, new, -, -, -, size, short⟩ := a
  obtain ⟨t, ex, d, hK, st, fresh⟩ := hP Γ C s s' id i K B m h.tidy go
  have h' := h.grow hY t ex d
  have free {b u} (l : m.listed.1[b]? = some u) : g.board.bound (id, i, b, u) = none :=
    by_contra fun c => (fresh u (.inl (List.mem_of_getElem? l))).1 (h.seen _ _ (Option.ne_none_iff_exists'.1 c).choose_spec).1
  have free' : g.board.keyed (id, i, m.listed.2) = none := by_contra fun c => (fresh _ (.inr rfl)).1 (h.seenKey _ _ (Option.ne_none_iff_exists'.1 c).choose_spec).1
  have stay {id' i' x} (k : g.faked (id', i') = some x) {v} : update g.faked (id, i) v (id', i') = some x :=
    (update_of_ne (fun c : (id', i') = (id, i) => new (c ▸ (h.pools _ _ _ k).made)) ..).trans k
  refine ⟨t, h.agrees, fun id' i' x k => ?_, fun b x k => ⟨(h'.done b x k).1, .inr (h'.done b x k).2⟩, fun r y k => ?_, fun r y k => ?_, fun r v k => ?_,
    fun id' l x k => ⟨(h.accepted id' l x k).1, ?_⟩⟩
  · by_cases same : (id', i') = (id, i)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      obtain rfl : (m, _, _) = x := by simpa using k
      refine ⟨honest, .inl rfl, hK ▸ update_self .., ⟨short, rfl, fun j l w => ?_⟩, st, fun b u l => (if_pos ⟨rfl, rfl, l⟩).trans (by rw [free l]; rfl),
        (update_self ..).trans (by rw [free']; rfl), fun b u c P _ w => absurd (h'.done _ _ w).2 new, fun c P w => absurd (h'.done _ _ w).2 new⟩
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 w; rfl
    · exact (h'.pools id' i' x ((update_of_ne same ..).symm.trans k)).grow (Set.subset_insert ..) (fun _ _ => size_keeps size) (.refl _) (fun _ _ => or_keeps)
        (fun _ _ => update_or_keeps) (fun _ => fun w => w) subset_rfl (fun _ _ _ _ _ => .inl) fun _ _ => .inl
  · by_cases lies : Lies id i m.listed.1 r
    · obtain ⟨_, _, _, u⟩ := r
      obtain ⟨rfl, rfl, l⟩ := lies
      exact ⟨(fresh u (.inl (List.mem_of_getElem? l))).2, .inl ⟨_, update_self .., l⟩⟩
    · exact (h'.seen r y ((if_neg lies).symm.trans k)).imp_right (Or.imp_left fun ⟨x, u, w⟩ => ⟨x, stay u, w⟩)
  · by_cases same : r = (id, i, m.listed.2)
    · subst same; exact ⟨(fresh _ (.inr rfl)).2, .inl ⟨_, update_self .., rfl⟩⟩
    · exact (h'.seenKey r y ((update_of_ne same ..).symm.trans k)).imp_right (Or.imp_left fun ⟨x, u, w⟩ => ⟨x, stay u, w⟩)
  · obtain ⟨a, K', b, c⟩ := h'.found r v k
    obtain ⟨y, w⟩ := Option.ne_none_iff_exists'.1 a
    exact ⟨fun z => (nomatch (or_keeps w).symm.trans z), K', size_keeps size b, c⟩
  · obtain ⟨y, w⟩ := Option.ne_none_iff_exists'.1 (h.accepted id' l x k).2
    exact fun z => nomatch (update_or_keeps w).symm.trans z

theorem look_step (hS : Steps) (hL : Looks) (t : Tidy C s) {id l K x e} (go : Goes s (lowLook id l K x) e s') : Tidy C s' ∧ Extends C s s' ∧ s'.done = s.done ∧
    (∀ b u, x.nodes[b]? = some u → u ∈ s'.known ∧ e.1 b = pulled s' (id, l, b, u) K) ∧ x.key ∈ s'.known ∧ e.2 = pulledKey s' (id, l, x.key) := by
  replace go := goes_bind.1 go; obtain ⟨_, s₁, g₁, go⟩ := go
  obtain ⟨⟨t₁, d₁⟩, e₁, marked⟩ := goes_loop (C := C) (Inv := fun u => Tidy C u ∧ u.done = s.done) (P := fun b _ u => x.nodes[b] ∈ u.known)
    (fun b u a u' ⟨tu, du⟩ gu => by
      obtain ⟨a₁, a₂⟩ := tu.step hS gu trivial
      obtain ⟨rfl, -⟩ := goes_mark.1 gu
      exact ⟨⟨a₁, du⟩, a₂, mem_insert_self _ _⟩) (fun _ _ _ _ a e => e.known a) ⟨t, rfl⟩ g₁
  replace go := goes_bind.1 go; obtain ⟨_, s₂, g₂, go⟩ := go
  obtain ⟨t₂, e₂⟩ := t₁.step hS g₂ trivial
  obtain ⟨rfl, a, b⟩ := hL Γ C s₂ s' id l K x e t₂ go
  obtain ⟨rfl, -⟩ := goes_mark.1 g₂
  refine ⟨t₂, e₁.trans e₂, d₁, fun b u k => ⟨?_, a b u k⟩, mem_insert_self _ _, b⟩
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 k
  exact e₂.known (marked ⟨b, lt⟩)
theorem Holds.accept (hY : Stays) (hS : Steps) (hL : Looks) (h : Holds C n g s) {id l K x} (a : n.Allows C cap (.accept id l K x))
    {y} (go : Goes s (runLow C n (.accept id l K x) g) y s') : Holds C (n.after (.accept id l K x)) y.2 s' := by
  replace go := goes_map.1 go; obtain ⟨e, go, rfl⟩ := go
  obtain ⟨t, ex, d, pull, shown, pull'⟩ := look_step hS hL h.tidy go
  have h' := h.grow hY t ex d
  have size := a.2.2.2
  refine ⟨t, h.agrees, fun id' i x k => (h'.pools id' i x k).grow subset_rfl (fun _ _ => size_keeps size) (.refl _) (fun _ _ => or_keeps)
    (fun _ _ => update_or_keeps) (fun _ => fun w => w) subset_rfl (fun _ _ _ _ _ => .inl) fun _ _ => .inl, h'.done, fun r y k => ?_, fun r y k => ?_, fun r v k => ?_,
    fun id' l' x' k => ?_⟩
  · rcases u : g.board.bound r with _ | y'
    · have lies : Lies id l x.nodes r := by_contra fun c => nomatch u.symm.trans ((if_neg c).symm.trans k)
      have free : g.found r = none := by_contra fun c => (h.found r _ (Option.ne_none_iff_exists'.1 c).choose_spec).1 u
      refine ⟨(pull _ _ lies.2.2).1, .inr ⟨e.1 r.2.2.1, (if_pos lies).trans (by rw [free]; rfl), ?_⟩⟩
      have := (if_pos lies).symm.trans k
      rw [u] at this; exact (Option.some.inj this).symm
    · obtain rfl : y' = y := Option.some.inj ((or_keeps u).symm.trans k)
      exact (h'.seen r _ u).imp_right (Or.imp_right fun ⟨v, a, b⟩ => ⟨v, or_keeps a, b⟩)
  · rcases u : g.board.keyed r with _ | y'
    · have same : r = (id, l, x.key) := by_contra fun c => nomatch u.symm.trans ((update_of_ne c ..).symm.trans k)
      subst same
      refine ⟨shown, .inr ⟨e.2, ?_, fun _ => pull'⟩⟩
      have := (update_self ..).symm.trans k
      rw [u] at this; exact (Option.some.inj this).symm
    · obtain rfl : y' = y := Option.some.inj ((update_or_keeps u).symm.trans k)
      exact h'.seenKey r _ u
  · rcases u : g.found r with _ | v'
    · have lies : Lies id l x.nodes r := by_contra fun c => nomatch u.symm.trans ((if_neg c).symm.trans k)
      obtain ⟨_, _, b, w⟩ := r
      obtain ⟨rfl, rfl, lies⟩ := lies
      have := (if_pos ⟨rfl, rfl, lies⟩).symm.trans k
      rw [u] at this
      refine ⟨fun z => ?_, K, update_self .., fun _ => (Option.some.inj this).symm.trans (pull b w lies).2⟩
      have := (if_pos ⟨rfl, rfl, lies⟩).symm.trans z
      simp at this
    · obtain rfl : v' = v := Option.some.inj ((or_keeps u).symm.trans k)
      obtain ⟨a, K', b, c⟩ := h'.found r _ u
      obtain ⟨y, w⟩ := Option.ne_none_iff_exists'.1 a
      exact ⟨fun z => (nomatch (or_keeps w).symm.trans z), K', size_keeps size b, c⟩
  · rcases k with k | k
    · cases k
      refine ⟨fun b u w z => ?_, fun z => ?_⟩
      · have := (if_pos ⟨rfl, rfl, w⟩).symm.trans z
        simp at this
      · have := (update_self ..).symm.trans z
        simp at this
    · obtain ⟨p, q⟩ := h.accepted id' l' x' k
      obtain ⟨y, w⟩ := Option.ne_none_iff_exists'.1 q
      refine ⟨fun b u o => ?_, fun z => nomatch (update_or_keeps w).symm.trans z⟩
      obtain ⟨v, w⟩ := Option.ne_none_iff_exists'.1 (p b u o)
      exact fun z => nomatch (or_keeps w).symm.trans z

theorem Holds.prove (hY : Stays) (hO : Opens) (hF : Lifts) (row : Γ.OnLines) (h : Holds C n g s) {id i c r}
    (a : n.Allows C cap (.prove id i c r)) {y} (go : Goes s (runLow C n (.prove id i c r) g) y s') : Holds C (n.after (.prove id i c r)) y.2 s' := by
  obtain ⟨made, new, tame, small⟩ := a
  have still {P : Prop} (no : ¬ P) : Holds C (n.after (.prove id i c r)) { g with differs := g.differs ∨ P } s :=
    h.move hY h.tidy (.refl _) rfl rfl rfl rfl (fun _ => fun w => w) subset_rfl (fun u => u.elim h.agrees no) rfl rfl rfl (Set.subset_insert ..) fun _ _ => .inl
  simp only [runLow] at go
  rcases k : g.faked (id, i) with _ | ⟨m, κ, y⟩
  · rw [k] at go
    obtain ⟨rfl, rfl, -⟩ := goes_pure.1 go
    exact h.move hY h.tidy (.refl _) rfl rfl rfl rfl (fun _ => fun w => w) subset_rfl h.agrees rfl rfl rfl (Set.subset_insert ..) fun _ _ => .inl
  have kept := h.pools id i _ k
  rw [kept.size, Option.getD_some] at new
  simp only [k, Option.elim_some] at go
  rcases e : able m y c r with _ | ⟨x, w⟩
  · rw [e] at go
    obtain ⟨rfl, rfl, -⟩ := goes_pure.1 go
    refine still fun ⟨x, y', bound, proves⟩ => ?_
    rcases (h.seen _ _ bound).2 with ⟨_, u, l⟩ | ⟨v, -, u⟩
    · obtain rfl := Option.some.inj (k.symm.trans u)
      obtain rfl : y = y' := by simpa using (kept.bound _ _ l).symm.trans bound
      obtain ⟨w, hw⟩ := (hF Γ c y (row.2 _) tame small).2 x r _ proves (kept.short.2.2 _ x proves.1) kept.short.1 kept.short.2.1
      rw [able, if_pos (show c.n / m.K < m.listed.1.length from (List.getElem?_eq_some_iff.1 l).1)] at e
      exact anyOf_none.1 e (x, w) ⟨proves, hw⟩
    · cases v <;> simp at u
  have lt : c.n / m.K < m.listed.1.length := by_contra fun o => by rw [able, if_neg o] at e; cases e
  have l : m.listed.1[c.n / m.K]? = some (m.listed.1.getD (c.n / m.K) 0) := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt]; rfl
  have bound := kept.bound _ _ l
  rw [e, Option.elim_some] at go
  replace go := goes_draw.1 go; obtain ⟨_ | τ, -, go⟩ := go
  · obtain ⟨rfl, rfl, -⟩ := goes_pure.1 go
    exact still fun u => u bound
  replace go := goes_map.1 go; obtain ⟨o, go, rfl⟩ := go
  obtain ⟨t, ex, d⟩ := (hO Γ C s s' id i h.tidy kept.honest).1 m c.shown τ o (by_contra fun u => new (h.done _ _ (Option.ne_none_iff_exists'.1 u).choose_spec).1) go
  refine h.move hY t ex rfl rfl rfl rfl (fun _ => noting_keeps _ _ _) subset_rfl (fun u => u.elim h.agrees fun u => u bound) rfl rfl rfl (Set.subset_insert ..)
    fun b x u => (d b x u).imp_right ?_
  rintro ⟨rfl, v⟩
  refine ⟨.inl (by rw [kept.size]; rfl), _, k, fun u c' _ w l' => ?_, fun _ w => (nomatch w)⟩
  obtain rfl : c.shown = c' := Sum.inl.inj (v.symm.trans w)
  obtain rfl := Option.some.inj (l.symm.trans l')
  show (noting g.board (nodeOf m id i c.n) c r).proved (nodeOf m id i c.n, c.shown) ≠ none
  simp [noting]
theorem Holds.proveKey (hY : Stays) (hO : Opens) (h : Holds C n g s) {id i c} (a : n.Allows C cap (.proveKey id i c)) {y}
    (go : Goes s (runLow C n (.proveKey id i c) g) y s') : Holds C (n.after (.proveKey id i c)) y.2 s' := by
  simp only [runLow] at go
  rcases k : g.faked (id, i) with _ | ⟨m, κ, y⟩
  · rw [k] at go
    obtain ⟨rfl, rfl, -⟩ := goes_pure.1 go
    exact h.move hY h.tidy (.refl _) rfl rfl rfl rfl (fun _ => fun w => w) subset_rfl h.agrees rfl rfl rfl (Set.subset_insert ..) fun _ _ => .inl
  have kept := h.pools id i _ k
  simp only [k, Option.elim_some] at go
  replace go := goes_map.1 go; obtain ⟨o, go, rfl⟩ := go
  have same : TakesKey C g.board (some i) (id, i, m.listed.2) c ↔ c.Holds κ := by
    simp only [TakesKey, kept.keyed, Option.some.injEq, Prod.mk.injEq, true_and, exists_eq_left', reduceCtorEq, false_and, or_false]
  obtain ⟨b₁, b₂, b₃, b₄⟩ := ties_bound (C := C) g.board (some i) (id, i, m.listed.2) c
  split at go
  · replace go := goes_map.1 go; obtain ⟨π, go, -⟩ := go
    obtain ⟨t, ex, d⟩ := (hO Γ C s s' id i h.tidy kept.honest).2 m.key c π (by_contra fun u => a.2 (h.done _ _ (Option.ne_none_iff_exists'.1 u).choose_spec).1) go
    refine h.move hY t ex rfl rfl b₁ b₂ (fun _ w => b₃ ▸ w) b₄ (fun u => u.elim h.agrees fun u => u same) rfl rfl rfl (Set.subset_insert ..) fun b x u => (d b x u).imp_right ?_
    rintro ⟨rfl, v⟩
    refine ⟨.inl rfl, _, k, fun _ _ w => (nomatch w), fun c' _ w => ?_⟩
    obtain rfl : c = c' := Sum.inr.inj (v.symm.trans w)
    exact ties_takes (same.2 ‹_›)
  · obtain ⟨-, rfl, -⟩ := goes_pure.1 go
    exact h.move hY h.tidy (.refl _) rfl rfl b₁ b₂ (fun _ w => b₃ ▸ w) b₄ (fun u => u.elim h.agrees fun u => u same) rfl rfl rfl (Set.subset_insert ..) fun _ _ => .inl

theorem Holds.verify (hY : Stays) (hR : Reads) (hS : Sound) (hO : Owns) (row : Γ.OnLines) (h : Holds C n g s) {r c o}
    (a : n.Allows C cap (.verify r c o)) {y} (go : Goes s (runLow C n (.verify r c o) g) y s') : Holds C (n.after (.verify r c o)) y.2 s' := by
  replace go := goes_map.1 go; obtain ⟨ok, go, rfl⟩ := go
  obtain ⟨t, ex, d, run, -⟩ := hR Γ C _ _ s s' ok h.tidy go
  have h' := h.grow hY t ex d
  split
  swap; · exact h'
  rename_i good
  obtain ⟨⟨x, acc, l⟩, tame⟩ := a
  obtain ⟨e, found⟩ := Option.ne_none_iff_exists'.1 ((h'.accepted _ _ x acc).1 _ _ l)
  obtain ⟨bound, K, size, pull⟩ := h'.found r e found
  obtain ⟨y, bound⟩ := Option.ne_none_iff_exists'.1 bound
  rw [size] at run
  obtain ⟨b₁, b₂, b₃⟩ := notes_bound (C := C) g.board r c (radiusFor (g.found r).join c)
  refine h'.move hY t (.refl _) rfl rfl b₁ b₂ (fun _ => notes_keeps _ _ _) b₃.ge (fun u => u.elim h.agrees ?_) rfl rfl rfl subset_rfl fun _ _ => .inl
  rcases (h'.seen r y bound).2 with ⟨m, made, l⟩ | ⟨e', found', rfl⟩
  · obtain ⟨P, u⟩ := (hO Γ C s' _ _ m.1 ok t (h'.pools _ _ m made).stands good).1 _ _ _ c.shown o l run
    exact notes_keeps _ _ _ ((h'.pools _ _ m made).proved _ _ _ P l u)
  · obtain rfl : e = e' := Option.some.inj (found.symm.trans found')
    refine notes_takes ?_
    by_cases bad : r.2.1 ∈ C
    · obtain ⟨v, u, x, radius, w⟩ := (hS Γ C s' ok row t good).1 r K c o bad tame run
      obtain rfl : e = some v := (pull bad).trans u
      have ex : ∃ radius, ∃ y' ∈ some v, ∃ x, y'.Proves x c radius := ⟨radius, v, rfl, x, w⟩
      rw [show g.found r = _ from found, Option.join_some, radiusFor, anyOf, dif_pos ex]
      obtain ⟨_, ⟨⟩, x, w⟩ := ex.choose_spec
      exact .inl ⟨x, _, bound, w⟩
    · exact .inr ⟨bad, fun i y u => by cases e <;> simp [bound] at u⟩
theorem Holds.verifyKey (hY : Stays) (hR : Reads) (hS : Sound) (hO : Owns) (row : Γ.OnLines) (h : Holds C n g s) {r c π}
    (a : n.Allows C cap (.verifyKey r c π)) {y} (go : Goes s (runLow C n (.verifyKey r c π) g) y s') : Holds C (n.after (.verifyKey r c π)) y.2 s' := by
  replace go := goes_map.1 go; obtain ⟨ok, go, rfl⟩ := go
  obtain ⟨t, ex, d, run, -⟩ := hR Γ C _ _ s s' ok h.tidy go
  have h' := h.grow hY t ex d
  split
  swap; · exact h'
  rename_i good
  obtain ⟨id, l, u⟩ := r
  obtain ⟨x, acc, rfl : x.key = u⟩ := a
  obtain ⟨y, keyed⟩ := Option.ne_none_iff_exists'.1 (h'.accepted _ _ x acc).2
  obtain ⟨b₁, b₂, b₃, b₄⟩ := ties_bound (C := C) g.board none (id, l, x.key) c
  refine h'.move hY t (.refl _) rfl rfl b₁ b₂ (fun _ w => b₃ ▸ w) b₄ (fun u => u.elim h.agrees fun u => u ?_) rfl rfl rfl subset_rfl fun _ _ => .inl
  rcases (h'.seenKey _ y keyed).2 with ⟨m, made, same⟩ | ⟨e, rfl, pull⟩
  · replace same : m.1.listed.2 = x.key := same
    rw [← same] at run ⊢
    obtain ⟨P, u⟩ := (hO Γ C s' _ _ m.1 ok t (h'.pools _ _ m made).stands good).2 c π run
    exact (ties_bound ..).2.2.2 ((h'.pools _ _ m made).tied c P u)
  · refine ties_takes ?_
    by_cases bad : l ∈ C
    · obtain ⟨v, u, w⟩ := (hS Γ C s' ok row t good).2 (id, l, x.key) c π bad run
      obtain rfl : e = some v := (pull bad).trans u
      exact .inl ⟨v, keyed, w⟩
    · exact .inr ⟨rfl, bad, fun i y u => by cases e <;> simp [keyed] at u⟩

theorem Holds.start : Holds C ({} : Noted Γ) {} {} := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, id, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Lab.full]

theorem steady_of (hF : Lifts) (hS : Steps) (hR : Reads) (hY : Stays) (hL : Looks) (hU : Sound) (hO : Owns) (hP : Pools) (hQ : Opens) : Steady := by
  intro Γ C cap D sized
  have all : ∀ (D : Prog (Ora₃ Γ ⊕ Use Γ) (Uses Γ) Prop) n g s, Holds C n g s → ∀ r s',
      Goes s (D.serve (serving C cap readLow (runLow C)) (n, g)) r s' → Holds C r.2.1 r.2.2 s' := by
    intro D
    induction D using Prog.induction_do with
    | hp a => intro n g s h r s' go; obtain ⟨rfl, rfl, -⟩ := goes_pure.1 go; exact h
    | hs β l k ih =>
      intro n g s h r s' go
      rw [serve_seq, serve_sample, bind_map_left] at go
      obtain ⟨a, -, go⟩ := goes_draw.1 go
      exact ih a n g _ h r s' go
    | hc x k ih =>
      intro n g s h r s' go
      rw [serve_seq, serve_call] at go
      obtain ⟨a, t, u, go⟩ := goes_bind.1 go
      refine ih a.1 a.2.1 a.2.2 t ?_ r s' go
      rcases x with z | x
      · replace u := goes_map.1 u; obtain ⟨y, u, rfl⟩ := u
        replace u := goes_map.1 u; obtain ⟨v, u, rfl⟩ := u
        obtain ⟨a₁, a₂, a₃, -⟩ := read_step hR h.tidy u
        exact h.grow hY a₁ a₂ a₃
      · simp only [serving] at u
        split at u
        · rename_i ok
          replace u := goes_map.1 u; obtain ⟨y, u, rfl⟩ := u
          cases x with
          | commit => exact h.commit hY hP ok u
          | accept => exact h.accept hY hS hL ok u
          | prove => exact h.prove hY hQ hF sized ok u
          | verify => exact h.verify hY hR hU hO sized ok u
          | proveKey => exact h.proveKey hY hQ ok u
          | verifyKey => exact h.verifyKey hY hR hU hO sized ok u
        · obtain ⟨rfl, rfl, -⟩ := goes_pure.1 u; exact h
  intro r hr good
  exact (all D _ _ _ Holds.start r.1 r.2 ⟨hr, good⟩).agrees

end Glaze.Game.Joined.Argument
