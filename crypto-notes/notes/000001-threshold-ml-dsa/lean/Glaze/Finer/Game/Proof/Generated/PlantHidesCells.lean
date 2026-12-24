import Glaze.Finer.Game.Proof.Generated.PlantHidesTie
-- A copy of `Glaze.Game.Proof.Generated.PlantHidesCells` for cells of 11 bits and more signers.
/-! # Hidden seeds and keys: the cells that a commitment reads -/
noncomputable section
namespace Glaze.Game.Generated.Plant.Hiding
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {R : ℕ} {α β : Type} {C : Finset (Party Γ.ρ)} {R₀ : ℕ} {i : Party Γ.ρ} {v : Entries Γ.ρ}

/-! ## Code of a party at the two levels -/
variable (C R₀ R i v) in
/-- The code `p` at level 2 holds the seeds, and it wins no more than `p'` at level 3, at the cost `k`. The property `J` stays. -/
def Sim (J : Core Γ.ρ → Prop) (k : ℕ) (p : Seeds Γ.ρ → Calls₅ Γ α) (p' : Calls₅ Γ α) : Prop :=
  ∀ (σ : Type) (H : Writing.Host Γ σ) q F F', Ahead (R := R) C R₀ (fun _ => J) q F F' → ∀ u h ν, J (core u) → Good C R₀ (core u) →
  Flat ν (act C (core u)) →
  mean ν (fun ω => best C ω u fun m => mean (lawWith H ((p (front ω)).serve (low C 2 i v) m) h) (F (front ω))) ≤
    mean (lawWith H (p'.serve (low C 3 i v) u) h) F' + left C R₀ (q + k) u
variable (C R₀) in
def With (J : Core Γ.ρ → Prop) (ω : Names Γ.ρ) (A : Set (Entries Γ.ρ × Slot Γ.ρ)) (K : Set (Slot Γ.ρ × B32)) (m u : Mach Γ R) : Prop :=
  Close C R₀ ω A K m u ∧ J (core u)
variable (C R₀ R i v) in
/-- The same for code that draws no secret. -/
def Alike (J : Core Γ.ρ → Prop) (ω : Names Γ.ρ) (A : Set (Entries Γ.ρ × Slot Γ.ρ)) (K : Set (Slot Γ.ρ × B32)) (p p' : Calls₅ Γ α) : Prop :=
  Runs (low C 2 i v) (low C 3 i v) (With (R := R) C R₀ J ω A K) p p'
namespace Sim
variable {J : Core Γ.ρ → Prop} {k k' : ℕ} {p : Seeds Γ.ρ → Calls₅ Γ α} {p' : Calls₅ Γ α}
theorem mono (h : Sim R C R₀ i v J k p p') (l : k ≤ k') : Sim R C R₀ i v J k' p p' := fun σ H q F F' a u s ν j g f =>
  (h σ H q F F' a u s ν j g f).trans (add_le_add_right (pot_mono (Nat.add_le_add_left l q) le_rfl) _)
theorem of_alike (h : ∀ ω A K, Alike R C R₀ i v J ω A K (p (front ω)) p') : Sim R C R₀ i v J 0 p p' := fun _ _ _ _ _ a u _ _ j g f =>
  step_le' (fun _ => False) _ a (P := fun s => (p s).serve (low C 2 i v))
    (fun ω m near _ => (h ω _ _ m u ⟨near.close g le_rfl, j⟩).mono fun _ _ e => ⟨⟨e.1, e.2.1⟩, e.2.2⟩) f (by simp [left])
theorem bind (h : Sim R C R₀ i v J k p p') {f : Seeds Γ.ρ → α → Calls₅ Γ β} {f'} (h' : ∀ a, Sim R C R₀ i v J k' (f · a) (f' a)) :
    Sim R C R₀ i v J (k' + k) (fun s => p s >>= f s) (p' >>= f') := fun σ H q F F' a u s ν j g fl => by
  simp only [serve_seq, mean_lawWith_seq, ← add_assoc]
  exact h σ H (q + k') (fun s r => mean (lawWith H ((f s r.1.1).serve (low C 2 i v) r.1.2) r.2) (F s)) _
    ⟨fun s _ => mean_le_one _ (a.one s), fun b u s ν j g fl => h' b σ H q F F' a u s ν j g fl⟩ u s ν j g fl
theorem pure (a : α) : Sim R C R₀ i v J 0 (fun _ => pure a) (pure a) := of_alike fun _ _ _ => .pure a
theorem each {l : ℕ} {f : Seeds Γ.ρ → Fin l → Calls₅ Γ α} {f'} (h : ∀ j, Sim R C R₀ i v J 1 (f · j) (f' j)) :
    Sim R C R₀ i v J l (fun s => each l (f s)) (each l f') := by
  induction l with
  | zero => exact pure _
  | succ l ih => exact (h 0).bind fun _ => ((ih fun j => h j.succ).bind fun _ => pure _).mono (zero_add l).le
theorem across {ι : Type} [Fintype ι] {f : Seeds Γ.ρ → ι → Calls₅ Γ α} {f'} (h : ∀ j, Sim R C R₀ i v J 1 (f · j) (f' j)) :
    Sim R C R₀ i v J (Fintype.card ι) (fun s => across (f s)) (across f') :=
  ((each (f := fun s k => f s ((Fintype.equivFin ι).symm k)) fun _ => h _).bind fun _ => pure _).mono (zero_add _).le
end Sim

/-! ## The state of a party that commits -/
variable (i v) in
structure Ctx (run : ℕ) (s : SeedList Γ.ρ) (salt : Dig) (c : Core Γ.ρ) : Prop where
  got : c.got (v, i) = some s
  owner : c.owner (v, i) = some run
  numbered : c.numbered v
  salted : Salted c v salt
variable {run : ℕ} {s : SeedList Γ.ρ} {salt : Dig} {ω : Names Γ.ρ} {A : Set (Entries Γ.ρ × Slot Γ.ρ)} {K : Set (Slot Γ.ρ × B32)} {m u : Mach Γ R}
  {c : Core Γ.ρ} {p : Side Γ.ρ} {U : PieceSet Γ.ρ} {G : Finset (Party Γ.ρ)}
theorem Ctx.ripe (h : Ctx i v run s salt c) : Ripe c v := ⟨h.numbered, salt, h.salted⟩
theorem With.read (h : With C R₀ (Ctx i v run s salt) ω A K m u) {z} (k : key C z = none) :
    Tracks (Both (With C R₀ (Ctx i v run s salt) ω A K)) (m.read z) (u.read z) :=
  ((h.1.read' k).leaves (read_leaves u z)).mono fun _ r' ⟨a, T, e, _, x⟩ => ⟨a.1, a.2, by
    obtain ⟨rho, y⟩ := h.2.salted
    rw [e]; exact ⟨h.2.got, h.2.owner, h.2.numbered, rho, x _ _ y⟩⟩
theorem of_update {ι γ : Type} {_ : DecidableEq ι} {f : ι → Option γ} {x y a} (h : update f x (some a) y = none) : f y = none := by
  rwa [update_of_ne (by rintro rfl; simp at h)] at h
theorem update_cases {ι γ : Type} {_ : DecidableEq ι} {f : ι → Option γ} {x y a b} (h : update f x (some a) y = some b) : y = x ∧ b = a ∨ f y = some b := by
  by_cases e : y = x
  · subst e; exact .inl ⟨rfl, by simpa [eq_comm] using h⟩
  · exact .inr (by rwa [update_of_ne e] at h)
theorem update_cases' {ι γ : Type} {_ : DecidableEq ι} {f : ι → Option γ} {x y a} (h : update f x (some a) y ≠ none) : y = x ∨ f y ≠ none :=
  (_root_.em (y = x)).imp_right fun e => by rwa [update_of_ne e] at h
theorem one_write {T : Tab (Ora₅.Ans (ρ := Γ.ρ))} {z a} {P : Ora₅ Γ.ρ → Prop} (h : T z = none) (h' : P z) (w) :
    update T z a w = T w ∨ T w = none ∧ P w := (_root_.em (w = z)).symm.imp (fun e => update_of_ne e ..) fun e : w = z => e ▸ ⟨h, h'⟩

/-! ## Pieces -/
theorem named_piece (t : Tie C R₀ ω A K c p) (x : Ctx i v run s salt c) (a : C ⊆ U.1) (b : i ∉ U.1) :
    Named C ω A v (.piece (ω (v, .inl U)) salt U) := ⟨_, t.act ▸ t.good.act_seed x.got a b, if_pos a⟩
theorem tie_piece {d : DecidableEq (Entries Γ.ρ × PieceSet Γ.ρ)} (t : Tie C R₀ ω A K c p) (x : Ctx i v run s salt c) (a : C ⊆ U.1) (b : i ∉ U.1) (e : c.pieces (v, U) = none) (y : Pair) :
    Tie C R₀ ω A K { c with pieces := update c.pieces (v, U) (some y) }
      { p with table := update p.table (.piece (ω (v, .inl U)) salt U) (some y) } := by
  have n := named_piece t x a b
  have g := t.good
  refine ⟨t.tabs.write v rfl (one_write (t.tabs.blank v _ n e) ⟨n, by simp [Blank]⟩) (fun w z h => ?_) fun z y' h => ?_,
    ⟨t.holds.1, t.holds.2, t.holds.3, t.holds.4⟩,
    ⟨g.tosses, g.owner, g.got, g.mail, g.opened, g.numbered, g.hidden, fun w U' h => ?_, g.noises, g.pairs⟩, t.act, t.asked⟩
  · cases z <;> first | exact h | exact of_update h
  · cases z <;> try exact .inl h
    obtain ⟨w, h, rfl, h'⟩ := h
    rcases update_cases h with ⟨o, rfl⟩ | h
    · cases o; cases x.salted.unique h'; exact .inr (by simp only [update_self])
    · exact .inl ⟨w, h, rfl, h'⟩
  · rcases update_cases' h with h | h
    · cases h; exact ⟨x.ripe, g.act_seed x.got a b⟩
    · exact g.pieces w U' h
theorem alike_piece (U) : Alike R C R₀ i v (Ctx i v run s salt) ω A K
    ((reseed C (front ω) v s U).elim (pure 0) fun x => ora₅ (.piece x salt U)) ((s U).elim (pure 0) fun x => ora₅ (.piece x salt U)) := by
  rcases e : s U with _ | x
  · simp only [reseed, e]; exact .pure _
  intro m u h
  by_cases a : C ⊆ U.1; swap
  · rw [show reseed C (front ω) v s U = some x by simp [reseed, e, a]]
    simp only [Option.elim_some, ora₅, serve_call, low, a, and_false, if_false]
    exact h.read (z := .piece x salt U) (if_neg a)
  rw [show reseed C (front ω) v s U = some (ω (v, .inl U)) by simp [reseed, e, a, front]]
  simp only [Option.elim_some, ora₅, serve_call, low, le_refl, a, and_self, if_true, show ¬ 3 ≤ 2 by norm_num, false_and, if_false]
  obtain ⟨⟨p, rfl, t⟩, x⟩ := id h
  have b : i ∉ U.1 := mt ((t.good.got v i s x.got).2.1 U).2 (by simp [e])
  unfold Mach.read cell
  rcases w : u.pieces (v, U) with _ | y
  · rw [show (lower u p).table (.piece (ω (v, .inl U)) salt U) = none from t.tabs.blank v _ (named_piece t x a b) w]
    simp only [Option.elim_none, Functor.map_map]
    refine .both _ fun y => ⟨rfl, ⟨{ p with table := update p.table (.piece (ω (v, .inl U)) salt U) (some y) }, rfl, ?_⟩,
      x.got, x.owner, x.numbered, x.salted⟩
    exact tie_piece (d := fun _ _ => propDecidable _) t x a b w y
  · rw [show (lower u p).table (.piece (ω (v, .inl U)) salt U) = some y from t.tabs.full _ _ ⟨v, w, rfl, x.salted⟩]
    exact .pure ⟨rfl, h⟩

/-! ## Pair keys -/
theorem pair_eq (l : Party Γ.ρ) : ({min i l, max i l} : Finset (Party Γ.ρ)) = {i, l} := by
  rcases le_total i l with o | o
  · rw [min_eq_left o, max_eq_right o]
  · rw [min_eq_right o, max_eq_left o, pair_comm]
variable {a b : Party Γ.ρ}
theorem named_pair (f : Fit C) (t : Tie C R₀ ω A K c p) (x : Ctx i v run s salt c) (ha : a ∉ C) (hb : b ∉ C) (hi : i ∈ ({a, b} : Finset _)) :
    Named C ω A v (.pairKey a b (among (reseed C (front ω) v s) {a, b}) salt) := t.act ▸ t.good.key_among x.got hi (f.pair a ha b hb)
theorem tie_pair {d : DecidableEq (Entries Γ.ρ × Party Γ.ρ × Party Γ.ρ)} (f : Fit C) (t : Tie C R₀ ω A K c p) (x : Ctx i v run s salt c) (ha : a ∉ C) (hb : b ∉ C) (hi : i ∈ ({a, b} : Finset _))
    (e : c.pairs (v, a, b) = none) (y : B32) : Tie C R₀ ω A K { c with pairs := update c.pairs (v, a, b) (some y) }
      { p with table := update p.table (.pairKey a b (among (reseed C (front ω) v s) {a, b}) salt) (some y) } := by
  have n := named_pair f t x ha hb hi
  have g := t.good
  refine ⟨t.tabs.write v rfl (one_write (t.tabs.blank v _ n e) ⟨n, by simp [Blank]⟩) (fun w z h => ?_) fun z y' h => ?_,
    ⟨t.holds.1, t.holds.2, t.holds.3, t.holds.4⟩,
    ⟨g.tosses, g.owner, g.got, g.mail, g.opened, g.numbered, g.hidden, g.pieces, g.noises, fun w a' b' h => ?_⟩, t.act, t.asked⟩
  · cases z <;> first | exact h | exact of_update h
  · cases z <;> try exact .inl h
    obtain ⟨w, h, h', l, hl, s', o, rfl⟩ := h
    rcases update_cases h with ⟨o', rfl⟩ | h
    · cases o'; cases x.salted.unique h'
      rw [g.among_eq x.numbered (by simpa using ⟨ha, hb⟩) hi hl x.got o]; exact .inr (by simp only [update_self])
    · exact .inl ⟨w, h, h', l, hl, s', o, rfl⟩
  · rcases update_cases' h with h | h
    · cases h; exact x.ripe
    · exact g.pairs w a' b' h
theorem alike_pair (f : Fit C) (l) : Alike R C R₀ i v (Ctx i v run s salt) ω A K
    (ora₅ (.pairKey (min i l) (max i l) (among (reseed C (front ω) v s) {i, l}) salt)) (ora₅ (.pairKey (min i l) (max i l) (among s {i, l}) salt)) := by
  have hi : i ∈ ({min i l, max i l} : Finset _) := by simp [pair_eq]
  rw [← pair_eq l]
  generalize min i l = a, max i l = b at hi ⊢
  intro m u h
  simp only [ora₅, serve_call, low, le_refl, true_and, show ¬ 3 ≤ 2 by norm_num, false_and, if_false]
  split; swap
  · next e =>
    have e : ¬ Disjoint C {a, b} := by simpa using e
    rw [among_reseed e]; exact h.read (by simp [key, pick_none e])
  next e =>
  obtain ⟨⟨p, rfl, t⟩, x⟩ := id h
  unfold Mach.read cell
  rcases w : u.pairs (v, a, b) with _ | y
  · rw [show (lower u p).table _ = none from t.tabs.blank v _ (named_pair f t x e.1 e.2 hi) w]
    simp only [Option.elim_none, Functor.map_map]
    refine .both _ fun y => ⟨rfl, ⟨{ p with table := update p.table (.pairKey a b (among (reseed C (front ω) v s) {a, b}) salt) (some y) }, rfl, ?_⟩,
      x.got, x.owner, x.numbered, x.salted⟩
    exact tie_pair (d := fun _ _ => propDecidable _) f t x e.1 e.2 hi w y
  · rw [show (lower u p).table (.pairKey a b _ salt) = some y from t.tabs.full _ _ ⟨v, w, x.salted, i, hi, s, x.got, rfl⟩]
    exact .pure ⟨rfl, h⟩

end Glaze.Game.Generated.Plant.Hiding
