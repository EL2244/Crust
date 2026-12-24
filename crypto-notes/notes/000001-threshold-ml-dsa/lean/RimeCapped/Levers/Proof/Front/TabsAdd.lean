import RimeCapped.Levers.Proof.Front.TabsBase
/-! # The relation under new records and new cells -/
noncomputable section
namespace RimeCapped.Levers.Mid
open Classical Finset Function Common Levers.Row
open scoped ENNReal
variable {ρ : Row} {D : Draws ρ} {i : Fin ρ.T} {a : Rho × Mat} {b b' k h : ℕ} {t : St ρ} {ω ω' : Hidden ρ} {T T' S : Table D} {g : Dig}
  {u : Rec ρ} {σ : Secret ρ} {z : Spot ρ}

namespace Tabs
theorem mono (h : Tabs i a b t ω T T') (hb : b ≤ b') : Tabs i a b' t ω T T' := { h with size := h.size.trans (Nat.cast_le.2 hb) }
/-- The relation does not read the books or the flagged inputs. -/
theorem books (h : Tabs i a b t ω T T') (bk : Books ρ) (fl : List Bytes) : Tabs i a b { t with books := bk, flagged := fl } ω T T' :=
  { h with shape := ⟨h.shape.nodup, h.shape.lt, h.shape.gid⟩ }
theorem approve (h : Tabs i a b t ω T T') {v msg mu} (hv : t.key = some v) (hd : Digests T (.of a v) msg mu) :
    Tabs i a b { t with approved := msg :: t.approved, aimed := mu :: t.aimed } ω T T' :=
  { h with
    aimed := fun m hm => (List.mem_cons.1 hm).elim (fun e => ⟨msg, List.mem_cons_self, v, hv, e ▸ hd⟩) fun c =>
      let ⟨y, p, q⟩ := h.aimed m c; ⟨y, List.mem_cons_of_mem _ p, q⟩
    shape := ⟨h.shape.nodup, h.shape.lt, h.shape.gid⟩ }
theorem agree (h : Tabs i a b t ω T T') (e : Agree t ω ω') : Tabs i a b t ω' T T' ∧ t.real ω = t.real ω' := by
  refine ⟨{ h with
    same := fun z c => h.same z (mt e.keyed.1 c)
    blank := fun z c => h.blank z (e.keyed.2 c)
    apart := fun k hk k' hk' z c c' => h.apart k hk k' hk' z ((e k hk).hides.2 c) ((e k' hk').hides.2 c')
    holds := fun g hg k hk => (e k hk).holds (h.holds g hg k hk)
    unread := fun k hk z c => h.unread k hk z ((e k hk).unread.2 c) }, ?_⟩
  simp only [St.real, State.mk.injEq, true_and, and_true]
  exact List.map_congr_left fun k hk => (e k (h.shape.lt k hk)).fill
/-- The form of put whose facts are asked only where they are read. -/
theorem put' (h : Tabs i a b t ω T T') (e : u.shown = (t.log k).shown) (e' : u.shown' = (t.log k).shown')
    (h1 : ∀ g, t.gid = some g → Holds i a g (ω k) T u ∧ Guard g T u)
    (h3 : ∀ tk n j, Unread i (ω k) u (cell (.draw tk n j)) → T (cell (.draw tk n j)) = none) : Tabs i a b (t.put k u) ω T T' where
  same z c := h.same z (mt (keyed_put e e').2 c)
  blank z c := h.blank z ((keyed_put e e').1 c)
  apart k₁ h₁ k₂ h₂ z c c' := h.apart k₁ h₁ k₂ h₂ z ((hides_put e e').1 c) ((hides_put e e').1 c')
  size := h.size
  clean := h.clean
  holds g hg k' hk := by
    by_cases c : k' = k
    · subst c; rw [put_log_self]; exact (h1 g hg).1
    · rw [put_log_ne c]; exact h.holds g hg k' hk
  guard g hg k' hk := by
    by_cases c : k' = k
    · subst c; rw [put_log_self]; exact (h1 g hg).2
    · rw [put_log_ne c]; exact h.guard g hg k' hk
  unread k' hk z hz := by
    by_cases c : k' = k
    · subst c; rw [put_log_self] at hz
      rcases z with y | c | d
      · exact hz.elim
      · cases c with
        | draw => exact h3 _ _ _ hz
        | order => exact h.unread k' hk _ ⟨hz.1, e ▸ hz.2⟩
        | rank => exact h.unread k' hk _ ⟨hz.1, e' ▸ hz.2⟩
        | _ => exact hz.elim
      · exact hz.elim
    · rw [put_log_ne c] at hz; exact h.unread k' hk z hz
  aimed := h.aimed
  shape := ⟨h.shape.nodup, h.shape.lt, h.shape.gid⟩
/-- A record gives way to one that hides the same cells. -/
theorem put (h : Tabs i a b t ω T T') (hg : t.gid = some g) (e : u.shown = (t.log k).shown) (e' : u.shown' = (t.log k).shown')
    (h1 : Holds i a g (ω k) T u) (h2 : Guard g T u) (h3 : ∀ tk n j, Unread i (ω k) u (cell (.draw tk n j)) → T (cell (.draw tk n j)) = none) :
    Tabs i a b (t.put k u) ω T T' := h.put' e e' (fun _ c => by cases hg.symm.trans c; exact ⟨h1, h2⟩) h3
theorem drop (h : Tabs i a b t ω T T') (k : ℕ) : Tabs i a b (t.put k (t.log k).drop) ω T T' :=
  h.put' rfl rfl (fun _ _ => ⟨trivial, trivial⟩) fun _ _ _ c => c.2.elim
theorem lose (h : Tabs i a b t ω T T') (k : ℕ) : Tabs i a b (t.lose k) ω T T' := (h.drop k).books _ t.flagged
/-- A new value in the game's table, beside any table that meets the first two clauses. -/
theorem add (h : Tabs i a b t ω T T') (hT : T z = none) (hu : ∀ k < t.count, ¬ Unread i (ω k) (t.log k) z) {v : Val D z}
    (hv : ¬ Hits t T z v) (h1 : ∀ y, ¬ Keyed i t ω y → update T z (some v) y = S y) (h2 : ∀ y, Keyed i t ω y → S y = none) :
    Tabs i a (b + 1) t ω (update T z (some v)) S where
  same := h1
  blank := h2
  apart := h.apart
  size := (Tab.size_update_le T z v).trans (by rw [Nat.cast_add_one]; gcongr; exact h.size)
  clean := h.clean.update fun m z' v' c e c' => hv ⟨m, c, .inl ⟨z', v', e, c'⟩⟩
  holds g hg k hk := (h.holds g hg k hk).grows (.update hT v)
  guard g hg k hk := (h.guard g hg k hk).update fun m c c' => hv ⟨m, c, .inr ⟨k, hk, c'⟩⟩
  unread k hk y c := by rw [update_of_ne fun e : y = z => hu k hk (e ▸ c)]; exact h.unread k hk y c
  aimed mu hm := let ⟨y, p, w, q, r⟩ := h.aimed mu hm; ⟨y, p, w, q, r.grows (.update hT v)⟩
  shape := h.shape
/-- A new value at a cell that no secret names, in both tables. -/
theorem add_open (h : Tabs i a b t ω T T') (hz : ¬ Keyed i t ω z) (hT : T z = none) {v : Val D z} (hv : ¬ Hits t T z v) :
    Tabs i a (b + 1) t ω (update T z (some v)) (update T' z (some v)) := by
  refine h.add hT (fun k hk c => hz (.inr ⟨k, hk, c.hides⟩)) hv (fun y c => ?_) fun y c => ?_
  · by_cases e : y = z
    · subst e; rw [update_self, update_self]
    · rw [update_of_ne e, update_of_ne e, h.same y c]
  · rw [update_of_ne fun e : y = z => hz (e ▸ c)]; exact h.blank y c
/-- A new value at a hidden cell, in the game's table alone. -/
theorem add_hidden (h : Tabs i a b t ω T T') (hz : Keyed i t ω z) (hT : T z = none) (hu : ∀ k < t.count, ¬ Unread i (ω k) (t.log k) z)
    {v : Val D z} (hv : ¬ Hits t T z v) : Tabs i a (b + 1) t ω (update T z (some v)) T' :=
  h.add hT hu hv (fun y c => by rw [update_of_ne fun e : y = z => c (e ▸ hz)]; exact h.same y c) h.blank
theorem puts_hidden {n : ℕ} (h : Tabs i a b t ω T T') {c : Fin n → Spot ρ} (hc : Injective c) (hz : ∀ j, Keyed i t ω (c j))
    (hT : ∀ j, T (c j) = none) (hu : ∀ j, ∀ k < t.count, ¬ Unread i (ω k) (t.log k) (c j)) (v : ∀ j, Val D (c j))
    (hv : ∀ j, mark (c j) (v j) = none) : Tabs i a (b + n) t ω (puts n c v T) T' := by
  induction n generalizing b T with
  | zero => exact h
  | succ n ih =>
    rw [show b + (n + 1) = b + 1 + n by ring]
    exact ih (h.add_hidden (hz 0) (hT 0) (hu 0) fun ⟨_, e, _⟩ => by rw [hv] at e; cases e) (c := fun j => c j.succ)
      (fun _ _ e => Fin.succ_injective _ (hc e)) (fun j => hz j.succ)
      (fun j => by rw [update_of_ne fun e => Fin.succ_ne_zero j (hc e)]; exact hT _) (fun j => hu j.succ) _ fun j => hv j.succ
theorem puts_open {n : ℕ} (h : Tabs i a b t ω T T') {c : Fin n → Spot ρ} (hc : Injective c) (hz : ∀ j, ¬ Keyed i t ω (c j))
    (hT : ∀ j, T (c j) = none) (v : ∀ j, Val D (c j)) (hv : ∀ j, mark (c j) (v j) = none) :
    Tabs i a (b + n) t ω (puts n c v T) (puts n c v T') := by
  induction n generalizing b T T' with
  | zero => exact h
  | succ n ih =>
    rw [show b + (n + 1) = b + 1 + n by ring]
    exact ih (h.add_open (hz 0) (hT 0) fun ⟨_, e, _⟩ => by rw [hv] at e; cases e) (c := fun j => c j.succ)
      (fun _ _ e => Fin.succ_injective _ (hc e)) (fun j => hz j.succ)
      (fun j => by rw [update_of_ne fun e => Fin.succ_ne_zero j (hc e)]; exact hT _) _ fun j => hv j.succ
/-- The draws of one use, under the token of a record that is gone. -/
theorem add_draws (h : Tabs i a b t ω T T') (hk : k < t.count) {s s'} (hu : t.log k = .gone s s') (n : Fin 3)
    (hT : ∀ j, T (cell (.draw (ω k).tk n j)) = none) (w : Fin ρ.K → D.Coins) :
    Tabs i a (b + ρ.K) t ω (puts ρ.K (fun j => cell (.draw (ω k).tk n j)) w T) T' := by
  refine h.puts_hidden (c := fun j => cell (.draw (ω k).tk n j)) (fun j j' e => by cases e; rfl) (fun j => .inr ⟨k, hk, rfl⟩) hT (fun j k' hk' c => ?_) w fun _ => rfl
  cases h.apart k' hk' k hk _ c.hides rfl
  rw [hu] at c; exact c.2
/-- The keys of the order, in both tables. -/
theorem add_orders (h : Tabs i a b t ω T T') (vw : Dig) (sds : Fin ρ.T → Seed) (hz : ∀ j, ¬ Keyed i t ω (cell (.order vw sds j)))
    (hT : ∀ j, T (cell (.order vw sds j)) = none) (w : Fin ρ.K → ρ.Keys) :
    Tabs i a (b + ρ.K) t ω (puts ρ.K (fun j => cell (.order vw sds j)) w T) (puts ρ.K (fun j => cell (.order vw sds j)) w T') :=
  h.puts_open (c := fun j => cell (.order vw sds j)) (fun j j' e => by cases e; rfl) hz hT w fun _ => rfl
/-- The ranks, in both tables. -/
theorem add_ranks (h : Tabs i a b t ω T T') (vw : Dig) (sds : Fin ρ.T → Seed) (hz : ∀ j, ¬ Keyed i t ω (cell (.rank vw sds j)))
    (hT : ∀ j, T (cell (.rank vw sds j)) = none) (w : Fin ρ.K → Fin ρ.k) :
    Tabs i a (b + ρ.K) t ω (puts ρ.K (fun j => cell (.rank vw sds j)) w T) (puts ρ.K (fun j => cell (.rank vw sds j)) w T') :=
  h.puts_open (c := fun j => cell (.rank vw sds j)) (fun j j' e => by cases e; rfl) hz hT w fun _ => rfl
end Tabs
end RimeCapped.Levers.Mid
