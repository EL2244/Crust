import RimeCapped.Levers.Proof.Any.Front.LinkTake
import RimeCapped.Levers.Proof.Front.LinkOpen
/-! # Any T of N: the slots and draws of Open in the core -/
noncomputable section
namespace RimeCapped.Levers.Any.Middle
open Classical Finset Function Common Levers.Row
open scoped ENNReal
open Levers.Mid (idx holds_mono opened_succ)
open RimeCapped.Mid (folds folds_inv mean_each_pair)
variable {G : Sharing} {D : Draws G} {A : Mat} {key : Key G} (T : Table D) (f : Front.State D) {c : Core.State G} {i : Party G}

theorem after_slots (h1 : 0 ≤ G.ρ.η * G.ρ.V0) (h2 : 0 ≤ G.ρ.η * G.ρ.VB) (hP : 0 ≤ G.ρ.P) (hi : i ∉ G.C.1) {n : ℕ}
    (l : (c.books i).next + n ≤ G.ρ.Qa) (h : (c.books i).Holds n) (Φ : (Fin n → Unit) → World D → ℝ≥0∞) :
    after A key (each n fun _ => Front.core D (.slot i)) (world T f c) Φ =
      Φ (fun _ => ()) (world T f { c with books := update c.books i ((c.books i).opened n) }) := by
  have keep (j : Fin n) (s : Core.State G) (e : s = { c with books := update c.books i ((c.books i).opened j) }) :
      { s with books := update s.books i ((s.books i).opened 1) } = { c with books := update c.books i ((c.books i).opened (j + 1)) } := by
    subst e; simp only [update_self, update_idem, opened_succ]
  have zero : c = { c with books := update c.books i ((c.books i).opened 0) } := by simp [Books.opened]
  rw [after_each _ (fun _ => pure ()) (fun _ _ => ()) (fun _ _ s => { s with books := update s.books i ((s.books i).opened 1) })
    (fun m s => s = { c with books := update c.books i ((c.books i).opened m) }) f (fun j s e T Φ => ?_) (fun j s _ => keep j s) zero, each_pure,
    mean_run_pure, folds_inv (fun m s => s = { c with books := update c.books i ((c.books i).opened m) }) keep zero]
  have : (s.books i).MayOpen := by
    have := j.2
    subst e
    simp only [update_self]
    refine ⟨by simp only [Books.opened]; omega, holds_mono h1 h2 hP h rfl ?_⟩
    have := card_union_le (c.books i).slots (Ico (c.books i).next ((c.books i).next + j))
    simp only [Nat.card_Ico, Books.opened] at this ⊢; omega
  rw [after_core, mean_run_pure]
  simp only [world, Core.answer, this, hi, not_false_eq_true, and_self, if_true, mean_lawWith_pure]

section Record
variable {β γ : Type} (s : Core.Record G β γ) (n : Name G) (ℓ : ℕ) (x : Option (Join G)) (k : G.ρ.Low) (keys : G.ρ.Keys) (v : β) (w : γ)
theorem drawn_attempts (m : Name G) : (s.drawn n ℓ x k keys v w).attempts m = (update s.attempts n (some ⟨ℓ, none, .drawn, none, v⟩) m).map fun u =>
    if ∃ y ∈ x, m.1 ∈ y.S.honest ∧ m.2 = y.num m.1 then { u with team := some n } else u := by
  cases x <;> simp [Core.Record.drawn, Core.Record.put]
theorem drawn_teams : (s.drawn n ℓ x k keys v w).teams =
    x.elim s.teams fun y => update s.teams n (some ⟨y.S, y.num, k + y.base, y.offsets, keys, none, w⟩) := by cases x <;> rfl
theorem drawn_aimed : (s.drawn n ℓ x k keys v w).aimed = s.aimed := by cases x <;> rfl
theorem drawn_flagged : (s.drawn n ℓ x k keys v w).flagged = s.flagged := by cases x <;> rfl
end Record

/-- The records after the first m draws of a session of i, from the attempt b on. o holds the first attempts of the others, what they add and the offsets, if the session
joins. -/
structure Drawn {n : ℕ} (A : Mat) (S : Signers G) (i : Party G) (b : ℕ) (ℓ : Fin n → ℕ) (o : Option ((Party G → ℕ) × (Fin n → G.ρ.Low) × G.ρ.Offsets))
    (y : Fin n → Pair) (keys : Fin n → G.ρ.Keys) (old : Core.Record G Pair Challenge) (m : ℕ) (new : Core.Record G Pair Challenge) : Prop where
  own : ∀ j : Fin n, j.val < m → new.attempts (i, b + j) = some ⟨ℓ j, o.map fun _ => (i, b + j), .drawn, none, y j⟩
  mate : ∀ x ∈ o, ∀ l ∈ S.honest.erase i, ∀ j : Fin n, j.val < m →
    new.attempts (l, x.1 l + j) = (old.attempts (l, x.1 l + j)).map ({ · with team := some (i, b + j) })
  rest : ∀ z, (∀ j : Fin n, j.val < m → z ≠ (i, b + j)) → (∀ x ∈ o, ∀ l ∈ S.honest.erase i, ∀ j : Fin n, j.val < m → z ≠ (l, x.1 l + j)) →
    new.attempts z = old.attempts z
  team : ∀ x ∈ o, ∀ j : Fin n, j.val < m →
    new.teams (i, b + j) = some ⟨S, update (x.1 · + j) i (b + j), low (idx A (y j)) + x.2.1 j, x.2.2, keys j, none, 0⟩
  teams : ∀ z, (o.isSome → ∀ j : Fin n, z ≠ (i, b + j)) → new.teams z = old.teams z
  aimed : new.aimed = old.aimed
  flagged : new.flagged = old.flagged
variable {n : ℕ} {S : Signers G} {b : ℕ} {ℓ : Fin n → ℕ} {o : Option ((Party G → ℕ) × (Fin n → G.ρ.Low) × G.ρ.Offsets)}
/-- The join of the attempt j. -/
def joinAt (S : Signers G) (i : Party G) (b : ℕ) (o : Option ((Party G → ℕ) × (Fin n → G.ρ.Low) × G.ρ.Offsets)) (j : Fin n) : Option (Join G) :=
  o.map fun x => ⟨S, update (x.1 · + j) i (b + j), x.2.1 j, x.2.2⟩
theorem Drawn.step {y keys old new} (hi : i ∈ S.honest) (j : Fin n) (d : Drawn A S i b ℓ o y keys old j new) (v : Pair × G.ρ.Keys) :
    Drawn A S i b ℓ o (update y j v.1) (update keys j v.2) old (j + 1)
      (new.drawn (i, b + j) (ℓ j) (joinAt S i b o j) (low (idx A v.1)) v.2 v.1 0) := by
  have hit (z : Name G) : (∃ w ∈ joinAt S i b o j, z.1 ∈ w.S.honest ∧ z.2 = w.num z.1) ↔
      ∃ x ∈ o, z = (i, b + j) ∨ ∃ l ∈ S.honest.erase i, z = (l, x.1 l + j) := by
    rcases o with _ | x
    · simp [joinAt]
    obtain ⟨l, m⟩ := z
    by_cases e : l = i
    · subst e; simp [joinAt, hi]
    · simp [joinAt, e]
  have att (z : Name G) : (new.drawn (i, b + j) (ℓ j) (joinAt S i b o j) (low (idx A v.1)) v.2 v.1 0).attempts z =
      (update new.attempts (i, b + j) (some ⟨ℓ j, none, .drawn, none, v.1⟩) z).map fun u =>
        if ∃ x ∈ o, z = (i, b + j) ∨ ∃ l ∈ S.honest.erase i, z = (l, x.1 l + j) then { u with team := some (i, b + j) } else u := by
    rw [drawn_attempts]; exact congrArg (Option.map · _) (funext fun u => if_congr (hit z) rfl rfl)
  have lt {j' : Fin n} (h : j'.val < j + 1) (e : j' ≠ j) : j'.val < j := by have := Fin.val_ne_of_ne e; omega
  refine ⟨fun j' h => ?_, fun x hx l hl j' h => ?_, fun z h h' => ?_, fun x hx j' h => ?_, fun z h => ?_, (drawn_aimed ..).trans d.aimed,
    (drawn_flagged ..).trans d.flagged⟩
  · rw [att]
    by_cases e : j' = j
    · subst e; rcases o with _ | x <;> simp
    · have ne : j'.val ≠ j.val := Fin.val_ne_of_ne e
      rw [update_of_ne (by simpa using ne), update_of_ne e, d.own j' (lt h e), Option.map_some, if_neg]
      rintro ⟨x, -, z | ⟨l, hl, z⟩⟩
      · exact ne (by simpa using z)
      · exact (mem_erase.1 hl).1 (congrArg Prod.fst z).symm
  · have li := (mem_erase.1 hl).1
    obtain rfl : o = some x := hx
    rw [att, update_of_ne fun z => li (congrArg Prod.fst z)]
    by_cases e : j' = j
    · subst e
      rw [d.rest _ (fun _ _ z => li (congrArg Prod.fst z)) fun x' hx' l' _ j'' h'' z => ?_]
      · exact congrArg (Option.map · _) (funext fun u => if_pos ⟨x, rfl, .inr ⟨l, hl, rfl⟩⟩)
      · cases hx'; cases (congrArg Prod.fst z : l = l')
        have : x.1 l + j'.val = x.1 l + j''.val := congrArg Prod.snd z
        omega
    · have ne : j'.val ≠ j.val := Fin.val_ne_of_ne e
      rw [d.mate x rfl l hl j' (lt h e), Option.map_map]
      refine congrArg (Option.map · _) (funext fun u => if_neg ?_)
      rintro ⟨_, ⟨⟩, z | ⟨l', -, z⟩⟩
      · exact li (congrArg Prod.fst z)
      · cases (congrArg Prod.fst z : l = l')
        exact ne (Nat.add_left_cancel (congrArg Prod.snd z))
  · rw [att, update_of_ne (h j (Nat.lt_succ_self _)), d.rest z (fun j' c => h j' (by omega)) fun x hx l hl j' c => h' x hx l hl j' (by omega)]
    refine (congrArg (Option.map · _) (funext fun u => if_neg ?_)).trans Option.map_id'
    rintro ⟨x, hx, e | ⟨l, hl, e⟩⟩
    exacts [h j (Nat.lt_succ_self _) e, h' x hx l hl j (Nat.lt_succ_self _) e]
  · obtain rfl : o = some x := hx
    rw [drawn_teams]
    by_cases e : j' = j
    · subst e; simp [joinAt]
    · have ne : j'.val ≠ j.val := Fin.val_ne_of_ne e
      simp only [joinAt, Option.map_some, Option.elim_some]
      rw [update_of_ne (by simpa using ne), update_of_ne e, update_of_ne e, d.team x rfl j' (lt h e)]
  · rw [drawn_teams, ← d.teams z h]
    rcases o with _ | x
    · rfl
    · exact update_of_ne (h rfl j) _ _
theorem Drawn.zero (y keys old) : Drawn A S i b ℓ o y keys old 0 old :=
  ⟨nofun, fun _ _ _ _ => nofun, fun _ _ _ => rfl, fun _ _ => nofun, fun _ _ => rfl, rfl, rfl⟩
/-- The core's draws for one session. -/
theorem after_draws (hi : i ∈ S.honest) (hk : c.key.isSome) (hb : (c.books i).att = b) (l : b + n ≤ G.ρ.Qa) (hℓ : ∀ j, ℓ j ∈ (c.books i).slots)
    (free : ∀ x ∈ o, ∀ l ∈ S.honest.erase i, ∀ j : Fin n, ∃ u ∈ c.log.attempts (l, x.1 l + j), u.stage = .drawn ∧ u.team = none)
    (F : (Fin n → Pair) → (Fin n → G.ρ.Keys) → ℝ≥0∞) (Φ : (Fin n → Option (G.ρ.Low × G.ρ.Keys)) → World D → ℝ≥0∞)
    (h : ∀ y keys log, Drawn A S i b ℓ o y keys c.log n log → F y keys ≤ Φ (fun j => some (low (idx A (y j)), keys j))
      (world T f { c with books := update c.books i ((c.books i).drawn n), log := log })) :
    mean (each n fun _ => D.laws.nonce A) (fun y => mean (unif (Fin n → G.ρ.Keys)) (F y)) ≤
      after A key (each n fun j => Front.core D (.draw i (ℓ j) (joinAt S i b o j))) (world T f c) Φ := by
  let J (y keys) (m : ℕ) (s : Core.State G) : Prop :=
    s = { c with books := update c.books i ((c.books i).drawn m), log := s.log } ∧ Drawn A S i b ℓ o y keys c.log m s.log
  let g (j : Fin n) (v : Pair × G.ρ.Keys) (s : Core.State G) : Core.State G :=
    { s with
      books := update s.books i ((s.books i).drawn 1)
      log := s.log.drawn (i, b + j) (ℓ j) (joinAt S i b o j) (low (idx A v.1)) v.2 v.1 0 }
  have keep (y keys) (j : Fin n) (s : Core.State G) (v) (e : J y keys j s) : J (update y j v.1) (update keys j v.2) (j + 1) (g j v s) := by
    refine ⟨?_, e.2.step hi j v⟩
    simp only [g]; rw [e.1]; simp only [update_self, update_idem, Books.drawn, Nat.add_assoc]
  have zero (y keys) : J y keys 0 c := ⟨by simp [Books.drawn], .zero ..⟩
  rw [after_each _ (fun _ => sample ((D.laws.nonce A).bind fun y => (unif G.ρ.Keys).map (y, ·))) (fun _ v => some (low (idx A v.1), v.2)) g
    (fun m s => ∃ y keys, J y keys m s) f (fun j s ⟨y, keys, e, d⟩ T Φ => ?_) (fun j s v ⟨y, keys, e⟩ => ⟨_, _, keep y keys j s v e⟩) (s := c)
    ⟨0, fun _ => Classical.arbitrary _, zero _ _⟩, mean_run_samples, mean_each_pair, unif_pi]
  · refine mean_mono _ fun y _ => mean_mono _ fun keys _ => ?_
    have := folds_inv (g := fun j => g j (y j, keys j)) (J y keys)
      (fun j s e => by simpa only [update_eq_self] using keep y keys j s (y j, keys j) e) (zero y keys)
    rw [this.1]
    exact h y keys _ this.2
  · have bk : s.books i = (c.books i).drawn j := by rw [e]; exact update_self ..
    have at' : (s.books i).att = b + j := by rw [bk, ← hb]; rfl
    have : s.key.isSome ∧ (s.books i).MayDraw (ℓ j) ∧ ∀ x ∈ joinAt S i b o j, s.log.MayJoin (i, b + j) x := by
      have := j.2
      refine ⟨by rw [e]; exact hk, ⟨by omega, by rw [bk]; exact hℓ j⟩, fun w hw => ?_⟩
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hw
      refine ⟨hi, by simp, fun l hl => ?_⟩
      have li := (mem_erase.1 hl).1
      show ∃ u ∈ s.log.attempts (l, update (x.1 · + j.val) i (b + j) l), _
      rw [update_of_ne li, d.rest _ (fun _ _ z => li (congrArg Prod.fst z)) fun x' hx' l' _ j' h' z => ?_]
      · exact free x hx l hl j
      · cases hx.symm.trans hx'; cases (congrArg Prod.fst z : l = l')
        have : x.1 l + j.val = x.1 l + j'.val := congrArg Prod.snd z
        omega
    rw [after_core, mean_run_sample]
    simp only [world, Core.answer, at']
    rw [if_pos this]
    simp only [mean_lawWith_sample_seq, mean_lawWith_pure, mean_bind, mean_map]
    rfl
end RimeCapped.Levers.Any.Middle
