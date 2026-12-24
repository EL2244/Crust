import Graupel.Adaptive.Keygen.Proof.Made.CouplesStores
/-! # Keys from the KEM: the key for one peer, and the keys of a run -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Made.Coupling
open Classical Finset Function Common Common.Threshold Common.Channels
open Net (Seat)
open RoundsKeyed (Naming)
open Graupel.Keygen.Links (Hosting)
open Graupel.Keygen.Links.Plant (Call)
set_option linter.unusedSectionVars false
variable {N n : ℕ} {K₀ : Type} [Fintype K₀] [Inhabited K₀] {κ : Capsule K₀} {d : Drawn n κ N}
  {Q σ α β : Type} {R : Q → Type} (g : Hosting R σ) (v : (Party × Party) × Fin (2 * n + 1) → Key)

variable (N κ) in
abbrev Halves := (K₀ × Label κ N → Option Key) × ((Party × Party) × Fin (2 * n + 1) → Prop)
abbrev plant : Hosting (fun _ : Read N n κ => Key) (Halves (n := n) N κ) := Keygen.Links.Plant.planted v
abbrev basis := Keygen.Links.both (cells N) (plant (N := N) (κ := κ) v)
theorem law_read (z : Read N n κ) (f : Key → Mid N n κ α) (t τ) :
    lawWith (basis v) (readAt z >>= f) (t, τ) = (plant v z τ).bind fun r => lawWith (basis v) (f r.1) (t, r.2) := PMF.bind_map ..
theorem plant_some {z : Read N n κ} {τ : Halves N κ} {a} (e : τ.1 z.x = some a) : plant v z τ = .pure (a, τ) := by
  simp only [plant, Keygen.Links.Plant.planted, e]
theorem plant_none {z} {τ : Halves N κ} (e : τ.1 z = none) : plant v ⟨z, none⟩ τ = (unif Key).map fun a => (a, update τ.1 z (some a), τ.2) := by
  simp only [plant, Keygen.Links.Plant.planted, e]; congr!
theorem plant_new {z y q} {τ : Halves N κ} (e : τ.1 z = none) (u : ¬ τ.2 y) :
    plant v ⟨z, some ⟨y, q⟩⟩ τ = .pure (q (v y), update τ.1 z (some (q (v y))), update τ.2 y True) := by
  simp only [plant, Keygen.Links.Plant.planted, e, if_neg u]; congr!
/-- A read at a point where the two tables agree. -/
theorem read_both {z} {τ : Halves N κ} {k : Desk n κ N} (e : τ.1 z = k.table z) (w : σ) :
    Coupled (fun r r' => r' = ((r.1, { k with table := update k.table z (some r.1) }), w) ∧ r.2 = (update τ.1 z (some r.1), τ.2) ∧
      ∀ x, τ.1 z = some x → r.1 = x) 1 0 (plant v ⟨z, none⟩ τ) (lawWith g (k.read z) w) := by
  rw [Desk.read, lawWith_map, Suite.lookup]
  rcases q : τ.1 z with _ | a
  · rw [plant_none v q, ← e, q, lawWith_map, lawWith_sample, PMF.map_comp, PMF.map_comp]
    exact .map ((Coupled.refl _).mono (fun a _ r => r ▸ ⟨by dsimp only [comp]; congr!, rfl, nofun⟩) le_rfl le_rfl)
  · rw [plant_some v q, ← e, q, lawWith_pure, PMF.pure_map]
    exact .pure ⟨by rw [← e.symm.trans q, update_eq_self], by rw [← q, update_eq_self], fun _ r => Option.some.inj r⟩
theorem secret_eq (good : Good d) (j : Seat N) (y : κ.CT) : ((slotOf d.2 j y).elim (pure (κ.decaps (d.1 j).2 y)) fun s => pure (d.2 s).2 :
    Prog Q R K₀) = pure (κ.decaps (d.1 j).2 y) := by
  unfold slotOf
  split_ifs with e
  · have := good.1 e.choose
    rw [e.choose_spec.1, e.choose_spec.2] at this
    exact congrArg pure this.symm
  · rfl

variable {K K' : RoundsKeyed.Keys (2 * n)} {C : Finset Party} {Used : Seat N → Fin n → Seat N → Prop}
variable (K K' C) in
/-- The two names give one key, and the second is a key of the coordinator only for a fallen peer. -/
def Named (j p : Party) (a a' : Naming (2 * n)) : Prop :=
  a.elim (K.1 (min j p, max j p)) id = a'.elim (K'.1 (min j p, max j p)) id ∧ (a'.isRight → p ∈ C)
theorem peer_both (hN : N ≤ 128) (good : Good d) (keys : ∀ p x, x ≠ 0 → K'.1 p x = v (p, x)) {j p : Seat N} {i : Fin n} (ne : p ≠ j)
    (hj : j.party ∉ C) (unused : ¬ Used j i p) (y : κ.CT) {b t} {τ : Halves N κ} {k : Desk n κ N} (h : Stores d K' C b τ.1 τ.2 k Used) (w : σ) :
    Coupled (fun r r' => r.2.1 = t ∧ r'.2 = w ∧ Named K K' C j.party p.party r.1.1 r'.1.1 ∧ r'.1.2.holds = k.holds ∧
        Stores d K' C r.1.2 r.2.2.1 r.2.2.2 r'.1.2 fun j' i' p' => Used j' i' p' ∨ j' = j ∧ i' = i ∧ p' = p) 1 0
      (lawWith (basis v) (peer d C j i p y b) (t, τ))
      (lawWith g (Desk.name d.2 (fun j y => pure (κ.decaps (d.1 j).2 y)) j i p y k) w) := by
  let l : Label κ N := (j, p, (d.2 (j, i, p)).1, y)
  have own : ((d.2 (j, i, p)).2, l) = cellOf d l := congrArg (·, l) (good.1 (j, i, p)).symm
  have other : (κ.decaps (d.1 j).2 y, flip l) = cellOf d (flip l) := rfl
  unfold peer Desk.name
  simp only [secret_eq good, pure_bind, h.fallen, h.numbers]
  rw [law_read]
  by_cases m : p.party ∈ C
  · have out (l') (e : l' = l ∨ l' = flip l) : ¬ Ours d C l' := fun o => by rcases e with rfl | rfl; exacts [o.2.2.1 m, o.2.1 m]
    rw [if_pos m, lawWith_seq]
    refine couple_bind (read_both g v (h.rest _ (h.free (.inl (out _ (.inr rfl))))) w) ?_
    rintro ⟨a, τ₁⟩ _ ⟨rfl, e₁, keep⟩
    dsimp only at e₁ keep ⊢; subst e₁
    have h₁ := h.read keep fun l' e o => absurd o (out l' (.inr (cell_inj e).symm))
    simp only [m, not_true, false_and, if_false]
    rw [law_read, lawWith_seq]
    refine couple_bind (read_both g v (z := ((d.2 (j, i, p)).2, l)) (h₁.rest _ (own ▸ h₁.free (.inl (out _ (.inl rfl))))) w) ?_
    rintro ⟨a', τ₂⟩ _ ⟨rfl, e₂, keep'⟩
    dsimp only at e₂ keep' ⊢; subst e₂
    exact .pure ⟨rfl, rfl, ⟨rfl, fun _ => m⟩, rfl,
      (h₁.read keep' fun l' e o => absurd o (out l' (.inl (cell_inj (own.symm.trans e)).symm))).more fun _ _ _ => .inl⟩
  rw [if_neg m]
  have ours : Ours d C l := ⟨ne.symm, hj, m, i, rfl⟩
  rcases q : b (sorted l) with _ | x
  · erw [q]
    rw [Option.elim_none, lawWith_seq]
    refine couple_bind (read_both g v (h.rest _ (h.free (.inr ((congrArg b (sorted_flip ne.symm)).trans q)))) w) ?_
    rintro ⟨a, τ₁⟩ _ ⟨rfl, e₁, keep⟩
    dsimp only at e₁ keep ⊢; subst e₁
    have empty : τ.1 (cellOf d l) = none := by_contra fun e => h.fresh l e ours q
    have new : ¬ τ.2 (pairing l, number j i p) := fun e => by
      obtain ⟨j', i', p', u, ne', e⟩ := h.used _ e
      obtain ⟨rfl, rfl, rfl⟩ := class_inj hN ne ne' e
      exact unused u
    have val : v (pairing l, number j i p) = K'.1 (pairing l) (number j i p) :=
      (keys _ _ fun e => by have := congrArg Fin.val e; simp only [number] at this; split_ifs at this <;> simp at this).symm
    simp only [m, not_false_eq_true, true_and, if_true]
    rw [law_read]
    erw [own, plant_new v (τ := (update τ.1 (cellOf d (flip l)) (some a), τ.2)) ((update_of_ne (flip_ne ne.symm) ..).trans empty) new, PMF.pure_bind, val]
    refine .pure ⟨rfl, rfl, ⟨add_sub_cancel .., nofun⟩, rfl, ?_⟩
    have := h.register (i := i) ⟨rfl, rfl⟩ ours q keep
    rw [h.numbers] at this
    exact this
  · obtain ⟨a, a', e, e', sum⟩ := h.sums l x q ne.symm
    erw [q]
    simp only [reduceCtorEq, and_false, if_false]
    erw [plant_some v (z := ⟨_, none⟩) e', PMF.pure_bind, law_read, own, plant_some v (z := ⟨_, none⟩) e, PMF.pure_bind]
    exact .pure ⟨rfl, rfl, ⟨sum, nofun⟩, rfl, h.more fun _ _ _ => .inl⟩
theorem handing_both (hN : N ≤ 128) (good : Good d) (keys : ∀ p x, x ≠ 0 → K'.1 p x = v (p, x)) {j : Seat N} {i : Fin n} (hj : j.party ∉ C)
    (y : Seat N → κ.CT) (l : List (Seat N)) (few : l.Nodup) (unused : ∀ p ∈ l, ¬ Used j i p) {t} {τ : Halves N κ}
    {u : (Seat N → Naming (2 * n)) × Numbers N n κ} {u' : (Seat N → Naming (2 * n)) × Desk n κ N} (h : Stores d K' C u.2 τ.1 τ.2 u'.2 Used)
    (names : ∀ p, Named K K' C j.party p.party (u.1 p) (u'.1 p)) (w : σ) :
    Coupled (fun r r' => r.2.1 = t ∧ r'.2 = w ∧ (∀ p, Named K K' C j.party p.party (r.1.1 p) (r'.1.1 p)) ∧
        Stores d K' C r.1.2 r.2.2.1 r.2.2.2 r'.1.2 fun j' i' p' => Used j' i' p' ∨ j' = j ∧ i' = i) 1 0
      (lawWith (basis v) (handing d C j i y l u) (t, τ))
      (lawWith g (l.foldlM (fun u p => if p = j then pure u else (fun r => (update u.1 p r.1, r.2)) <$>
        Desk.name d.2 (fun j y => pure (κ.decaps (d.1 j).2 y)) j i p (y p) u.2) u') w) := by
  induction l generalizing u u' τ Used with
  | nil => exact .pure ⟨rfl, rfl, names, h.more fun _ _ _ => .inl⟩
  | cons p l ih =>
    obtain ⟨out, few⟩ := List.nodup_cons.1 few
    rw [handing, List.foldlM_cons, List.foldlM_cons]
    by_cases e : p = j
    · rw [if_pos e, if_pos e, pure_bind, pure_bind]
      exact ih few (fun q m => unused q (List.mem_cons_of_mem _ m)) h names
    rw [if_neg e, if_neg e, bind_map_left, bind_map_left, lawWith_seq, lawWith_seq]
    refine couple_bind (peer_both (K := K) g v hN good keys e hj (unused p List.mem_cons_self) (y p) h w) ?_
    rintro ⟨⟨a, b⟩, t', τ'⟩ ⟨⟨a', k'⟩, w'⟩ ⟨rfl, rfl, named, -, h'⟩
    refine (ih few (fun q m => ?_) (u := (update u.1 p a, b)) (u' := (update u'.1 p a', k')) h' fun q => ?_).mono
      (fun r r' x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.more fun _ _ _ => by tauto⟩) le_rfl le_rfl
    · rintro (x | ⟨-, -, rfl⟩)
      exacts [unused q (List.mem_cons_of_mem _ m) x, out m]
    · by_cases x : q = p
      · subst x; simpa only [update_self] using named
      · simpa only [update_of_ne x] using names q
end Graupel.Adaptive.Keygen.Made.Coupling
