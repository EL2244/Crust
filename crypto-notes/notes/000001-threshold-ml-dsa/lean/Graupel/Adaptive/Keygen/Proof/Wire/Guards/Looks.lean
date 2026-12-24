import Graupel.Adaptive.Keygen.Proof.Wire.Guards.Moves
/-! # From the game over three parts to the game over the tables: new equal values, and looks at streams -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Wire.Guard
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names Stream Point View follows honest)
open Graupel.Keygen.Links (Tools Seat Lines Coins Peer Hosting Exact)
open Graupel.Release (Entry)
open Plays (mem_honest)
open scoped ENNReal
variable {Λ : Tools} {T N : ℕ} {h : Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {e : Spare} {P : Stand} {a b : Coins}

/-! ## Cells -/
theorem minmax_not {C : Finset Party} {i j : Party} (hi : i ∉ C) (hj : j ∉ C) : min i j ∉ C ∧ max i j ∉ C := by
  rcases le_total i j with l | l
  · rw [min_eq_left l, max_eq_right l]; exact ⟨hi, hj⟩
  · rw [min_eq_right l, max_eq_left l]; exact ⟨hj, hi⟩
theorem minmax_le (i j : Party) : ¬ max i j < min i j := not_lt.2 min_le_max
theorem turned_keeps_input (O : Finset Party) (z : Λ.Paired Λ.Name Λ.Hist) : (turned O z).2 = z.2 := by
  unfold turned; split_ifs <;> rfl
theorem cell_snd (V : Vault Λ) (i j : Party) (s : Λ.Name) : (V.cell i j s).2 = (min i j, max i j, .stored s) :=
  turned_keeps_input ..
theorem keyed_snd {k : Desk Λ} {B z} (ky : Keyed N k B z) : ∃ i j s, z.2 = (min i j, max i j, .stored s) := by
  obtain ⟨-, -, i, -, j, -, rfl⟩ := ky; exact ⟨i, j, _, cell_snd ..⟩
/-- A cell of a tag between two parties that have not fallen. -/
def HonestTag (k : Desk Λ) : Secret Λ → Prop
  | .inl ((_, a, b), _, _, .tag ..) => ¬ b < a ∧ a ∉ k.fallen ∧ b ∉ k.fallen
  | _ => False
theorem shown_not_tag {k : Desk Λ} {z : Secret Λ} (s : Shown k.fallen z) : ¬ HonestTag k z := by
  rcases z with ⟨⟨n, a, b⟩, i, j, u⟩ | z
  · cases u <;> first | exact id | exact fun t => s.elim t.1 fun s => s.elim t.2.1 t.2.2
  · exact id
theorem shown_apart {k : Desk Λ} {B} {z : Secret Λ} (s : Shown k.fallen z) (n : ¬ ∃ z', z = .inl z' ∧ Keyed N k B z') (safe : h ∉ k.fallen) :
    ¬ Apart N h k B z := by
  rcases z with ⟨⟨n', i, j⟩, i', j', u⟩ | z
  · rintro (⟨j'', m, d⟩ | q | q)
    · cases u <;> simp only [Dealing] at d
      all_goals
        obtain ⟨-, -, e⟩ := d
        simp only [Shown, Prod.mk.injEq] at s e
        obtain ⟨rfl, rfl⟩ := e
        rcases s with s | s | s
        exacts [minmax_le _ _ s, (minmax_not safe m).1 s, (minmax_not safe m).2 s]
    · cases u <;> simp only [Sealed] at q
      obtain ⟨e, l, m, m'⟩ := q
      simp only [Shown, Prod.mk.injEq] at s e
      obtain ⟨rfl, rfl⟩ := e
      tauto
    · exact n ⟨_, rfl, q⟩
  · rcases z with _ | _ | _ | _ <;> simp only [Apart, Shown] at s ⊢
    all_goals first | (rintro rfl; exact safe s) | exact fun m => m s

/-! ## New equal values -/
/-- The tables gain equal values at cells on which they agree, which are no tags between parties that have not fallen. -/
theorem Core.gain {k : Desk Λ} {B g n} {x x' : Lower Λ} {y y' : Tables Λ} (c : Core T N h F e P a b k B g n x y) {S}
    (q : Quiet S x x' y y') (hA : ∀ z, S z → ¬ Apart N h k B z) (hT : ∀ z, S z → ¬ HonestTag k z) :
    Core T N h F e P a b k B g n x' y' := by
  have off {z} (m : ¬ S z) : x'.2.2.1 z = x.2.2.1 z ∧ y'.2 (.inr z) = y.2 (.inr z) := q.gains.off m
  refine ⟨q.gains.answers.1, fun z => (q.right z).trans ((c.hashes z).trans (congrArg (· z) q.left.symm)), q.left ▸ c.size,
    c.order.gain q.gains.answers.2, fun m i j u d hi hj z => ?_, q.left ▸ q.gains.vowed ▸ c.prints, c.cells.gain q.gains hA⟩
  by_cases s : S (.inl ((m, min i j, max i j), j, i, .tag u d))
  · exact (hT _ s ⟨minmax_le i j, (minmax_not hi hj).1, (minmax_not hi hj).2⟩).elim
  · exact c.tags m i j u d hi hj (by rwa [(off s).1] at z)

/-! ## Two cells of stored keys -/
theorem pairs {i j i' j' : Party} (e : (min i j, max i j) = (min i' j', max i' j')) : i = i' ∧ j = j' ∨ i = j' ∧ j = i' := by
  simp only [Prod.mk.injEq] at e
  rcases le_total i j with l | l <;> rcases le_total i' j' with l' | l' <;>
    simp only [min_eq_left, max_eq_right, min_eq_right, max_eq_left, l, l'] at e <;> obtain ⟨rfl, rfl⟩ := e <;> tauto
/-- The cells of the stored keys of one pair are one cell. -/
theorem keyed_unique {k : Desk Λ} {B g n x y} (c : Core T N h F e P a b k B g n x y) {z z'} (m : Keyed N k B z) (m' : Keyed N k B z')
    (p : (z.2.1, z.2.2.1) = (z'.2.1, z'.2.2.1)) : z = z' := by
  obtain ⟨B', hB, i, hi, j, pj, rfl⟩ := m
  obtain ⟨B'', hB', i', hi', j', pj', rfl⟩ := m'
  have eB : B'' = B' := Option.some.inj (hB'.symm.trans hB)
  subst eB
  rw [cell_snd, cell_snd] at p
  rcases pairs p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  obtain ⟨d, w, r, all, -⟩ := c.prints.stored _ hB
  have si := (c.order.sent _ _ _ _ (all _ hi)).name
  have sj := (c.order.sent _ _ _ _ (all _ hi')).name
  have nm := (c.order.pact _ _ (by rw [all _ hi]; rfl) (by rw [hB]; exact hi') pj.2).2
  have ni := (mem_honest.1 hi).2; have nj := (mem_honest.1 hi').2
  have o₁ (q) (m : q ∈ k.vault.store.2 i) : q ∈ B'' := c.order.early _ hB i m
  have o₂ (q) (m : q ∈ k.vault.store.2 j) : q ∈ B'' := c.order.early _ hB j m
  simp only [Vault.cell, names, turned] at nm ⊢
  rw [if_neg fun q => q.elim (fun q => (minmax_not ni nj).1 (o₁ _ q)) fun q => (minmax_not ni nj).2 (o₁ _ q),
    if_neg fun q => q.elim (fun q => (minmax_not nj ni).1 (o₂ _ q)) fun q => (minmax_not nj ni).2 (o₂ _ q), nm, ← si, ← sj,
    min_comm, max_comm]

/-! ## Looks at streams -/
theorem kind_class {B : Finset Party} {p p' : Party × Party} (e : (kind B p).1 = (kind B p').1) : p = p' := by
  unfold kind at e; split_ifs at e <;> cases e <;> rfl
/-- A first look at the cell of a stored key reads the planted value, which the layer has written. -/
theorem Core.keyed_look {k : Desk Λ} {B g n} {x : Lower Λ} {y : Tables Λ} (c : Core T N h F e P a b k B g n x y) {B'} (hB : B' ∈ B)
    {z} (ky : Keyed N k B z) (m : x.2.2.1 (.inl z) = none) {d d'} : Core T N h F e P a b k B g n
      (x.1, x.2.1, @update _ _ d x.2.2.1 (.inl z) (some (keyValue T N h e P a b B' (z.2.1, z.2.2.1))),
        @update _ _ d' x.2.2.2 (kind B' (z.2.1, z.2.2.1)).1 True) y := by
  obtain ⟨i₀, j₀, s₀, ez⟩ := keyed_snd ky
  have other {z'} (ne : z' ≠ .inl z) :
      @update _ _ d x.2.2.1 (.inl z) (some (keyValue T N h e P a b B' (z.2.1, z.2.2.1))) z' = x.2.2.1 z' := put_ne ne
  have cls {c' : Class} (ne : c' ≠ (kind B' (z.2.1, z.2.2.1)).1) :
      @update _ _ d' x.2.2.2 (kind B' (z.2.1, z.2.2.1)).1 True c' ↔ x.2.2.2 c' := by rw [put_ne ne]
  have nk (c' : Class) (f : ∀ p, c' ≠ .named p ∧ c' ≠ .hidden p) : c' ≠ (kind B' (z.2.1, z.2.2.1)).1 := by
    unfold kind; split_ifs; exacts [(f _).1, (f _).2]
  have drawn (d : Λ.Drawn Λ.Hist) : (Sum.inr d : Secret Λ) ≠ .inl z := Sum.inr_ne_inl
  have notStored {z' : Λ.Paired Λ.Name Λ.Hist} (q : ∀ i j s, z'.2 ≠ (min i j, max i j, .stored s)) : (Sum.inl z' : Secret Λ) ≠ .inl z := by
    rintro ⟨⟩; exact q _ _ _ ez
  refine ⟨c.answers, c.hashes, c.size, c.order, fun m' i j u d hi hj t => c.tags m' i j u d hi hj ?_, c.prints, ?_⟩
  · dsimp only at t
    rwa [other (notStored fun _ _ _ q => by cases q)] at t
  have cc := c.cells
  refine ⟨fun z' na => ?_, cc.blind, fun r => ?_, fun r => ?_, fun i mi => ?_, fun j mj => ?_, fun B'' mB z' ky' => ?_,
    fun z' se nk' => ?_, fun e => ?_, cc.secrets⟩ <;> dsimp only
  · rw [other (by rintro rfl; exact na (.inr (.inr ky)))]; exact cc.same z' na
  · exact ⟨by rw [cls (nk .masks fun _ => ⟨nofun, nofun⟩)]; exact (cc.masks r).1,
      fun s => by rw [other (drawn _)]; exact (cc.masks r).2 s⟩
  · exact ⟨by rw [cls (nk .errors fun _ => ⟨nofun, nofun⟩)]; exact (cc.errors r).1,
      fun s d => by rw [other (drawn _)]; exact (cc.errors r).2 s d⟩
  · exact ⟨by rw [cls (nk (.coin i) fun _ => ⟨nofun, nofun⟩)]; exact (cc.coins i mi).1,
      fun d y => by rw [other (drawn _)]; exact (cc.coins i mi).2 d y⟩
  · refine ⟨by rw [cls (nk (.dealt j) fun _ => ⟨nofun, nofun⟩)]; exact (cc.deals j mj).1, fun z' d => ?_⟩
    have ne : (Sum.inl z' : Secret Λ) ≠ .inl z := notStored fun i' j' s q => by
      obtain ⟨n', a', b', u'⟩ := z'
      cases u' <;> simp only [Dealing] at d <;> cases q
    rw [other ne]; exact (cc.deals j mj).2 z' d
  · obtain rfl : B'' = B' := Option.some.inj (mB.symm.trans hB)
    by_cases ez' : z' = z
    · subst ez'
      refine ⟨fun q => (by rw [put_self] at q; cases q), fun y' q => ?_⟩
      rw [put_self] at q; cases q
      have := (cc.keys B'' mB z' ky').1 m
      split_ifs with sh
      · exact (this.2 sh).resolve_right fun p => p.1
      · rfl
    · have ne : (kind B'' (z'.2.1, z'.2.2.1)).1 ≠ (kind B'' (z.2.1, z.2.2.1)).1 := fun c' =>
        ez' (keyed_unique c ky' ky (kind_class c'))
      rw [other fun c' => ez' (Sum.inl.inj c'), cls ne]
      exact cc.keys B'' mB z' ky'
  · rw [other (by rintro ⟨⟩; exact nk' ky)]; exact cc.blank z' se nk'
  · obtain ⟨B₀, hB₀, -⟩ := ky; rw [e] at hB₀; cases hB₀
theorem lawWith_readAt {σ : Type} (H : Hosting (Piece.Ans Λ) σ) (c : Read Λ) (s : σ) : lawWith H (readAt c) s = H (.inr (.inr c)) s :=
  lawWith_call ..
theorem keeps_look (whole : Bool) (z : Secret Λ) : Keeps (Λ := Λ) T N h loads F e P a b whole 0 0 (.inl (.look z)) := by
  rintro n ⟨⟨B, named, s, w, g, l⟩, X⟩ ⟨⟨k, g', l'⟩, Y⟩ tie -
  obtain ⟨rfl, rfl, rfl, rfl, rfl, fl, c⟩ := tie_iff.1 tie
  rw [error_zero, left_eq, right_eq, middle.eq_7]
  by_cases ky : ∃ z', z = .inl z' ∧ Keyed N k B z'
  · obtain ⟨z, rfl, ky⟩ := ky
    obtain ⟨B', hB, -⟩ := id ky
    have hB' : B = some B' := hB
    subst hB'
    obtain ⟨i, hi, j, pj, ez⟩ : ∃ i ∈ honest N B', ∃ j, Peer N i j ∧
        z = turned (k.vault.store.2 i) (cell k.vault.store i j (min i j, max i j, .stored (k.seats i).hist.1)) := by
      obtain ⟨B'', hB'', i, hi, j, pj, e⟩ := ky; cases hB''; exact ⟨i, hi, j, pj, e⟩
    rw [laid.eq_7, ← fl]
    split_ifs with sh
    swap
    · rw [lawWith_pure, lawWith_pure, PMF.pure_map, PMF.pure_map]; exact Coupled.pure ⟨rfl, tie⟩
    dsimp only [lookAt, Option.bind_some, note]
    rw [if_pos ⟨i, hi, j, pj, ez⟩, lawWith_map, lawWith_map, lawWith_readAt, lawWith_call, PMF.map_comp, PMF.map_comp, pieces_read,
      tables_read]
    have key := c.cells.keys B' rfl z ky
    unfold Keygen.Links.Plant.planted
    rcases m : X.2.2.1 (.inl z) with _ | y <;> dsimp only
    · obtain ⟨unused, filled⟩ := key.1 m
      have filled := (filled sh).resolve_right fun p => p.1
      rw [if_neg unused, ro_some _ filled, PMF.pure_map, PMF.pure_map, PMF.pure_map, PMF.pure_map]
      exact Coupled.pure ⟨rfl, tie_iff.2 ⟨rfl, rfl, rfl, rfl, rfl, fl, c.keyed_look rfl ky m⟩⟩
    · have := key.2 y m
      rw [if_pos sh] at this
      rw [ro_some _ this, PMF.pure_map, PMF.pure_map, PMF.pure_map, PMF.pure_map]
      exact Coupled.pure ⟨rfl, tie⟩
  · have plain (z' : Λ.Paired Λ.Name Λ.Hist) (e : z = .inl z') : (B.bind fun B => if ∃ i ∈ honest N B, ∃ j, Peer N i j ∧
        z' = turned (k.vault.store.2 i) (cell k.vault.store i j (min i j, max i j, .stored (k.seats i).hist.1))
        then some (kind B (z'.2.1, z'.2.2.1)) else none) = none := by
      cases B with
      | none => rfl
      | some B =>
        rw [Option.bind_some, if_neg]
        rintro ⟨i, hi, j, pj, q⟩
        refine ky (Exists.intro z' ⟨e, Exists.intro B ⟨(show some B = some B from rfl), i, hi, j, pj, ?_⟩⟩)
        rw [q]; rfl
    rcases z with z | z
    · rw [laid.eq_7, ← fl]
      split_ifs with sh
      swap
      · rw [lawWith_pure, lawWith_pure, PMF.pure_map, PMF.pure_map]; exact Coupled.pure ⟨rfl, tie⟩
      dsimp only [lookAt, note]
      rw [plain z rfl, lawWith_map, lawWith_map, lawWith_readAt, lawWith_call, PMF.map_comp, PMF.map_comp]
      refine Coupled.map ((read_same (.inl z) c.answers (c.cells.same _ (shown_apart (fl ▸ sh) ky c.order.safe))).imp
        fun r _ r' _ u => ?_)
      exact ⟨congrArg some u.1, tie_iff.2 ⟨rfl, rfl, rfl, rfl, rfl, fl, c.gain u.2.1 (fun z' e => e ▸ shown_apart (fl ▸ sh) ky c.order.safe)
        fun z' e => e ▸ shown_not_tag (fl ▸ sh)⟩⟩
    · rw [laid.eq_8, ← fl]
      split_ifs with sh
      swap
      · rw [lawWith_pure, lawWith_pure, PMF.pure_map, PMF.pure_map]; exact Coupled.pure ⟨rfl, tie⟩
      dsimp only [note]
      rw [lawWith_map, lawWith_map, lawWith_readAt, lawWith_call, PMF.map_comp, PMF.map_comp]
      refine Coupled.map ((read_same (.inr z) c.answers (c.cells.same _ (shown_apart (fl ▸ sh) ky c.order.safe))).imp
        fun r _ r' _ u => ?_)
      exact ⟨congrArg some u.1, tie_iff.2 ⟨rfl, rfl, rfl, rfl, rfl, fl, c.gain u.2.1 (fun z' e => e ▸ shown_apart (fl ▸ sh) ky c.order.safe)
        fun z' e => e ▸ shown_not_tag (fl ▸ sh)⟩⟩
end Graupel.Adaptive.Keygen.Wire.Guard
