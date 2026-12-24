import LargeTables.Witness.Frame.Room
import LargeTables.Proof.Join.Rules
import LargeTables.Proof.Rings.Shapes

/-! # Layouts and supplies for the four programs, on any frame with room -/
noncomputable section
namespace LargeTables.Witness
open Common Finset Function Classical SeedEngine LargeTables.Setting LargeTables.Run Frame
variable {p : Profile} {F : Frame p}

theorem exists_trace_one {H σ : Type} (k : Kind H σ) : ∃ e : k.P, k.tr e = 1 := by
  have : Nontrivial k.P := (algebraMap k.P k.Λ).domain_nontrivial
  obtain ⟨t⟩ := k.basis.index_nonempty
  exact ⟨_, (k.pairs t t).trans (if_pos rfl)⟩
theorem splits_whole {H σ : Type} [Fintype σ] {k : Ring H σ} (U : Finset σ) : Splits (⟨U, 0⟩ : k.Shape) :=
  ⟨.mk' (fun m s => if s ∈ U then m s else 0) fun a b => by funext s; simp only [Pi.add_apply]; split_ifs <;> simp,
    fun m => k.mem_whole.2 fun s hs => if_neg hs, fun m hm => funext fun s => by
      show (if s ∈ U then m s else 0) = m s
      split_ifs with e; exacts [rfl, (k.mem_whole.1 hm s e).symm]⟩
theorem splits (ok : F.Ok) (ρ : Rg) (h : Shaped) : Splits (F.shape ρ h) := by
  have oi (x) : (F.kind ρ).out ((F.kind ρ).inn x) = x := by simpa [(F.kind ρ).inn_one] using (F.kind ρ).out_mul x 1
  have oa (a : (F.kind ρ).A) (b) : (F.kind ρ).out (algebraMap (F.kind ρ).A (F.kind ρ).P a) b = a := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, ← (F.kind ρ).inn_one, oi]; simp
  suffices ∃ π : (F.σ → (F.kind ρ).P) →+ F.σ → (F.kind ρ).P, (∀ m, F.Within ρ (π m) h) ∧ ∀ m, F.Within ρ m h → π m = m by
    simpa only [Splits, (ok.shapes ρ h).2] using this
  have b := F.lane F.first ρ
  cases h with
  | laned => exact ⟨.mk' (fun m s => (F.kind ρ).inn ((F.kind ρ).out (m s))) fun a b => by funext s; simp, fun m s => ⟨_, rfl⟩, fun m hm => funext fun s => by
      obtain ⟨x, e⟩ := hm s; show (F.kind ρ).inn ((F.kind ρ).out (m s)) = m s; rw [e, oi]⟩
  | plain => exact ⟨.mk' (fun m _ => algebraMap (F.kind ρ).A (F.kind ρ).P ((F.kind ρ).out (m F.base) b)) fun a b => by funext s; simp, fun m => ⟨_, fun _ => rfl⟩,
      fun m ⟨a, e⟩ => funext fun s => by show algebraMap (F.kind ρ).A (F.kind ρ).P ((F.kind ρ).out (m F.base) b) = m s; rw [e, e, oa]⟩
  | lanes => exact ⟨.mk' (fun m => Pi.single F.base ((F.kind ρ).inn ((F.kind ρ).out (m F.base)))) fun a b => by simp [Pi.single_add], fun m => ⟨_, rfl⟩,
      fun m ⟨a, e⟩ => by subst e; simp [oi]⟩
  | one => exact ⟨.mk' (fun m => Pi.single F.base (algebraMap (F.kind ρ).A (F.kind ρ).P ((F.kind ρ).out (m F.base) b))) fun a b => by simp [Pi.single_add], fun m => ⟨_, rfl⟩,
      fun m ⟨a, e⟩ => by subst e; simp [oa]⟩
  | whole => exact ⟨.mk' (fun m => Pi.single F.base (m F.base)) fun a b => by simp [Pi.single_add], fun m => ⟨_, rfl⟩, fun m ⟨a, e⟩ => by subst e; simp⟩
  | traceless =>
    obtain ⟨u, hu⟩ := exists_trace_one (F.kind ρ)
    exact ⟨.mk' (fun m => Pi.single F.base (m F.base - (F.kind ρ).tr (m F.base) • u)) fun a b => by
      rw [← Pi.single_add]; congr 1; simp [add_smul]; ring, fun m => ⟨_, by simp [hu], rfl⟩, fun m ⟨a, z, e⟩ => by subst e; simp [z]⟩
  | low => exact ⟨.mk' (fun m s => if s ∈ Set.range F.zslot then m s else 0) fun a b => by funext s; simp only [Pi.add_apply]; split_ifs <;> simp,
      fun m s hs => if_neg hs, fun m hm => funext fun s => by
        show (if s ∈ Set.range F.zslot then m s else 0) = m s
        split_ifs with e; exacts [rfl, (hm s e).symm]⟩
theorem splits_held (ok : F.Ok) (s : F.Sketch) (L : F.Layout) (ρ : Rg) (x : F.setting.Held ρ) : Splits ((s.program L).held x) := by
  cases x with
  | prog x => exact splits ok ρ _
  | seed | root | iota => exact splits ok ρ .laned
  | blind => exact splits ok ρ .plain
  | last => exact splits_whole {F.base}
  | _ => exact splits_whole univ

/-- Forms and sums of the sketch have fewer than K terms. -/
def Short (s : F.Sketch) (K : ℕ) : Prop :=
  (∀ ρ x h m o, s.made ρ x = some (h, m, o) → match m with
    | .gate _ φ => φ.length < K | .sums _ g => ∀ a l, g a = some l → l.length < K | _ => True) ∧
  ∀ ρ l u, s.lift ρ l = some u → ∀ φ ∈ u.form, φ.length < K
theorem Short.rows {s : F.Sketch} {K : ℕ} (h : Short s K) (h2 : 2 ≤ K) (hσ : Fintype.card F.σ ≤ K) (L : F.Layout) (ρ y z) :
    ((s.program L).row (ρ := ρ) y z).length ≤ K := by
  refine row_length h2 hσ (fun ρ v u e => ?_) h.2 (fun ρ e => ?_) ρ y z
  swap
  · cases ρ <;> try exact e.elim
    simp only [Sketch.program, Sketch.further]
    split
    · rename_i g _ hm
      split_ifs
      · cases hl : g (F.base, F.lane F.first .long)
        exacts [Nat.zero_le _, by simpa using h.1 _ _ _ _ _ hm _ _ hl]
      · exact Nat.zero_le _
    · exact Nat.zero_le _
  rcases hm : s.made ρ v.1 with _ | ⟨sh, m | ⟨r, φ⟩ | ⟨r, g⟩, o⟩ <;> simp only [Sketch.program, hm, reduceCtorEq] at e
  · split_ifs at e; cases e
    simpa [Program.reads, Sketch.program, hm] using h.1 ρ _ _ _ _ hm
  · obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 e
    exact h.1 ρ _ _ _ _ hm _ _ hl

/-- The frame has room for weights, entries, streams and lists, and its keys are those of pairs. -/
structure Roomy (F : Frame p) (K L : ℕ) : Prop where
  levels : 1 ≤ L ∧ L ≤ F.top ∧ 2 ≤ K ∧ Fintype.card F.σ ≤ K ∧ p.N ≤ 256
  names : ∀ ρ, Fintype.card (F.setting.Row ρ) ≤ Fintype.card F.A ∧ 2 * Fintype.card (F.setting.Held ρ) ≤ Fintype.card F.A ∧
    Fintype.card (F.setting.Row ρ) * K + 2 ≤ 8 ^ L
  short : ∀ o s, F.sketch o = some s → Short s K
  streams : ∃ (key : p.Party → p.Party → F.Key) (read : F.St →+ Fin 256 → p.Party → p.Party → F.setting.Drafts) (pack : _ →+ F.Listed) (unpack : F.Listed →+ _),
    (∀ j l, F.members (key j l) = {j, l}) ∧ Surjective read ∧ LeftInverse unpack (pack : (Fin 256 → p.Party → p.Party → F.setting.Drafts) → _)
theorem exists_layout (hl : LayoutExists) (hs : SupplyExists) (ok : F.Ok) {K n : ℕ} (room : Roomy F K n) (hA : Nonempty F.A) (dl) {o s} (e : F.sketch o = some s) :
    ∃ L : F.Layout, let P := s.program L; P.Good ∧ OnPairs dl P ∧ ∀ C', #C' = p.f → P.Shifts C' := by
  obtain ⟨a⟩ := hA
  let L₀ : F.Layout := ⟨0, 0, fun _ _ => (a, none), 0, fun _ _ => (a, none), 0, fun _ => [], 0, fun _ _ => none, 0, 0⟩
  obtain ⟨Q, hQ⟩ := hl F.setting (s.program L₀) K n room.levels.1 room.levels.2.1 room.names
    ((room.short o s e).rows room.levels.2.2.1 room.levels.2.2.2.1 L₀)
  let L₁ : F.Layout := ⟨0, 0, Q.pair, Q.scale, Q.formPair, Q.formScale, Q.blocks, Q.entry, Q.lead, Q.atX, Q.atY⟩
  have good (d l) : (s.program { L₁ with draft := d, list := l }).Good :=
    have z := Over.sane_sketch' ok e { L₁ with draft := d, list := l }
    ⟨z.depth, z.wires, z.values, z.covers, z.lifts, fun ρ _ => hQ ρ, Rules.backed ok e _⟩
  obtain ⟨key, read, pack, unpack, hk, hr, hp⟩ := room.streams
  obtain ⟨d, l, h1, h2⟩ := hs F.setting (s.program L₁) key read pack unpack ok.engine (good 0 0)
    (by simpa using room.levels.2.2.2.2) hk hr hp (splits_held ok s L₁) (fun
      | .bit => .inl ⟨1, F.downS.size.2.2⟩ | .short => .inl ⟨_, F.downS.size.1⟩ | .long => .inl ⟨_, F.downL.size.1⟩
      | .res => .inr (by rw [show (F.setting.kind .res).N = Common.q from ok.residues.1]; norm_num [Common.q])) dl
  exact ⟨{ L₁ with draft := d, list := l }, good d l, h1, h2⟩
/-- One family of layouts serves all sets C'. -/
theorem exists_rules (hl : LayoutExists) (hs : SupplyExists) (ok : F.Ok) {K n : ℕ} (room : Roomy F K n) (hA : Nonempty F.A) (dl) :
    ∃ X : F.Rules, (∀ o P, X.program o = some P → P.Good ∧ OnPairs dl P) ∧ ∀ C', #C' = p.f → X.Ok C' := by
  have : ∀ o : F.Order, ∃ L : F.Layout, ∀ s, F.sketch o = some s → let P := s.program L; P.Good ∧ OnPairs dl P ∧ ∀ C', #C' = p.f → P.Shifts C' := fun o => by
    rcases e : F.sketch o with _ | s
    · obtain ⟨L, -⟩ := exists_layout hl hs ok room hA dl (o := .first) rfl
      exact ⟨L, fun _ h => nomatch h⟩
    · obtain ⟨L, h⟩ := exists_layout hl hs ok room hA dl e
      exact ⟨L, fun _ h' => by cases h'; exact h⟩
  choose X hX using this
  refine ⟨X, fun o P h => ?_, fun C' c o P h => ?_⟩ <;> obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
  exacts [⟨(hX o s hs).1, (hX o s hs).2.1⟩, ⟨(hX o s hs).2.2 C' c, (hX o s hs).1.checks⟩]

end LargeTables.Witness
