import MoulinTables.Proof.Two.Wire.Locks.Tables.Grab

/-! # The relation between the boards before and after tables, bundles and rows are drawn ahead -/
noncomputable section
namespace MoulinTables.Two.Wire.Locks.Tables
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores (coupled_binds coupled_seq coupled_maps)
open MoulinCores.Wire.Locks (Reads)
open MoulinTables.Wire.Locks (reads_couple)
variable {p : Profile} {R : Rings p} (C C' : Finset p.Party) (ω : Kept R) {α : Type}

/-- The plain values under the streams of tables and bundles. -/
def plainOf (m : Named R) (a : Name) (g : p.Party) : Garbled R := let s := hid ω a; let o := (s.1 g).2.2.2
  (fun i x => o.step i x, fun d => o.2.2 (cellAt R d), fun b l => m.rho C C' s g l b)
def knownOf (m : Named R) (a : Name) : Rows R :=
  (∑ n ∈ R.panel a ∩ C, term C' ⟨0, {}, fun _ => m, []⟩ {} 0 (0, fun _ => hid ω a) n (.commit a) (R.panel a) : (Label.commit a).Msg R).2.2
/-- The terms that complete the rows. -/
def restOf (F : Fixed R) (a : Name) (g : p.Party) : Rows R := fun t k =>
  F.1.seedAt C' (hid ω a) k (decide (F.2.2.2.2.2 t = 1)) - knownOf C C' ω F.1 a t k - ∑ n ∈ (R.panel a \ C).erase g, ω (.rows a n) t k
theorem known_eq (σ : Setting R) (a : Name) : (∑ n ∈ R.panel a ∩ C, term C' σ {} 0 (0, fun _ => hid ω a) n (.commit a) (R.panel a) :
    (Label.commit a).Msg R).2.2 = knownOf C C' ω (σ.named (.attempt a)) a := by
  unfold knownOf
  have e (f : p.Party → (Label.commit a).Msg R) (s : Finset p.Party) : (∑ n ∈ s, f n).2.2 = ∑ n ∈ s, (f n).2.2 :=
    map_sum (⟨⟨fun x => x.2.2, rfl⟩, fun _ _ => rfl⟩ : (Label.commit a).Msg R →+ Rows R) f s
  rw [e, e]; exact sum_congr rfl fun n _ => by simp only [term]
variable (R) in
/-- The spots whose points are set. -/
def Settable : Spot p → Prop
  | .first a g .. | .last a g _ | .bundle a g _ => g ∈ R.garblers a \ C' | .row a g _ k => Apart C' (R.garblers a) g ∧ k ∈ R.garblers a | _ => False
def keyOf : Spot p → Key p
  | .first a g i x => .label a g i x | .last a g d => .exit a g d | .bundle a g b => .seed a g b | .row a g t _ => .turn a g t
  | .body v _ j | .lock v _ j => .gate v.list.coin j
def pt (y : Spot p) : Hash R := Side.pointAt C C' ω {} y
abbrev Sets (R : Rings p) := (z : Hash R) → Option z.Val
/-- The cells of both sides, and the values that were set on the right. -/
structure Pair (Φ : Name → Option (Fixed R)) (σ : Sets R) (K K' : Cells R) : Prop where
  same : ∀ z, owner z = none → K z = K' z
  new : ∀ a, Φ a = none → ∀ i, K (place a i) = none ∧ K' (place a i) = none
  tied : ∀ a, ∀ F ∈ Φ a, Tied a (plainOf C C' ω F.1 a) (restOf C C' ω F a) K K'
  value : ∀ z, ∀ y ∈ σ z, Settable R C' (spotOf z) ∧ pt C C' ω (spotOf z) = z ∧ ∃ s ∈ K (.spot (spotOf z)), uncast z s = y
variable {C C' ω} {Φ : Name → Option (Fixed R)} {σ : Sets R} {K K' : Cells R}
theorem settable_owner {y : Spot p} (h : Settable R C' y) : owner (R := R) (.spot y) ≠ none := by cases y <;> first | exact h.elim | nofun
theorem Pair.keep (h : Pair C C' ω Φ σ K K') {T T' : Cells R} (e : ∀ z, owner z = none → T z = T' z)
    (o : ∀ z, owner z ≠ none → T z = K z ∧ T' z = K' z) : Pair C C' ω Φ σ T T' := by
  have n (a i) : owner (place (R := R) a i) ≠ none := by rw [owner_place]; nofun
  refine ⟨e, fun a x i => ?_, fun a F x => ?_, fun z y x => ?_⟩
  · rw [(o _ (n a i)).1, (o _ (n a i)).2]; exact h.new a x i
  · obtain ⟨w, hw⟩ := h.tied a F x
    exact ⟨w, fun i => by rw [(o _ (n a i)).1, (o _ (n a i)).2]; exact hw i⟩
  · obtain ⟨a, b, c⟩ := h.value z y x
    exact ⟨a, b, by rwa [(o _ (settable_owner a)).1]⟩
/-- Code that reads no cell of a garbler runs alike. -/
theorem Pair.reads (h : Pair C C' ω Φ σ K K') {q : Code R α} (r : Reads (owner · = none) q) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Pair C C' ω Φ σ r.2 r'.2) 1 0 (lawWith (ro Slot.law) q K) (lawWith (ro Slot.law) q K') :=
  (reads_couple r h.same).mono (fun _ _ c => ⟨c.1, h.keep c.2.1 c.2.2⟩) le_rfl le_rfl
theorem Pair.grab (h : Pair C C' ω Φ σ K K') (a : Name) (F : Fixed R) (hF : Φ a = none ∨ Φ a = some F) :
    Coupled (fun r r' => Pair C C' ω (update Φ a (some F)) σ r.2 r'.2) 1 0 (lawWith (ro Slot.law) (grabAll a) K) (lawWith (ro Slot.law) (grabAll a) K') := by
  rcases hF with e | e
  swap
  · rw [(grab_tied (h.tied a F e)).1, (grab_tied (h.tied a F e)).2, ← e, update_eq_self]; exact Coupled.pure h
  refine (grab_fresh a (plainOf C C' ω F.1 a) (restOf C C' ω F a) (h.new a e)).mono (fun r r' ⟨t, o⟩ => ?_) le_rfl le_rfl
  have n {b} (c : b ≠ a) (i) : owner (place (R := R) b i) ≠ some a := by rw [owner_place]; exact fun x => c (Option.some.inj x)
  refine ⟨fun z x => ?_, fun b x i => ?_, fun b G x => ?_, fun z y x => ?_⟩
  · have := o z (by rw [x]; nofun); rw [this.1, this.2]; exact h.same z x
  · have c : b ≠ a := by rintro rfl; simp at x
    rw [(o _ (n c i)).1, (o _ (n c i)).2]; exact h.new b (by rwa [update_of_ne c] at x) i
  · by_cases c : b = a
    · subst c; obtain rfl : F = G := by simpa using x
      exact t
    · obtain ⟨w, hw⟩ := h.tied b G (by rwa [update_of_ne c] at x)
      exact ⟨w, fun i => by rw [(o _ (n c i)).1, (o _ (n c i)).2]; exact hw i⟩
  · obtain ⟨s, b, v, hv, c⟩ := h.value z y x
    refine ⟨s, b, v, ?_, c⟩
    rw [(o _ fun q => ?_).1]; exact hv
    have : ∃ i, place (R := R) a i = .spot (spotOf z) := by
      generalize spotOf z = y at q
      cases y <;> cases q
      exacts [⟨(_, .first ..), rfl⟩, ⟨(_, .last _), rfl⟩, ⟨(_, .row ..), rfl⟩, ⟨(_, .bundle _), rfl⟩]
    obtain ⟨i, hi⟩ := this
    have := (h.new a e i).1
    rw [show K (place a i) = none ↔ K (.spot (spotOf z)) = none by rw [hi]] at this
    rw [this] at hv; cases hv
def grabs : List Name → Code R Unit | [] => pure () | a :: l => grabAll a >>= fun _ => grabs l
theorem Pair.grabs (J : Job R) (l : List Name) (h : Pair C C' ω Φ σ K K') (hF : ∀ a ∈ l, Φ a = none ∨ Φ a = some (J.fixes a)) :
    Coupled (fun r r' => Pair C C' ω (fun a => if a ∈ l then some (J.fixes a) else Φ a) σ r.2 r'.2) 1 0
      (lawWith (ro Slot.law) (grabs l) K) (lawWith (ro Slot.law) (grabs l) K') := by
  induction l generalizing Φ K K' with
  | nil => exact Coupled.pure (by simpa using h)
  | cons a l ih =>
    simp only [Tables.grabs, lawWith_seq]
    refine coupled_seq (h.grab a _ (hF a List.mem_cons_self)) fun r r' c => (ih c fun b m => ?_).mono (fun _ _ c => ?_) le_rfl le_rfl
    · by_cases e : b = a
      · subst e; simp
      · rw [update_of_ne e]; exact hF b (List.mem_cons_of_mem _ m)
    · convert c using 2 with b
      by_cases e : b = a
      · subst e; simp
      · simp [e]

variable (C C' ω) in
/-- The keys and the set points. -/
structure Keys (Φ : Name → Option (Fixed R)) (σ : Sets R) (S : Side R) : Prop where
  opened : ∀ z, σ z ≠ none → keyOf (spotOf z) ∈ S.opened
  set : ∀ y, Settable R C' y → keyOf y ∈ S.opened → σ (pt C C' ω y) ≠ none
  named : ∀ a, S.named a ≠ none → Φ a ≠ none
  knows : ∀ c ∈ S.opened, S.Knows c
theorem run_drawn {c : Slot R} {y} (h : K c = some y) : lawWith (ro Slot.law) (cell c) K = .pure (y, K) := (lawWith_call _ _ _).trans (ro_some _ h)
theorem reads_cell {c : Slot R} (h : owner c = none) : Reads (owner · = none) (cell c) := ⟨h, fun _ => trivial⟩
/-- A call of `Hash`. -/
theorem couple_hash {S : Side R} (h : Pair C C' ω Φ σ K K') (k : Keys C C' ω Φ σ S) (z : Hash R) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Pair C C' ω Φ σ r.2 r'.2 ∧ Keys C C' ω Φ σ r.1.2) 1 0 (lawWith (ro Slot.law) (hashC C C' ω z S) K)
      (lawWith (ro Slot.law) ((σ z).elim (hashC C C' ω z S) fun y => pure (y, S)) K') := by
  have plain (S' : Side R) (k' : Keys C C' ω Φ σ S') {q : Code R z.Val} (r : Reads (owner · = none) q) :
      Coupled (fun r r' => r.1 = r'.1 ∧ Pair C C' ω Φ σ r.2 r'.2 ∧ Keys C C' ω Φ σ r.1.2) 1 0 (lawWith (ro Slot.law) ((·, S') <$> q) K)
        (lawWith (ro Slot.law) ((·, S') <$> q) K') := by
    rw [lawWith_map, lawWith_map]
    exact Coupled.map ((h.reads r).mono (fun _ _ c => ⟨by rw [c.1], c.2, k'⟩) le_rfl le_rfl)
  rcases e : σ z with _ | y
  · simp only [Option.elim, hashC]
    by_cases m : (spotOf z).Mine R C' ∧ Shaped z
    swap; · simp only [if_neg m]; exact plain S k (reads_cell (c := .plain z) rfl)
    simp only [if_pos m]
    split
    · rename_i g _; exact plain { S with log := g :: S.log } ⟨k.opened, k.set, k.named, k.knows⟩ (reads_cell (c := .plain z) rfl)
    rename_i f
    by_cases t : S.pointAt C C' ω (spotOf z) = z
    swap; · simp only [if_neg t]; exact plain S k (reads_cell (c := .plain z) rfl)
    simp only [if_pos t]
    have o (g) (hg : g ∈ guesses C' z) : g.1 ∈ S.opened := by simpa using List.find?_eq_none.1 f g hg
    have no (s : Settable R C' (spotOf z)) (o : keyOf (spotOf z) ∈ S.opened) (t : pt C C' ω (spotOf z) = z) : False :=
      k.set _ s o (by rw [show σ (pt C C' ω (spotOf z)) = none ↔ σ z = none by rw [t]]; exact e)
    cases z with
    | body v i j c => exact plain S k (Reads.map _ ((reads_cell (c := .terms v i j) rfl).bind fun _ => (reads_cell (c := .point v i j) rfl).bind fun _ => trivial))
    | lock v i j c => exact plain S k (Reads.map _ (reads_cell (c := .spot (.lock v i j)) rfl))
    | first | last | bundle => exact (no m.1 (o _ (List.mem_singleton_self _)) t).elim
    | row a g n j c =>
      have q := o _ (List.mem_singleton_self _)
      have out : j ∉ R.garblers a := fun x => no ⟨m.1, x⟩ q t
      obtain ⟨F, hF⟩ := Option.ne_none_iff_exists'.1 (k.named a (k.knows _ q))
      obtain ⟨w, hw⟩ := h.tied a F hF
      obtain ⟨x, x'⟩ := hw (g, .row n j)
      have x'' : K' (.spot (.row a g n j)) = some (rowOf w g n j) := x'.trans (congrArg some (if_neg out))
      simp only [spotOf, spotC, lawWith_map]
      erw [lawWith_map, lawWith_map, run_drawn (c := .spot (.row a g n j)) x, run_drawn (c := .spot (.row a g n j)) x'']
      simp only [PMF.pure_map]
      exact Coupled.pure ⟨rfl, h, k⟩
  · obtain ⟨s, t, v, hv, c⟩ := h.value z y e
    have o := k.opened z (by rw [e]; nofun)
    have m : (spotOf z).Mine R C' ∧ Shaped z := by cases z <;> first | exact s.elim | exact ⟨s, trivial⟩ | exact ⟨s.1, trivial⟩
    have f : (guesses C' z).find? (fun g => decide (g.1 ∉ S.opened)) = none := by
      cases z <;> first | exact s.elim | simpa [guesses, keyOf, spotOf] using o
    have t' : S.pointAt C C' ω (spotOf z) = z := by cases z <;> first | exact s.elim | exact t
    have q : spotC (R := R) (spotOf z) = cell (.spot (spotOf z)) := by cases z <;> first | exact s.elim | rfl
    simp only [Option.elim, hashC, if_pos m, f, if_pos t', q, lawWith_map, run_drawn hv, PMF.pure_map, c]
    exact Coupled.pure ⟨rfl, h, k⟩

end MoulinTables.Two.Wire.Locks.Tables
