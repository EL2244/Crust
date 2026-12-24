import Graupel.Adaptive.Keygen.Proof.NetBack.Carries.Flow
import Graupel.Adaptive.Keygen.Proof.Back.Gathers.Ties
import Graupel.Adaptive.Keygen.Proof.Net.Rounds
/-! # The pads that carry the move: the two games in a common form -/
noncomputable section
namespace Graupel.Adaptive.Keygen.NetBack.Carry
open Classical Finset Function Common Common.Threshold
open Moulin.Engine (Crs Trapdoor Echo Coins Body)
open Graupel.Keygen.Whole (Names Padded View Halves Public Stream honest lead)
open Graupel.Keygen.Whole.Start (merge merge_left merge_right)
open Net (Seat Base World Opens Tosses)
open Back.Gather (Low low offing Ans lift)
open Back.Gather.Carry (Host pads pads_left reply_mem)
open Pads (Edge)

abbrev Kept := Back.Gather.Carry.Drawn

/-! ## Private tables -/
section
variable {Q Z σ α : Type} {R : Q → Type} {V : Z → Type} (g : (x : Q) → σ → PMF (R x × σ)) (ν : (z : Z) → PMF (V z))
theorem keeps_left (x) (u : Tab V × σ) : under g (keeps ν) (.inl x) u = (g x u.2).map fun r => (r.1, u.1, r.2) := by
  simp only [under, keeps, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem keeps_right (z) (u : Tab V × σ) : under g (keeps ν) (.inr z) u = (ro ν z u.1).map fun r => (r.1, r.2, u.2) := by
  rcases e : u.1 z with _ | v
  · rw [ro_none _ e]; simp only [under, keeps, e, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
  · rw [ro_some _ e]; simp only [under, keeps, e, lawWith_pure, PMF.pure_map]
theorem law_below (p : Prog Q R α) (X : Tab V) (l : σ) : lawWith (under g (keeps ν)) (p.via fun z => call (Sum.inl z)) (X, l) =
    (lawWith g p l).map fun r => (r.1, X, r.2) := by
  rw [lawWith_via]
  exact (lawWith_abs (h := g) (fun l => (X, l)) (fun x l => by rw [lawWith_call, keeps_left]) p l).symm
theorem law_above (p : Prog Z V α) (X : Tab V) (l : σ) : lawWith (under g (keeps ν)) (p.via fun z => call (Sum.inr z)) (X, l) =
    (lawWith (ro ν) p X).map fun r => (r.1, r.2, l) := by
  rw [lawWith_via]
  exact (lawWith_abs (h := ro ν) (fun X => (X, l)) (fun x X => by rw [lawWith_call, keeps_right]) p X).symm
variable {Z' : Type} {V' : Z' → Type} (ν' : (z : Z') → PMF (V' z))
theorem ro_left (z) (t : Tab V) (t' : Tab V') : ro (laws ν ν') (.inl z) (merge t t') = (ro ν z t).map fun r => (r.1, merge r.2 t') := by
  have := Keygen.Whole.Start.law_left (laws ν ν') (call z) t t'
  rwa [via_call, lawWith_call, lawWith_call] at this
theorem ro_right (z) (t : Tab V) (t' : Tab V') : ro (laws ν ν') (.inr z) (merge t t') = (ro ν' z t').map fun r => (r.1, merge t r.2) := by
  rcases e : t' z with _ | v
  · rw [ro_none _ e, ro_none (laws ν ν') (z := .inr z) e, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun y => congrArg (y, ·) (merge_right (i := fun _ _ => propDecidable _) t t' z (some y)).symm)
  · rw [ro_some _ e, ro_some (laws ν ν') (z := .inr z) e, PMF.pure_map]
theorem law_far (p : Prog Z' V' α) (t : Tab V) (t' : Tab V') (l : σ) :
    lawWith (under g (keeps (laws ν ν'))) (p.via fun z => call (Sum.inr (Sum.inr z))) (merge t t', l) =
      (lawWith (ro ν') p t').map fun r => (r.1, merge t r.2, l) := by
  rw [lawWith_via]
  exact (lawWith_abs (h := ro ν') (fun t' => (merge t t', l)) (fun z t' => by
    rw [lawWith_call, keeps_right, ro_right, PMF.map_comp]; rfl) p t').symm
end

variable {T N : ℕ} {loads : Table → Prop} {D : Tape} {E : Evaluator} {F : Primitives E} {n : ℕ} {h : Seat N} {U : Back.Under T N F}
  {P : Public} {d : Keygen.Whole.Drawn} {b : Halves} {o : Padded} {s : Crs (Base N)} {π : Trapdoor (Base N)}

/-! ## The later game -/
variable (h loads U P d b o) in
/-- The parties' own code, where h adds o in round 23. -/
def own : Host T N D F (Desk D × Low U) := fun x t =>
  (lawWith (low U) (offing h.party loads D P d b o x (true, t.1)) t.2).map fun r => (r.1.1, r.1.2.2, r.2)
theorem offing_zero (x k) : offing h.party loads D P d b 0 x k = Back.acting T N loads D F P d b x k := by
  rcases x with (x | z | ⟨i, r, O, u⟩ | i) | σ <;> try rfl
  refine (congrArg (· <$> _) (funext fun y => ?_)).trans (id_map _)
  obtain ⟨_ | m, y⟩ := y
  · rfl
  refine congrArg (fun m => (some m, y)) ?_
  unfold Back.Gather.shifted
  split_ifs <;> first | rfl | exact congrArg (fun p => ({ m with padded := p } : Keygen.Whole.Message)) (add_zero _)
theorem acting_true (x k l) : ∀ r ∈ (lawWith (low U) (Back.acting T N loads D F P d b x (true, k)) l).support, r.1.2.1 = true := by
  intro r hr
  rcases x with (x | z | ⟨i, y, O, u⟩ | i) | σ
  · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hr; rfl
  · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hr; rfl
  · exact (reply_mem hr).2.1
  · change r ∈ (lawWith _ (ite (N ≤ i.val) _ _) l).support at hr
    by_cases lt : N ≤ i.val
    · rw [if_pos lt] at hr; rw [mem_lawWith_pure.1 hr]
    · rw [if_neg lt] at hr; obtain ⟨⟨_ | _, _⟩, -, rfl⟩ := mem_lawWith_map.1 hr <;> rfl
  · rw [show r = _ from mem_lawWith_pure.1 hr]
/-- The pads over H, where S is added to each pad. -/
def moving {τ : Type} (S : Edge → Padded) (H : Host T N D F τ) : (z : (Call T N F ⊕ Names) ⊕ Edge) → Kept × τ →
    PMF (Two (Ans T N D F) (fun _ => Padded) z × Kept × τ)
  | .inl x, u => pads H (.inl x) u
  | .inr z, u => (pads H (.inr z) u).map fun r => (r.1 + S z, r.2)
variable (U) in
abbrev wide := under (low U) (keeps (laws (fun _ : Edge => unif Padded) fun _ : Echo × Net.Digest N => unif (Coins (Base N))))
theorem right_later (x) (u : Stage N D) (tb : Kept) (τ : Tosses N) (l : Low U) :
    lawWith (wide U) (later T N loads D F P d b o x u) (merge tb τ, l) =
      (lawWith (moving (fun z => u.took z.1 • added u.move z.2.1 z.2.2) (own loads h U P d b 0))
        (Pads.answer T N D F (Back.carry N o) x u.cover) (tb, u.desk, l)).map fun r =>
          ((r.1.1, { u with cover := r.1.2, desk := r.2.2.1 }), merge r.2.1 τ, r.2.2.2) := by
  rw [later, lawWith_map, lawWith_serve, ← lawWith_abs (fun v : Kept × Desk D × Low U => ((true, v.2.1), merge v.1 τ, v.2.2))
    (h := moving (fun z => u.took z.1 • added u.move z.2.1 z.2.2) (own loads h U P d b 0)) ?_ _ (tb, u.desk, l), PMF.map_comp, PMF.map_comp]
  · rfl
  rintro (y | z) ⟨tb, k, l⟩
  · simp only [moving, pads_left, own, offing_zero, law_below, PMF.map_comp]
    refine bind_congr_support _ fun r hr => congrArg PMF.pure ?_
    obtain ⟨⟨a, c, k'⟩, l'⟩ := r
    obtain rfl : c = true := acting_true _ _ _ _ hr
    rfl
  · simp only [moving, pads, keeps_right, lawWith_map, lawWith_call, ro_left, PMF.map_comp]; rfl
variable (h loads n U P d b o s π) in
/-- The game in the cell, as one host. -/
def left := under (under (under (mid U) (owned T N loads D F n h P d b o s π)) (keeps fun _ : Edge => unif Padded)) (Net.Padded.answer T N D F)
theorem left_lifted {α : Type} (p : Pads.Under T N D F α) (tb w f g k τ) (l : Low U) :
    lawWith (under (under (mid U) (owned T N loads D F n h P d b o s π)) (keeps fun _ : Edge => unif Padded)) (Net.Padded.lifted T N D F p)
      (tb, (w, f, g, k), τ, l) = (lawWith (pads (own loads h U P d b o)) p (tb, k, l)).map fun r =>
        (r.1, r.2.1, (w, f, g, r.2.2.1), τ, r.2.2.2) := by
  rw [Net.Padded.lifted, lawWith_via]
  refine (lawWith_abs (h := pads (own loads h U P d b o)) (fun v => (v.1, (w, f, g, v.2.1), τ, v.2.2)) ?_ p (tb, k, l)).symm
  rintro ((x | σ) | z) ⟨tb, k, l⟩
  · rw [lawWith_call, keeps_left, pads_left]
    simp only [under, owned, netted, mid, lawWith_map]
    erw [law_below]
    simp only [own, lawWith_map, PMF.map_comp]; rfl
  · rw [pads_left]; exact (PMF.map_comp ..).trans ((PMF.map_comp ..).trans (PMF.pure_map ..))
  · rw [lawWith_call, keeps_right, pads, keeps_right, PMF.map_comp]; rfl

/-! ## The moves of the engine -/
abbrev Tossing (N : ℕ) := Prog (Echo × Net.Digest N) fun _ => Coins (Base N)
theorem settle_passed {w : World N} {j i y p r} (hr : r ∈ (settle w j i y p).support) : r.2.passed = w.passed := by
  obtain ⟨⟨(_ | _) | _, _⟩, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr <;> rfl
theorem reply_via {Q : Type} {R : Q → Type} (g : (z : Echo × Net.Digest N) → Prog Q R (Coins (Base N))) (C y w) :
    Net.engine N n C (fun e y => g (e, Net.root y)) (fun _ _ w => pure (none, w)) (fun j i r x a w => sample (goes N j i r x a w)) (.inr y) w =
      (Net.engine N n C (fun e y => call (e, Net.root y)) (fun _ _ w => pure (none, w)) (fun j i r x a w => sample (goes N j i r x a w))
        (.inr y) w : Tossing N _).via g := by
  obtain ⟨j, i, r, x⟩ := y
  simp only [Net.engine]
  cases (w.runs j)[i]?.filter fun _ => j.party ∉ C
  · rfl
  rename_i a
  simp only [Option.elim_some]
  cases a.wait
  · rfl
  rename_i y
  simp only [Option.elim_some]
  split_ifs
  · cases y.1.filter Opens <;> simp only [Option.elim_none, Option.elim_some, via_bind, via_call, via_sample, pure_bind]
  · rfl
theorem reply_passed {C y} {w : World N} {τ r} (hr : r ∈ (lawWith (ro fun _ => unif _) (Net.engine N n C (fun e y => call (e, Net.root y))
    (fun _ _ w => pure (none, w)) (fun j i r x a w => sample (goes N j i r x a w)) (.inr y) w : Tossing N _) τ).support) :
    r.1.2.passed = w.passed := by
  obtain ⟨j, i, y, x⟩ := y
  simp only [Net.engine] at hr
  generalize ((w.runs j)[i]?.filter fun _ => j.party ∉ C) = a at hr
  rcases a with _ | a
  · rw [show r = _ from mem_lawWith_pure.1 hr]
  simp only [Option.elim_some] at hr
  generalize a.wait = e at hr
  rcases e with _ | e
  · rw [show r = _ from mem_lawWith_pure.1 hr]
  simp only [Option.elim_some] at hr
  split_ifs at hr
  · obtain ⟨_, -, hr⟩ := mem_lawWith_seq.1 hr
    exact settle_passed (mem_lawWith_sample.1 hr).1
  · rw [show r = _ from mem_lawWith_pure.1 hr]; rfl
/-- A move of the engine is one program on the tosses in both games, and it passes no session. -/
theorem turn (x : Net.Move T N F) (a : ∀ y, x ≠ .base y) (a' : ∀ y, x ≠ .pass y) (C : Finset Party) (w : World N) (f : Firsts N) :
    ∃ q : Tossing N (x.Ans T N D F × World N × Firsts N), (∀ τ, ∀ r ∈ (lawWith (ro fun _ => unif _) q τ).support, r.1.2.1.passed = w.passed) ∧
      (∀ u : Bool × Desk D, u.2.fallen = C → owned T N loads D F n h P d b o s π x (w, f, u) =
        (fun r => (r.1, r.2.1, r.2.2, u)) <$> q.via fun z => call (Sum.inr z)) ∧
      ∀ u : Stage N D, u.world = w → u.firsts = f → u.desk.fallen = C → answer T N loads D F n P d b o s π (· = h) (.inl x) u =
        (fun r => (r.1, { u with world := r.2.1, firsts := r.2.2 })) <$> q.via fun z => call (Sum.inr (Sum.inr z)) := by
  rcases x with x | j | ⟨j, i, r, x⟩ | ⟨e, y⟩ | y | j
  · exact (a _ rfl).elim
  · refine ⟨if j.party ∉ C ∧ (w.runs j).length < n then (fun r => (r.2.1, r.2.2, update f j (f j ++ [r.1]))) <$>
      sample (begin N s j (w.runs j).length (w.fresh j)) else pure (none, w, f), fun τ r hr => ?_, ?_, ?_⟩
    · split_ifs at hr
      · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
        obtain ⟨⟨_ | _, _⟩, -, m⟩ := (PMF.mem_support_bind_iff ..).1 (mem_lawWith_sample.1 hy).1
        · obtain ⟨z, m, e⟩ := (PMF.mem_support_map_iff ..).1 m
          exact (congrArg (·.2.2.passed) e).symm.trans (settle_passed m)
        · exact congrArg (·.2.2.passed) ((PMF.mem_support_pure_iff ..).1 m)
      · rw [mem_lawWith_pure.1 hr]
    · rintro u rfl; simp only [owned, netted]; split_ifs <;> rfl
    · rintro u rfl rfl rfl; simp only [answer]; split_ifs <;> rfl
  · refine ⟨(fun r => (r.1, r.2, f)) <$> Net.engine N n C (fun e y => call (e, Net.root y)) (fun _ _ w => pure (none, w))
      (fun j i r x a w => sample (goes N j i r x a w)) (.inr (j, i, r, x)) w, fun τ r hr => ?_, ?_, ?_⟩
    · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr; exact reply_passed hy
    · rintro u rfl
      rw [via_map, Functor.map_map, ← reply_via]; rfl
    · rintro u rfl rfl rfl
      rw [via_map, Functor.map_map, ← reply_via]; rfl
  · refine ⟨if Opens e ∧ w.Opened C e y then (fun x => (some x, w, f)) <$> call (e, Net.root y) else pure (none, w, f), fun τ r hr => ?_, ?_, ?_⟩
    · split_ifs at hr
      · obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 hr; rfl
      · rw [mem_lawWith_pure.1 hr]
    · rintro u rfl; simp only [owned, netted]; split_ifs <;> rfl
    · rintro u rfl rfl rfl; simp only [answer]; split_ifs <;> rfl
  · exact (a' _ rfl).elim
  · exact ⟨pure (if j.party ∈ C then w.tape j else [], w, f), fun τ r hr => by rw [mem_lawWith_pure.1 hr],
      by rintro u rfl; rfl, by rintro u rfl rfl rfl; rfl⟩
end Graupel.Adaptive.Keygen.NetBack.Carry
