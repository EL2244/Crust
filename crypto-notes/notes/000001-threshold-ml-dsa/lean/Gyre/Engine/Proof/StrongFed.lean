import Gyre.Engine.Statement.Strong
import Gyre.Engine.Proof.ReleaseHook
import Gyre.Engine.Proof.GyreGood
/-! # What anyone computes from the openings of a set -/
noncomputable section
namespace Gyre.Engine.Strong
open Common Gyre.Circuit Classical Finset
variable {p : Setup} {α : Type}

def isAsk {S : Type} : Circ S α → Bool | .ask .. => true | _ => false
theorem fed_run (φ : Fq → PUnit) (c : Circ Fq α) : fed (c.image φ id) c.run.1 = .ret c.run.2 := by
  induction c with
  | ret a => rfl
  | ask r k ih => exact ih _
theorem fed_take (φ : Fq → PUnit) (c : Circ Fq α) (n : ℕ) :
    isAsk (fed (c.image φ id) (c.run.1.take n)) = decide (n < c.run.1.length) := by
  induction c generalizing n with
  | ret a => cases n <;> rfl
  | ask r k ih =>
    cases n with
    | zero => rfl
    | succ n => simpa [Circ.run, Circ.image, fed] using ih _ n
theorem slice_flatMap {β γ : Type} (f : β → List γ) (L : ℕ) (l : List β) (h : ∀ x ∈ l, (f x).length = L) (i : ℕ) (hi : i < l.length) :
    ((l.flatMap f).drop (L * i)).take L = f l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x l ih =>
    have hx := h x List.mem_cons_self
    cases i with
    | zero => simp [← hx]
    | succ i =>
      rw [List.flatMap_cons, Nat.mul_succ, Nat.add_comm, ← hx, List.drop_append, List.drop_eq_nil_of_le (by omega), hx]
      simpa using ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) i (by simpa using hi)

variable (H : Bytes → Out) (E : Rho → Mat) (k : KeyDraw)
abbrev dOf (x : List Fq × Bytes) : Vec 6 Fq := fun i => x.1.getD i 0
/-- What a fresh attempt shows, and its signature. -/
def result (x : List Fq × Bytes) (δ : Draw) : Online.Shown × Option Sig :=
  outcome H (E k.2.2) k.key (dOf x) (muOf H (.of (k.2.2, E k.2.2) (image (E k.2.2) k.key)) x.2) δ
/-- The last opening of an accepted attempt. -/
def third (m : Vec 5 ℤ) : List Fq := (List.range 640).map (pack 2 1024 (modq m + const 288))
theorem opensOf_eq (x δ) : opensOf gyreGood H E k x δ = openings (dOf x) (result H E k x δ).1 :=
  congrArg Prod.fst (finish_run H (E k.2.2) k.key (dOf x) _ δ)
theorem openings_eq (d : Vec 6 Fq) (x : Online.Shown) :
    openings d x = openings d (x.1, none) ++ x.2.elim [] fun m => [third m] := by
  unfold openings
  rw [show (((x.1, none) : Online.Shown).2.elim [] fun m => [(List.range 640).map (pack 2 1024 (modq m + const 288))]) = [] from rfl,
    List.append_nil]
  rfl
theorem openings_two (d : Vec 6 Fq) (v : Online.View) : ∃ a b, openings d (v, none) = [a, b] ∧ a.length = 308 ∧ b.length = 2816 :=
  ⟨_, _, List.append_nil _, by rw [List.length_map, List.length_range], by rw [List.length_append, List.length_ofFn, List.length_ofFn]⟩
theorem third_length (m) : (third m).length = 640 := by rw [third, List.length_map, List.length_range]
theorem publicPart_eq {name : Name p} (h₁ : name.rho = k.2.2) (h₂ : name.t = image (E k.2.2) k.key) (x δ) :
    ∃ c : Circ Fq (Option Sig), publicPart H E name x = c.image (fun _ => ⟨⟩) id ∧
      c.run = (openings (dOf x) (result H E k x δ).1, (result H E k x δ).2) := by
  refine ⟨_, ?_, finish_run H (E k.2.2) k.key (dOf x) _ δ⟩
  have := (Main.natural Fq PUnit 0 rfl).2.2.2 H (E k.2.2) (image (E k.2.2) k.key) (modq k.key.1) (δ.ready (E k.2.2) (dOf x))
    (muOf H (.of (k.2.2, E k.2.2) (image (E k.2.2) k.key)) x.2)
  unfold publicPart
  rw [h₁, h₂]
  exact this
theorem accepted_eq (name : Name p) (note : Note) (o₁ o₂) : accepted H E name note o₁ o₂ = (List.range note.length).find?
    fun i => isAsk (fed (publicPart H E name (note.getD i ([], []))) (pieces o₁ o₂ i)) := by
  unfold accepted
  congr 1; funext i
  cases fed (publicPart H E name (note.getD i ([], []))) (pieces o₁ o₂ i) <;> rfl
/-- All openings of each attempt of a set, from draw number a on. -/
def fulls (δ : ℕ → Draw) (a : ℕ) (note : Note) : List (List (List Fq)) :=
  note.mapIdx fun i x => openings (dOf x) (result H E k x (δ (a + i))).1
theorem opensFrom_eq (δ : ℕ → Draw) (a note) : opensFrom H E gyreGood k δ a note = fulls H E k δ a note :=
  congrArg (note.mapIdx ·) (funext fun _ => funext fun _ => opensOf_eq H E k _ _)
attribute [local irreducible] accepted openings result third opensOf publicPart
/-- The results of the attempts of a set, from draw number a on. -/
def results (δ : ℕ → Draw) (a : ℕ) (note : Note) : List (Online.Shown × Option Sig) :=
  note.mapIdx fun i x => result H E k x (δ (a + i))
/-- The first two openings of each attempt. -/
def views (δ : ℕ → Draw) (a : ℕ) (note : Note) : List (List (List Fq)) :=
  note.mapIdx fun i x => openings (dOf x) ((result H E k x (δ (a + i))).1.1, none)
theorem flat_views (δ a note) (n : ℕ) (hn : n < 2) :
    (fulls H E k δ a note).flatMap (·.getD n []) = (views H E k δ a note).flatMap (·.getD n []) := by
  rw [List.flatMap_def, List.flatMap_def]
  congr 1
  refine List.ext_getElem (by simp only [fulls, views, List.length_map, List.length_mapIdx]) fun i h₁ h₂ => ?_
  have hi : i < note.length := by simpa only [views, List.length_map, List.length_mapIdx] using h₂
  simp only [fulls, views, List.getElem_map, List.getElem_mapIdx]
  rw [openings_eq]
  obtain ⟨a, b, e, -⟩ := openings_two (dOf note[i]) (result H E k note[i] (δ (a + i))).1.1
  rw [e]
  interval_cases n <;> rfl
theorem views_short (δ a note) : (views H E k δ a note).find? (2 < ·.length) = none := by
  rw [List.find?_eq_none]
  intro o ho
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ho
  have hi' : i < note.length := by simpa only [views, List.length_mapIdx] using hi
  simp only [views, List.getElem_mapIdx]
  obtain ⟨a, b, e, -⟩ := openings_two (dOf note[i]) (result H E k note[i] (δ (a + i))).1.1
  rw [e]; simp
theorem pieces_views (δ a note) (i : ℕ) (hi : i < note.length) :
    pieces ((views H E k δ a note).flatMap (·.getD 0 [])) ((views H E k δ a note).flatMap (·.getD 1 [])) i =
      openings (dOf note[i]) ((result H E k note[i] (δ (a + i))).1.1, none) := by
  have all (n L : ℕ) (h : ∀ a b : List Fq, a.length = 308 → b.length = 2816 → ([a, b].getD n []).length = L) :
      ∀ x ∈ views H E k δ a note, (x.getD n []).length = L := by
    intro o ho
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ho
    have hi' : i < note.length := by simpa only [views, List.length_mapIdx] using hi
    simp only [views, List.getElem_mapIdx]
    obtain ⟨a, b, e, ha, hb⟩ := openings_two (dOf note[i]) (result H E k note[i] (δ (a + i))).1.1
    rw [e]; exact h a b ha hb
  unfold pieces
  rw [slice_flatMap _ 308 _ (all 0 308 fun _ _ h _ => h) i (by simpa [views] using hi),
    slice_flatMap _ 2816 _ (all 1 2816 fun _ _ _ h => h) i (by simpa [views] using hi)]
  simp only [views, List.getElem_mapIdx]
  obtain ⟨a, b, e, -⟩ := openings_two (dOf note[i]) (result H E k note[i] (δ (a + i))).1.1
  rw [e]; rfl
theorem find_range {β : Type} (l : List β) (P : β → Bool) (Q : ℕ → Bool) (h : ∀ i (hi : i < l.length), Q i = P l[i]) :
    l.find? P = ((List.range l.length).find? Q).bind (l[·]?) := by
  induction l generalizing Q with
  | nil => rfl
  | cons x l ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.find?_cons, List.find?_cons, h 0 (by simp)]
    simp only [List.getElem_cons_zero]
    cases P x
    · rw [ih (Q ∘ Nat.succ) fun i hi => h (i + 1) (by simpa using hi), List.find?_map]
      cases (List.range l.length).find? (Q ∘ Nat.succ) <;> rfl
    · rfl
/-- The accepted attempt of a set, its last opening and its signature. -/
theorem set_facts {name : Name p} (h₁ : name.rho = k.2.2) (h₂ : name.t = image (E k.2.2) k.key) (δ a) (note : Note) :
    let o₁ := (views H E k δ a note).flatMap (·.getD 0 []); let o₂ := (views H E k δ a note).flatMap (·.getD 1 [])
    match accepted H E name note o₁ o₂ with
    | none => (fulls H E k δ a note).find? (2 < ·.length) = none
    | some i => ∃ r o, (results H E k δ a note)[i]? = some r ∧ (fulls H E k δ a note).find? (2 < ·.length) = some o ∧
        o.getD 2 [] = third (r.1.2.getD 0) ∧ i < note.length ∧
        fed (publicPart H E name (note.getD i ([], []))) (pieces o₁ o₂ i ++ [third (r.1.2.getD 0)]) = .ret r.2 := by
  intro o₁ o₂
  have len : (fulls H E k δ a note).length = note.length := by simp [fulls]
  have one (i) (hi : i < note.length) : isAsk (fed (publicPart H E name (note.getD i ([], []))) (pieces o₁ o₂ i)) =
      decide (2 < (openings (dOf note[i]) (result H E k note[i] (δ (a + i))).1).length) := by
    obtain ⟨c, e, hc⟩ := publicPart_eq H E k h₁ h₂ note[i] (δ (a + i))
    have h1 : c.run.1 = openings (dOf note[i]) (result H E k note[i] (δ (a + i))).1 := congrArg Prod.fst hc
    have h2 : c.run.1.take 2 = openings (dOf note[i]) ((result H E k note[i] (δ (a + i))).1.1, none) := by
      rw [h1, openings_eq]
      obtain ⟨a, b, e, -⟩ := openings_two (dOf note[i]) (result H E k note[i] (δ (a + i))).1.1
      rw [e]; rfl
    rw [List.getD_eq_getElem _ _ hi, e, pieces_views H E k δ a note i hi, ← h1, ← h2]
    exact fed_take _ c 2
  have key := find_range (fulls H E k δ a note) (2 < ·.length)
    (fun i => isAsk (fed (publicPart H E name (note.getD i ([], []))) (pieces o₁ o₂ i))) fun i hi => by
      rw [one i (len ▸ hi)]; simp only [fulls, List.getElem_mapIdx]
  rw [len, ← accepted_eq] at key
  split
  · rename_i h; rw [key, h]; rfl
  · rename_i i h
    have h' := h
    rw [accepted_eq] at h'
    have hi : i < note.length := List.mem_range.1 (List.mem_of_find?_eq_some h')
    have hp := List.find?_some h'
    rw [one i hi, openings_eq] at hp
    obtain ⟨c, e, hc⟩ := publicPart_eq H E k h₁ h₂ note[i] (δ (a + i))
    obtain ⟨x, y, e', -⟩ := openings_two (dOf note[i]) (result H E k note[i] (δ (a + i))).1.1
    cases hm : (result H E k note[i] (δ (a + i))).1.2 with
    | none => rw [hm, e'] at hp; simp at hp
    | some m =>
      have full : openings (dOf note[i]) (result H E k note[i] (δ (a + i))).1 = [x, y, third m] := by rw [openings_eq, hm, e']; rfl
      refine ⟨result H E k note[i] (δ (a + i)), [x, y, third m], by simp [results, hi], ?_, by rw [hm]; rfl, hi, ?_⟩
      · rw [key, h, Option.bind_some, List.getElem?_eq_getElem (len ▸ hi)]
        simp only [fulls, List.getElem_mapIdx]; rw [full]
      · rw [List.getD_eq_getElem _ _ hi, e, pieces_views H E k δ a note i hi, e', hm]
        have := fed_run (fun _ => ⟨⟩) c
        rw [hc, full] at this
        exact this
end Gyre.Engine.Strong
