import Gyre.Band.Engine.Strong.Statement
import Gyre.Band.Engine.Proof.Good
import Gyre.Engine.Proof.StrongFed
/-! # What anyone computes from the openings of a set -/
noncomputable section
namespace Gyre.Engine.BandStrong
open Common Classical Finset
open Gyre.Circuit (Circ KeyDraw)
open Gyre.Online (muOf)
open Gyre.Band (Shown)
open Gyre.Band.Engine (band openings good atLeast atLeast_run opens_eq)
open Gyre.Engine.Strong (fed pieces isAsk fed_run fed_take slice_flatMap find_range dOf)
variable {p : Setup} {α : Type}

abbrev Draw := Band.Circuit.Draw
theorem fed_width (φ : Fq → PUnit) (c : Circ Fq α) (n : ℕ) :
    width (fed (c.image φ id) (c.run.1.take n)) = (c.run.1.getD n []).length := by
  induction c generalizing n with
  | ret a => cases n <;> rfl
  | ask r k ih =>
    cases n with
    | zero => simp [Circ.run, Circ.image, fed, width, gatesOf, Gyre.Circuit.Round.value]
    | succ n => simpa [Circ.run, Circ.image, fed] using ih _ n
theorem slice_sizes {β γ : Type} (f : β → List γ) (l : List β) (L : ℕ → ℕ) (h : ∀ j (hj : j < l.length), L j = (f l[j]).length)
    (i : ℕ) (hi : i < l.length) : ((l.flatMap f).drop (∑ j ∈ range i, L j)).take (L i) = f l[i] := by
  induction l generalizing i L with
  | nil => simp at hi
  | cons x l ih =>
    have hx : L 0 = (f x).length := h 0 (by simp)
    cases i with
    | zero => simp [hx]
    | succ i =>
      rw [List.flatMap_cons, sum_range_succ', hx, Nat.add_comm _ (f x).length, List.drop_append, List.drop_eq_nil_of_le (by omega),
        Nat.add_sub_cancel_left, List.nil_append]
      exact ih (fun j => L (j + 1)) (fun j hj => h (j + 1) (by simpa using hj)) i (by simpa using hi)

variable (H : Bytes → Out) (E : Rho → Mat) (k : KeyDraw)
/-- What a fresh attempt shows, and its signature. -/
def result (x : List Fq × Bytes) (δ : Draw) : Shown × Option Sig :=
  Band.Circuit.outcome H (E k.2.2) k.key (dOf x) (muOf H (.of (k.2.2, E k.2.2) (image (E k.2.2) k.key)) x.2) δ
/-- The last opening of an accepted attempt. -/
def third (m : Vec 5 (Fin 32768)) : List Fq := List.ofFn fun i => ((m i).val : Fq)
/-- The three joint openings. -/
def front (d : Vec 6 Fq) (x : Shown) : List (List Fq) := openings d (x.1, x.2.1, none)
theorem opensOf_eq (x δ) : opensOf good H E k x δ = openings (dOf x) (result H E k x δ).1 := opens_eq H E k x δ
theorem result_open (x δ) (h : (result H E k x δ).1.2.1 = none) : (result H E k x δ).1.2.2 = none := by
  revert h
  unfold result Band.Circuit.outcome Band.shown
  dsimp only
  intro h
  rw [h]
  exact if_neg (by simp)
def pad (l : List (List Fq)) : List (List Fq) := l ++ List.replicate (3 - l.length) []
theorem pad_facts (a b : List Fq) {β γ : Type} (f : β → List Fq) (g : γ → List Fq) (o : Option β) (m : Option γ)
    (h : o = none → m = none) : ∃ c,
    pad ([a, b] ++ o.elim [] (fun o => [f o]) ++ (none : Option γ).elim [] fun m => [g m]) = [a, b, c] ∧
    pad ([a, b] ++ o.elim [] (fun o => [f o]) ++ m.elim [] fun m => [g m]) = [a, b, c] ++ m.elim [] fun m => [g m] := by
  cases o with
  | none => rw [h rfl]; exact ⟨[], rfl, rfl⟩
  | some o => cases m <;> exact ⟨f o, rfl, rfl⟩
theorem front_facts (d : Vec 6 Fq) (x : Shown) (h : x.2.1 = none → x.2.2 = none) : ∃ a b c, front d x = [a, b, c] ∧
    a.length = 308 ∧ b.length = 2816 ∧ openings d x = [a, b, c] ++ x.2.2.elim [] fun m => [third m] := by
  obtain ⟨c, h1, h2⟩ := pad_facts _ _ _ third x.2.1 x.2.2 h
  exact ⟨_, _, c, h1, by rw [List.length_map, List.length_range], by rw [List.length_append, List.length_ofFn, List.length_ofFn], h2⟩
theorem third_length (m) : (third m).length = 1280 := by rw [third, List.length_ofFn]
attribute [local irreducible] Band.Circuit.finish Circ.run Band.Circuit.openings Band.Circuit.outcome atLeast in
theorem publicPart_eq {name : Name p} (h₁ : name.rho = k.2.2) (h₂ : name.t = image (E k.2.2) k.key) (x δ) :
    ∃ c : Circ Fq (Option Sig), publicPart H E name x = c.image (fun _ => ⟨⟩) id ∧
      c.run = (openings (dOf x) (result H E k x δ).1, (result H E k x δ).2) := by
  have r := Band.Circuit.finish_run H (E k.2.2) k.key (dOf x) (muOf H (.of (k.2.2, E k.2.2) (image (E k.2.2) k.key)) x.2) δ
  have := good.finish_map Fq PUnit 0 rfl H (E k.2.2) (image (E k.2.2) k.key) (modq k.key.1) (δ.ready (E k.2.2) (dOf x))
    (muOf H (.of (k.2.2, E k.2.2) (image (E k.2.2) k.key)) x.2)
  refine ⟨atLeast 3 (Band.Circuit.finish H (E k.2.2) (image (E k.2.2) k.key) (modq k.key.1) (δ.ready (E k.2.2) (dOf x))
    (muOf H (.of (k.2.2, E k.2.2) (image (E k.2.2) k.key)) x.2)), ?_, (atLeast_run 3 _).trans (congrArg
    (fun y : List (List Fq) × Option Sig => (y.1 ++ List.replicate (3 - y.1.length) [], y.2)) r)⟩
  unfold publicPart
  rw [h₁, h₂]
  exact this
theorem accepted_eq (name : Name p) (note : Note) (o₁ o₂ o₃) : accepted H E name note o₁ o₂ o₃ = (List.range note.length).find?
    fun i => isAsk (fed (publicPart H E name (note.getD i ([], []))) (parts H E name note o₁ o₂ o₃ i)) := by
  unfold accepted
  congr 1; funext i
  cases fed (publicPart H E name (note.getD i ([], []))) (parts H E name note o₁ o₂ o₃ i) <;> rfl
/-- All openings of each attempt of a set, from draw number a on. -/
def fulls (δ : ℕ → Draw) (a : ℕ) (note : Note) : List (List (List Fq)) :=
  note.mapIdx fun i x => openings (dOf x) (result H E k x (δ (a + i))).1
theorem opensFrom_eq (δ : ℕ → Draw) (a note) : opensFrom H E good k δ a note = fulls H E k δ a note :=
  congrArg (note.mapIdx ·) (funext fun _ => funext fun _ => opensOf_eq H E k _ _)
theorem facts (x δ) : ∃ a b c, front (dOf x) (result H E k x δ).1 = [a, b, c] ∧ a.length = 308 ∧ b.length = 2816 ∧
    openings (dOf x) (result H E k x δ).1 = [a, b, c] ++ (result H E k x δ).1.2.2.elim [] fun m => [third m] :=
  front_facts _ _ (result_open H E k x δ)
attribute [local irreducible] accepted openings front result third opensOf publicPart
/-- The results of the attempts of a set, from draw number a on. -/
def results (δ : ℕ → Draw) (a : ℕ) (note : Note) : List (Shown × Option Sig) :=
  note.mapIdx fun i x => result H E k x (δ (a + i))
/-- The joint openings of each attempt. -/
def views (δ : ℕ → Draw) (a : ℕ) (note : Note) : List (List (List Fq)) :=
  note.mapIdx fun i x => front (dOf x) (result H E k x (δ (a + i))).1
theorem flat_views (δ a note) (n : ℕ) (hn : n < 3) :
    (fulls H E k δ a note).flatMap (·.getD n []) = (views H E k δ a note).flatMap (·.getD n []) := by
  rw [List.flatMap_def, List.flatMap_def]
  congr 1
  refine List.ext_getElem (by simp only [fulls, views, List.length_map, List.length_mapIdx]) fun i h₁ h₂ => ?_
  have hi : i < note.length := by simpa only [views, List.length_map, List.length_mapIdx] using h₂
  simp only [fulls, views, List.getElem_map, List.getElem_mapIdx]
  obtain ⟨a, b, c, e, -, -, e'⟩ := facts H E k note[i] (δ (a + i))
  rw [e, e', List.getD_append [a, b, c] _ _ n hn]
theorem views_short (δ a note) : (views H E k δ a note).find? (3 < ·.length) = none := by
  rw [List.find?_eq_none]
  intro o ho
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ho
  have hi' : i < note.length := by simpa only [views, List.length_mapIdx] using hi
  simp only [views, List.getElem_mapIdx]
  obtain ⟨a, b, c, e, -⟩ := facts H E k note[i] (δ (a + i))
  rw [e]; simp
theorem pieces_views (δ a note) (i : ℕ) (hi : i < note.length) :
    pieces ((views H E k δ a note).flatMap (·.getD 0 [])) ((views H E k δ a note).flatMap (·.getD 1 [])) i =
      (front (dOf note[i]) (result H E k note[i] (δ (a + i))).1).take 2 := by
  have all (n L : ℕ) (h : ∀ a b c : List Fq, a.length = 308 → b.length = 2816 → ([a, b, c].getD n []).length = L) :
      ∀ x ∈ views H E k δ a note, (x.getD n []).length = L := by
    intro o ho
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ho
    have hi' : i < note.length := by simpa only [views, List.length_mapIdx] using hi
    simp only [views, List.getElem_mapIdx]
    obtain ⟨a, b, c, e, ha, hb, -⟩ := facts H E k note[i] (δ (a + i))
    rw [e]; exact h a b c ha hb
  unfold pieces
  rw [slice_flatMap _ 308 _ (all 0 308 fun _ _ _ h _ => h) i (by simpa [views] using hi),
    slice_flatMap _ 2816 _ (all 1 2816 fun _ _ _ _ h => h) i (by simpa [views] using hi)]
  simp only [views, List.getElem_mapIdx]
  obtain ⟨a, b, c, e, -⟩ := facts H E k note[i] (δ (a + i))
  rw [e]; rfl
theorem parts_views {name : Name p} (h₁ : name.rho = k.2.2) (h₂ : name.t = image (E k.2.2) k.key) (δ a note) (i : ℕ)
    (hi : i < note.length) : parts H E name note ((views H E k δ a note).flatMap (·.getD 0 []))
      ((views H E k δ a note).flatMap (·.getD 1 [])) ((views H E k δ a note).flatMap (·.getD 2 [])) i =
      front (dOf note[i]) (result H E k note[i] (δ (a + i))).1 := by
  have len : (views H E k δ a note).length = note.length := by simp [views]
  unfold parts
  dsimp only
  rw [slice_sizes (·.getD 2 []) (views H E k δ a note) (fun j => width (fed (publicPart H E name (note.getD j ([], [])))
    (pieces ((views H E k δ a note).flatMap (·.getD 0 [])) ((views H E k δ a note).flatMap (·.getD 1 [])) j))) (fun j hj => ?_) i (len ▸ hi), pieces_views H E k δ a note i hi]
  · simp only [views, List.getElem_mapIdx]
    obtain ⟨a, b, c, e, -⟩ := facts H E k note[i] (δ (a + i))
    rw [e]; rfl
  · have hj' : j < note.length := len ▸ hj
    obtain ⟨c, e, hc⟩ := publicPart_eq H E k h₁ h₂ note[j] (δ (a + j))
    obtain ⟨x, y, z, e₁, -, -, e₂⟩ := facts H E k note[j] (δ (a + j))
    obtain ⟨t, e₂⟩ : ∃ t, openings (dOf note[j]) (result H E k note[j] (δ (a + j))).1 = [x, y, z] ++ t := ⟨_, e₂⟩
    have := fed_width (fun _ => ⟨⟩) c 2
    rw [hc, e₂] at this
    rw [List.getD_eq_getElem _ _ hj', e, pieces_views H E k δ a note j hj']
    simp only [views, List.getElem_mapIdx]
    rw [e₁]
    exact this
/-- The accepted attempt of a set, its last opening and its signature. -/
theorem set_facts {name : Name p} (h₁ : name.rho = k.2.2) (h₂ : name.t = image (E k.2.2) k.key) (δ a) (note : Note) :
    let o₁ := (views H E k δ a note).flatMap (·.getD 0 []); let o₂ := (views H E k δ a note).flatMap (·.getD 1 [])
    let o₃ := (views H E k δ a note).flatMap (·.getD 2 [])
    match accepted H E name note o₁ o₂ o₃ with
    | none => (fulls H E k δ a note).find? (3 < ·.length) = none
    | some i => ∃ r o, (results H E k δ a note)[i]? = some r ∧ (fulls H E k δ a note).find? (3 < ·.length) = some o ∧
        o.getD 3 [] = third (r.1.2.2.getD 0) ∧ i < note.length ∧
        fed (publicPart H E name (note.getD i ([], []))) (parts H E name note o₁ o₂ o₃ i ++ [third (r.1.2.2.getD 0)]) = .ret r.2 := by
  intro o₁ o₂ o₃
  have len : (fulls H E k δ a note).length = note.length := by simp [fulls]
  have one (i) (hi : i < note.length) : isAsk (fed (publicPart H E name (note.getD i ([], []))) (parts H E name note o₁ o₂ o₃ i)) =
      decide (3 < (openings (dOf note[i]) (result H E k note[i] (δ (a + i))).1).length) := by
    obtain ⟨c, e, hc⟩ := publicPart_eq H E k h₁ h₂ note[i] (δ (a + i))
    have h1 : c.run.1 = openings (dOf note[i]) (result H E k note[i] (δ (a + i))).1 := congrArg Prod.fst hc
    have h2 : c.run.1.take 3 = front (dOf note[i]) (result H E k note[i] (δ (a + i))).1 := by
      obtain ⟨a, b, c, e, -, -, e'⟩ := facts H E k note[i] (δ (a + i))
      rw [h1, e, e']; rfl
    rw [List.getD_eq_getElem _ _ hi, e, parts_views H E k h₁ h₂ δ a note i hi, ← h1, ← h2]
    exact fed_take _ c 3
  have key := find_range (fulls H E k δ a note) (3 < ·.length)
    (fun i => isAsk (fed (publicPart H E name (note.getD i ([], []))) (parts H E name note o₁ o₂ o₃ i))) fun i hi => by
      rw [one i (len ▸ hi)]; simp only [fulls, List.getElem_mapIdx]
  rw [len, ← accepted_eq] at key
  split
  · rename_i h; rw [key, h]; rfl
  · rename_i i h
    have h' := h
    rw [accepted_eq] at h'
    have hi : i < note.length := List.mem_range.1 (List.mem_of_find?_eq_some h')
    have hp := List.find?_some h'
    obtain ⟨c, e, hc⟩ := publicPart_eq H E k h₁ h₂ note[i] (δ (a + i))
    obtain ⟨x, y, z, e', -, -, full⟩ := facts H E k note[i] (δ (a + i))
    rw [one i hi, full] at hp
    cases hm : (result H E k note[i] (δ (a + i))).1.2.2 with
    | none => rw [hm] at hp; simp at hp
    | some m =>
      rw [hm] at full
      refine ⟨result H E k note[i] (δ (a + i)), [x, y, z, third m], by simp [results, hi], ?_, by rw [hm]; rfl, hi, ?_⟩
      · rw [key, h, Option.bind_some, List.getElem?_eq_getElem (len ▸ hi)]
        simp only [fulls, List.getElem_mapIdx]; rw [full]; rfl
      · rw [List.getD_eq_getElem _ _ hi, e, parts_views H E k h₁ h₂ δ a note i hi, e', hm]
        have := fed_run (fun _ => ⟨⟩) c
        rw [hc, full] at this
        exact this
end Gyre.Engine.BandStrong
