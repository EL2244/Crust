import Selection.Proof.Sdith.Correct
import Selection.Proof.Sdith.Sketch
/-! The opened nodes are recovered from the released values. -/
namespace Selection.Sdith
open Faest Seeds
open Faest.Prog hiding pure bind
open Eval (ev ev_bind ev_pure ev_lift det_bind det_ask det_lift lift_det)
variable {P : Params} (i : Indices P) (f : Fns P) (salt : Block)

theorem det_recover (y hs nodes) : Deterministic (recover salt i y hs nodes) := by
  induction hs generalizing nodes with
  | nil => trivial
  | cons h hs ih => exact det_bind (det_nodesBelow ..) fun _ => ih _
theorem det_openedNodes (y) : Deterministic (openedNodes salt i y) := det_bind (det_recover ..) fun _ => trivial
theorem det_released (ch z) : Deterministic (released (P := P) salt ch z) := det_bind (det_nodesBelow ..) fun _ => trivial
theorem det_compactEncode (pub a row y) : Deterministic (compactEncode (P := P) pub a row y) := by
  refine det_bind (det_search _ _) fun r => ?_
  match r with
  | none => trivial
  | some (_, _) => exact det_bind (det_openedNodes ..) fun _ => det_encode ..

def Opened (u : Nat) : Prop := ∃ c ∈ i.cover, Desc c u

/-- The values `V` of open nodes follow the expansion. -/
def Grows (V : Nat → Block) : Prop := ∀ v, Opened i v →
  (ev (S := O P) f (children (V v) salt v))[0] = V (2 * v) ∧ (ev (S := O P) f (children (V v) salt v))[1] = V (2 * v + 1)

variable {i f salt} {V : Nat → Block}

theorem below_grows (hV : Grows i f salt V) (v : Nat) (hv : Opened i v) :
    (∀ x ∈ ev (S := O P) f (below salt v (V v)), x.2 = V x.1 ∧ Desc v x.1) ∧
    ∀ u < 2 * P.leaves, Desc v u → (u, V u) ∈ ev (S := O P) f (below salt v (V v)) := by
  induction hn : P.leaves - v using Nat.strongRecOn generalizing v with
  | _ n ih =>
  have ⟨c, hc, hd⟩ := hv
  rw [below]
  split
  · have l := ih _ (by omega) (2 * v) ⟨c, hc, hd.trans ((Desc.refl _).parent (by omega))⟩ rfl
    have r := ih _ (by omega) (2 * v + 1) ⟨c, hc, hd.trans ((Desc.refl _).parent (by omega))⟩ rfl
    simp only [ev_bind, ev_pure, (hV v hv).1, (hV v hv).2, List.mem_cons, List.mem_append]
    refine ⟨?_, fun u hu hd => ?_⟩
    · rintro x (rfl | hx | hx)
      · exact ⟨rfl, .refl _⟩
      · exact (l.1 x hx).imp_right (·.parent (by omega))
      · exact (r.1 x hx).imp_right (·.parent (by omega))
    · rcases hd.cases with rfl | e | e
      · exact .inl rfl
      · exact .inr (.inl (l.2 u hu e))
      · exact .inr (.inr (r.2 u hu e))
  · have := cover_range i hc
    have := hd.le
    simp only [ev_pure, List.mem_singleton]
    exact ⟨by rintro _ rfl; exact ⟨rfl, .refl _⟩, fun u hu hd => by rw [hd.eq_of_leaf (L := P.leaves) (by omega) hu]⟩

theorem foldl_keep {l : List (Nat × Block)} {u : Nat} (hl : ∀ x ∈ l, x.1 ≠ u) (a : Array Block) :
    (l.foldl (fun a (x : Nat × Block) => a.setIfInBounds x.1 x.2) a).getD u 0 = a.getD u 0 := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih =>
    rw [List.foldl_cons, ih fun y hy => hl y (by simp [hy])]
    simp [hl x (by simp)]

theorem foldl_size (l : List (Nat × Block)) (a : Array Block) :
    (l.foldl (fun a (x : Nat × Block) => a.setIfInBounds x.1 x.2) a).size = a.size := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih => rw [List.foldl_cons, ih, Array.size_setIfInBounds]

theorem nodesBelow_spec (hV : Grows i f salt V) {names : List Nat} (hn : ∀ c ∈ names, c ∈ i.cover) (a : Array Block)
    (ha : a.size = 2 * P.leaves) :
    let a' := ev (S := O P) f (nodesBelow salt (names.map fun c => (c, V c)) a)
    a'.size = 2 * P.leaves ∧
    (∀ u < 2 * P.leaves, (∃ c ∈ names, Desc c u) ∨ a.getD u 0 = V u → a'.getD u 0 = V u) ∧
    ∀ u, (∀ c ∈ names, ¬Desc c u) → a'.getD u 0 = a.getD u 0 := by
  have B c (hc : c ∈ names) := below_grows hV c ⟨c, hn c hc, .refl _⟩
  simp only [nodesBelow, ev_bind, ev_pure, ev_each]
  refine ⟨(foldl_size ..).trans ha, fun u hu h => foldl_set ?_ _ (by omega) (h.imp_left ?_), fun u h => foldl_keep ?_ _⟩
  all_goals simp only [List.map_map, List.mem_flatten, List.mem_map]
  · rintro x ⟨_, ⟨v, hv, rfl⟩, hx⟩
    exact ((B v hv).1 x hx).1
  · exact fun ⟨c, hc, hd⟩ => ⟨_, ⟨c, hc, rfl⟩, (B c hc).2 u hu hd⟩
  · rintro x ⟨_, ⟨v, hv, rfl⟩, hx⟩ rfl
    exact h v hv ((B v hv).1 x hx).2

/-- The state when the layers above `h` are done. -/
structure Done (i : Indices P) (V : Nat → Block) (h : Nat) (a : Array Block) : Prop where
  size : a.size = 2 * P.leaves
  known : ∀ c ∈ i.cover, c / 2 < P.edge h → ∀ u < 2 * P.leaves, Desc c u → a.getD u 0 = V u
  unknown : ∀ c ∈ i.cover, P.edge h ≤ c / 2 → a.getD c 0 = 0

variable (hV : Grows i f salt V) {Z : Array Block} (hZ : ∀ u < 2 * P.leaves, Opened i u → Z.getD u 0 = V u)
include hZ

theorem weighed_add {h a c} (hD : Done i V h a) (hc : c ∈ i.cover) (hl : P.inLayer h (c / 2)) :
    weighed i Z h c + weighed i a h c = ⟨V c⟩ := by
  have hr := cover_range i hc
  rw [weighed_eq i _ hc hl, weighed_eq i _ hc hl, hD.unknown c hc (inLayer_iff.1 hl).1, hZ c hr.2 ⟨c, hc, .refl _⟩,
    total_congr (g := fun n => if P.edge h + n ∈ i.paths.inner then 0 else _)]
  · exact (congrArg _ (GF.zero_add _)).trans ((GF.add_assoc ..).trans ((congrArg _ (GF.add_self _)).trans (GF.add_zero _)))
  · intro n hn
    split
    · rfl
    · rename_i hi
      have hv : P.inLayer h (P.edge h + n) := inLayer_iff.2 (by rw [Params.size] at hn; omega)
      obtain ⟨c', hc', hd⟩ := open_of_layer i hv hi
      have h1 := inLayer_range hv
      have hd' : Desc c' (2 * (P.edge h + n) + c % 2) := hd.trans ((Desc.refl _).parent (by omega))
      have h2 : c' / 2 < P.edge h := by
        have := hd.le
        have := inLayer_iff.1 hv
        cases h with
        | zero => simp at this; omega
        | succ h => rw [edge_succ, Nat.add_sub_cancel] at *; omega
      rw [hZ _ (by omega) ⟨c', hc', hd'⟩, hD.known c' hc' h2 _ (by omega) hd']

include hV

theorem recover_done (h : Nat) {a} (hD : Done i V h a) : Done i V 0 (ev (S := O P) f (recover salt i
    (i.cover.map fun c => (c, weighed i Z (heightOf P (c / 2)) c)) (List.range' 1 h).reverse a)) := by
  induction h generalizing a with
  | zero => exact hD
  | succ h ih =>
    rw [List.range'_concat, List.reverse_append, List.reverse_singleton, List.singleton_append, Nat.one_mul,
      Nat.add_comm 1 h, recover, ev_bind]
    apply ih
    have hz : (((i.cover.map fun c => (c, weighed i Z (heightOf P (c / 2)) c)).filter
        fun (c, _) => P.inLayer (h + 1) (c / 2)).map fun (c, x) => (c, (x + (List.zipWith (· * ·) (weights i (h + 1) (c / 2))
          (([0, 1].map fun b => (List.range (min (P.size (h + 1)) P.tau)).map (powerSum P a (h + 1) b)).getD (c % 2) [])).sum).val)) =
        (i.cover.filter fun c => P.inLayer (h + 1) (c / 2)).map fun c => (c, V c) := by
      rw [List.filter_map, List.map_map]
      refine List.map_congr_left fun c hc => ?_
      have ⟨hc, hl⟩ := List.mem_filter.1 hc
      have hr := inner_range i (parent_inner i hc)
      have e : ([0, 1].map fun b => (List.range (min (P.size (h + 1)) P.tau)).map (powerSum P a (h + 1) b)).getD (c % 2) [] =
          (List.range (rank P (h + 1))).map (powerSum P a (h + 1) (c % 2)) := by
        rcases Nat.mod_two_eq_zero_or_one c with e | e <;> rw [e] <;> rfl
      simp only [Function.comp] at hl ⊢
      rw [e, sum_zipWith, inLayer_unique (heightOf_spec hr.1 hr.2).2 hl]
      exact congrArg (fun x : K => (c, x.val)) (weighed_add hZ hD hc hl)
    rw [hz]
    have ⟨s1, s2, s3⟩ := nodesBelow_spec hV (names := i.cover.filter fun c => P.inLayer (h + 1) (c / 2))
      (fun c hc => (List.mem_filter.1 hc).1) a hD.size
    refine ⟨s1, fun c hc hlt u hu hd => s2 u hu ?_, fun c hc hle => (s3 c fun c' hc' hd => ?_).trans
      (hD.unknown c hc (Nat.le_trans (edge_anti P (Nat.le_succ h)) hle))⟩
    · by_cases e : c / 2 < P.edge (h + 1)
      · exact .inr (hD.known c hc e u hu hd)
      · exact .inl ⟨c, List.mem_filter.2 ⟨hc, inLayer_iff.2 ⟨by omega, hlt⟩⟩, hd⟩
    · have ⟨m, l⟩ := List.mem_filter.1 hc'
      rw [← cover_antichain i hc m hd, inLayer_iff, Nat.add_sub_cancel] at l
      omega

theorem openedNodes_phi (n) : ev (S := O P) f (openedNodes salt i ((compact P).phi (some (n, i)) (sketch P Z))) =
    i.cover.map fun c => ⟨V c⟩ := by
  have hz : i.cover.zip (i.cover.map fun c => weighed i Z (heightOf P (c / 2)) c) =
      i.cover.map fun c => (c, weighed i Z (heightOf P (c / 2)) c) := List.ext_getElem (by simp) fun _ _ _ => by simp
  rw [phi_sketch, openedNodes, ev_bind, ev_pure, hz]
  have := recover_done hV hZ P.depth (a := .replicate (2 * P.leaves) 0) ⟨by simp, fun c hc h => by
    have := cover_range i hc; rw [edge_depth] at h; omega, fun c hc _ => by simp [(cover_range i hc).2]⟩
  refine List.map_congr_left fun c hc => congrArg _ (this.known c hc ?_ c (cover_range i hc).2 (.refl _))
  have := cover_range i hc
  rw [edge_zero]; omega

omit hV hZ

def grown (i : Indices P) (f : Fns P) (salt : Block) (g : Nat → Block) (u : Nat) : Block :=
  if u ∈ i.cover then g u else if 2 ≤ u then
    (ev (S := O P) f (children (grown i f salt g (u / 2)) salt (u / 2)))[u % 2]'(Nat.mod_lt _ (by decide)) else 0

theorem grows_grown (g) : Grows i f salt (grown i f salt g) := by
  intro v ⟨c, hc, hd⟩
  have := cover_range i hc
  have := hd.le
  have hn {u} (e : u / 2 = v) : u ∉ i.cover := fun h =>
    (open_not_listed i (open_below i hc hd)).1 (e ▸ parent_inner i h)
  constructor
  · rw [grown.eq_1 i f salt g (2 * v), ite_eq_right (hn (by omega)), ite_eq_left (by omega)]; simp
  · rw [grown.eq_1 i f salt g (2 * v + 1), ite_eq_right (hn (by omega)), ite_eq_left (by omega)]
    simp [show (2 * v + 1) / 2 = v by omega]

theorem releasedDetermines : ReleasedDetermines := by
  intro P f salt ⟨n, i⟩ z hz
  obtain ⟨g, rfl⟩ := exists_map (nodup_cover i) hz
  have hg {c} (hc : c ∈ i.cover) : grown i f salt g c = g c := by rw [grown, ite_eq_left hc]
  have e : i.cover.zip (i.cover.map g) = i.cover.map fun c => (c, grown i f salt g c) :=
    List.ext_getElem (by simp) fun _ _ _ => by simp [hg]
  rw [yields_iff (det_bind (det_released ..) (det_openedNodes _ _)), ev_bind, released, ev_bind, ev_pure, e,
    openedNodes_phi (grows_grown g) fun u hu h =>
      (nodesBelow_spec (grows_grown g) (fun _ h => h) _ (by simp)).2.1 u hu (.inl h), List.map_map]
  exact List.map_congr_left fun c hc => congrArg _ (hg hc)

end Selection.Sdith
