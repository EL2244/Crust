import Gyre.Async.Quantum.Proof.Hashed.RoomLift
import Gyre.Async.Quantum.Proof.Hashed.RoomSim
open Gyre.Async.Hashed.Near Common Common.Coin
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Gyre.Async.Coupling Classical Filter
open Gyre.Async.Base.Cover (Loc near read_near finite_range)
open Gyre.Async.Fallback.Cover (aimS aimR)
namespace Near
section Reach
variable {Q α σ T X Y : Type} {R : Q → Type} {l : Filter T} {t₀ : T} {F : (x : Q) → Set (R x)}
def reach (k : (x : Q) → σ → R x × σ) (F : (x : Q) → Set (R x)) : Coin.Prog Q R α → σ → Set (Option Q × σ)
  | .ret _, s => {(none, s)}
  | .coin _ c, s => ⋃ i, reach k F (c i) s
  | .ask x c, s => insert (some x, s) (reach k F (c (k x s).1) (k x s).2 ∪ ⋃ r ∈ F x, reach k F (c r) s)
theorem reach_finite (hF : ∀ x, (F x).Finite) (k : (x : Q) → σ → R x × σ) : ∀ (p : Coin.Prog Q R α) s, (reach k F p s).Finite
  | .ret _, _ => Set.finite_singleton _
  | .coin _ c, s => Set.finite_iUnion fun i => reach_finite hF k (c i) s
  | .ask x c, s => ((reach_finite hF k (c _) _).union ((hF x).biUnion fun r _ => reach_finite hF k (c r) s)).insert _
theorem reach_loc (hF : ∀ x, (F x).Finite) {k : T → (x : Q) → σ → R x × σ} (hk : ∀ x s, Loc l t₀ fun t => k t x s) :
    ∀ (p : Coin.Prog Q R α) s, Loc l t₀ fun t => reach (k t) F p s
  | .ret _, _ => .const _
  | .coin _ c, s => (Loc.pi fun i => reach_loc hF hk (c i) s).comp Set.iUnion
  | .ask x c, s => by
    refine Loc.comp₂ (fun a b => insert (some x, s) (a ∪ b))
      (Loc.app (fun t (r : R x × σ) => reach (k t) F (c r.1) r.2) (hk x s) (reach_loc hF hk _ _)) ?_
    filter_upwards [Loc.set (hF x) fun r _ => reach_loc hF hk (c r) s] with t e
    exact Set.iUnion₂_congr e
theorem reach_start (k : (x : Q) → σ → R x × σ) : ∀ (p : Coin.Prog Q R α) s, ∃ o, (o, s) ∈ reach k F p s
  | .ret _, _ => ⟨none, rfl⟩
  | .coin _ c, s => (reach_start k (c 0) s).imp fun _ h => Set.mem_iUnion.2 ⟨0, h⟩
  | .ask x _, _ => ⟨some x, Set.mem_insert _ _⟩
theorem along_of (D : Link.Look X Y Q R σ) (o : Q → Bool) (S : Finset X) (h : X → Y) : ∀ (p : Coin.Prog Q R α) s U,
    (∀ v ∈ reach (D.kept o h) F p (s, U), (∀ x ∈ v.1, ∀ y ∈ D.point x, y ∈ S) ∧ ∀ y ∈ v.2.2, y ∈ S) → D.Along o S h (ofCoins p) s
  | .ret _, _, _, _ => trivial
  | .coin _ c, s, U, e => fun i _ => along_of D o S h (c i) s U fun v hv => e v (Set.mem_iUnion.2 ⟨i, hv⟩)
  | .ask x c, s, U, e => by
    have next := fun v hv => e v (Set.mem_insert_of_mem _ (Set.mem_union_left _ hv))
    refine ⟨?_, along_of D o S h _ _ _ next⟩
    split_ifs with ho
    · exact (e _ (Set.mem_insert _ _)).1 x rfl
    · obtain ⟨y, hy⟩ := reach_start (F := F) (D.kept o h) (c (D.kept o h x (s, U)).1) (D.kept o h x (s, U)).2
      exact fun z hz => (next _ hy).2 z (by rw [Link.Look.kept, if_neg ho]; exact List.mem_append_left _ hz)
end Reach
variable {L : Type} [Field L] [Algebra Fq L]
theorem within_of {σ α : Type} {F} {k k' : (x : Call (V L)) → σ → x.Reply × σ} {C : Finset (Call (V L))}
    (hk : ∀ x s, k' x s = k x s ∨ ∃ r ∈ F x, k' x s = (r, s)) : ∀ (p : Coin.Prog (Call (V L)) Call.Reply α) s,
    (∀ v ∈ reach k F p s, ∀ x ∈ v.1, x ∈ C) → Within C k' p s
  | .ret _, _, _ => trivial
  | .coin _ c, s, e => fun i => within_of hk (c i) s fun v hv => e v (Set.mem_iUnion.2 ⟨i, hv⟩)
  | .ask x c, s, e => by
    refine ⟨e _ (Set.mem_insert _ _) x rfl, ?_⟩
    rcases hk x s with e1 | ⟨r, hr, e1⟩ <;> rw [e1]
    · exact within_of hk _ _ fun v hv => e v (Set.mem_insert_of_mem _ (Set.mem_union_left _ hv))
    · exact within_of hk _ _ fun v hv => e v (Set.mem_insert_of_mem _ (Set.mem_union_right _ (Set.mem_biUnion hr hv)))
theorem lists_finite {β : Type} {A : Set β} (hA : A.Finite) (b : ℕ) : {l : List β | (∀ y ∈ l, y ∈ A) ∧ l.length ≤ b}.Finite := by
  have := hA.to_subtype
  refine ((List.finite_length_le A b).image (List.map Subtype.val)).subset fun l ⟨h1, h2⟩ => ⟨l.attachWith _ h1, ?_, ?_⟩
  · simpa using h2
  · simp
variable [Fintype L]
theorem alike_finite (x : In (V L)) : {x' | Alike x x'}.Finite := by
  cases x
  case leaf a d =>
    refine (Set.finite_range fun κ : V L => In.leaf { a with part := κ } d).subset fun x' h => ?_
    cases x'
    case leaf b e =>
      refine ⟨b.part, congrArg₂ In.leaf ?_ h.2⟩
      cases a; cases b
      simpa using h.1
    all_goals exact h.elim
  case vec y e =>
    refine (((List.finite_length_eq (V L) e.1.length).prod ((Set.finite_singleton 0).insert e.2)).image (In.vec y)).subset fun x' h => ?_
    cases x'
    case vec y' e' => exact ⟨e', ⟨h.2.1.symm, h.2.2⟩, by rw [h.1]⟩
    all_goals exact h.elim
  all_goals exact Set.finite_empty.subset fun _ h => h.elim
def fakes : (x : Call (V L)) → Set x.Reply | .act .. => {none} | _ => Set.univ
theorem fakes_finite (x : Call (V L)) : (fakes x).Finite := by
  cases x
  case act => exact Set.finite_singleton _
  all_goals exact Set.finite_univ
inductive Kx (L : Type) | t (x : Place (V L)) | h (x : In (V L)) | r (x : SaltName (V L)) | p (x : PadName L)
abbrev Kx.Ans : Kx L → Type | .t _ => V L | .h _ => Hashed.Ans L | .r _ => Fin (2 ^ 256) | .p _ => V L
instance (i : Kx L) : Finite i.Ans := by cases i <;> infer_instance
def pack {I : Idx L} (ω : Ω I) (h : In (V L) → Ans L) : (i : Kx L) → i.Ans
  | .t x => ω.τ x | .h x => h x | .r x => table I.R ω.1.2.2.2.2.1 x | .p x => ω.π x
variable (E : Coupling.Env L) (H : Bytes → Common.Out)
def kz (z : (i : Kx L) → i.Ans) :=
  (look E.p E.u H (fun x => z (.t x)) (fun x => (z (.r x)).val) (fun x => z (.p x)) fun _ _ _ => True).kept oracle fun x => z (.h x)
def data (ls : List (Act ℕ (V L) × Way (V L))) (z : (i : Kx L) → i.Ans) :
    List (In (V L)) × Finset (In (V L) × Ans L) × List (Act ℕ (V L)) :=
  let S : Scene L := ⟨E.p, E.u, H, fun x => z (.h x), fun x => z (.t x), fun x => (z (.r x)).val, fun x => z (.p x), ls⟩
  ((S.at' ls.length).2, S.D, S.acts ls.length)
theorem data_finite (ls) : (Set.range (data E H ls)).Finite := finite_range fun z₀ => by
  have h1 (x) := read_near z₀ (.h x)
  have h2 (x) := read_near z₀ (.t x)
  have h3 (x) := (read_near z₀ (.r x)).comp Fin.val
  have h4 (x) := read_near z₀ (.p x)
  exact Loc.comp₂ Prod.mk ((at_loc E.p E.u H ls h1 h2 h3 h4 _).comp Prod.snd)
    (Loc.comp₂ Prod.mk (D_loc E.p E.u H ls h1 h2 h3 h4) (acts_loc E.p E.u H ls h1 h2 h3 h4 _))
theorem scene_pack {I : Idx L} {T} (w : Wide I T) (ls) : scene E w ls = ⟨E.p, E.u, I.H, fun x => pack w.1 w.h (.h x),
    fun x => pack w.1 w.h (.t x), fun x => (pack w.1 w.h (.r x)).val, fun x => pack w.1 w.h (.p x), ls⟩ := rfl
theorem data_pack {I : Idx L} {T} (w : Wide I T) (ls) : data E I.H ls (pack w.1 w.h) =
    (((scene E w ls).at' ls.length).2, (scene E w ls).D, (scene E w ls).acts ls.length) := by
  rw [scene_pack, data]
end Near
open Gyre.Async.Hashed.Near
variable {L : Type} [Field L] [Algebra Fq L] [Fintype L]

attribute [local irreducible] Scene.at' Scene.D Scene.acts Enough Covers CoversSim cls data in
theorem room : Room L := by
  intro E H a b _
  obtain ⟨V₀, hV₀⟩ := Cover.named (f := fun z => reach (kz E H z) fakes a (.init, []))
    (fun z₀ => reach_loc fakes_finite (fun x s => kept_loc E.p E.u (fun x => read_near z₀ (.h x)) (fun x => read_near z₀ (.t x))
      (fun x => (read_near z₀ (.r x)).comp Fin.val) (fun x => read_near z₀ (.p x)) _ x s) a _)
    fun z => reach_finite fakes_finite _ a _
  let C : Finset (Call (V L)) := V₀.biUnion fun v => v.1.toFinset
  have hA : {y : Act ℕ (V L) × Way (V L) | Call.act y.1 y.2 ∈ C}.Finite :=
    C.finite_toSet.preimage (f := fun y : Act ℕ (V L) × Way (V L) => Call.act y.1 y.2) fun _ _ _ _ e =>
      Prod.ext (Call.act.inj e).1 (Call.act.inj e).2
  let W := ((lists_finite hA b).biUnion fun ls _ => data_finite E H ls).toFinset
  choose J hJ using fun d : List (In (V L)) × Finset (In (V L) × Ans L) × List (Act ℕ (V L)) =>
    long_script ⟨{ E.p with tag := fun y => E.p.tag ((cls E.p d.2.1).sts y) }, E.u, E.dims⟩ H d.2.2
  refine ⟨C, ⟨W.biUnion (J · |>.S) ∪ C.biUnion fun x => (aimS (some (tagOf x))).toFinset, ∅, W.biUnion (J · |>.M),
      W.biUnion (J · |>.R) ∪ C.biUnion fun x => (aimR (some (tagOf x))).toFinset, W.biUnion (J · |>.P), W.biUnion (J · |>.T),
      W.biUnion (J · |>.K), W.biUnion (J · |>.C), H⟩,
    C.biUnion (fun | .hash x => {x} | _ => ∅) ∪ V₀.biUnion (·.2.2.toFinset) ∪
      W.biUnion fun d => d.1.toFinset.biUnion fun x => insert x (alike_finite x).toFinset,
    fun I T hH ⟨hS, hM, hR, hP, hT, hK, hC⟩ h0 => ?_⟩
  simp only [Finset.union_subset_iff, Finset.biUnion_subset] at hS hM hR hP hT hK hC h0
  subst hH
  have inC (z) : ∀ v ∈ reach (kz E I.H z) fakes a (.init, []), ∀ x ∈ v.1, x ∈ C := fun v hv x hx =>
    Finset.mem_biUnion.2 ⟨v, hV₀ z v hv, Option.mem_toFinset.2 hx⟩
  refine ⟨fun w => ⟨within_of (fun _ _ => .inl rfl) a _ (inC (Hashed.Near.pack w.1 w.h)), within_of (fun x s => ?_) a _ (inC (Hashed.Near.pack w.1 w.h))⟩,
    ⟨fun x hx => Cover.aimed (fun y hy => hS.2 x hx (List.mem_toFinset.2 hy)) fun y hy => hR.2 x hx (List.mem_toFinset.2 hy),
      fun w ls h1 h2 => ?_⟩, fun M ω h => along_of (F := fakes) _ _ _ _ a _ [] fun v hv => ?_⟩
  · unfold maskK
    split_ifs
    · exact .inr ⟨_, by cases x <;> trivial, rfl⟩
    · exact .inl rfl
  · have hd : data E I.H ls (Hashed.Near.pack w.1 w.h) ∈ W := (Set.Finite.mem_toFinset _).2 (Set.mem_biUnion (x := ls) ⟨h1, h2⟩ ⟨_, rfl⟩)
    rw [data_pack] at hd
    exact ⟨fun x hx => ⟨h0.2 _ hd x (List.mem_toFinset.2 hx) (Finset.mem_insert_self ..), fun x' hx' =>
        h0.2 _ hd x (List.mem_toFinset.2 hx) (Finset.mem_insert_of_mem ((Set.Finite.mem_toFinset _).2 hx'))⟩,
      hJ _ I rfl ⟨hS.1 _ hd, hM _ hd, hR.1 _ hd, hP _ hd, hT _ hd, hK _ hd, hC _ hd⟩⟩
  · refine ⟨fun x hx y hy => ?_, fun y hy => h0.1.2 v (hV₀ (Hashed.Near.pack ω h) v hv) (List.mem_toFinset.2 hy)⟩
    have := h0.1.1 x (inC (Hashed.Near.pack ω h) v hv x hx)
    cases x <;> cases hy
    exact this (Finset.mem_singleton_self _)
end Gyre.Async.Hashed
