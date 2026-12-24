import Refine.Freshet.Proof.Raw.Twins
import Refine.Nilas.Proof.Raw
/-! # Values by name are values by number -/
noncomputable section
namespace Refine.Freshet.Whole.Raw
open Aeneas Aeneas.Std Common Rust freshet Spec Prepare Classical Function MeasureTheory
open Refine.Nilas (label padOfStream first)
open Refine.Nilas.Code (value)
open Refine.RangeKeys (candidate)
open Refine.RangeKeys.Spec (Vals zeros seedBytes)
open _root_.Freshet
open _root_.Freshet.Dealing (Point)
open scoped ENNReal
open Oracle
open Refine.Nilas.Raw (pin)
variable [Lock] {Y : Setting} {T T' t : Y.Table} {a : Rho × Mat} {k : Pairs Y} {κ : Fin Y.U} {l : Party Y} {c : Ask} {g : Group} {s : State Y} {S : Seats Y}
  {u : (y : Spot) → Cell Y y} {α α' : Slot Y → Part Y} {f : Prop} {i : Slot Y} {z : Point Y.G} {y : Spot}

/-! ## The game on values by seat -/
def cell (u : (y : Spot) → Cell Y y) (α : Slot Y → Part Y) (z : Point Y.G) : Block :=
  (slot z).elim (u ((spot [] z).getD ([], []))).1 fun i => (α i (tail z)).1
def table (t : Y.Table) (u : (y : Spot) → Cell Y y) (α : Slot Y → Part Y) (S : Seats Y) : Y.Table :=
  fun z => if (place S z).isSome then got z (t z) (flow (cell u α z)) else t z
def bytesAt (u : (y : Spot) → Cell Y y) (α : Slot Y → Part Y) (S : Seats Y) (y : Spot) : Block :=
  if h : ∃ z : Pts Y, place S z.1 = some y then cell u α h.choose.1 else 0
def inner (t : Y.Table) (u : (y : Spot) → Cell Y y) (a : Rho × Mat) (k : Pairs Y) (α : Slot Y → Part Y) (x : Move Y) (e : Stage Y) : PMF (x.Reply × Stage Y) :=
  Common.fixed (fun _ => ()) (drive id (table t u α) (bytesAt u α) a k x e)
theorem drive_congr {𝒯 𝒯' : Seats Y → Y.Table} {B B' : Seats Y → Spot → Block} (h : 𝒯 S = 𝒯' S) (h' : ∀ y, (∃ z : Pts Y, place S z.1 = some y) → B S y = B' S y) (x : Move Y) :
    drive id 𝒯 B a k x (s, S, f) = drive id 𝒯' B' a k x (s, S, f) := by
  cases x with
  | seat κ n => rfl
  | code x => rw [drive, drive, h]
  | hash y => rw [drive, drive]; split; exacts [by rw [h' y ‹_›], rfl]
theorem glue_cell (ρ : Key → Part Y) (h : place S z = some y) : glue u ρ y = cell u (fun i => ρ ((S i).getD (.inl 0))) z := by
  rcases (place_split h).2.2 with ⟨i, n, e1, e2, rfl, e3⟩ | ⟨e1, e2, s, hs, e3⟩
  · have c : Named ((tail z).at (n.elim .ofFn (·.1))) := ⟨(n, tail z), rfl, e3⟩
    obtain ⟨c1, c2⟩ := Exists.choose_spec c
    rw [glue, dif_pos c, cell, e1, Option.elim, e2]
    rw [(key_inj c2 e3 c1).1, (key_inj c2 e3 c1).2]; rfl
  · rw [glue, dif_neg fun ⟨e, c, _⟩ => at_view hs (c ▸ e3), cell, e1, Option.elim, e2]; rfl
theorem host_inner (ρ : Key → Part Y) (x : Move Y) (e : Stage Y) : Common.fixed (fun _ => ()) (drive id (read t (glue u ρ)) (fun _ => glue u ρ) a k x e) =
    inner t u a k (fun i => ρ ((e.2.1 i).getD (.inl 0))) x e := by
  obtain ⟨s, S, f⟩ := e
  refine congrArg _ (drive_congr (funext fun z => ?_) (fun y h => by rw [bytesAt, dif_pos h, glue_cell ρ h.choose_spec]) x)
  rw [read, table]
  cases h : place S z with
  | none => rfl
  | some y => rw [Option.elim, glue_cell ρ h]; rfl
theorem inner_local (h : ∀ z i, slot z = some i → S i ≠ none → α i = α' i) (x : Move Y) : inner t u a k α x (s, S, f) = inner t u a k α' x (s, S, f) := by
  have one {z y} (e : place S z = some y) : cell u α z = cell u α' z := by
    rcases (place_split e).2.2 with ⟨i, n, e1, e2, -⟩ | ⟨e1, -⟩ <;> rw [cell, cell, e1]
    · rw [Option.elim, Option.elim, h z i e1 (by rw [e2]; nofun)]
    · rfl
  rw [inner, inner]
  refine congrArg (Common.fixed fun _ => ()) (drive_congr (𝒯 := table t u α) (𝒯' := table t u α') (funext fun z => ?_)
    (fun y c => by rw [bytesAt, bytesAt, dif_pos c, dif_pos c, one c.choose_spec]) x)
  rw [table, table]; split
  · next c => rw [one (Option.isSome_iff_exists.1 c).choose_spec]
  · rfl
theorem inner_stays {x : Move Y} (hx : ∀ i n, x ≠ .seat i n) : ∀ e ∈ (inner t u a k α x (s, S, f)).support, e.2.2.1 = S := fun e he => by
  cases x with
  | seat κ n => exact absurd rfl (hx κ n)
  | hash y => rw [(PMF.mem_support_pure_iff ..).1 he]
  | code x =>
    rw [inner, drive] at he
    cases hs : shut S x <;> rw [hs] at he
    · rw [Option.elim_none, Fix.map] at he
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 he; rfl
    · rw [(PMF.mem_support_pure_iff ..).1 he]
omit [Lock] in
theorem redraw {K : Type} {P : K → Type} [Fintype ((i : K) → P i)] [∀ i, Nonempty (P i)] (i : K) [Fintype (P i)] (F : ((i : K) → P i) → ℝ≥0∞) :
    mean (unif ((i : K) → P i)) F = mean (unif (P i)) fun v => mean (unif ((i : K) → P i)) fun ρ => F (update ρ i v) := by
  let q : ((i : K) → P i) × P i ≃ ((i : K) → P i) × P i := ⟨fun y => (update y.1 i y.2, y.1 i), fun y => (update y.1 i y.2, y.1 i),
    fun y => by simp, fun y => by simp⟩
  have h := mean_unif_equiv q fun y => F y.1
  rw [mean_unif_prod, mean_unif_prod] at h
  simp only [mean_const, q, Equiv.coe_fn_mk] at h
  rw [← h, mean_comm]
/-- W gives α at the seats, and a value of its own at each free seat and key. -/
structure Holds {K : Type} (key : Slot Y → Key → K) (W : (K → Part Y) → Slot Y → Key → Part Y) (S : Seats Y) (α : Slot Y → Part Y) : Prop where
  (apart : ∀ i n j n', i ≠ j → n ≠ n' → key i n ≠ key j n') (seated : ∀ ρ i n, S i = some n → W ρ i n = α i)
  (free : ∀ ρ i n, S i = none → (∀ j, S j ≠ some n) → W ρ i n = ρ (key i n))
theorem Holds.at {K : Type} {key : Slot Y → Key → K} {W} (h : Holds key W S α) (ρ) (x : Move Y) :
    inner t u a k (fun i => W ρ i ((S i).getD (.inl 0))) x (s, S, f) = inner t u a k α x (s, S, f) := inner_local (fun _ i _ c => by
  obtain ⟨n, e⟩ := Option.ne_none_iff_exists'.1 c
  rw [e]; exact h.seated ρ i n e) x
theorem Holds.take {K : Type} {key : Slot Y → Key → K} {W} (h : Holds key W S α) {n} (c : S i = none ∧ ∀ j, S j ≠ some n) (v : Part Y) :
    Holds key (fun ρ => W (update ρ (key i n) v)) (update S i (some n)) (update α i v) where
  apart := h.apart
  seated ρ j n' e := by
    by_cases d : j = i
    · subst d; rw [update_self] at e; cases e; rw [h.free _ _ _ c.1 c.2, update_self, update_self]
    · rw [update_of_ne d] at e ⊢; exact h.seated _ _ _ e
  free ρ j n' e1 e2 := by
    have d : j ≠ i := fun d => by rw [d, update_self] at e1; cases e1
    have d' : n' ≠ n := fun d => e2 i (by rw [d, update_self])
    rw [update_of_ne d] at e1
    rw [h.free _ _ _ e1 fun j e => e2 j (by rw [update_of_ne fun d => by rw [d, c.1] at e; cases e]; exact e), update_of_ne (h.apart _ _ _ _ d d')]
theorem seats {β K K' : Type} [Fintype (K → Part Y)] [Fintype (K' → Part Y)] {key : Slot Y → Key → K} {key' : Slot Y → Key → K'}
    (p : Prog (Move Y) Move.Reply β) (φ : β × Stage Y → ℝ≥0∞) : ∀ {s S f α W W'}, Holds key W S α → Holds key' W' S α →
    (mean (unif (K → Part Y)) fun ρ => mean (lawWith (fun x e => inner t u a k (fun i => W ρ i ((e.2.1 i).getD (.inl 0))) x e) p (s, S, f)) φ) =
      mean (unif (K' → Part Y)) fun ρ => mean (lawWith (fun x e => inner t u a k (fun i => W' ρ i ((e.2.1 i).getD (.inl 0))) x e) p (s, S, f)) φ := by
  induction p with
  | ret v => intros; simp only [lawWith, mean_pure, mean_const]
  | draw l f ih =>
    intro s S f α W W' h h'
    simp only [lawWith, mean_bind]
    rw [mean_comm, mean_comm (unif (K' → Part Y))]
    exact mean_congr _ fun b _ => ih b h h'
  | ask x f ih =>
    intro s S f α W W' h h'
    simp only [lawWith, mean_bind, h.at, h'.at]
    by_cases hx : ∀ i n, x ≠ .seat i n
    · rw [mean_comm, mean_comm (unif (K' → Part Y))]
      refine mean_congr _ fun e he => ?_
      obtain ⟨e1, e2, e3, e4⟩ := e
      obtain rfl : e3 = S := inner_stays hx _ he
      exact ih e1 h h'
    obtain ⟨i, n, rfl⟩ : ∃ i n, x = .seat i n := by simpa only [not_forall, not_not, ne_eq] using hx
    simp only [inner, drive, Fix.pure, mean_pure, Seats.take]
    split
    · next c =>
      rw [redraw (P := fun _ => Part Y) (key i n), redraw (P := fun _ => Part Y) (key' i n)]
      exact mean_congr _ fun v _ => ih () (h.take c v) (h'.take c v)
    · exact ih () h h'
/-- The seats of points, finitely many, and keys for all other seats. -/
abbrev Place (Y : Setting) := (Fin Y.U ⊕ {z : Point Y.G // Tabled z}) ⊕ Key
instance : Fintype (Place Y) :=
  have : Finite {z : Point Y.G // Tabled z} := ((Set.finite_range fun e : Fin Y.U × Dig × Key => let tb : Bytes := (e.2.2.elim List.ofFn Subtype.val).drop 1
      (Point.g (.table (.ofFn e.2.1 ++ tb) (Y.G.ents e.1 (entriesIn Y tb))) : Point Y.G)).subset fun z (h : Tabled z) => by
    obtain ⟨y, a, b⟩ := h
    rcases spot_split a with ⟨_, _, -, c, -, d, -⟩ | ⟨-, -, ⟨_, c, d, -⟩ | ⟨-, -, l, κ, c⟩⟩
    · exact absurd (d.symm.trans b) (view_table (List.mem_append_left _ c))
    · exact absurd (d.symm.trans b) (view_table (List.mem_append_right _ c))
    have c := c [] []
    generalize front z = pd at c
    rcases form_cases c with ⟨_, _, _, -, c, -⟩ | ⟨_, _, _, -, c, -⟩ | ⟨tb, rfl, -, e⟩ | ⟨-, c⟩ | ⟨_, -, c, -⟩ |
      ⟨_, _, _, _, _, -, c, -⟩ | ⟨_, _, _, -, c, -⟩ | ⟨_, _, _, -, c, -⟩ | ⟨_, _, -, c, -⟩ | ⟨_, _, _, -, c, -⟩ <;> try exact absurd c (by decide)
    exact ⟨(κ, pd, .inr ⟨y.2, l⟩), by simp only [Sum.elim_inr, e, List.drop_left' (le_length ..)]⟩).to_subtype
  .ofFinite _
instance : Fintype (Place Y → Part Y) := @Pi.instFintype _ _ (Classical.decEq _) _ _
def placeOf : Slot Y → Key → Place Y
  | .inl κ, _ => .inl (.inl κ)
  | .inr z, n => if h : Tabled z then .inl (.inr ⟨z, h⟩) else .inr n
theorem placeOf_inj {i j : Slot Y} {n n'} (h : placeOf i n = placeOf j n') : i = j ∨ n = n' := by
  rcases i with κ | z <;> rcases j with κ' | z' <;> simp only [placeOf] at h <;> (try split_ifs at h) <;> cases h <;> first | exact .inl rfl | exact .inr rfl
theorem placeOf_slot (h : slot z = some i) (n n') : placeOf i n = placeOf i n' := by
  rcases slot_some h with ⟨κ, -, rfl⟩ | ⟨-, c, rfl⟩
  · rfl
  · rw [placeOf, placeOf, dif_pos c, dif_pos c]

/-! ## The game on one table -/
def whole (t : Y.Table) (b : (z : Pts Y) → Own z) : Y.Table := fun z => if h : Coded z then got z (t z) (flow (b ⟨z, h⟩).1) else t z
theorem fits_table (x : Bytes) (f : Block) : Fits Y (label "freshet/table", x) f :=
  (fits_else (by dsimp only; decide)).2 fun h e => by rw [head, Reads.plain (by dsimp only; decide)] at e; cases e
/-- The values of a point and of its seat meet the same condition. -/
theorem fits_slot (z : Pts Y) (h : slot z.1 = some i) (f : Block) : Fits Y ((tail z.1).at (zeros 64)) f ↔ Fits Y ((spot (zeros 64) z.1).getD ([], [])) f := by
  rcases slot_some h with ⟨κ, e, -⟩ | ⟨e, ⟨y, a, b⟩, -⟩
  · rw [named_spot z.2 e]; rfl
  · rw [view_spot z.2 e, a, (show tail z.1 = none by generalize z.1 = w at e; cases w <;> first | rfl | cases e), show y = (label "freshet/table", y.2) from Prod.ext b rfl]
    exact iff_of_true (fits_table _ f) (fits_table _ f)
def own (u : (y : Spot) → Cell Y y) (α : Slot Y → Part Y) (z : Pts Y) : Own z := ⟨cell u α z.1, by
  rw [cell]
  cases e : slot z.1 with
  | none => rw [view_spot z.2 (slot_none e).1]; exact (u _).2
  | some i => exact (fits_slot z e _).1 (α i _).2⟩
theorem table_whole (h : Coded z → (place S z).isSome) : table t u α S z = whole t (own u α) z := by
  rw [table, whole]
  by_cases c : Coded z
  · rw [if_pos (h c), dif_pos c]; rfl
  · rw [if_neg fun d => c (place_split (Option.isSome_iff_exists.1 d).choose_spec).1, dif_neg c]
theorem match_whole (ok : Y.Ok) : Match id (table t u α) id fun _ => whole t (own u α) := by
  have near (S κ) (e : S.name κ ≠ none) : Near κ (table t u α S) (whole t (own u α)) := fun z hz => table_whole fun c => by
    obtain ⟨y, a⟩ := Option.isSome_iff_exists.1 c
    rcases hz with ⟨h1, h2⟩ | h
    · rw [view_place a h1 fun d => h2 ?_]; · rfl
      obtain ⟨κ, s, f, -, -, e⟩ := spot_some a
      generalize front z = pd at f
      rcases form_cases f with ⟨_, _, _, -, rfl, -⟩ | ⟨_, _, _, -, rfl, -⟩ | ⟨_, rfl, -⟩ | ⟨-, rfl⟩ | ⟨_, -, rfl, -⟩ |
        ⟨_, _, _, _, _, -, rfl, -⟩ | ⟨_, _, _, -, rfl, -⟩ | ⟨_, _, _, -, rfl, -⟩ | ⟨_, _, -, rfl, -⟩ | ⟨_, _, _, -, rfl, -⟩ <;>
        first | trivial | exact absurd (e.symm.trans d) (by decide)
    · obtain ⟨n, e⟩ := Option.ne_none_iff_exists'.1 e
      rw [place_eq, h, Option.elim, e, Option.bind_some, named_spot c h]; rfl
  exact ⟨fun _ => ⟨.refl, .refl⟩, near, fun _ _ c => table_whole fun d => absurd d c, fun a S κ g hg s j R x c me seed lasting st _ ses _ cl =>
    st.elim (fun st => (near S κ st).step ok hg (fun z y e _ => table_whole fun _ => by rw [e]; rfl) R x me seed lasting ses cl) fun e => by subst e; rfl⟩
theorem drive_whole {β : Type} (p : Prog (Move Y) Move.Reply β) (φ : β → State Y → ℝ≥0∞) (s S f) :
    (mean (Common.fixed (fun _ => ()) (p.serve (drive id (fun _ => T) (bytesAt u α) a k) (s, S, f))) fun e => φ e.1 e.2.1) =
      mean (Common.fixed (fun _ => ()) (((p.serve seating S).via (pin (own u α))).serve (Whole.host T a k) s)) fun e => φ e.1.1 e.2 := by
  induction p generalizing s S f with
  | ret v => exact (mean_pure ..).trans (by symm; exact mean_pure ..)
  | draw l f ih => exact (mean_bind ..).trans ((mean_congr _ fun b _ => ih b ..).trans (by symm; exact mean_bind ..))
  | ask x p ih =>
    show mean (Common.fixed _ (Prog.bind _ _)) _ = mean (Common.fixed _ (Prog.serve _ (Prog.via _ (Prog.bind _ _)) _)) _
    rw [Refine.Nilas.Code.via_bind, Refine.Nilas.Code.serve_bind, Refine.Nilas.Code.fixed_bind, Refine.Nilas.Code.fixed_bind, mean_bind, mean_bind]
    cases x with
    | seat κ n => exact (mean_pure ..).trans ((ih ..).trans (by symm; exact mean_pure ..))
    | hash y =>
      simp only [drive, seating, bytesAt]
      split <;> exact (mean_pure ..).trans ((ih ..).trans (by symm; exact mean_pure ..))
    | code x =>
      rw [drive, seating]
      cases hs : shut S x
      swap; · exact (mean_pure ..).trans ((ih ..).trans (by symm; exact mean_pure ..))
      rw [Option.elim_none, Option.elim_none, Fix.map, mean_map, show serve id T a k x s = Whole.host T a k x s by cases x <;> rfl]
      show _ = mean (Common.fixed _ (Prog.bind _ _)) _
      rw [Refine.Nilas.Code.fixed_bind, mean_bind]
      exact mean_congr _ fun e _ => (ih ..).trans (by symm; exact mean_pure ..)

end Refine.Freshet.Whole.Raw
