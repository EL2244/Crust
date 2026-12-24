import MoulinMajority.Sealed.OnBytes.Moves.Tables.Reads
import MoulinMajority.Sealed.OnBytes.Moves.Tables.Pins
/-! # Both sides read one table -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Moves.Making
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup plain Coins
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type}
open MoulinMajority.Byte Common.Threshold.Witness
variable {T : Site} {w : Pinned G} {top : Made → Bytes} {μ : Low → Mask} {g g' : Slots G} {x : Pt G} {f : Fun} {o : (z : Ora) → z.Ans}

/-! ## Groups -/
def Atom.point : Atom G → Pt G
  | .whole x => .inl x | .more x => .inr x | .stream rk n _ _ => .inl (.streams rk n) | .pad k rid n _ => .inr (.pad k rid n)
  | .dither seed rid salt n c _ => .inl (.dither seed rid salt n c) | .wide key _ => .inr (.wide key)
def Atom.rest : Atom G → Option ((Use × Bool ⊕ Fin 8) ⊕ Fin 4 ⊕ Bool)
  | .whole _ | .more _ => none | .stream _ _ u h => some (.inl (.inl (u, h))) | .dither _ _ _ _ _ j => some (.inl (.inr j)) | .wide _ j => some (.inr (.inl j))
  | .pad _ _ _ h => some (.inr (.inr h))
theorem Atom.ext' {a a' : Atom G} (h : a.point = a'.point) (h' : a.rest = a'.rest) : a = a' := by
  cases a <;> cases a' <;> simp_all [Atom.point, Atom.rest]
variable (T w top) in
def groupOf : Slot G → Pt G ⊕ Fun
  | .inl x | .inr (.inr x) => .inl x
  | .inr (.inl f) => if h : ∃ a : Atom G, a.input T w.1 w.cx top = some f then .inl h.choose.point else .inr f
instance groupFinite (i : Pt G ⊕ Fun) : Finite {z // groupOf T w top z = i} := by
  let code : Slot G → Bool ⊕ Option ((Use × Bool ⊕ Fin 8) ⊕ Fin 4 ⊕ Bool) := fun
    | .inl _ => .inl true | .inr (.inr _) => .inl false
    | .inr (.inl f) => .inr (if h : ∃ a : Atom G, a.input T w.1 w.cx top = some f then h.choose.rest else none)
  refine Finite.of_injective (fun z => code z.1) fun ⟨z, e⟩ ⟨z', e'⟩ c => Subtype.ext ?_
  have e := e.trans e'.symm
  rcases z with x | f | x <;> rcases z' with x' | f' | x' <;> simp only [code, groupOf, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at c e ⊢
  · exact e
  · split_ifs at c e with u u'
    · have := Atom.ext' (Sum.inl.inj e) c
      exact Option.some.inj (u.choose_spec.symm.trans (this ▸ u'.choose_spec))
    · exact Sum.inr.inj e
  · exact e
section One
variable (one : ∀ (a a' : Atom G) f, a.input T w.1 w.cx top = some f → a'.input T w.1 w.cx top = some f → a = a')
include one
theorem group_atom {a : Atom G} (h : a.input T w.1 w.cx top = some f) : groupOf T w top (.inr (.inl f)) = .inl a.point := by
  have e : ∃ a : Atom G, a.input T w.1 w.cx top = some f := ⟨a, h⟩
  exact (dif_pos e).trans (by rw [one _ _ _ e.choose_spec h])
omit one in
theorem pair_congr {p : Bool → Option Fun} (h : ∀ b f, p b = some f → g (.inr (.inl f)) = g' (.inr (.inl f))) (t s) : pairAt g p t s = pairAt g' p t s := by
  have d (b) {m} (t s : ZMod m) (k) : drawnOn g (p b) b t s k = drawnOn g' (p b) b t s k := by
    cases e : p b with
    | none => simp only [drawnOn, Option.elim]
    | some f => simp only [drawnOn, Option.elim, str_congr (h b f e)]
  funext k; simp only [pairAt, d]
theorem flip_near (z) (h : ∀ y, groupOf T w top y = groupOf T w top z → g y = g' y) : flipped T w top g z = flipped T w top g' z := by
  have key (x : Pt G) (h : ∀ y, groupOf T w top y = .inl x → g y = g' y) : flipValue T w top g x = flipValue T w top g' x ∧ spareAt T w top g x = spareAt T w top g' x := by
    have t := h (.inl x) rfl; have s := h (.inr (.inr x)) rfl
    have F (a : Atom G) (f) (p : a.point = x) (e : a.input T w.1 w.cx top = some f) : g (.inr (.inl f)) = g' (.inr (.inl f)) := h _ (p ▸ group_atom one e)
    by_cases c : Single x
    · rw [flipValue_single c, flipValue_single c, spareAt_single c, spareAt_single c, t, s]
      refine ⟨?_, rfl⟩
      cases e : inp T w top x with
      | none => rfl
      | some f => exact congrArg (fun y => cutAt x (bytesOf f y)) (F (atomOf x) f (by cases x <;> rfl) e)
    obtain ⟨rk, n, rfl⟩ | ⟨k, rid, n, rfl⟩ | ⟨seed, rid, salt, n, c', rfl⟩ | ⟨key, rfl⟩ := many c <;> simp only [flipValue, spareAt, t, s, and_true]
    · exact funext fun u => pair_congr (fun b f => F (.stream rk n u b) f rfl) ..
    · exact pair_congr (fun b f => F (.pad k rid n b) f rfl) ..
    · split_ifs with u
      exacts [funext fun j => str_congr (F (.dither seed rid salt n c' j) _ rfl (if_pos u)), rfl]
    · exact funext fun j => str_congr (F (.wide key j) _ rfl rfl)
  rcases z with x | f | x
  · exact (key x h).1
  · have s := h _ rfl
    by_cases c : ∃ a : Atom G, a.input T w.1 w.cx top = some f
    swap; · exact (dif_neg c).trans (s.trans (show flipped T w top g' (.inr (.inl f)) = _ from dif_neg c).symm)
    obtain ⟨a, e⟩ := c
    have t := h (.inl a.point) (group_atom one e).symm
    rw [flip_atom one e, flip_atom one e]
    cases a <;> simp only [Atom.point] at t <;> simp only [atomAt, wholeAt, fillAt, str_congr s, s, t]
  · exact (key x h).2

/-! ## The hashes of the committees -/
omit one in
variable (w g) in
/-- The values of the process, where the hashes of the committees stand. -/
def setAt : Slots G
  | .inl (.inl (.hash x)) => if h : ∃ ρ : Manned G, (cohort (G := G) ρ).raw = x then w.2 h.choose else g (.inl (.inl (.hash x)))
  | z => g z
abbrev cohortAt (ρ : ℕ) : Pt G := .inl (.hash (cohort (G := G) ρ).raw)
omit one in
theorem set_other {z : Slot G} (h : ∀ ρ : Manned G, z ≠ .inl (cohortAt ρ)) : setAt w g z = g z := by
  rcases z with ((x | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | x) | z <;> try rfl
  exact dif_neg fun ⟨ρ, e⟩ => h ρ (by rw [← e])
omit one in
theorem set_cohort (ρ : Manned G) : setAt w g (.inl (cohortAt ρ)) = w.2 ρ := by
  have e : ∃ ρ' : Manned G, (cohort (G := G) ρ').raw = (cohort (G := G) ρ).raw := ⟨ρ, rfl⟩
  refine (dif_pos e).trans (congrArg _ (Subtype.ext ?_))
  simpa [cohort, Hashed.raw] using e.choose_spec
omit one in
theorem pin_right (z : Broad G) : NoDraw (pinRight w z) ∧ Hop.eval (rightOf o μ g) (pinRight w z) = rightOf o μ (setAt w g) z := by
  rcases z with ((z | (x | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _)) | z) | (f | x) | y
  case inl.inl.inr.hash => simp only [pinRight, rightOf, setAt]; split_ifs <;> first | exact ⟨trivial, rfl⟩ | exact ⟨fun _ => trivial, rfl⟩
  all_goals exact ⟨fun _ => trivial, rfl⟩
variable (named : ∀ ρ : Manned G, inp T w top (cohortAt ρ) = some (T.cohortIn w.1 ρ))
include named
theorem set_string (h : ¬ ∃ ρ : Manned G, T.cohortIn w.1 ρ = f) : flipped T w top (setAt w g) (.inr (.inl f)) = flipped T w top g (.inr (.inl f)) :=
  flip_near one _ fun y e => set_other fun ρ u => by
    subst u
    simp only [groupOf] at e
    split_ifs at e with c
    have s := c.choose_spec
    generalize c.choose = a at e s
    cases a <;> cases e
    exact h ⟨ρ, Option.some.inj ((named ρ).symm.trans s)⟩
theorem set_spare (x : Pt G) : flipped T w top (setAt w g) (.inr (.inr x)) = flipped T w top g (.inr (.inr x)) := by
  by_cases c : ∃ ρ : Manned G, x = cohortAt ρ
  · obtain ⟨ρ, rfl⟩ := c
    have u (g : Slots G) : flipped T w top g (.inr (.inr (cohortAt ρ))) = g (.inr (.inr (cohortAt ρ))) :=
      (spareAt_single (x := cohortAt ρ) trivial).trans (if_pos (by rw [named ρ]; rfl))
    exact (u _).trans (u g).symm
  exact flip_near one _ fun y e => set_other fun ρ u => by subst u; exact c ⟨ρ, (Sum.inl.inj e).symm⟩
theorem pin_left (z : Octet G) : NoDraw (pinLeft T w z) ∧ Hop.eval (leftOf o (flipped T w top g)) (pinLeft T w z) = leftOf o (flipped T w top (setAt w g)) z := by
  rcases z with z | f | x
  · exact ⟨fun _ => trivial, rfl⟩
  · rw [pinLeft]; split_ifs with c
    swap; · exact ⟨fun _ => trivial, (set_string one named c).symm⟩
    have s := c.choose_spec
    generalize c.choose = ρ at s
    subst s
    refine ⟨trivial, Eq.symm ((flip_atom one (named ρ)).trans ?_)⟩
    rw [atomAt_of, wholeAt, set_cohort]
    refine of_congr (f := T.cohortIn w.1 ρ) fun k u => ?_
    exact congrArg (Option.getD · _) ((ofFn_at ..).trans (dif_pos u)) |>.trans (show nth (w.2 ρ) k = _ from dif_pos u).symm
  · exact ⟨fun _ => trivial, (set_spare one named x).symm⟩
end One
theorem cohort_named (hG : G.Ok) (hT : T.Codes G) (h : w.Good) (ρ : Manned G) : inp T w top (cohortAt ρ) = some (T.cohortIn w.1 ρ) := by
  obtain ⟨ρ, m⟩ := ρ
  obtain ⟨j, -, rfl⟩ := mem_image.1 m
  have len (l : List (Party G)) : (l.flatMap w.1).length = 1568 * l.length := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.flatMap_cons, List.length_append, h.1, ih, List.length_cons]; omega
  have few := few_members hG (G.committee j)
  show T.input w.1 (.hash (.rid [List.replicate (G.committee j) 0] [])) = _
  simp only [Site.input, List.headD_cons, List.length_replicate]
  refine (if_neg fun c => ?_).trans (if_pos ⟨trivial, trivial, ⟨j, mem_filter.2 ⟨mem_univ _, rfl⟩⟩, by simp, fun p u => ?_⟩)
  · have : (115 : Fin 256) ∈ List.replicate (G.committee j) (0 : Fin 256) := by rw [show List.replicate (G.committee j) 0 = text "sealed" from Option.some.inj c.2]; decide +kernel
    exact absurd (List.eq_of_mem_replicate this) (by decide)
  · rw [List.mem_singleton.1 u, Site.bytes, List.length_append, List.length_append, len, hT.1, length_sort]; simp only [List.length_map, List.length_cons, List.length_nil]; omega

/-! ## One run on both sides -/
theorem same_read (one : ∀ (a a' : Atom G) f, a.input T w.1 w.cx (topOf T μ) = some f → a'.input T w.1 w.cx (topOf T μ) = some f → a = a')
    (named : ∀ ρ : Manned G, inp T w (topOf T μ) (cohortAt ρ) = some (T.cohortIn w.1 ρ)) (h : Full g) (z : Mixed G) : NoDraw (onLeft T w z) ∧ NoDraw (onRight T w z) ∧
    Hop.eval (veiledOf o μ (flipped T w (topOf T μ) g)) (onLeft T w z) = Hop.eval (rightOf o μ g) (onRight T w z) := by
  have h' : Full (setAt w g) := h
  have opened {β : Type} {p : Octets G β} (n : NoDraw p) (g : Slots G) : NoDraw (open' p) ∧ Hop.eval (veiledOf o μ g) (open' p) = Hop.eval (leftOf o g) p :=
    ⟨noDraw_via n fun _ _ => trivial, eval_via ..⟩
  have pinned {β : Type} {p : Octets G β} (n : NoDraw p) : NoDraw (open' (p.via (pinLeft T w))) ∧
      Hop.eval (veiledOf o μ (flipped T w (topOf T μ) g)) (open' (p.via (pinLeft T w))) = Hop.eval (leftOf o (flipped T w (topOf T μ) (setAt w g))) p :=
    have n' := noDraw_via n fun z => (pin_left (o := o) (g := g) one named z).1
    ⟨(opened n' g).1, (opened n' _).2.trans ((eval_via ..).trans (congrArg (Hop.eval · p) (funext fun z => (pin_left one named z).2)))⟩
  have point (x : Pt G) (top) (e : valueAt T w top x = valueAt T w (topOf T μ) x) : NoDraw (open' ((valueAt T w top x).via (pinLeft T w))) ∧
      Hop.eval (veiledOf o μ (flipped T w (topOf T μ) g)) (open' ((valueAt T w top x).via (pinLeft T w))) = setAt w g (.inl x) := by
    have v := value_at (T := T) (w := w) (top := topOf T μ) (o := o) (Full.flip one h') x
    rw [e]
    exact ⟨(pinned v.1).1, (pinned v.1).2.trans (v.2.trans (congrFun (flip_flip one _) (.inl x)))⟩
  rcases z with z | (z | x) | x
  · have b := back_at (o := o) one h' z
    refine and_left_comm.1 ⟨noDraw_via b.1 fun z => (pin_right (o := o) (μ := μ) (g := g) z).1, ?_⟩
    rw [onRight, eval_via, funext fun z => (pin_right z).2, b.2]
    rcases z with z | f | x
    · exact ⟨fun _ => trivial, rfl⟩
    · simp only [onLeft, veiled, veiledFn, shown]
      cases e : taskAt w f with
      | none => exact ⟨(opened (pin_left (o := o) (g := g) one named _).1 g).1, (opened (pin_left (o := o) (g := g) one named _).1 _).2.trans (pin_left one named _).2⟩
      | some ρ =>
        have n : ¬ ∃ ρ : Manned G, T.cohortIn w.1 ρ = f := by
          rintro ⟨ρ', rfl⟩; cases e.symm.trans (task_at one (named ρ'))
        rw [set_string one named n]
        exact ⟨fun _ _ => trivial, rfl⟩
    · exact ⟨fun _ => trivial, (set_spare one named x).symm⟩
  · exact ⟨fun _ => trivial, fun _ => trivial, rfl⟩
  · exact ⟨(point (.inl x) (fun _ => []) rfl).1, (pin_right (o := o) (μ := μ) (g := g) _).1, (point (.inl x) (fun _ => []) rfl).2.trans (pin_right (.inl (.inl (.inr x)))).2.symm⟩
  · refine and_left_comm.1 ⟨fun _ => trivial, ?_⟩
    cases x with
    | half k a b n =>
      have e (m : Mask) : valueAt T w (T.top m) (.inr (.half k a b n)) = _ := value_single trivial
      refine ⟨fun m => noDraw_via (noDraw_via (value_at (T := T) (w := w) (o := o) h (.inr (.half k a b n))).1 fun z => (pin_left (o := o) (g := g) one named z).1) fun _ _ => trivial,
        (point (.inr (.half k a b n)) (T.top (μ (block 62 n.1.cx 0))) ?_).2⟩
      rw [e, value_single (by trivial)]
      exact congrArg (Option.elim · _ _) (further_top rfl)
    | _ => exact point (.inr _) (fun _ => []) rfl

/-! ## The claim -/
theorem pt_finite (x : Pt G) : Finite (Pt.Ans G x) := by
  rcases x with (_ | ⟨_, _ | _ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ <;> infer_instance
instance slotFinite (z : Slot G) : Finite (Slot.Ans G z) := by
  rcases z with x | f | x
  exacts [pt_finite x, by cases f <;> infer_instance, pt_finite x]
instance slotNonempty (z : Slot G) : Nonempty (Slot.Ans G z) := by
  rcases z with x | f | x
  exacts [⟨cutAt x 0⟩, ⟨ofBytes f 0⟩, ⟨cutAt x 0⟩]
instance slotFintype (z : Slot G) : Fintype (Slot.Ans G z) := .ofFinite _
theorem pt_law (x : Pt G) (i : Fintype (Pt.Ans G x)) : laws Spot.law More.law x = @unif _ i ⟨cutAt x 0⟩ := by
  rcases x with (_ | ⟨_, _ | _ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ <;> exact unif_eq _ i ⟨0⟩
abbrev Side := Ora ⊕ Low
abbrev Side.Ans : Side → Type := Two Ora.Ans fun _ => Mask
abbrev sideLaw : (z : Side) → PMF (Side.Ans z) := laws Ora.law fun _ => unif _
abbrev Over (G : Setup) := Prog (Side ⊕ Slot G) (Two Side.Ans (Slot.Ans G))
abbrev Whole (G : Setup) := (z : Side ⊕ Slot G) → Two Side.Ans (Slot.Ans G) z
def slotLaw (G : Setup) : (z : Side ⊕ Slot G) → PMF (Two Side.Ans (Slot.Ans G) z) := laws sideLaw fun z => unif (Slot.Ans G z)
def placeL : Veiled G → Side ⊕ Slot G | .inl (.inl z) => .inl (.inl z) | .inl (.inr c) => .inr (.inr c) | .inr y => .inl (.inr y)
def castL : (z : Veiled G) → Two Side.Ans (Slot.Ans G) (placeL z) → Veiled.Ans G z
  | .inl (.inl _) => id | .inl (.inr (.inl _)) => id | .inl (.inr (.inr _)) => id | .inr _ => id
def placeR : Broad G → Side ⊕ Slot G
  | .inl (.inl (.inl z)) => .inl (.inl z) | .inl (.inl (.inr x)) => .inr (.inl (.inl x)) | .inl (.inr x) => .inr (.inl (.inr x))
  | .inr (.inl c) => .inr (.inr c) | .inr (.inr y) => .inl (.inr y)
def castR : (z : Broad G) → Two Side.Ans (Slot.Ans G) (placeR z) → Broad.Ans G z
  | .inl (.inl (.inl _)) => id | .inl (.inl (.inr _)) => id | .inl (.inr _) => id | .inr (.inl (.inl _)) => id | .inr (.inl (.inr _)) => id | .inr (.inr _) => id
def readL (z : Veiled G) : Over G (Veiled.Ans G z) := castL z <$> call (placeL z)
def readR (z : Broad G) : Over G (Broad.Ans G z) := castR z <$> call (placeR z)
theorem lazy_left (p : Veileds G Prop) : lazy (slotLaw G) (p.via readL) (fun _ => none) = lazy (Veiled.law G) p fun _ => none :=
  Moment.tables.1 _ _ _ _ _ (Veiled.law G) (slotLaw G) placeL castL p
    (fun a b c => by rcases a with (a | a) | a <;> rcases b with (b | b) | b <;> simp_all [placeL]) fun z => by
    rcases z with (z | f | x) | y
    exacts [PMF.map_id _, (PMF.map_id _).trans (fun_law f _).symm, (PMF.map_id _).trans (pt_law x _).symm, PMF.map_id _]
theorem lazy_right (p : Broads G Prop) : lazy (slotLaw G) (p.via readR) (fun _ => none) = lazy (Broad.law G) p fun _ => none :=
  Moment.tables.1 _ _ _ _ _ (Broad.law G) (slotLaw G) placeR castR p
    (fun a b c => by rcases a with ((a | a) | a) | a | a <;> rcases b with ((b | b) | b) | b | b <;> simp_all [placeR]) fun z => by
    rcases z with ((z | x) | x) | (f | x) | y
    exacts [PMF.map_id _, (PMF.map_id _).trans (pt_law (.inl x) _).symm, (PMF.map_id _).trans (pt_law (.inr x) _).symm, (PMF.map_id _).trans (fun_law f _).symm,
      (PMF.map_id _).trans (pt_law x _).symm, PMF.map_id _]
/-- The string at the input f is spent. -/
def spentIn (f : Fun) (h : Bool) : Over G Prop := .ask (.inr (.inr (.inl f))) fun y => .ret (Stream.Spent (modulus h) fun k => bytesOf f y k)
theorem spentIn_le (f : Fun) (h : Bool) (e : (∃ l y, f = .g l y) ∨ ∃ k l y, f = .prf k l y) :
    lazy (slotLaw G) (spentIn f h) (fun _ => none) True ≤ .ofReal (1 / 2 ^ 3000) := by
  refine le_trans (le_of_eq ?_) (spent_rare (modulus h) (by cases h <;> simp [modulus]))
  have u (p : PMF Stream) (S : Stream → Prop) : (p.bind fun y => PMF.pure (S y)) True = p.toOuterMeasure {y | S y} := by
    rw [PMF.bind_apply, PMF.toOuterMeasure_apply]
    exact tsum_congr fun y => by by_cases c' : S y <;> simp [c', Set.indicator]
  obtain ⟨l, y, rfl⟩ | ⟨k, l, y, rfl⟩ := e
  · rw [← u, unif_eq _ (slotFintype (G := G) (.inr (.inl (.g l y))))]
    exact congrArg (fun S : Stream → Prop => (PMF.bind _ fun y => PMF.pure (S y)) True) (funext fun _ => congrArg _ (funext fun k => dif_pos k.2))
  · rw [← u, unif_eq _ (slotFintype (G := G) (.inr (.inl (.prf k l y))))]
    exact congrArg (fun S : Stream → Prop => (PMF.bind _ fun y => PMF.pure (S y)) True) (funext fun _ => congrArg _ (funext fun k => dif_pos k.2))
abbrev Place' := (Dig × ℕ × ℕ × Use × Bool) ⊕ (Dig × Dig) × ℕ × ℕ × Bool
theorem both_four (A A' C C' : Type) {B : Type} [Fintype A] [Fintype A'] [Fintype C] [Fintype C'] (S : Finset B) :
    ∃ s : Finset ((A × B × B × C) ⊕ A' × B × B × C'), #s = Fintype.card A * (#S * (#S * Fintype.card C)) + Fintype.card A' * (#S * (#S * Fintype.card C')) ∧
      (∀ k a b c, a ∈ S → b ∈ S → .inl (k, a, b, c) ∈ s) ∧ ∀ k a b c, a ∈ S → b ∈ S → .inr (k, a, b, c) ∈ s :=
  ⟨(four A C S).disjSum (four A' C' S), by rw [card_disjSum, card_four, card_four], fun k _ _ c h h' => inl_mem_disjSum.2 (mem_four k c h h'),
    fun k _ _ c h h' => inr_mem_disjSum.2 (mem_four k c h h')⟩
/-- The set s holds each input of a stream. -/
def Holds (s : Finset Place') : Prop := (∀ k a b c, a < 2 ^ 17 → b < 2 ^ 17 → .inl (k, a, b, c) ∈ s) ∧ ∀ k a b c, a < 2 ^ 17 → b < 2 ^ 17 → .inr (k, a, b, c) ∈ s
def spentAt : Place' → Over G Prop
  | .inl c => (streamIn (G := G) c.1 (.inl c.2.1, .inl c.2.2.1) c.2.2.2.1 c.2.2.2.2).elim (.ret False) fun f => spentIn f c.2.2.2.2
  | .inr c => (padIn (G := G) c.1.1 c.1.2 (.inl c.2.1, .inl c.2.2.1) c.2.2.2).elim (.ret False) fun f => spentIn f c.2.2.2
theorem spent_le (c : Place') : lazy (slotLaw G) (spentAt c) (fun _ => none) True ≤ .ofReal (1 / 2 ^ 3000) := by
  rcases c with c | c <;> rw [spentAt]
  · cases e : streamIn (G := G) c.1 (.inl c.2.1, .inl c.2.2.1) c.2.2.2.1 c.2.2.2.2 with
    | none => exact (PMF.pure_apply_of_ne _ _ (by simp)).trans_le zero_le
    | some f => exact spentIn_le f _ (.inl (stream_wide e))
  · cases e : padIn (G := G) c.1.1 c.1.2 (.inl c.2.1, .inl c.2.2.1) c.2.2.2 with
    | none => exact (PMF.pure_apply_of_ne _ _ (by simp)).trans_le zero_le
    | some f => exact spentIn_le f _ (.inr (pad_wide e))
set_option exponentiation.threshold 1200 in
theorem few_places : ∃ s : Finset Place', Holds s ∧ #s • ENNReal.ofReal (1 / 2 ^ 3000) ≤ .ofReal (1 / 2 ^ 1900) := by
  obtain ⟨s, e, c⟩ := both_four Dig (Dig × Dig) (Use × Bool) Bool (range (2 ^ 17))
  refine ⟨s, ⟨fun k a b x u v => c.1 k a b x (mem_range.2 u) (mem_range.2 v), fun k a b x u v => c.2 k a b x (mem_range.2 u) (mem_range.2 v)⟩, ?_⟩
  have cs : #s ≤ 2 ^ 1100 := by
    have u : Fintype.card (Use × Bool) = 76 := by decide
    have d : Fintype.card Dig = 256 ^ 64 := by simp
    rw [e, u, Fintype.card_prod, d, Fintype.card_bool, card_range]; norm_num
  generalize #s = n at cs
  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have : (n : ℝ) ≤ 2 ^ 1100 := by exact_mod_cast cs
  have p (k : ℕ) : (0 : ℝ) < 2 ^ k := by positivity
  rw [mul_one_div, div_le_div_iff₀ (p _) (p _), one_mul, show 3000 = 1100 + 1900 from rfl, pow_add]
  exact mul_le_mul_of_nonneg_right this (p _).le
theorem spent_seen {s : Finset Place'} (hs : Holds s) (t : Whole G) (h : ¬ Full fun z => t (.inr z)) : 1 ≤ ∑ c ∈ s, fixed t (spentAt c) True := by
  have go (c) (m : c ∈ s) (e : fixed t (spentAt c) = PMF.pure True) : 1 ≤ ∑ c ∈ s, fixed t (spentAt c) True :=
    le_trans (le_of_eq (by rw [e, PMF.pure_apply_self])) (single_le_sum (f := fun c => fixed t (spentAt c) True) (fun _ _ => zero_le) m)
  simp only [Full, not_and_or, not_forall, not_not] at h
  obtain ⟨rk, n, u, b', f, e, sp⟩ | ⟨k, rid, n, b', f, e, sp⟩ := h
  · obtain ⟨⟨a, b, rfl, u₁, u₂⟩, -⟩ := stream_input e
    refine go (.inl (rk, a, b, u, b')) (hs.1 rk a b (u, b') (by omega) (by omega)) ?_
    rw [spentAt]; dsimp only; rw [e]
    exact congrArg PMF.pure (eq_true sp)
  · have p := (map_some e).1
    rcases n with ⟨a | a, b | b⟩ <;> simp only [inParts] at p <;> try cases p
    refine go (.inr ((k, rid), a, b, b')) (hs.2 (k, rid) a b b' ?_ ?_) ?_
    iterate 2 split_ifs at p <;> first | omega | cases p
    rw [spentAt]; dsimp only; rw [e]
    exact congrArg PMF.pure (eq_true sp)
theorem mean_le {p : PMF β} {f f' : β → PMF Prop} {ε : ℝ≥0∞} (h : ∀ b, f b True ≤ f' b True + ε) : p.bind f True ≤ p.bind f' True + ε := by
  rw [PMF.bind_apply, PMF.bind_apply]
  refine (ENNReal.tsum_le_tsum fun b => mul_le_mul_right (h b) _).trans_eq ?_
  simp only [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
theorem swaps : Swaps := fun G T w hG hT good P => by
  have : ∀ z : Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  have : ∀ z, Countable (Side.Ans z) := fun z => by cases z <;> infer_instance
  have : ∀ z, Countable (Two Side.Ans (Slot.Ans G) z) := fun z => by cases z <;> infer_instance
  obtain ⟨S, hS, few⟩ := few_places
  let e : Low → Side ⊕ Slot G := fun y => .inl (.inr y)
  have he : Injective e := fun _ _ u => by cases u; rfl
  rw [← lazy_left, ← lazy_right, pin_class (e := e) (m := fun _ => id) _ he fun _ => PMF.map_id _, pin_class (e := e) (m := fun _ => id) _ he fun _ => PMF.map_id _]
  refine mean_le fun μ => ?_
  have one := oneToOne G T w μ hG hT good
  let _ (i) : Fintype {z // groupOf T w (topOf T μ) z = i} := .ofFinite _
  obtain ⟨rd, still, rl, rr, turn⟩ := Turn.turns sideLaw (groupOf T w (topOf T μ)) (flipped T w (topOf T μ)) (flip_flip one) fun _ _ z => flip_near one z
  refine (turn _).symm.trans_le ((lazy_le_sum (slotLaw G) (insertNone S) _
    (fun s => s.elim (((P.via (onRight T w)).via readR).via (pinAll e (fun _ => id) μ)) spentAt) 0 _ fun t => ?_).trans ?_)
  · rw [add_zero, sum_insertNone]
    by_cases h : Full fun z => t (.inr z)
    swap; · exact (PMF.coe_le_one _ _).trans (le_add_left (spent_seen hS t h))
    refine le_trans (le_of_eq (congrArg (fun p : PMF Prop => p True) ?_)) le_self_add
    let g : Slots G := fun z => t (.inr z); let o : (z : Ora) → z.Ans := fun z => t (.inl (.inl z))
    have same := same_read (o := o) one (cohort_named hG hT good) h
    refine (Turn.fixed_via _ _ still _).trans <| (fixed_pinAll ..).trans <| (Turn.fixed_via _ _ (fun _ => noDraw_map _ (noDraw_call _)) _).trans <|
      (Turn.fixed_via _ _ (fun z => (same z).1) _).trans <| Eq.trans ?_ <| Eq.symm <| (fixed_pinAll ..).trans <|
      (Turn.fixed_via _ _ (fun _ => noDraw_map _ (noDraw_call _)) _).trans (Turn.fixed_via _ _ (fun z => (same z).2.1) _)
    have o₁ (t : Whole G) (z : Ora) : putAll e (fun _ => id) t μ (.inl (.inl z)) = t (.inl (.inl z)) := putAll_out t μ fun ⟨_, u⟩ => by cases u
    have o₂ (t : Whole G) (z : Slot G) : putAll e (fun _ => id) t μ (.inr z) = t (.inr z) := putAll_out t μ fun ⟨_, u⟩ => by cases u
    have o₃ (t : Whole G) (y : Low) : putAll e (fun _ => id) t μ (.inl (.inr y)) = μ y := putAll_in (e := e) (m := fun _ => id) he t μ y
    let t' : Whole G := fun z => Hop.eval t (rd z)
    have a₁ : (fun z => Hop.eval (putAll e (fun _ => id) (fun z => Hop.eval t (rd z)) μ) (readL z)) = veiledOf o μ (flipped T w (topOf T μ) g) := funext fun z => by
      rcases z with (z | f | x) | y
      exacts [(o₁ t' z).trans (rl t _), (o₂ t' (.inr (.inl f))).trans (rr t _), (o₂ t' (.inr (.inr x))).trans (rr t _), o₃ t' y]
    have a₂ : (fun z => Hop.eval (putAll e (fun _ => id) t μ) (readR z)) = rightOf o μ g := funext fun z => by
      rcases z with ((z | x) | x) | (f | x) | y
      exacts [o₁ t z, o₂ t (.inl (.inl x)), o₂ t (.inl (.inr x)), o₂ t (.inr (.inl f)), o₂ t (.inr (.inr x)), o₃ t y]
    refine congrArg (fixed · P) (funext fun z => ?_)
    exact (congrArg (Hop.eval · _) a₁).trans ((same z).2.2.trans (congrArg (Hop.eval · _) a₂).symm)
  · rw [add_zero, sum_insertNone]
    exact add_le_add le_rfl ((sum_le_card_nsmul _ _ (.ofReal (1 / 2 ^ 3000)) fun s _ => spent_le s).trans few)
end MoulinMajority.Sealed.OnBytes.Moves.Making
