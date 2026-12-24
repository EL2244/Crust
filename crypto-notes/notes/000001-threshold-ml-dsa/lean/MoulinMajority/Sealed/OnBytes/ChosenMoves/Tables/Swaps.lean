import MoulinMajority.Sealed.OnBytes.ChosenMoves.Tables.Reads
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Tables.Pins
/-! # Both sides read one table -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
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
variable (w top) in
def groupOf : Slot G → Pt G ⊕ Fun
  | .inl x | .inr (.inr x) => .inl x
  | .inr (.inl f) => if h : ∃ a : Atom G, a.input w.1 top = some f then .inl h.choose.point else .inr f
instance groupFinite (i : Pt G ⊕ Fun) : Finite {z // groupOf w top z = i} := by
  let code : Slot G → Bool ⊕ Option ((Use × Bool ⊕ Fin 8) ⊕ Fin 4 ⊕ Bool) := fun
    | .inl _ => .inl true | .inr (.inr _) => .inl false
    | .inr (.inl f) => .inr (if h : ∃ a : Atom G, a.input w.1 top = some f then h.choose.rest else none)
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
variable (one : ∀ (a a' : Atom G) f, a.input w.1 top = some f → a'.input w.1 top = some f → a = a')
include one
theorem group_atom {a : Atom G} (h : a.input w.1 top = some f) : groupOf w top (.inr (.inl f)) = .inl a.point := by
  have e : ∃ a : Atom G, a.input w.1 top = some f := ⟨a, h⟩
  exact (dif_pos e).trans (by rw [one _ _ _ e.choose_spec h])
omit one in
theorem pair_congr {p : Bool → Option Fun} (h : ∀ b f, p b = some f → g (.inr (.inl f)) = g' (.inr (.inl f))) (t s) : pairAt g p t s = pairAt g' p t s := by
  have d (b) {m} (t s : ZMod m) (k) : drawnOn g (p b) b t s k = drawnOn g' (p b) b t s k := by
    cases e : p b with
    | none => simp only [drawnOn, Option.elim]
    | some f => simp only [drawnOn, Option.elim, str_congr (h b f e)]
  funext k; simp only [pairAt, d]
theorem flip_near (z) (h : ∀ y, groupOf w top y = groupOf w top z → g y = g' y) : flipped w top g z = flipped w top g' z := by
  have key (x : Pt G) (h : ∀ y, groupOf w top y = .inl x → g y = g' y) : flipValue w top g x = flipValue w top g' x ∧ spareAt w top g x = spareAt w top g' x := by
    have t := h (.inl x) rfl; have s := h (.inr (.inr x)) rfl
    have F (a : Atom G) (f) (p : a.point = x) (e : a.input w.1 top = some f) : g (.inr (.inl f)) = g' (.inr (.inl f)) := h _ (p ▸ group_atom one e)
    by_cases c : Single x
    · rw [flipValue_single c, flipValue_single c, spareAt_single c, spareAt_single c, t, s]
      refine ⟨?_, rfl⟩
      cases e : inp w top x with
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
    by_cases c : ∃ a : Atom G, a.input w.1 top = some f
    swap; · exact (dif_neg c).trans (s.trans (show flipped w top g' (.inr (.inl f)) = _ from dif_neg c).symm)
    obtain ⟨a, e⟩ := c
    have t := h (.inl a.point) (group_atom one e).symm
    rw [flip_atom one e, flip_atom one e]
    cases a <;> simp only [Atom.point] at t <;> simp only [atomAt, wholeAt, fillAt, str_congr s, s, t]
  · exact (key x h).2

end One

/-! ## One run on both sides -/
theorem pin_right {ν : Bool × Low → Mask} (e : ∀ y, ν (false, y) = μ y) (z : Broad G) :
    NoDraw (pinRight w z) ∧ Hop.eval (rightOf o ν g) (pinRight w z) = rightOf o (maskCells w μ) g z := by
  rcases z with ((z | x) | z) | (f | x) | ⟨_ | _, y⟩
  case inr.inr.true => exact ⟨trivial, rfl⟩
  case inr.inr.false => exact ⟨fun _ => trivial, e y⟩
  all_goals exact ⟨fun _ => trivial, rfl⟩
theorem same_read (hG : G.Ok) (one : ∀ (a a' : Atom G) f, a.input w.1 (topOf T w μ) = some f → a'.input w.1 (topOf T w μ) = some f → a = a')
    {ν : Bool × Low → Mask} (low : ∀ y, ν (false, y) = μ y) (h : Full g) (z : Mixed G) : NoDraw (onLeft T w z) ∧ NoDraw (onRight T w z) ∧
    Hop.eval (veiledOf o μ (flipped w (topOf T w μ) g)) (onLeft T w z) = Hop.eval (rightOf o ν g) (onRight T w z) := by
  have opened {β : Type} {p : Octets G β} (n : NoDraw p) (g : Slots G) : NoDraw (open' p) ∧ Hop.eval (veiledOf o μ g) (open' p) = Hop.eval (leftOf o g) p :=
    ⟨noDraw_via n fun _ _ => trivial, eval_via ..⟩
  have point (x : Pt G) (top) (e : valueAt w top x = valueAt w (topOf T w μ) x) : NoDraw (open' (valueAt w top x)) ∧
      Hop.eval (veiledOf o μ (flipped w (topOf T w μ) g)) (open' (valueAt w top x)) = g (.inl x) := by
    have v := value_at (w := w) (top := topOf T w μ) (o := o) (Full.flip one h) x
    rw [e]
    exact ⟨(opened v.1 g).1, (opened v.1 _).2.trans (v.2.trans (congrFun (flip_flip one _) (.inl x)))⟩
  have single (x : More G) (s : Single (.inr x)) (top) (e : further w.1 top x = further w.1 (topOf T w μ) x) : valueAt w top (.inr x) = valueAt w (topOf T w μ) (.inr x) := by
    rw [value_single s, value_single s]; exact congrArg (Option.elim · _ _) e
  rcases z with z | (z | x) | x
  · have b := back_at (o := o) hG one h z
    refine and_left_comm.1 ⟨noDraw_via b.1 fun z => (pin_right (o := o) (g := g) low z).1, ?_⟩
    rw [onRight, eval_via, funext fun z => (pin_right low z).2, b.2]
    rcases z with z | f | x
    · exact ⟨fun _ => trivial, rfl⟩
    · simp only [onLeft, veiled, veiledFn, shown, pinLeft]
      cases taskAt T w f with
      | none => cases cohortAt w.1 f <;> exact ⟨fun _ => trivial, rfl⟩
      | some ρ => exact ⟨fun _ _ => trivial, rfl⟩
    · exact ⟨fun _ => trivial, rfl⟩
  · exact ⟨fun _ => trivial, fun _ => trivial, rfl⟩
  · exact ⟨(point (.inl x) (w.top T) rfl).1, fun _ => trivial, (point (.inl x) (w.top T) rfl).2⟩
  · refine and_left_comm.1 ⟨fun _ => trivial, ?_⟩
    cases x with
    | half k a b n =>
      exact ⟨fun m => noDraw_via (value_at (w := w) (o := o) h (.inr (.half k a b n))).1 fun _ _ => trivial,
        (point (.inr (.half k a b n)) (w.topAt T (μ (block 62 n.1.cx 0))) (single (.half k a b n) trivial _ (further_top rfl))).2⟩
    | coins sv d i j =>
      have : Names (w.top T) d.t d.parts ↔ Names (topOf T w μ) d.t d.parts := names_congr (fun _ => (if_pos rfl).symm) fun _ => (if_pos rfl).symm
      exact point (.inr _) (w.top T) (single (.coins sv d i j) trivial _ (by simp only [further, this]))
    | context parts ρ ρ' => exact point (.inr _) (w.top T) (single (.context parts ρ ρ') trivial _ context_top)
    | _ => exact point (.inr _) (w.top T) rfl

/-! ## The claim -/
theorem pt_finite (x : Pt G) : Finite (Pt.Ans G x) := by
  rcases x with (_ | ⟨_, _ | _ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> infer_instance
instance slotFinite (z : Slot G) : Finite (Slot.Ans G z) := by
  rcases z with x | f | x
  exacts [pt_finite x, by cases f <;> infer_instance, pt_finite x]
instance slotNonempty (z : Slot G) : Nonempty (Slot.Ans G z) := by
  rcases z with x | f | x
  exacts [⟨cutAt x 0⟩, ⟨ofBytes f 0⟩, ⟨cutAt x 0⟩]
instance slotFintype (z : Slot G) : Fintype (Slot.Ans G z) := .ofFinite _
theorem pt_law (x : Pt G) (i : Fintype (Pt.Ans G x)) : laws Spot.law More.law x = @unif _ i ⟨cutAt x 0⟩ := by
  rcases x with (_ | ⟨_, _ | _ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> exact unif_eq _ i ⟨0⟩
abbrev Side := Ora ⊕ Bool × Low
abbrev Side.Ans : Side → Type := Two Ora.Ans fun _ => Mask
abbrev sideLaw : (z : Side) → PMF (Side.Ans z) := laws Ora.law fun _ => unif _
abbrev Over (G : Setup) := Prog (Side ⊕ Slot G) (Two Side.Ans (Slot.Ans G))
abbrev Whole (G : Setup) := (z : Side ⊕ Slot G) → Two Side.Ans (Slot.Ans G) z
def slotLaw (G : Setup) : (z : Side ⊕ Slot G) → PMF (Two Side.Ans (Slot.Ans G) z) := laws sideLaw fun z => unif (Slot.Ans G z)
def placeL : Veiled G → Side ⊕ Slot G | .inl (.inl z) => .inl (.inl z) | .inl (.inr c) => .inr (.inr c) | .inr y => .inl (.inr (false, y))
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
  let e : Low → Side ⊕ Slot G := fun y => .inl (.inr (false, y))
  have he : Injective e := fun _ _ u => by cases u; rfl
  rw [← lazy_left, ← lazy_right, pin_class (e := e) (m := fun _ => id) _ he fun _ => PMF.map_id _, pin_class (e := e) (m := fun _ => id) _ he fun _ => PMF.map_id _]
  refine mean_le fun μ => ?_
  have one := oneToOne G T w μ hG hT good
  let _ (i) : Fintype {z // groupOf w (topOf T w μ) z = i} := .ofFinite _
  obtain ⟨rd, still, rl, rr, turn⟩ := Turn.turns sideLaw (groupOf w (topOf T w μ)) (flipped w (topOf T w μ)) (flip_flip one) fun _ _ z => flip_near one z
  refine (turn _).symm.trans_le ((lazy_le_sum (slotLaw G) (insertNone S) _
    (fun s => s.elim (((P.via (onRight T w)).via readR).via (pinAll e (fun _ => id) μ)) spentAt) 0 _ fun t => ?_).trans ?_)
  · rw [add_zero, sum_insertNone]
    by_cases h : Full fun z => t (.inr z)
    swap; · exact (PMF.coe_le_one _ _).trans (le_add_left (spent_seen hS t h))
    refine le_trans (le_of_eq (congrArg (fun p : PMF Prop => p True) ?_)) le_self_add
    let g : Slots G := fun z => t (.inr z); let o : (z : Ora) → z.Ans := fun z => t (.inl (.inl z))
    let ν : Bool × Low → Mask := fun c => putAll e (fun _ => id) t μ (.inl (.inr c))
    have same := same_read (o := o) hG one (ν := ν) (fun y => putAll_in (e := e) (m := fun _ => id) he t μ y) h
    refine (Turn.fixed_via _ _ still _).trans <| (fixed_pinAll ..).trans <| (Turn.fixed_via _ _ (fun _ => noDraw_map _ (noDraw_call _)) _).trans <|
      (Turn.fixed_via _ _ (fun z => (same z).1) _).trans <| Eq.trans ?_ <| Eq.symm <| (fixed_pinAll ..).trans <|
      (Turn.fixed_via _ _ (fun _ => noDraw_map _ (noDraw_call _)) _).trans (Turn.fixed_via _ _ (fun z => (same z).2.1) _)
    have o₁ (t : Whole G) (z : Ora) : putAll e (fun _ => id) t μ (.inl (.inl z)) = t (.inl (.inl z)) := putAll_out t μ fun ⟨_, u⟩ => by cases u
    have o₂ (t : Whole G) (z : Slot G) : putAll e (fun _ => id) t μ (.inr z) = t (.inr z) := putAll_out t μ fun ⟨_, u⟩ => by cases u
    have o₃ (t : Whole G) (y : Low) : putAll e (fun _ => id) t μ (.inl (.inr (false, y))) = μ y := putAll_in (e := e) (m := fun _ => id) he t μ y
    let t' : Whole G := fun z => Hop.eval t (rd z)
    have a₁ : (fun z => Hop.eval (putAll e (fun _ => id) (fun z => Hop.eval t (rd z)) μ) (readL z)) = veiledOf o μ (flipped w (topOf T w μ) g) := funext fun z => by
      rcases z with (z | f | x) | y
      exacts [(o₁ t' z).trans (rl t _), (o₂ t' (.inr (.inl f))).trans (rr t _), (o₂ t' (.inr (.inr x))).trans (rr t _), o₃ t' y]
    have a₂ : (fun z => Hop.eval (putAll e (fun _ => id) t μ) (readR z)) = rightOf o ν g := funext fun z => by
      rcases z with ((z | x) | x) | (f | x) | y
      exacts [o₁ t z, o₂ t (.inl (.inl x)), o₂ t (.inl (.inr x)), o₂ t (.inr (.inl f)), o₂ t (.inr (.inr x)), rfl]
    refine congrArg (fixed · P) (funext fun z => ?_)
    exact (congrArg (Hop.eval · _) a₁).trans ((same z).2.2.trans (congrArg (Hop.eval · _) a₂).symm)
  · rw [add_zero, sum_insertNone]
    exact add_le_add le_rfl ((sum_le_card_nsmul _ _ (.ofReal (1 / 2 ^ 3000)) fun s _ => spent_le s).trans few)
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
