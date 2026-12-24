import MoulinMajority.Sealed.OnBytes.Keys.Tables.Flip
/-! # Both sides read one table -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Keys.Making
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup plain Coins
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type}
open MoulinMajority.Byte
/-! ## A point that is read first -/
section Pin
variable {Z : Type} {V : Z → Type}
def put (g : (z : Z) → V z) (z₀ : Z) (c : V z₀) (z : Z) : V z := if h : z = z₀ then h ▸ c else g z
def pin (z₀ : Z) (c : V z₀) (z : Z) : Prog Z V (V z) := if h : z = z₀ then .ret (h ▸ c) else call z
theorem put_self (g : (z : Z) → V z) (z₀ c) : put g z₀ c z₀ = c := dif_pos rfl
theorem put_ne (g : (z : Z) → V z) {z₀ z} (c) (h : z ≠ z₀) : put g z₀ c z = g z := dif_neg h
theorem fixed_pin (g : (z : Z) → V z) (z₀ c) (p : Prog Z V α) : fixed g (p.via (pin z₀ c)) = fixed (put g z₀ c) p := by
  refine (Turn.fixed_via _ _ (fun z => ?_) _).trans (congrArg (fixed · p) (funext fun z => ?_))
  · unfold pin; split_ifs; exacts [trivial, noDraw_call _]
  · unfold pin put; split_ifs <;> rfl
theorem lazy_pin (ν : (z : Z) → PMF (V z)) (z₀ c) (p : Prog Z V α) (T) : lazy ν p (update T z₀ (some c)) = lazy ν (p.via (pin z₀ c)) T := by
  induction p generalizing T with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b T)
  | ask z k ih =>
    show _ = lazy ν ((pin z₀ c z).bind fun y => (k y).via (pin z₀ c)) T
    by_cases e : z = z₀
    · subst e
      rw [pin, dif_pos rfl, lazy, update_self]; exact ih _ T
    · rw [pin, dif_neg e, lazy, update_of_ne e]
      show _ = lazy ν (.ask z fun y => (k y).via (pin z₀ c)) T
      rw [lazy]
      cases T z with
      | some v => exact ih v T
      | none => exact congrArg (ν z).bind (funext fun v => by rw [update_comm (Ne.symm e)]; exact ih v _)
theorem pinned (ν : (z : Z) → PMF (V z)) (z₀) (k k' : V z₀ → Prog Z V Prop) (ε : ℝ≥0∞)
    (h : ∀ c, lazy ν ((k c).via (pin z₀ c)) (fun _ => none) True ≤ lazy ν ((k' c).via (pin z₀ c)) (fun _ => none) True + ε) :
    lazy ν (.ask z₀ k) (fun _ => none) True ≤ lazy ν (.ask z₀ k') (fun _ => none) True + ε := by
  simp only [lazy, lazy_pin, PMF.bind_apply]
  refine (ENNReal.tsum_le_tsum fun c => mul_le_mul_right (h c) _).trans_eq ?_
  simp only [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
end Pin

variable {T : Site} {pk : Party G → Bytes} {cx : Bytes} {g g' : Slots G} {x : More G} {f : Fun}
/-! ## Groups -/
def Atom.point : Atom G → More G | .whole x => x | .wide s _ => .wide s | .pad k rid a b _ => .pad k rid a b
def Atom.rest : Atom G → Option (Fin 4 ⊕ Bool) | .whole _ => none | .wide _ j => some (.inl j) | .pad _ _ _ _ h => some (.inr h)
theorem Atom.ext' {a a' : Atom G} (h : a.point = a'.point) (h' : a.rest = a'.rest) : a = a' := by
  cases a <;> cases a' <;> simp_all [Atom.point, Atom.rest]
variable (T pk cx) in
def grouped : Slot G → (Point G ⊕ Fun) ⊕ More G
  | .inl (.inr (.inl f)) => if h : ∃ a : Atom G, a.input T pk cx = some f then .inr h.choose.point else .inl (groupOf (T.setting pk) (.inr (.inl f)))
  | .inl z => .inl (groupOf (T.setting pk) z)
  | .inr (.inl x) | .inr (.inr x) => .inr x
theorem grouped_other {z} (h : Other T pk cx z) : grouped T pk cx (.inl z) = .inl (groupOf (T.setting pk) z) := by
  rcases z with x | f | x
  exacts [rfl, dif_neg (h f rfl), rfl]
theorem other_or (z : OnBytes.Slot G) : Other T pk cx z ∨ ∃ f, z = .inr (.inl f) ∧ ∃ a : Atom G, a.input T pk cx = some f := by
  by_cases o : Other T pk cx z
  · exact .inl o
  · simp only [Other, not_forall, not_not] at o
    obtain ⟨f, e, c⟩ := o; exact .inr ⟨f, e, c⟩
instance groupedFinite (i : (Point G ⊕ Fun) ⊕ More G) : Finite {z // grouped T pk cx z = i} := by
  cases i with
  | inl j =>
    refine Set.Finite.to_subtype (s := {z | grouped T pk cx z = .inl j})
      (((Set.finite_coe_iff (s := {y | groupOf (T.setting pk) y = j})).1 (groupFinite j)).image Sum.inl |>.subset fun z e => ?_)
    rcases z with z | x | x
    · obtain o | ⟨f, rfl, c⟩ := other_or (T := T) (pk := pk) (cx := cx) z
      · exact ⟨z, Sum.inl.inj ((grouped_other o).symm.trans e), rfl⟩
      · cases (dif_pos c).symm.trans e
    all_goals cases e
  | inr x =>
    let code : Slot G → Bool ⊕ Option (Fin 4 ⊕ Bool) := fun
      | .inl (.inr (.inl f)) => .inr (if h : ∃ a : Atom G, a.input T pk cx = some f then h.choose.rest else none)
      | .inr (.inl _) => .inl true | _ => .inl false
    refine Finite.of_injective (fun z => code z.1) fun ⟨z, e⟩ ⟨z', e'⟩ c => Subtype.ext ?_
    rcases z with (y | f | y) | y | y <;> rcases z' with (y' | f' | y') | y' | y' <;>
      simp only [code, grouped, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at c e e' ⊢
    · split_ifs at c e e' with u u'
      have := Atom.ext' ((Sum.inr.inj e).trans (Sum.inr.inj e').symm) c
      exact Option.some.inj (u.choose_spec.symm.trans (this ▸ u'.choose_spec))
    all_goals exact e.trans e'.symm
variable (first : ∀ (a a' : OnBytes.Atom G) f, a.input (T.setting pk) = some f → a'.input (T.setting pk) = some f → a = a')
  (one : ∀ (a a' : Atom G) f, a.input T pk cx = some f → a'.input T pk cx = some f → a = a')
include one in
theorem grouped_atom {a : Atom G} (h : a.input T pk cx = some f) : grouped T pk cx (.inl (.inr (.inl f))) = .inr a.point := by
  have e : ∃ a : Atom G, a.input T pk cx = some f := ⟨a, h⟩
  exact (dif_pos e).trans (by rw [one _ _ _ e.choose_spec h])
include first one in
theorem flip_near' (z) (h : ∀ y, grouped T pk cx y = grouped T pk cx z → g y = g' y) : flipped T pk cx g z = flipped T pk cx g' z := by
  rcases z with z | x | x
  · obtain o | ⟨f, rfl, a, e⟩ := other_or (T := T) (pk := pk) (cx := cx) z
    · rw [flip_other o, flip_other o]
      exact flip_near first z fun y c => h (.inl y) (by rw [grouped_other o, grouped_other (other_of_group o c), c])
    have s := h _ rfl; have t := h (.inr (.inl a.point)) (grouped_atom one e).symm
    have s' : str (inner g) f = str (inner g') f := str_congr s
    rw [flip_atom one e, flip_atom one e]
    cases a <;> simp only [Atom.point] at t <;> simp only [atomAt, s', s, t]
  · have t := h (.inr (.inl x)) rfl; have s := h (.inr (.inr x)) rfl
    have F (a : Atom G) (f) (p : a.point = x) (e : a.input T pk cx = some f) : g (.inl (.inr (.inl f))) = g' (.inl (.inr (.inl f))) := h _ (p ▸ grouped_atom one e)
    by_cases c : Single x
    · refine (valueAt_single c).trans (Eq.trans ?_ (valueAt_single c).symm)
      cases e : T.input pk cx x with
      | none => exact s
      | some f => exact congrArg (fun w => x.cut (bytesOf f w)) (F (.whole x) f rfl e)
    cases x with
    | wide u => exact funext fun j => str_congr (g := inner g) (g' := inner g') (F (.wide u j) _ rfl rfl)
    | pad k rid a b =>
      rw [val_pad, val_pad, t, s]
      split_ifs with n
      swap; · rfl
      have d (b') : str (inner g) (padIn k rid a b b') = str (inner g') (padIn k rid a b b') := str_congr (F (.pad k rid a b b') _ rfl (if_pos n))
      simp only [drawnOn, d]
    | _ => exact (c trivial).elim
  · rw [flip_spare, flip_spare, h (.inr (.inl x)) rfl, h (.inr (.inr x)) rfl]

/-! ## Tables with no spent stream -/
variable (T pk g) in
def Full : Prop := OnBytes.Full (T.setting pk) (inner g) ∧ ∀ k rid a b h, (T.setting pk).Names [a, b] → ¬ (str (inner g) (padIn k rid a b h)).Spent (modulus h)
include first one in
theorem Full.flip (h : Full T pk g) : Full T pk (flipped T pk cx g) :=
  ⟨fun rk a b u b' f n e => by
    rw [str_congr (g := inner (flipped T pk cx g)) (g' := OnBytes.flipped (T.setting pk) (inner g))
      (flip_other (other_atom (b := .stream rk a b u b') ((if_pos n).trans e)))]
    exact OnBytes.Full.flip first h.1 rk a b u b' f n e, fun k rid a b b' n c => h.2 k rid a b b' n ((spent_flip one n).1 c)⟩
abbrev Whole (G : Setup) := (z : Ora ⊕ Slot G) → Two Ora.Ans (Slot.Ans G) z
def leftOf' (o : (z : Ora) → z.Ans) (g : Slots G) : (z : Octet G) → Octet.Ans G z | .inl z => leftOf o (inner g) z | .inr x => g (.inr (.inr x))
def rightOf' (o : (z : Ora) → z.Ans) (g : Slots G) : (z : Wide G) → Wide.Ans G z
  | .inl (.inl z) => rightOf o (inner g) (.inl z) | .inl (.inr x) => g (.inr (.inl x))
  | .inr (.inl c) => rightOf o (inner g) (.inr c) | .inr (.inr x) => g (.inr (.inr x))
variable {o : (z : Ora) → z.Ans}
theorem value_single' (h : Single x) : T.value pk cx x = (T.input pk cx x).elim (.ask (.inr x) .ret) fun f => lifted ((fun y => x.cut (bytesOf f y)) <$> fn f) := by
  cases x <;> first | rfl | exact h.elim
theorem value_at' (h : Full T pk g) (x : More G) : NoDraw (T.value pk cx x) ∧ Hop.eval (leftOf' o g) (T.value pk cx x) = valueAt T pk cx g x := by
  by_cases c : Single x
  · rw [value_single' c, valueAt_single c]
    cases T.input pk cx x
    exacts [⟨fun _ => trivial, rfl⟩, ⟨fun _ => trivial, rfl⟩]
  cases x with
  | wide u => exact ⟨noDraw_via (noDraw_each fun _ _ => trivial) fun _ _ => trivial,
      (eval_via ..).trans ((eval_each ..).trans (funext fun j => (str_wide g u j).symm))⟩
  | pad k rid a b =>
    unfold Site.value valueAt; dsimp only; split_ifs with n
    swap; · exact ⟨fun _ => trivial, rfl⟩
    refine ⟨fun _ _ => trivial, funext fun i => ?_⟩
    simp only [drawnOn, if_neg (h.2 _ _ _ _ _ n)]
    rw [str_pad, str_pad]; rfl
  | _ => exact (c trivial).elim
theorem widened_at (p : Broads G α) (h : NoDraw p) : NoDraw (p.via widened) ∧ Hop.eval (rightOf' o g) (p.via widened) = Hop.eval (rightOf o (inner g)) p :=
  ⟨noDraw_via h fun z => by cases z <;> exact fun _ => trivial,
    (eval_via ..).trans (congrArg (Hop.eval · p) (funext fun z => by cases z <;> rfl))⟩
theorem back_at' (h : Full T pk g) (z : Octet G) : NoDraw (back T pk cx z) ∧ Hop.eval (rightOf' o g) (back T pk cx z) = leftOf' o (flipped T pk cx g) z := by
  have old (z : OnBytes.Octet G) := And.intro (widened_at (o := o) (g := g) _ (back_at (o := o) h.1 z).1).1
    ((widened_at (o := o) (g := g) _ (back_at (o := o) h.1 z).1).2.trans (back_at h.1 z).2)
  rcases z with (z | f | x) | x
  · exact old (.inl z)
  · show _ ∧ _ = flipped T pk cx g (.inl (.inr (.inl f)))
    unfold back flipped; dsimp only; split_ifs with c
    swap; · exact old (.inr (.inl f))
    have e := c.choose_spec
    generalize c.choose = a at e
    cases a with
    | whole x => exact ⟨fun _ _ => trivial, rfl⟩
    | wide => exact ⟨fun _ => trivial, rfl⟩
    | pad k rid a b b' =>
      obtain ⟨n, rfl⟩ := ite_some e
      exact ⟨fun _ _ => trivial, (if_neg (h.2 _ _ _ _ _ n)).symm⟩
  · exact old (.inr (.inr x))
  · show _ ∧ _ = flipped T pk cx g (.inr (.inr x))
    rw [flip_spare]; unfold back; dsimp only
    split_ifs <;> exact ⟨fun _ => trivial, rfl⟩

/-! ## The claim -/
theorem more_finite (x : More G) : Finite x.Ans := by cases x <;> infer_instance
instance slotFinite' (z : Slot G) : Finite (Slot.Ans G z) := by
  rcases z with z | x | x
  exacts [slotFinite z, more_finite x, more_finite x]
instance slotNonempty' (z : Slot G) : Nonempty (Slot.Ans G z) := by
  rcases z with z | x | x
  exacts [slotNonempty z, ⟨x.cut 0⟩, ⟨x.cut 0⟩]
instance slotFintype' (z : Slot G) : Fintype (Slot.Ans G z) := .ofFinite _
theorem more_law (x : More G) (i : Fintype x.Ans) : x.law = @unif _ i ⟨x.cut 0⟩ := by cases x <;> exact unif_eq _ i ⟨0⟩
abbrev Over (G : Setup) := Prog (Ora ⊕ Slot G) (Two Ora.Ans (Slot.Ans G))
def slotLaw (G : Setup) : (z : Ora ⊕ Slot G) → PMF (Two Ora.Ans (Slot.Ans G) z) := laws Ora.law fun z => unif (Slot.Ans G z)
def placeL : Octet G → Ora ⊕ Slot G | .inl (.inl z) => .inl z | .inl (.inr c) => .inr (.inl (.inr c)) | .inr x => .inr (.inr (.inr x))
def castL : (z : Octet G) → Two Ora.Ans (Slot.Ans G) (placeL z) → Octet.Ans G z
  | .inl (.inl _) => id | .inl (.inr (.inl _)) => id | .inl (.inr (.inr _)) => id | .inr _ => id
def placeR : Wide G → Ora ⊕ Slot G
  | .inl (.inl (.inl z)) => .inl z | .inl (.inl (.inr x)) => .inr (.inl (.inl x)) | .inl (.inr x) => .inr (.inr (.inl x))
  | .inr (.inl c) => .inr (.inl (.inr c)) | .inr (.inr x) => .inr (.inr (.inr x))
def castR : (z : Wide G) → Two Ora.Ans (Slot.Ans G) (placeR z) → Wide.Ans G z
  | .inl (.inl (.inl _)) => id | .inl (.inl (.inr _)) => id | .inl (.inr _) => id | .inr (.inl (.inl _)) => id | .inr (.inl (.inr _)) => id | .inr (.inr _) => id
def readL (z : Octet G) : Over G (Octet.Ans G z) := castL z <$> call (placeL z)
def readR (z : Wide G) : Over G (Wide.Ans G z) := castR z <$> call (placeR z)
theorem lazy_left (p : Octets G Prop) : lazy (slotLaw G) (p.via readL) (fun _ => none) = lazy (Octet.law G) p fun _ => none :=
  Moment.tables.1 _ _ _ _ _ (Octet.law G) (slotLaw G) placeL castL p
    (fun a b c => by rcases a with (a | a) | a <;> rcases b with (b | b) | b <;> simp_all [placeL]) fun z => by
    rcases z with (z | f | x) | x
    exacts [PMF.map_id _, (PMF.map_id _).trans (fun_law f _).symm, (PMF.map_id _).trans (point_law x _).symm, (PMF.map_id _).trans (more_law x _).symm]
theorem lazy_right (p : Wides G Prop) : lazy (slotLaw G) (p.via readR) (fun _ => none) = lazy (Wide.law G) p fun _ => none :=
  Moment.tables.1 _ _ _ _ _ (Wide.law G) (slotLaw G) placeR castR p
    (fun a b c => by rcases a with ((a | a) | a) | a | a <;> rcases b with ((b | b) | b) | b | b <;> simp_all [placeR]) fun z => by
    rcases z with ((z | x) | x) | (f | x) | x
    exacts [PMF.map_id _, (PMF.map_id _).trans (point_law x _).symm, (PMF.map_id _).trans (more_law x _).symm, (PMF.map_id _).trans (fun_law f _).symm,
      (PMF.map_id _).trans (point_law x _).symm, (PMF.map_id _).trans (more_law x _).symm]
/-- The table whose slots are turned. -/
def turnedAt (T : Site) (pk : Party G → Bytes) (cx : Bytes) (t : Whole G) : Whole G | .inl z => t (.inl z) | .inr z => flipped T pk cx (fun y => t (.inr y)) z
include first one in
theorem same_run (t : Whole G) (h : Full T pk fun z => t (.inr z)) (P : Mixeds G Prop) :
    fixed (turnedAt T pk cx t) ((P.via (onLeft T pk cx)).via readL) = fixed t ((P.via (onRight T pk cx)).via readR) := by
  let g : Slots G := fun z => t (.inr z); let o : (z : Ora) → z.Ans := fun z => t (.inl z)
  have h' := Full.flip first one h
  have nl : ∀ z, NoDraw (onLeft T pk cx z) := fun z => by
    rcases z with z | (z | x) | x
    exacts [fun _ => trivial, fun _ => trivial, noDraw_via (value_at (o := o) h.1 x).1 fun _ _ => trivial, (value_at' (o := o) h x).1]
  have nr : ∀ z, NoDraw (onRight T pk cx z) := fun z => by
    rcases z with z | z
    exacts [(back_at' (o := o) h z).1, fun _ => trivial]
  have a₁ : (fun z => Hop.eval (turnedAt T pk cx t) (castL z <$> call (placeL z))) = leftOf' o (flipped T pk cx g) := funext fun z => by rcases z with (z | f | x) | x <;> rfl
  have a₂ : (fun z => Hop.eval t (castR z <$> call (placeR z))) = rightOf' o g := funext fun z => by rcases z with ((z | x) | x) | (f | x) | x <;> rfl
  refine (Turn.fixed_via _ _ (fun _ => noDraw_map _ (noDraw_call _)) _).trans <| (Turn.fixed_via _ _ nl _).trans <|
    Eq.trans ?_ ((Turn.fixed_via _ _ (fun _ => noDraw_map _ (noDraw_call _)) _).trans (Turn.fixed_via _ _ nr _)).symm
  rw [a₁, a₂]
  refine congrArg (fixed · P) (funext fun z => ?_)
  rcases z with z | (z | x) | x
  · exact (back_at' h z).2.symm
  · rfl
  · exact (eval_via ..).trans ((value_at (o := o) h'.1 x).2.trans (flip_back first (other_point x)))
  · exact (value_at' h' x).2.trans (congrFun (flip_flip first one g) (.inr (.inl x)))
/-- The slot of the hash of the committee. -/
abbrev cohortAt (T : Site) (pk : Party G → Bytes) : Ora ⊕ Slot G := .inr (.inl (.inr (.inl (T.cohortIn pk))))
include first one in
theorem turned_put (t : Whole G) (c) : put (turnedAt T pk cx t) (cohortAt T pk) c = turnedAt T pk cx (put t (cohortAt T pk) c) := funext fun z => by
  have o : Other T pk cx (.inr (.inl (T.cohortIn pk))) := fun _ e => by cases e; exact cohort_second
  by_cases e : z = cohortAt T pk
  · subst e
    refine (put_self ..).trans (Eq.symm ?_)
    refine (flip_other (g := fun y => put t (cohortAt T pk) c (.inr y)) o).trans ((flip_free cohort_first).trans ?_)
    exact put_self t (cohortAt T pk) c
  rw [put_ne _ _ e]
  rcases z with z | z
  · exact (put_ne t c e).symm
  refine flip_near' first one z fun y u => (put_ne t c fun v => e ?_).symm
  cases v
  rw [grouped_other o, show groupOf (T.setting pk) (.inr (.inl (T.cohortIn pk))) = .inr (T.cohortIn pk) from dif_neg cohort_first] at u
  rcases z with z | x | x
  · obtain o' | ⟨f, rfl, a⟩ := other_or (T := T) (pk := pk) (cx := cx) z
    · rw [grouped_other o'] at u
      rcases z with x | f | x
      · cases u
      · simp only [groupOf] at u
        split_ifs at u <;> cases u; rfl
      · cases u
    · cases u.trans (dif_pos a)
  all_goals cases u
theorem Full.put {t : Whole G} (h : Full T pk fun z => t (.inr z)) (c) : Full T pk fun z => put t (cohortAt T pk) c (.inr z) :=
  ⟨fun rk a b u b' f n e => by
    obtain ⟨l, y, rfl⟩ := stream_form e
    rw [str_congr (g' := inner fun z => t (.inr z)) (put_ne t (z := .inr (.inl (.inr (.inl (.g l y))))) c nofun)]; exact h.1 rk a b u b' _ n e,
  fun k rid a b b' n => by
    rw [str_congr (g' := inner fun z => t (.inr z)) (put_ne t (z := .inr (.inl (.inr (.inl (padIn k rid a b b'))))) c nofun)]; exact h.2 k rid a b b' n⟩
/-- The string at the input f is spent. -/
def spentIn (f : Fun) (h : Bool) : Over G Prop := .ask (.inr (.inl (.inr (.inl f)))) fun w => .ret (Stream.Spent (modulus h) fun k => bytesOf f w k)
theorem spentIn_le (f : Fun) (h : Bool) (e : (∃ l y, f = .g l y) ∨ ∃ k l y, f = .prf k l y) :
    lazy (slotLaw G) (spentIn f h) (fun _ => none) True ≤ .ofReal (1 / 2 ^ 3000) := by
  refine le_trans (le_of_eq ?_) (spent_rare (modulus h) (by cases h <;> simp [modulus]))
  have u (p : PMF Stream) (S : Stream → Prop) : (p.bind fun w => PMF.pure (S w)) True = p.toOuterMeasure {w | S w} := by
    rw [PMF.bind_apply, PMF.toOuterMeasure_apply]
    exact tsum_congr fun w => by by_cases c' : S w <;> simp [c', Set.indicator]
  obtain ⟨l, y, rfl⟩ | ⟨k, l, y, rfl⟩ := e
  · rw [← u, unif_eq _ (slotFintype' (G := G) (.inl (.inr (.inl (.g l y)))))]
    exact congrArg (fun S : Stream → Prop => (PMF.bind _ fun w => PMF.pure (S w)) True) (funext fun w => congrArg _ (funext fun k => dif_pos k.2))
  · rw [← u, unif_eq _ (slotFintype' (G := G) (.inl (.inr (.inl (.prf k l y)))))]
    exact congrArg (fun S : Stream → Prop => (PMF.bind _ fun w => PMF.pure (S w)) True) (funext fun w => congrArg _ (funext fun k => dif_pos k.2))
abbrev Place' (G : Setup) := Spot' G ⊕ (Dig × Dig) × Party G × Party G × Bool
theorem both_four (A A' C C' : Type) {B : Type} [Fintype A] [Fintype A'] [Fintype C] [Fintype C'] (S : Finset B) :
    ∃ s : Finset ((A × B × B × C) ⊕ A' × B × B × C'), #s = Fintype.card A * (#S * (#S * Fintype.card C)) + Fintype.card A' * (#S * (#S * Fintype.card C')) ∧
      (∀ k a b c, a ∈ S → b ∈ S → .inl (k, a, b, c) ∈ s) ∧ ∀ k a b c, a ∈ S → b ∈ S → .inr (k, a, b, c) ∈ s :=
  ⟨(four A C S).disjSum (four A' C' S), by rw [card_disjSum, card_four, card_four], fun k _ _ c h h' => inl_mem_disjSum.2 (mem_four k c h h'),
    fun k _ _ c h h' => inr_mem_disjSum.2 (mem_four k c h h')⟩
/-- The set s holds each input of a stream among the members of committee ρ. -/
def Covers (ρ : ℕ) (s : Finset (Place' G)) : Prop :=
  (∀ k a b c, a ∈ G.members ρ → b ∈ G.members ρ → .inl (k, a, b, c) ∈ s) ∧ ∀ k a b c, a ∈ G.members ρ → b ∈ G.members ρ → .inr (k, a, b, c) ∈ s
def spentAt' : Place' G → Over G Prop
  | .inl c => (streamIn c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2).elim (.ret False) fun f => spentIn f c.2.2.2.2
  | .inr c => spentIn (padIn c.1.1 c.1.2 c.2.1 c.2.2.1 c.2.2.2) c.2.2.2
theorem spent_le' (c : Place' G) : lazy (slotLaw G) (spentAt' c) (fun _ => none) True ≤ .ofReal (1 / 2 ^ 3000) := by
  rcases c with c | c
  · rw [spentAt']
    cases e : streamIn c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2 with
    | none => exact (PMF.pure_apply_of_ne _ _ (by simp)).trans_le zero_le
    | some f => exact spentIn_le f _ (.inl (stream_form e))
  · exact spentIn_le _ _ (.inr ⟨_, _, _, rfl⟩)
set_option exponentiation.threshold 1200 in
theorem few_places (hG : G.Ok) (ρ : ℕ) : ∃ s : Finset (Place' G), Covers ρ s ∧ #s • ENNReal.ofReal (1 / 2 ^ 3000) ≤ .ofReal (1 / 2 ^ 1900) := by
  have m := few_members hG ρ
  obtain ⟨s, e, c⟩ := both_four Dig (Dig × Dig) (Use × Bool) Bool (G.members ρ)
  refine ⟨s, c, ?_⟩
  have cs : #s ≤ 2 ^ 1100 := by
    have u : Fintype.card (Use × Bool) = 76 := by decide
    have d : Fintype.card Dig = 256 ^ 64 := by simp
    rw [e, u, Fintype.card_prod, d, Fintype.card_bool]
    exact (Nat.add_le_add (Nat.mul_le_mul le_rfl (Nat.mul_le_mul m (Nat.mul_le_mul m le_rfl)))
      (Nat.mul_le_mul le_rfl (Nat.mul_le_mul m (Nat.mul_le_mul m le_rfl)))).trans (by norm_num)
  generalize #s = n at cs
  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have : (n : ℝ) ≤ 2 ^ 1100 := by exact_mod_cast cs
  have p (k : ℕ) : (0 : ℝ) < 2 ^ k := by positivity
  rw [mul_one_div, div_le_div_iff₀ (p _) (p _), one_mul, show 3000 = 1100 + 1900 from rfl, pow_add]
  exact mul_le_mul_of_nonneg_right this (p _).le
theorem spent_seen' {s : Finset (Place' G)} (hs : Covers T.home s) (t : Whole G) (h : ¬ Full T pk fun z => t (.inr z)) : 1 ≤ ∑ c ∈ s, fixed t (spentAt' c) True := by
  have two {a b : Party G} (n : (T.setting pk).Names [a, b]) : a ∈ G.members T.home ∧ b ∈ G.members T.home :=
    ⟨n.1 a List.mem_cons_self, n.1 b (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  have go (c) (m : c ∈ s) (e : fixed t (spentAt' c) = PMF.pure True) : 1 ≤ ∑ c ∈ s, fixed t (spentAt' c) True :=
    le_trans (le_of_eq (by rw [e, PMF.pure_apply_self])) (single_le_sum (f := fun c => fixed t (spentAt' c) True) (fun _ _ => zero_le) m)
  simp only [Full, OnBytes.Full, not_and_or, not_forall, not_not] at h
  obtain ⟨rk, a, b, u, b', f, n, e, sp⟩ | ⟨k, rid, a, b, b', n, sp⟩ := h
  · refine go (.inl (rk, a, b, u, b')) (hs.1 rk a b (u, b') (two n).1 (two n).2) ?_
    rw [spentAt']; dsimp only; rw [e]
    exact congrArg PMF.pure (eq_true sp)
  · exact go (.inr ((k, rid), a, b, b')) (hs.2 (k, rid) a b b' (two n).1 (two n).2) (congrArg PMF.pure (eq_true sp))
theorem swaps : Swaps := fun G T pk hG hN P => by
  have first := oneToOne G Unit (T.setting pk) hG hN
  have : ∀ z : Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  have : ∀ z, Countable (Two Ora.Ans (Slot.Ans G) z) := fun z => by cases z <;> infer_instance
  obtain ⟨S, hS, few⟩ := few_places hG T.home
  rw [← lazy_left, ← lazy_right]
  refine pinned (slotLaw G) (cohortAt T pk) (fun c => ((P c).via (onLeft T pk (List.ofFn c))).via readL)
    (fun c => ((P c).via (onRight T pk (List.ofFn c))).via readR) _ fun c => ?_
  have one := Atom.one (T := T) (pk := pk) (cx := List.ofFn (show Dig from c)) hG List.length_ofFn
  let _ (i) : Fintype {z // grouped T pk (List.ofFn (show Dig from c)) z = i} := .ofFinite _
  obtain ⟨rd, still, rl, rr, turn⟩ := Turn.turns Ora.law (grouped T pk (List.ofFn (show Dig from c))) (flipped T pk _) (flip_flip first one)
    fun _ _ z => flip_near' first one z
  refine (turn _).symm.trans_le ((Common.Threshold.Witness.lazy_le_sum (slotLaw G) (insertNone S) _
    (fun s => s.elim ((((P c).via (onRight T pk (List.ofFn c))).via readR).via (pin (cohortAt T pk) c)) spentAt') 0 _ fun t => ?_).trans ?_)
  · rw [add_zero, sum_insertNone]
    by_cases h : Full T pk fun z => t (.inr z)
    swap; · exact (PMF.coe_le_one _ _).trans (le_add_left (spent_seen' hS t h))
    refine le_trans (le_of_eq (congrArg (fun p : PMF Prop => p True) ?_)) le_self_add
    have e : (fun z => Hop.eval t (rd z)) = turnedAt T pk (List.ofFn (show Dig from c)) t := funext fun z => by cases z; exacts [rl .., rr ..]
    refine (Turn.fixed_via _ _ still _).trans ?_
    rw [e, fixed_pin, turned_put first one]
    exact (same_run first one _ (h.put c) (P c)).trans (fixed_pin ..).symm
  · rw [add_zero, sum_insertNone]
    exact add_le_add le_rfl ((sum_le_card_nsmul _ _ (.ofReal (1 / 2 ^ 3000)) fun s _ => spent_le' s).trans few)
end MoulinMajority.Sealed.OnBytes.Keys.Making
