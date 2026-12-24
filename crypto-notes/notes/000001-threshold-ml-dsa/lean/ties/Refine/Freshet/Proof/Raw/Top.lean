import Refine.Freshet.Proof.Raw.Exchange
import Refine.Freshet.Proof.Carry.Opened
/-! # A win on bytes is a forgery in the model -/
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
open Common.Hop (play)
open Refine.Nilas.Raw (pin wide fixed_wide aside_wide fixed_routes lazy_drawn)
open Refine.Nilas.Code (bind_bind)
variable [Lock] {Y : Setting}

/-! ## The reduction in the model's game, as one host -/
abbrev Inner (Y : Setting) := ((Rho × Mat) × Pairs Y) × Kept Y × Dealing.State Y.G
def opening (Y : Setting) : Dealing.O Y.G (((Rho × Mat) × (Party Y → Bytes)) × Inner Y) := do
  let a ← sample (unif (Rho × Mat)); let k ← each Y.s.n fun _ => sample Y.keygen
  pure ((a, fun i => (k i).1), (a, k), .start, .empty)
def middle (x : Whole.Move Y) (s : Inner Y) : Dealing.O Y.G (x.Reply × Inner Y) :=
  (fun e => (e.1.1, s.1, e.1.2, e.2)) <$> (relay s.1.1 (fun i => (s.1.2 i).1) x s.2.1).serve (beneath s.1.1 s.1.2) s.2.2
def verdict (e : End Y) : Dealing.O Y.G Prop := (fun w => w ∨ e.t.forged.isSome ∨ e.t.met) <$> judged e
def ending (E : Fin Y.G.D ↪ Party Y) (o : Code.Output) (s : Inner Y) : Dealing.O Y.G Prop :=
  (Win.closing s.1.1 E o s.2.1).serve (beneath s.1.1 s.1.2) s.2.2 >>= fun r => verdict ⟨s.1.1, s.1.2, r.1.1, r.1.2, r.2⟩
theorem serve_middle {α : Type} (p : Prog (Whole.Move Y) Whole.Move.Reply α) (e t m) : p.serve middle (e, t, m) =
    (fun r => (r.1.1, e, r.1.2, r.2)) <$> (p.serve (relay e.1 fun i => (e.2 i).1) t).serve (beneath e.1 e.2) m := by
  induction p using Prog.induction_do generalizing t m with
  | hp v => rfl
  | hs β l f ih => exact congrArg (Prog.draw l) (funext fun b => ih b t m)
  | hc y f ih => simp only [serve_seq, serve_call, middle, bind_map_left, _root_.map_bind, ih]
theorem played_play (E) (B : Whole.Adversary Y) : played E B >>= verdict = play (opening Y) middle (ending E) B := by
  simp only [played, play, opening, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, serve_middle, Win.finish_eq, serve_seq, bind_map_left, ending]
/-- The adversary with its seats, before the answers of the table go into its bytes. -/
def seated (A : Adversary Y) (i : (Rho × Mat) × (Party Y → Bytes)) : Below Y Code.Output := Prod.fst <$> (A i).serve seating fun _ => none
theorem callable (ok : Y.Ok) (z : Pts Y) : Callable z.1 := by
  obtain ⟨z, hz⟩ := z
  rcases spot_reads ok (List.length_replicate ..) (own_spot ⟨z, hz⟩) with ⟨⟨_, _, rfl⟩, -⟩ | ⟨c, -⟩
  · trivial
  · cases z <;> first | exact c.elim | trivial
theorem mending_pin (ok : Y.Ok) (T : Y.Table) (f : (z : Pts Y) → Own z) (x) (s : Inner Y) :
    Common.fixed T (((mending x).via (pin f)).serve middle s) = Common.fixed T ((pin (fun z => guard z (T z.1) (f z)) x).serve middle s) := by
  rcases x with x | z
  · rfl
  have : Common.fixed T (middle (.point z.1) s) = PMF.pure (some (T z.1), s) := by
    rw [middle, Fix.map, relay, if_pos (callable ok z)]
    refine (congrArg (PMF.map _) ((below_map T s.1.1 s.1.2 _ _ _).trans (by rw [below_call, if_pos (callable ok z), PMF.pure_map]))).trans (PMF.pure_map ..)
  show Common.fixed T (Prog.bind (middle (.point z.1) s) _) = PMF.pure _
  rw [Refine.Nilas.Code.fixed_bind, this, PMF.pure_bind]; rfl
theorem right (ok : Y.Ok) (E) (A : Adversary Y) : letI : ∀ c, MeasurableSpace (Close (Y := Y) c) := fun _ => ⊤
    ∫⁻ u, Common.fixed (Nilas.Raw.both (fun z => u (.inl z)) fun z => guard z (u (.inl z.1)) (u (.inr z))) (wide (opening Y) middle (ending E) (seated A)) True
      ∂Measure.infinitePi (fun c => (laws Point.law (fun z => unif (Own z)) c : PMF (Close (Y := Y) c)).toMeasure) =
    Whole.whole (played E (plain A) >>= verdict) := by
  rw [whole_eq_lazy, played_play]
  refine Eq.symm ((congrArg (fun p => lazy Point.law p (fun _ => none) True)
    (aside_wide (fun z => unif (Own z)) (opening Y) middle (ending E) fun i => (seated A i).via mending).symm).trans ?_)
  rw [ExpandA.Swap.lazy_aside]
  refine (lazy_drawn (V := Close) _ _).trans (lintegral_congr fun u => ?_)
  rw [fixed_wide]
  conv_lhs => rw [show u = Nilas.Raw.both (fun z => u (.inl z)) fun x => u (.inr x) from funext fun c => by cases c <;> rfl, fixed_wide]
  refine congrArg (fun p : PMF Prop => p True) ?_
  simp only [play, Fix.bind, Nilas.Raw.via_via, fixed_routes (mending_pin ok _ _)]

/-! ## Counts -/
section Counts
variable {o : Move Y → Bool} {o' : Whole.Move Y → Bool} {α : Type}
def relayed (x : Move Y) (e : Seats Y × ((z : Pts Y) → Option (Own z))) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> ((seating x e.1).via mending).serve (keeps fun z => unif (Own z)) e.2
theorem plain_eq (A : Adversary Y) (i) : plain A i = Prod.fst <$> (A i).serve relayed (fun _ => none, fun _ => none) := by
  have (p : Prog (Move Y) Move.Reply Code.Output) (S T) : (fun r => (r.1.1, r.1.2, r.2)) <$> ((p.serve seating S).via mending).serve (keeps fun z => unif (Own z)) T =
      p.serve relayed (S, T) := by
    induction p using Prog.induction_do generalizing S T with
    | hp v => rfl
    | hs β l f ih => exact congrArg (Prog.draw l) (funext fun b => ih b S T)
    | hc y f ih => simp only [serve_seq, serve_call, Common.via_bind, relayed, bind_map_left, _root_.map_bind, ih]
  rw [plain, aside, ← this, via_map, serve_map, Functor.map_map, Functor.map_map]
/-- A move of the game passes or ends at once, a seat costs nothing, and a call on bytes is at most one call of the table. -/
theorem relayed_calls (x : Move Y) (e) {n : ℕ} (h1 : ∀ y, x = .code y → (o' y).toNat ≤ n) (h2 : ∀ y z, x = .hash y → (o' (.point z)).toNat ≤ n) :
    (relayed x e).Calls o' n := by
  refine .map ?_
  cases x with
  | seat κ m => trivial
  | code y => rw [seating]; cases shut e.1 y; exacts [⟨h1 y rfl, fun _ => trivial⟩, trivial]
  | hash y =>
    rw [seating]; split
    swap; · trivial
    show (Prog.bind (keeps (V := Whole.Move.Reply) _ (.inr _) e.2) _).Calls _ _
    simp only [keeps]
    split
    · exact ⟨h2 y _ rfl, fun _ => trivial⟩
    · exact fun _ => ⟨h2 y _ rfl, fun _ => trivial⟩
theorem calls_plain {m} (h1 : ∀ x, o' x = o (.code x)) (h2 : ∀ y z, o' (.point z) = o (.hash y)) {A : Adversary Y} {i} (h : (A i).Calls o m) :
    (plain A i).Calls o' m := by
  rw [plain_eq]
  simpa using (Prog.Calls.serve (k := 1) (fun x s => relayed_calls x s (fun y e => by rw [e, h1, one_mul]) fun y z e => by rw [e, h2 y, one_mul]) h _).map
theorem counted {A : Adversary Y} {m q n u} (h : Counted A m q n u) : Whole.Counted (plain A) q n u ∧ ∀ i, NamesAtMost Whole.Move.session m (plain A i) ∅ :=
  ⟨fun i => ⟨calls_plain (fun _ => rfl) (fun _ _ => rfl) (h i).1, calls_plain (fun _ => rfl) (fun _ _ => rfl) (h i).2.1,
    calls_plain (fun _ => rfl) (fun _ _ => rfl) (h i).2.2.1⟩, fun i => by
    rw [plain_eq]
    refine .map _ (.serve_same (fun x s => relayed_calls x s (fun y e => ?_) fun y z _ => ?_) (h i).2.2.2 _)
    · subst e; simp [stray, Move.session]
    · simp [stray, Whole.Move.session]⟩
theorem counted_pin {A : Adversary Y} {m q n u} (h : Counted A m q n u) (b : (z : Pts Y) → Own z) : Whole.Counted (fun i => (seated A i).via (pin b)) q n u := by
  have one {o : Move Y → Bool} {o' : Whole.Move Y → Bool} (h1 : ∀ x, o' x = o (.code x)) (p : Prog (Move Y) Move.Reply Code.Output) :
      ∀ S m, p.Calls o m → ((Prod.fst <$> p.serve seating S).via (pin b)).Calls o' m := by
    induction p with
    | ret v => exact fun _ _ _ => trivial
    | draw l f ih => exact fun S m h c => ih c S m (h c)
    | ask x f ih =>
      intro S m h
      have skip (r S') := ih r S' m ((h.2 r).mono (Nat.sub_le ..))
      show ((Prod.fst <$> Prog.bind (seating x S) _).via _).Calls _ _
      cases x with
      | seat κ n => exact skip _ _
      | hash y => rw [seating]; split <;> exact skip _ _
      | code y =>
        rw [seating]; cases shut S y
        exacts [⟨h1 y ▸ h.1, fun r => h1 y ▸ ih r S _ (h.2 r)⟩, skip _ _]
  exact fun i => ⟨one (fun _ => rfl) _ _ _ (h i).1, one (fun _ => rfl) _ _ _ (h i).2.1, one (fun _ => rfl) _ _ _ (h i).2.2.1⟩
end Counts

/-! ## The chain -/
theorem by_number (t : Y.Table) (u) (A : Adversary Y) (E : Prop × Prop × Prop → Prop) :
    (mean (unif (Key → Part Y)) fun ρ => odds id (read t (glue u ρ)) (fun _ => glue u ρ) t A E) = mean (unif (Place Y → Part Y)) fun σ =>
      odds id (table t u fun i => σ (placeOf i (.inl 0))) (bytesAt u fun i => σ (placeOf i (.inl 0))) t A E := by
  simp only [odds, fixed_serve, host_inner]
  rw [mean_comm, mean_comm (unif (Place Y → Part Y))]
  refine mean_congr _ fun a _ => ?_
  rw [mean_comm, mean_comm (unif (Place Y → Part Y))]
  refine mean_congr _ fun k _ => (seats (key := fun _ n => n) (key' := placeOf) (W := fun ρ _ n => ρ n) (W' := fun σ i n => σ (placeOf i n)) (α := Classical.ofNonempty) _ _
    ⟨fun _ _ _ _ _ h => h, fun _ _ _ h => (by cases h), fun _ _ _ _ _ => rfl⟩ ⟨fun _ _ _ _ h h' e => (placeOf_inj e).elim h h', fun _ _ _ h => (by cases h), fun _ _ _ _ _ => rfl⟩).trans (mean_congr _ fun σ _ => ?_)
  exact congrArg (fun h => mean (lawWith h _ _) _) (funext₂ fun x ⟨s, S, f⟩ => inner_local (fun z i e _ => congrArg σ (placeOf_slot e ..)) x)
theorem forged_whole (t : Y.Table) (b a) : Forged (whole t b) a = Forged t a := by
  have e (x) : whole t b (.h x) = t (.h x) := dif_neg (plain_uncoded fun _ _ _ _ => rfl)
  delta Forged Accepts; simp only [e]
theorem on_table (t : Y.Table) (u α) (A : Adversary Y) : odds id (fun _ => whole t (own u α)) (bytesAt u α) t A (fun e => (e.1 ∧ ¬ e.2.1) ∧ e.2.2) ≤
    Common.fixed (fun _ => ()) ((fun e => e.1 ∧ e.2) <$> Whole.game (whole t (own u α)) fun i => (seated A i).via (pin (own u α))) True := by
  simp only [← mean_ind_true, Whole.game, Fix.bind, Fix.map, Fix.sample, Fix.pure, Fix.each, mean_bind, mean_map, mean_pure, seated, via_map,
    serve_map, forged_whole]
  refine mean_mono _ fun a _ => mean_mono _ fun k _ => le_trans ?_ (drive_whole _ (fun o s => ind (Forged t a o s ∧ s.sound)) _ _ True).le
  exact mean_mono _ fun e _ => ind_mono fun h => ⟨h.1.1, not_not.1 h.1.2⟩
theorem chance_le (ok : Y.Ok) (E) {A : Adversary Y} {m q n u : ℕ} (hc : Counted A m q n u) :
    chance A Won ≤ Whole.whole (played E (plain A) >>= verdict) + .ofReal (guessed Y n u) + chance A (·.2.1) := by
  let _ : ∀ c, MeasurableSpace (Outer Y c) := fun _ => ⊤
  have : ∀ c, DiscreteMeasurableSpace (Outer Y c) := fun _ => ⟨fun _ => trivial⟩
  obtain ⟨P, e₁, e⟩ := exchange ok (wide (opening Y) middle (ending E) (seated A))
  have me : Measurable fun w : (c : _) → Outer Y c => Common.fixed w P True := by
    simp only [← mean_ind_true]; exact measurable_fixed P ind
  have c (x : ℝ≥0∞) : x = ∫⁻ _ : (c : _) → Outer Y c, x
      ∂Measure.infinitePi fun c => (laws Point.law (fun y => unif (Cell Y y)) c : PMF (Outer Y c)).toMeasure := by rw [lintegral_const, measure_univ, mul_one]
  rw [← right ok, ← e, chance, chance, ← Top.left_eq, c (Hid.left ..), ← lintegral_add_left me, ← lintegral_add_left (me.add_const _)]
  refine lintegral_mono fun w => ?_
  have bt {α : Type} (p : PMF α) (f : α → PMF Prop) : p.bind f True = mean p fun a => f a True := by
    rw [← mean_ind_true, mean_bind]; simp only [mean_ind_true]
  rw [bt, bt]
  refine le_trans (mean_mono _ (g' := fun ρ => odds id (read (fun z => w (.inl z)) (glue (fun y => w (.inr y)) ρ)) (fun _ => glue (fun y => w (.inr y)) ρ) (fun z => w (.inl z)) A (fun e => (e.1 ∧ ¬ e.2.1) ∧ e.2.2) +
    Common.fixed (fun _ => ()) ((·.2.1) <$> game (onto Y (glue (fun y => w (.inr y)) ρ)) (fun z => w (.inl z)) (glue (fun y => w (.inr y)) ρ) A) True) fun ρ _ => ?_) ?_
  · refine le_trans ?_ (add_le_add ((game_odds ..).le.trans (odds_twin ok (match_bytes ok).1 A fun _ c => c.2)) le_rfl)
    simp only [← mean_ind_true, Fix.map, mean_map, ← mean_add]
    exact mean_mono _ fun e _ => (ind_mono fun h => (Classical.em e.2.1).elim .inr fun c => .inl ⟨⟨h.1, c⟩, h.2.resolve_right c⟩).trans (ind_or_le ((e.1 ∧ ¬ e.2.1) ∧ e.2.2) e.2.1)
  rw [mean_add]
  refine add_le_add ?_ le_rfl
  rw [by_number, e₁, ← mean_add_const]
  refine mean_mono _ fun σ _ => ((odds_twin ok (match_whole ok) A fun _ c => c.2).trans (on_table ..)).trans ((game_le ok _ E (counted_pin hc _)).trans_eq ?_)
  dsimp only
  rw [fixed_wide, ← played_play]; rfl
omit [Lock] in
theorem carried : Carried := fun Y E A _ _ _ _ ok h =>
  ⟨(chance_le ok E h).trans (add_le_add (Top.whole_le ok E (counted h).1) le_rfl), counted h⟩

end Refine.Freshet.Whole.Raw
