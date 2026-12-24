import Graupel.Adaptive.Keygen.Witness.DummyCarry
import Graupel.Adaptive.Keygen.Witness.DummySpec
import Graupel.Keygen.Whole.Proof.Laws.Valid
/-! # The run on dummy secrets: the claims -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Control.Dummy
open Classical Finset Function Common Common.Threshold
open Graupel.Control (Sure sure_bind sure_map sure_serve_bind sure_pure Opens)
open Graupel.Keygen.Whole (View Point Padded Public Made honest)
open Graupel.Keygen.Whole.Control (Sizes)
open Graupel.Keygen.Whole.Relay (Path mem_honest keeps_same t_true opens_at)
open Graupel.Keygen.Whole.Relay.Rates (mem_bind mem_pure mem_unif mem_each mem_indep withKey withKey_mem withKey_small withKey_square still_mem)
open Graupel.Adaptive.Control (oraOf)
open Plan Padding
attribute [local irreducible] rowsUnderSk rowsUnderOk Keygen.Whole.places Keygen.Whole.group Keygen.Whole.Group.read Keygen.Whole.phi
variable {T N : ℕ} {D : Tape} {E : Evaluator} {F : Primitives E} {u : Party → Keygen.Whole.Held} {g : (z : Ask) → z.Ans}
  {ω : Party → D.Ω} {when : Party → ℕ} {d : Keygen.Whole.Drawn} {x : Party → Party → Point} {P : Public} {msg : Bytes} {α : Type}

/-! ## The calls of the coordinator -/
theorem asks_only {p : Keygen.Whole.Code α} (h : Only (fun | .inl z => Easy z | .inr _ => True) p) : Only (EasyCall T N F) (asks T N D F p) :=
  h.via (by rintro (z | z) m <;> exact ⟨m, fun _ => trivial⟩)
theorem up_only {p : Player T N D F α} (h : Only (EasyCall T N F) p) : Only EasyPad (up T N D F p) := h.via fun _ m => ⟨m, fun _ => trivial⟩
theorem fall_only (ι) (y : Board D E) : Only EasyPad (up T N D F (fall T N D F when ι y)) :=
  up_only (Only.map (only_each fun _ => only_ite (only_call (by trivial)) trivial))
theorem turn_only (ι y r) : Only EasyPad (Padding.turn T N D F when ι y r) := by
  unfold Padding.turn
  refine (fall_only ι y).bind fun _ => Only.bind (only_each fun _ => only_ite (Only.map (only_each fun _ => only_ite
    (Only.map (only_call (by trivial))) trivial)) trivial) fun _ => Only.bind (only_each fun _ => up_only (only_call (by trivial))) fun _ =>
    Only.bind (up_only (asks_only ?_)) fun _ => trivial
  generalize e : View.take _ _ _ = o
  rcases o with _ | p
  exacts [trivial, take_only e]
theorem signer_only : Only EasyPad (Padding.signer T N D F when msg ()) := by
  unfold Padding.signer Padding.relay
  refine Only.bind ((fall_only ..).bind fun _ => Only.bind ⟨trivial, fun _ => trivial⟩ fun _ => (turn_only ..).bind fun _ =>
    (turn_only ..).bind fun _ => (turn_only ..).bind fun _ => (turn_only ..).bind fun _ => (turn_only ..).bind fun _ => (turn_only ..).bind fun _ =>
    (turn_only ..).bind fun _ => (turn_only ..).bind fun _ => (turn_only ..).bind fun _ => (turn_only ..).bind fun _ => fall_only ..) fun _ =>
    up_only (Only.map (asks_only ?_))
  exact ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩⟩⟩
theorem padded_only {p : Actor T N D F α} (h : Only EasyPad p) (fell k) :
    Only (EasyCall T N F) (aside (fun _ => unif Padded) (Prod.fst <$> p.serve (Pads.answer T N D F fell) k)) := by
  refine Only.map (Only.serve (ok := EasyPad) (Only.map (h.serve (fun y k m => answer_only y k m) _)) (fun y t m => ?_) _)
  rcases y with y | y
  · exact ⟨m, fun _ => trivial⟩
  · simp only [keeps]
    cases t y
    exacts [fun _ => trivial, trivial]

/-! ## The run in the game -/
variable (T N F when msg g) in
/-- A valid signature under pk after a store, with no fall after round 30. -/
def Signed (pk : PK) (r : Forgery types × Bool × Stand T N D F) : Prop :=
  r.1.origin.key = pk ∧ r.1.msg = msg ∧ Sure (oraOf (onSigning g)) (accepts (fun x => call (Oracle.H x)) 55 pk msg r.1.sig) id ∧
    r.2.2.2.1.handle.isSome ∧ fallen T N F r.2.2.2.2.1 = falling N when ∧ ¬ Bad r.2
attribute [local irreducible] Padding.relay in
theorem sure_signed (one : 1 ≤ T) (room : T ≤ N) (most : N ≤ 128) (few : #(falling N when) < T) (early : ∀ j, when j ≠ 31 ∧ when j ≠ 32)
    (hd : d ∈ Keygen.Whole.Drawn.law.support) (e : P.coin = d.coin) (bit : d.made.bit = 1) (sizes : Sizes T N ∅ d.made (D.read ∘ ω) P)
    (gives : Keygen.Whole.Relay.Gives (still g) P) (U) :
    Sure g ((Padding.signer T N D F when msg ()).serve (Padding.served T N D F d u U)
      (.start 0, false, ω, .start (D.read ∘ ω) x 0, ⟨⟨View.start.table, []⟩, blank T N, ()⟩, []))
      fun r => Signed T N F g when msg ⟨P.table.ρ, P.A, high (image P.A d.made.s)⟩ (r.1, r.2.2) := by
  have key' : ∃ v, Opens ((upright T N u ω when d x 0 P).ρ.v31 T N ∅).table.pk v := ⟨_, opens_at (f := D.read ∘ ω) (x := x) (K := 0) hd sizes⟩
  have true := t_true (ρ := (upright T N u ω when d x 0 P).ρ) sizes
  generalize hq : upright T N u ω when d x 0 P = q at true key'
  obtain ⟨rfl, rfl, hf, rfl, hK, rfl⟩ : when = q.when ∧ d = q.ρ.d ∧ D.read ∘ ω = q.ρ.f ∧ x = q.ρ.x ∧ 0 = q.ρ.K ∧ P = q.ρ.P :=
    hq ▸ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h : Fixed T N u q := ⟨one, most, left (few.trans_le room) most, e, hq ▸ rfl, hq ▸ rfl, hq ▸ rfl, hq ▸ rfl⟩
  have same (v J) : q.ρ.sums v J = J := hq ▸ rfl
  have zero : q.ρ.δ = 0 := hq ▸ rfl
  have set : q.O = honest N (q.down N 30) := by
    rw [show q.O = ({j | j.val < N ∧ ¬ (j.val < N ∧ 21 ≤ q.when j ∧ q.when j ≤ 30)} : Finset Party) from hq ▸ rfl]
    ext j; simp only [mem_filter, mem_univ, true_and, mem_honest, mem_down]
  have pk : (q.ρ.v31 T N ∅).table.pk = ⟨q.ρ.P.table.ρ, q.ρ.P.A, high (image q.ρ.P.A q.ρ.d.made.s)⟩ := by
    rw [Table.pk, true, zero, add_zero]; rfl
  rw [hf] at sizes ⊢
  rw [hK]
  clear hq true
  refine sure_serve_bind.2 ((Padding.sure_relay (p := covering T N U q) rfl ⟨room, hf, Nat.le_sub_one_of_lt few, can_real⟩ h gives zero same set
    fun ι low high b j hj O o => passes' room h sizes bit (keeps_same same)
      (Path.k4_true (fit_none one room most) sizes same fun _ => by simp only [zero, Pi.zero_apply, mul_zero, sum_const_zero])
      same set rfl low high b hj o).mono ?_)
  rintro ⟨y, k, _⟩ ⟨c, rfl, sync, hc, -, -, -, view, -⟩
  have table : y.view.table.pk = (q.ρ.v31 T N ∅).table.pk := congrArg (·.table.pk) view
  dsimp only
  rw [table]
  refine (sure_up (P := Signed T N F g q.when msg _) (Law.calls_map.2 (asks_quiet _)) (sync.trans hc.symm) ?_).mono fun r a => a.1
  rw [serve_map]
  refine sure_map.2 ((sure_asks (P := fun σ => Sure (oraOf (onSigning g)) (accepts (fun x => call (Oracle.H x)) 55 _ msg σ) id)
    (Sure.via (g := oraOf (onSigning g)) (g' := still g) (r := fun z => call (Sum.inl z)) (fun _ => rfl)
      ((Reuse.sure_signZero _).mono fun _ e => e ▸ Reuse.signedZero_accepted (epsilon_spec key'))) _).mono ?_)
  rintro ⟨σ, _⟩ ⟨valid, rfl⟩
  refine ⟨pk, rfl, pk ▸ valid, rfl, hc, ?_⟩
  rintro ⟨i, m, sent⟩
  have m := mem_down.1 (hc ▸ m : i ∈ (covering T N U q).down N 32)
  have late : ¬ 31 ≤ (covering T N U q).level N 32 i := by
    have := early i
    have w : (covering T N U q).when i = q.when i := rfl
    unfold level last
    rw [if_pos m.1, if_pos (mem_down.2 ⟨m.1, m.2.1, by omega⟩)]
    omega
  have : (state T N U (covering T N U q) true ((covering T N U q).level N 32)).sent i 31 = none := if_neg fun a => late a.2.1
  rw [show _ = none from this] at sent
  cases sent

/-! ## The path -/
theorem mem_given {β : Type} {p : PMF β} {test : β → Prop} {a} (m : a ∈ p.support) (t : test a) : a ∈ (given p test).support := by
  rw [PMF.mem_support_iff, given_apply (event_ne_zero_iff.2 ⟨a, t, m⟩), if_pos t]
  exact mul_ne_zero m (ENNReal.inv_ne_zero.2 (ne_top_of_le_ne_top ENNReal.one_ne_top (by
    rw [← PMF.toOuterMeasure_apply_eq_one_iff _ Set.univ |>.2 (Set.subset_univ _)]; exact MeasureTheory.OuterMeasure.mono _ (Set.subset_univ _))))
theorem zero_gauss (s : ℝ) : 0 ∈ (gauss s).support := by
  unfold gauss
  dsimp only
  split_ifs
  · rw [PMF.mem_support_normalize_iff]; exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  · exact mem_pure 0
theorem still_exact : Keygen.Whole.Relay.Rates.still ∈ Back.exact.support := by
  have z {ι : Type} [Fintype ι] (σ : ι → ℝ) : 0 ∈ (Common.gaussVec σ).support := mem_indep fun _ => zero_gauss _
  exact mem_bind (z _) (mem_bind (z _) (mem_bind (z _) (mem_bind (z _) (mem_bind (z _) (mem_bind (z _)
    (mem_bind (mem_indep fun _ => Keygen.Whole.Relay.Rates.zero_parts (zero_gauss _)) (mem_pure _)))))))
theorem offset_zero (A : Mat) (s : Pair) : Back.offset P (Back.moved A (image A s) s) = 0 := by
  have e : Back.moved A (image A s) s = 0 := funext fun p => by cases p <;> simp [Back.moved]
  have digit (k) : Keygen.Checks.digit 0 k = 0 := by
    rw [Keygen.Checks.digit, Function.iterate_fixed (by simp [Keygen.Checks.bal])]; rfl
  rw [e, Back.offset]
  refine Prod.ext (funext fun c => ?_) rfl
  rcases c with _ | _ | c
  exacts [by simp, rfl, by cases c <;> simp [digit]]
theorem carry_zero : Back.carry N 0 = Pads.Cover.fell := by
  funext i k; simp [Back.carry, Pads.Cover.fell]
theorem carrier_zero : Back.carrier N 0 = 0 := by funext C i; simp [Back.carrier]
theorem small : (∀ i, |(0 : Pair).1 i| ≤ 4) ∧ ∀ i, |(0 : Pair).2 i| ≤ 4 := ⟨fun _ => by simp, fun _ => by simp⟩
theorem bits : (withKey 0).bit = 1 := by
  have auto (k) : (withKey 0).value (.auto k) = 0 := by simp [Made.value, correlation, withKey, polyMul, Common.part]
  refine funext fun b => if_pos ?_
  have : (withKey 0).tested b = 0 := by
    unfold Made.tested
    simp only [withKey_square, auto, zero_pow two_ne_zero, sum_const_zero, mul_zero, add_zero]
    fin_cases b <;> rfl
  rw [this, Int.cast_zero, ZMod.val_zero]; exact Nat.zero_le _
/-- The public values and the answers along the path. -/
def values : Public := ⟨0, 0, 0, 0, 0, 0⟩
def path : (z : Ask) → z.Ans | .inr (.claims _) => 0 | z => (sown values z).getD (some' askLaw z)
theorem path_gives : Keygen.Whole.Relay.Gives (still path) values := by
  constructor <;> first | rfl | simp [still, path, sown, update_of_ne]
theorem path_mem (z : Ask) : path z ∈ (askLaw z).support := by
  rcases z with (z | z) | z
  · cases z <;> exact mem_unif _
  · have : sown values (.inl (.inr z)) = none := by simp [sown]
    simp only [path, this]; exact some_mem (ν := askLaw) (.inl (.inr z))
  · cases z <;> exact mem_unif _
def table (s : Pair) : Table := ⟨⟨values.table.ρ, image 0 s, values.table.seed, 0, 0⟩, 0, 0, 0⟩
def drawn (κ : Made) : Keygen.Whole.Drawn := ⟨κ, 0, values.coin, 0, 0⟩
theorem coins (D : Tape) : ∃ a ∈ D.law.support, D.read a = Keygen.Whole.Relay.Rates.still :=
  (PMF.mem_support_map_iff ..).1 (D.fits ▸ still_mem : _ ∈ (D.law.map D.read).support)
theorem path_signed (one : 1 ≤ T) (room : T ≤ N) (most : N ≤ 128) (few : #(falling N when) < T) (early : ∀ j, when j ≠ 31 ∧ when j ≠ 32) {s : Pair}
    (small : (∀ i, |s.1 i| ≤ 4) ∧ ∀ i, |s.2 i| ≤ 4) (bit : (withKey s).bit = 1) {a : D.Ω} (e : D.read a = Keygen.Whole.Relay.Rates.still) (u U) :
    Sure path ((Padding.signer T N D F when msg ()).serve (Padding.served T N D F (drawn (withKey s)) u U) (.start 0, false, fun _ => a,
      .start (fun _ => Keygen.Whole.Relay.Rates.still) 0 0, ⟨⟨View.start.table, []⟩, blank T N, ()⟩, []))
      fun r => Signed T N F path when msg (table s).pk (r.1, r.2.2) := by
  have read : D.read ∘ (fun _ : Party => a) = fun _ => Keygen.Whole.Relay.Rates.still := funext fun _ => e
  have run := sure_signed (T := T) (N := N) (F := F) (u := u) (ω := fun _ => a) (d := drawn (withKey s)) (x := 0) (msg := msg) one room most few early
    (mem_bind (withKey_mem small) (mem_bind (mem_unif _) (mem_bind (mem_unif _) (mem_bind (mem_unif _) (mem_bind (mem_unif _) (mem_pure _))))))
    rfl bit (read ▸ Keygen.Whole.Relay.Rates.sizes T N ∅ (withKey_small small) ..) path_gives U
  rwa [read] at run
theorem none_fallen : fallen T N F (⟨⟨View.start.table, []⟩, blank T N, ()⟩ : Config (scheme F T N)) = ∅ :=
  eq_empty_of_forall_notMem fun _ m => List.not_mem_nil (mem_fallen.1 m)
variable {σ : Type} {h : Gives (After.Reply After.ideal F T N) σ} {Pre Post : Finset Party → σ → Prop} {w : σ}
theorem can_dummy (G : Ground h path Pre Post) (choice : ∀ c, ∃ b w', h (.inr c) w (some b, w') ∧ Pre ∅ w') {κ : Made} {s : Pair} {a : D.Ω}
    (ha : a ∈ D.law.support) (e : D.read a = Keygen.Whole.Relay.Rates.still) {o} (ho : Back.offset values (Back.moved 0 (image 0 s) κ.s) = o)
    (run : Sure path ((aside (fun _ => unif Padded) (Prod.fst <$> (Padding.signer T N D F when msg ()).serve (Pads.answer T N D F (Back.carry N o))
      (.start (Back.carrier N o)))).serve (game T N D F (drawn κ) 0) (false, fun _ => a, .start (fun _ => Keygen.Whole.Relay.Rates.still) 0 0,
        ⟨⟨View.start.table, []⟩, blank T N, ()⟩, [])) (Signed T N F path when msg (table s).pk)) :
    Can h (Back.dummy T N (fun _ => True) D F κ (Padding.signer T N D F when msg) (table s, fun _ => none)) w fun r =>
      r.1.origin.key = (table s).pk ∧ r.1.msg = msg ∧
        Sure (oraOf (onSigning path)) (accepts (fun x => call (Oracle.H x)) 55 (table s).pk msg r.1.sig) id ∧ Post (falling N when) r.2 := by
  obtain ⟨p, hp⟩ := (Keygen.Whole.prepare values).support_nonempty
  obtain ⟨c, hc⟩ : ∃ c, Back.rounding κ.s = some c := ⟨_, dif_pos ⟨_, (Keygen.Whole.valid values p hp).2⟩⟩
  obtain ⟨b, w', q, pre⟩ := choice c
  have mir := mirror (b := b) G path_gives (padded_only signer_only _ _) run (fun _ s => s.2.2.2.2.2)
    ⟨rfl, fun _ => ⟨none_fallen ▸ pre, rfl, fun _ => by simp [Run.start]⟩, nofun⟩
  refine Can.aside (g := fun z => path (.inr z)) (fun z => path_mem (.inr z)) (Can.map ?_)
  unfold Back.dummyRun
  refine can_sample (b := values) (mem_bind (mem_given (mem_unif 0) ⟨rfl, rfl⟩) (mem_bind (mem_unif 0) (mem_bind (mem_unif 0)
    (mem_bind (mem_unif 0) (mem_bind (mem_unif 0) ((PMF.mem_support_pure_iff ..).2 (by simp [values, table]; rfl))))))) ?_
  refine can_sample (mem_unif 0) (can_sample (mem_unif 0) (can_sample (mem_unif 0) ?_))
  rw [hc]
  refine ⟨(some b, w'), q, can_sample (b := fun _ => (Keygen.Whole.Relay.Rates.still, a)) (mem_indep fun _ => (PMF.mem_support_bind_iff ..).2
    ⟨_, still_exact, (PMF.mem_support_map_iff ..).2 ⟨a, mem_given ha e, rfl⟩⟩) (can_sample (mem_unif 0) (Can.map (Can.serve ?_)))⟩
  rw [show Back.offset values (Back.moved (table s).A (table s).t κ.s) = o from ho]
  rw [none_fallen] at mir
  refine mir.mono ?_
  rintro r ⟨a', ⟨s₁, s₂, s₃, s₄, s₅, -⟩, t⟩
  exact ⟨s₁, s₂, s₃, s₅ ▸ (t.after s₄).1⟩
theorem can_same (one : 1 ≤ T) (room : T ≤ N) (most : N ≤ 128) (few : #(falling N when) < T) (early : ∀ j, when j ≠ 31 ∧ when j ≠ 32)
    (G : Ground h path Pre Post) (choice : ∀ c, ∃ b w', h (.inr c) w (some b, w') ∧ Pre ∅ w') :
    Can h (Back.dummy T N (fun _ => True) D F (withKey 0) (Padding.signer T N D F when msg) (table 0, fun _ => none)) w fun r =>
      r.1.origin.key = (table 0).pk ∧ r.1.msg = msg ∧
        Sure (oraOf (onSigning path)) (accepts (fun x => call (Oracle.H x)) 55 (table 0).pk msg r.1.sig) id ∧ Post (falling N when) r.2 := by
  obtain ⟨a, ha, e⟩ := coins D
  refine can_dummy G choice ha e (offset_zero 0 0) ?_
  rw [carry_zero, carrier_zero]
  exact sure_padded (path_signed one room most few early small bits e 0)

/-! ## Two keys with one autocorrelation -/
def unit (c : ℤ) : Pair := (0, fun i => if i.val = 0 then c else 0)
theorem unit_small {c : ℤ} (h : |c| ≤ 4) : (∀ i, |(unit c).1 i| ≤ 4) ∧ ∀ i, |(unit c).2 i| ≤ 4 :=
  ⟨fun _ => by simp [unit], fun i => by simp only [unit]; split_ifs; exacts [h, by simp]⟩
theorem unit_auto : ∀ c ∈ [1, -1], ∀ k : Fin 128, correlation 1 36 (unit c) (unit c) (k.castLE (by decide)) = if k = 0 then 36 else 0 := by
  intro c m k
  have square : c * c = 1 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl <;> rfl
  have mul (a : Fin 256 → ℤ) (z : ∀ n, n ≠ 0 → a n = 0) (n) : polyMul a (polyConj a) n = a n * a 0 := by
    rw [polyMul, sum_eq_single 0 (fun e _ q => by rw [polyConj, if_neg q, z _ (neg_ne_zero.2 q), neg_zero, mul_zero]) (by simp)]
    simp [polyConj]
  have at' (j : Fin 6) (n : Fin 256) : Common.part (unit c).2 j n = if j = 0 ∧ n = 0 then c else 0 := by
    simp only [Common.part, unit, finProdFinEquiv_apply_val, Fin.ext_iff]
    exact if_congr (by simp only [Fin.val_zero]; omega) rfl rfl
  have low : ∑ j, polyMul (Common.part (unit c).1 j) (polyConj (Common.part (unit c).1 j)) (k.castLE (by decide)) = 0 := by
    simp [unit, polyMul, Common.part]
  rw [correlation, low, sum_congr rfl fun j _ => mul _ (fun n q => by rw [at', if_neg fun e => q e.2]) _,
    sum_eq_single 0 (fun j _ q => by rw [at', if_neg fun e => q e.1, zero_mul]) (by simp), at', at']
  by_cases e : k = 0
  · subst e; simp [square]
  · rw [if_neg fun q => e (Fin.ext (by simpa using congrArg Fin.val q.2)), if_neg e]; simp
theorem unit_bits {c} (m : c ∈ [1, -1]) : (withKey (unit c)).bit = 1 := by
  have auto (k) : (withKey (unit c)).value (.auto k) = if k = 0 then 36 else 0 := unit_auto c m k
  refine funext fun b => if_pos ?_
  have : (withKey (unit c)).tested b = ![0, 6174000] b := by
    have rest : ∑ k with k ≠ 0, (withKey (unit c)).value (.auto k) ^ 2 = 0 :=
      sum_eq_zero fun k m => by rw [auto, if_neg (mem_filter.1 m).2, zero_pow two_ne_zero]
    unfold Made.tested
    rw [rest]
    simp only [withKey_square, auto, zero_pow two_ne_zero, sum_const_zero, if_true]
    fin_cases b <;> rfl
  rw [this]
  fin_cases b <;> decide +kernel
/-- What takes the one key to the other. -/
def between : Values | .secret p => Back.moved 0 (image 0 (unit (-1))) (unit 1) p | _ => 0
theorem between_key : OnKey between := fun c n => by
  rcases c with p | _ | _
  · cases p
    case s2 => exact (n _ rfl).elim
    all_goals exact Int.cast_zero
  all_goals rfl
theorem offset_between : Back.offset values (Back.moved 0 (image 0 (unit (-1))) (unit 1)) = asPad between := by
  refine Prod.ext (funext fun c => ?_) rfl
  rcases c with _ | _ | c
  exacts [rfl, rfl, by cases c <;> simp [Back.offset, between, values, Keygen.Whole.Relay.Rates.weight_zero, Keygen.Whole.Cells.digit_zero]]
theorem image_none (s : Pair) : image 0 s = modq s.2 := by
  have : (0 : Mat).app (modq s.1) = 0 := by funext i; simp [Mat.app, ringMul]
  rw [Common.image, this, zero_add]
theorem whole_between : (drawn (withKey (unit (-1)))).whole = (drawn (withKey (unit 1))).whole + asHeld between := by
  refine Prod.ext (funext fun c => ?_) (by simp [Keygen.Whole.Drawn.whole, drawn])
  show (drawn (withKey (unit (-1)))).value c = (drawn (withKey (unit 1))).value c + between c
  rcases c with p | b | _
  · rcases p with _ | _ | _ | _ | _ | i | i | k
    case s2 =>
      simp only [Keygen.Whole.Drawn.value, drawn, between, Back.moved, image_none, Made.value, withKey, unit, modq, Pi.sub_apply]
      split_ifs
      · decide +kernel
      · simp
    case auto =>
      rw [between_key _ (by simp), add_zero]
      exact congrArg Int.cast ((unit_auto (-1) (by simp) k).trans (unit_auto 1 (by simp) k).symm)
    all_goals rw [between_key _ (by simp), add_zero]; simp only [Keygen.Whole.Drawn.value, drawn, Made.value, withKey, unit]
  · rw [between_key _ (by simp), add_zero]
    exact (congrFun (unit_bits (by simp)) b).trans (congrFun (unit_bits (by simp)) b).symm
  · rw [between_key _ (by simp), add_zero]; rfl
theorem can_other (two : 2 ≤ T) (room : T ≤ N) (most : N ≤ 128) (one : falling N when = {0}) (early : ∀ j, when j ≠ 31 ∧ when j ≠ 32)
    (G : Ground h path Pre Post) (choice : ∀ c, ∃ b w', h (.inr c) w (some b, w') ∧ Pre ∅ w') :
    Can h (Back.dummy T N (fun _ => True) D F (withKey (unit 1)) (Padding.signer T N D F when msg) (table (unit (-1)), fun _ => none)) w fun r =>
      r.1.origin.key = (table (unit (-1))).pk ∧ Post {0} r.2 := by
  obtain ⟨a, ha, e⟩ := coins D
  refine (can_dummy (κ := withKey (unit 1)) (s := unit (-1)) (o := asPad between) G choice ha e offset_between (sure_carried fun U => ?_)).mono
    fun r m => ⟨m.1, one ▸ m.2.2.2⟩
  refine (follows (u := 0) (a := (.start (Back.carrier N (asPad between)), false, fun _ => a, .start (fun _ => Keygen.Whole.Relay.Rates.still) 0 0,
    ⟨⟨View.start.table, []⟩, blank T N, ()⟩, [])) (two.trans room) between_key (fun _ => rfl) whole_between signer_only
    (path_signed (one_le_two.trans two) room most (by rw [one, card_singleton]; omega) early (unit_small (c := -1) (by decide)) (unit_bits (by simp)) e _ _)
    (fun r m ⟨i, n, q⟩ => n (mem_singleton.1 (one ▸ m.2.2.2.2.1 ▸ q))) ⟨rfl, none_fallen.symm, .inl ⟨rfl, rfl⟩, ⟨nofun, fun _ => rfl⟩, fun _ _ => rfl⟩).mono ?_
  rintro ⟨f, k, _ | _, ω, s, c, l⟩ m <;> exact m

/-! ## The claims -/
theorem plain_ground : Ground (atop (fixed path) (noting T N F)) path (fun C w => w.1 = (C, false)) fun C w => w.1 = (C, true) := by
  refine ⟨fun C w z _ _ => ⟨_, rfl, rfl⟩, fun C w i m n => ?_, ?_, ?_⟩
  · have : w.1.1 = C := by rcases m with m | m <;> rw [m]
    exact congrArg (·, ()) (if_neg (this ▸ n))
  · rintro C ⟨_, _⟩ i rfl m
    exact ⟨_, ((insert i C, false), ()), congrArg (·, ()) (if_pos m), rfl⟩
  · rintro C ⟨_, _⟩ x rfl
    exact ⟨((C, true), ()), rfl, rfl⟩
theorem can_challenge {s : Pair} (small : (∀ i, |s.1 i| ≤ 4) ∧ ∀ i, |s.2 i| ≤ 4) : Can (fixed path) challenge () (· = (table s, ())) := by
  refine ⟨0, mem_unif _, _, rfl, s, Proof.Sign.mem_stockKey.2 small, _, rfl, _, rfl, ?_⟩
  show ((⟨⟨values.table.ρ, image (path (.inl (.inl (.expandA values.table.ρ)))) s, values.table.seed, 0, 0⟩, path (.inl (.inl (.expandA values.table.ρ))),
      path (.inl (.inl (.halvesSk values.table.seed))), path (.inl (.inl (.halvesOk values.table.seed)))⟩ : Table), ()) = _
  rw [show path (.inl (.inl (.expandA _))) = _ from path_gives.a, show path (.inl (.inl (.halvesSk _))) = _ from path_gives.sk,
    show path (.inl (.inl (.halvesOk _))) = _ from path_gives.ok]; rfl
theorem stores : Stores := fun T N D E F when one room most few early msg => by
  refine pos_of_can path_mem (Can.bind ((can_challenge small).mono ?_))
  rintro _ rfl
  refine can_sample (mem_given (withKey_mem small) bits) (Can.bind (Can.serve ((can_same (w := ((∅, false), ())) one room most few early
    plain_ground fun _ => ⟨0, _, rfl, rfl⟩).mono fun r a => ?_)))
  exact ⟨a.2.2.2, a.1⟩
theorem carries : Carried := fun T N D E F ι msg two room most low up => by
  have at' (j : Party) : (Pi.single 0 ι : Party → ℕ) j = if j = 0 then ι else 0 := Pi.single_apply ..
  have one : falling N (Pi.single 0 ι) = {0} := by
    ext j
    simp only [falling, mem_filter, mem_univ, true_and, mem_singleton, at']
    split_ifs with e
    · subst e; exact iff_of_true ⟨by show 0 < N; omega, low, by omega⟩ rfl
    · exact iff_of_false (by omega) e
  refine pos_of_can path_mem (Can.bind ((can_challenge (unit_small (c := -1) (by decide))).mono ?_))
  rintro _ rfl
  refine can_sample (mem_given (withKey_mem (unit_small (c := 1) (by decide))) (unit_bits (by simp))) (Can.bind (Can.serve
    ((can_other (w := ((∅, false), ())) two room most one (fun j => by rw [at']; split_ifs <;> omega) plain_ground fun _ => ⟨0, _, rfl, rfl⟩).mono
      fun r a => ?_)))
  refine ⟨fun e => ?_, a.2, a.1⟩
  have e' : high (modq (unit 1).2) = high (modq (unit (-1)).2) :=
    (congrArg high (image_none _)).symm.trans (e.trans (congrArg high (image_none _)))
  have := congrFun e' ⟨0, by decide⟩
  revert this
  decide +kernel
theorem can_hash {H : (z : Oracle) → z.Ans} {p : Prog Bytes (fun _ => Out) α} {Q} (a : Sure H (p.via fun x => call (Oracle.H x)) Q) :
    Can (fixed fun x => H (.H x)) p () fun r => Q r.1 := by
  induction p with
  | ret _ => exact a
  | draw q k ih => exact ⟨_, q.support_nonempty.some_mem, ih _ (a _ q.support_nonempty.some_mem)⟩
  | ask z k ih => exact ⟨_, rfl, ih _ a⟩
def fixedPath : (z : Proof.Sign.Fixed) → z.Ans Graupel.engine.toEngine
  | .a ρ => path (.inl (.inl (.expandA ρ))) | .main y => path (.inl (.inl (.halvesSk y))) | .sub y => path (.inl (.inl (.halvesOk y)))
theorem wins : Wins := fun T N D E F when one room most few early msg c => by
  obtain ⟨I, hL⟩ := plainly c.late
  let H (y : Bytes) : Out := path (.inl (.inl (.H y)))
  have ans : Answers H fixedPath (oraOf (onSigning path)) := ⟨fun _ => rfl, fun z => by cases z <;> rfl⟩
  let x : Party → RQ := fun _ => ringElement (withKey 0).ok
  have G : Ground (ground (Back.toForger c.late) H fixedPath F T N x (table 0)) path (Early fixedPath I F T N x true) (Late fixedPath I F T N x) := by
    refine ⟨fun C w z m easy => ?_, fun C w i m n => ground_refuses (by rcases m with m | m; exacts [m.down ▸ n, m.2.1 ▸ n]),
      fun C w i m n => ground_falls m n, fun C w y m => ground_change hL m y⟩
    rcases m with ⟨_, _, _, _, π, -, -, -, e, -, -, agree, low⟩ | ⟨-, -, -, -, π, e, agree, low⟩ <;>
      exact ground_ora hL ans low (e ▸ agree) easy
  have e : (⟨⟨values.table.ρ, image 0 0, values.table.seed, 0, 0⟩, fixedPath (.a values.table.ρ), fixedPath (.main values.table.seed),
      fixedPath (.sub values.table.seed)⟩ : Table) = table 0 := by
    rw [show fixedPath (.a _) = _ from path_gives.a, show fixedPath (.main _) = _ from path_gives.sk, show fixedPath (.sub _) = _ from path_gives.ok]; rfl
  refine pos_of_can (g := H) (fun _ => mem_unif _) ⟨(values.table.ρ, 0), mem_unif _, 0, Proof.Sign.mem_stockKey.2 small,
    withKey 0, mem_given (withKey_mem small) bits, ?_⟩
  have A : fixedPath (.a values.table.ρ) = 0 := path_gives.a
  have := can_lower (F := F) (T := T) (N := N) (x := x) (H := H) (G := fixedPath) hL (ρ := values.table.ρ) (s := values.table.seed) (t := image 0 0)
    ((PMF.mem_support_map_iff ..).2 ⟨0, mem_given (mem_unif _) rfl, rfl⟩)
    (Back.dummy T N (fun _ => True) D F (withKey 0) (Padding.signer T N D F when msg))
    (P := fun o => Can (fixed H) (accepts call 55 (table 0).pk o.1 o.2) () (·.1)) (by
      rw [e]
      refine fun u m => (can_same one room most few early G fun c => ground_choice m c).mono ?_
      rintro ⟨f, _⟩ ⟨-, rfl, valid, late⟩
      refine ⟨can_hash (H := oraOf (onSigning path)) (Q := id) (by rw [via_accepts']; exact valid), ?_, _, late⟩
      obtain ⟨_, m⟩ := sure_some (sure_bind.1 valid)
      exact m.2)
  rw [A] at this
  refine Can.bind (p := (Back.toForger c.late).run _ _) (this.mono ?_)
  rintro ⟨o, _⟩ a
  exact a
theorem claims : Claims := ⟨stores, wins, carries⟩
end Graupel.Adaptive.Keygen.Control.Dummy
