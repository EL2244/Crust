import LargeRobust.Proof.Wire.Plan
import LargeFew.Proof.Wire.Join
import LargeRobust.Proof.Whole

/-! # The theorems on messages, from the step on the board and both ends -/
noncomputable section
namespace LargeRobust.Wire
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (bits Costs costs_iff)
open MoulinCores.Join
open LargeTables (Profile)
open LargeFew.Wire (Fair halt fair_halt calls_halt bits_ge)
open scoped ENNReal
variable {p : Profile} {W : Wires p} [Fintype W.E] {R : Rings W} {C C' : Finset p.Party}

section Halt
variable {X σ : Type} {Y : X → Type} {ok : (x : X) → Y x → Prop}
theorem win_eq (h : (x : X) → σ → OnCells R (Y x × σ)) (s : σ) (D : Prog X Y Prop) :
    win h s D = mean (lawWith (under (ro Table.law) h) D (s, fun _ => none)) fun r => ind r.1 := mean_lawWith_serve ..
theorem le_halt (h : (x : X) → σ → OnCells R (Y x × σ)) (s : σ) (D : Prog X Y Prop) : win h s D ≤ win h s (halt ok D) := by
  rw [win_eq, win_eq]
  generalize ((s, fun _ => none) : σ × Tab (Table.Val (R := R))) = u
  induction D generalizing u with
  | ret a => rfl
  | draw l k ih => simp only [halt, lawWith, mean_bind]; exact mean_mono _ fun b _ => ih b u
  | ask x k ih =>
    simp only [halt, lawWith, mean_bind]
    refine mean_mono _ fun r _ => ?_
    split_ifs
    · exact ih _ _
    · rw [lawWith, mean_pure, ind_pos trivial]; exact mean_ind_le_one ..
theorem halt_eq (h : (x : X) → σ → OnCells R (Y x × σ)) (strict : ∀ x u, ∀ r ∈ (under (ro Table.law) h x u).support, ok x r.1) (s : σ) (D : Prog X Y Prop) :
    win h s (halt ok D) = win h s D := by
  rw [win_eq, win_eq]
  generalize ((s, fun _ => none) : σ × Tab (Table.Val (R := R))) = u
  induction D generalizing u with
  | ret a => rfl
  | draw l k ih => simp only [halt, lawWith, mean_bind, ih]
  | ask x k ih =>
    simp only [halt, lawWith, mean_bind]
    exact le_antisymm (mean_mono _ fun r hr => by rw [if_pos (strict x u r hr), ih]) (mean_mono _ fun r hr => by rw [if_pos (strict x u r hr), ih])
end Halt
theorem lean_strict (x u) : ∀ r ∈ (under (ro Table.law) (lean R C C') x u).support, Strict C x r.1 := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  cases x with
  | key v j k ok =>
    rw [lean, onCells, via_map] at hy
    obtain ⟨z, -, rfl⟩ := mem_lawWith_map.1 hy
    exact fun e => e.2
  | count w j G t voted =>
    rw [lean, onCells, via_map] at hy
    obtain ⟨z, -, rfl⟩ := mem_lawWith_map.1 hy
    exact fun i e => (mem_filter.1 e).2
  | _ => trivial

/-! ## The counts of the translator -/
section Counts
variable {w : (Bytes ⊕ Call W) ⊕ Table R → ℕ} (free : ∀ z, w (.inr z) = 0)
def Reads {α : Type} : Relay R α → Prop
  | .ret _ => True | .draw _ k => ∀ b, Reads (k b) | .ask (.inl _) _ => False | .ask (.inr _) k => ∀ r, Reads (k r)
/-- Code that reads tables alone. -/
structure Tables {α : Type} (c : Relay R α) : Prop where out : Reads c
theorem t_look (z : Table R) : Tables (look z : Relay R _) := ⟨fun _ => trivial⟩
theorem t_pure {α : Type} (a : α) : Tables (pure a : Relay R α) := ⟨trivial⟩
theorem Tables.bind {α β : Type} {c : Relay R α} {f : α → Relay R β} (a : Tables c) (b : ∀ y, Tables (f y)) : Tables (c >>= f) := by
  induction c with
  | ret y => exact b y
  | draw _ _ ih => exact ⟨fun y => (ih y ⟨a.out y⟩).out⟩
  | ask x _ ih => cases x; exacts [False.elim a.out, ⟨fun y => (ih y ⟨a.out y⟩).out⟩]
theorem Tables.map {α β : Type} {c : Relay R α} {f : α → β} (a : Tables c) : Tables (f <$> c) := a.bind fun _ => t_pure _
theorem Tables.each {α : Type} {n : ℕ} {f : Fin n → Relay R α} (a : ∀ i, Tables (f i)) : Tables (each n f) := by
  induction n with
  | zero => exact t_pure _
  | succ n ih => rw [each_succ]; exact (a 0).bind fun _ => (ih fun i => a i.succ).bind fun _ => t_pure _
theorem Tables.ite {α : Type} {c : Prop} {i : Decidable c} {a b : Relay R α} (x : Tables a) (y : Tables b) : Tables (@ite _ c i a b) := by split_ifs; exacts [x, y]
theorem Tables.elim {α β : Type} (o : Option α) {a : Relay R β} {f : α → Relay R β} (x : Tables a) (y : ∀ z, Tables (f z)) : Tables (o.elim a f) := by
  cases o; exacts [x, y _]
include free in
theorem Tables.costs {α : Type} {c : Relay R α} (a : Tables c) : Costs w c 0 := by
  induction c with
  | ret y => trivial
  | draw _ _ ih => exact fun y _ => ih y ⟨a.out y⟩
  | ask x _ ih => cases x; exacts [False.elim a.out, ⟨(free _).le, fun y => by simpa using ih y ⟨a.out y⟩⟩]
variable (M : Notes W)
theorem t_points (v) : Tables (M.points (R := R) C' v) := (t_look _).map
theorem t_terms (u v) : Tables (M.terms (R := R) C C' u v) := (t_points M v).bind fun _ => .each fun _ => .ite (t_look _).map (t_pure _)
theorem t_say (u v j l) : Tables (M.say (R := R) C C' u v j l) :=
  (Tables.elim _ (.ite (t_terms ..).map (Tables.map (c := sample _) ⟨fun _ => trivial⟩)) fun _ => (t_terms ..).map).bind fun _ => t_pure _
theorem t_fix (u v) : Tables (M.fix (R := R) C C' u v) := .ite ((t_terms ..).bind fun _ => (t_look _).bind fun _ => t_pure _) (t_pure _)
theorem t_reveal (v) : Tables (M.reveal (R := R) C C' v) := (t_points M v).bind fun m => by
  generalize (v.list.signers \ C).toList = l
  induction l generalizing M with
  | nil => exact t_pure _
  | cons a l ih => exact ((t_look _).bind fun _ => (t_look _).bind fun _ => (t_look _).bind fun _ => (t_look _).bind fun _ => t_pure _).bind fun _ => ih _
theorem t_counted (x j G t) : Tables (M.counted (R := R) C C' x j G t) :=
  Tables.map (Tables.map (Tables.each fun i => .ite (t_look (.vote x i j)) (t_pure _)))
theorem t_voting (x j) : Tables (M.voting (R := R) C x j) := Tables.map (Tables.map (Tables.each fun i => .ite (t_look (.vote x j i)) (t_pure _)))
theorem t_baring (o v j) : Tables (M.baring (R := R) C C' o v j) :=
  (Tables.elim _ (t_pure _) fun _ => t_fix ..).bind fun _ => (Tables.elim _ (t_pure _) fun _ => (t_fix ..).bind fun _ => t_reveal ..).bind fun _ => (t_points ..).bind fun _ =>
    .ite ((Tables.elim _ (t_pure _) fun _ => t_look (.key v j)).bind fun _ => t_pure _) (t_pure _)
theorem c_pass (x) : Costs w (M.pass (R := R) x) (w (.inl (.inr x))) := (Costs.call le_rfl).map
theorem c_onward {r u n} (h : ∀ M, Costs w (u M) n) : Costs w (Notes.onward (R := R) r u) n := Costs.ite (h _) trivial
/-- The call of the game that a move passes on. -/
def passed : Move W → Call W → Prop
  | .hold .., .hold .. | .list .., .list .. | .number .., .number .. | .release .., .release .. | .burn .., .burn .. | .dispute .., .dispute .. | .pass .., .pass ..
  | .finish .., .finish .. | .show .., .show .. | .help .., .help .. => True
  | .call x, y => x = y ∧ Plain x | _, _ => False
def twice : Move W → Bool | .release .. | .dispute .. => true | _ => false
include free in
theorem costs_move (x : Move W) {a b : ℕ} (one : ∀ y, passed x y → w (.inl (.inr y)) ≤ a) (ask : ∀ n, w (.inl (.inr (.ask n))) ≤ b) :
    Costs w (M.move (R := R) C C' x) (a + if twice x then b else 0) := by
  have z {α : Type} {c : Relay R α} (t : Tables c) {n} : Costs w c n := (t.costs free).le (Nat.zero_le _)
  have ps (M : Notes W) (y) (e : passed x y) : Costs w (M.pass (R := R) y) a := (c_pass M y).le (one y e)
  have ak (M : Notes W) (l) : Costs w (M.asking (R := R) l) b := ((c_pass M _).le (ask _)).map
  have el {α β : Type} (o : Option α) {c : Relay R β} {f : α → Relay R β} {n} (x : Costs w c n) (y : ∀ z, Costs w (f z) n) : Costs w (o.elim c f) n := by cases o; exacts [x, y _]
  have pre {α β : Type} {c : Relay R α} {f : α → Relay R β} {n} (t : Tables c) (y : ∀ r, Costs w (f r) n) : Costs w (c >>= f) n := (t.costs free).bind y (by omega)
  cases x with
  | hash => exact z (Tables.elim _ (t_look _) fun _ => t_pure _).map
  | hold => exact (ps _ _ (by trivial)).map
  | list => exact (ps _ _ (by trivial)).bind (fun _ => c_onward fun _ => z (t_say ..).map) le_rfl
  | number =>
    refine (ps _ _ (by trivial)).bind (fun _ => c_onward fun _ => z (.elim _ (t_pure _) fun _ => .ite (t_pure _) ((t_say ..).bind fun _ => ?_))) le_rfl
    exact .ite ((t_reveal ..).bind fun _ => (t_look _).bind fun _ => (t_look _).bind fun _ => t_pure _) ((t_look _).bind fun _ => (t_look _).bind fun _ => t_pure _)
  | release =>
    refine el _ trivial fun _ => Costs.ite (pre (t_look _) fun _ => Costs.ite ((ps _ _ (by trivial)).bind (fun _ => c_onward fun _ => ?_) le_rfl) trivial) trivial
    refine Costs.ite ((ak ..).bind (b := 0) (fun _ => z ?_) le_rfl) (z ?_)
    all_goals
      refine (t_say ..).bind fun _ => (t_say ..).bind fun _ => ?_
      exact .ite ((t_reveal ..).bind fun _ => (t_look _).bind fun _ => (t_look _).bind fun _ => t_pure _) ((t_look _).bind fun _ => (t_look _).bind fun _ => t_pure _)
  | burn => exact pre (t_counted ..) fun _ => (ps _ _ (by trivial)).bind (fun _ => c_onward fun _ => z (t_voting ..)) le_rfl
  | dispute =>
    exact pre (t_counted ..) fun _ => (ps _ _ (by trivial)).bind (fun _ => c_onward fun _ => Costs.ite (z (t_baring ..)) ((ak ..).bind (b := 0) (fun _ => z (t_baring ..)) le_rfl)) le_rfl
  | pass => exact (ps _ _ (by trivial)).bind (fun _ => c_onward fun _ => z (t_voting ..)) le_rfl
  | finish | help => exact pre (t_counted ..) fun _ => (ps _ _ (by trivial)).bind (fun _ => c_onward fun _ => z (t_baring ..)) le_rfl
  | «show» => exact el _ trivial fun _ => Costs.ite (pre (t_look _) fun _ => Costs.ite ((ps _ _ (by trivial)).bind (fun _ => c_onward fun _ => z (t_voting ..)) le_rfl) trivial) trivial
  | call => rw [Notes.move]; split; exacts [(ps _ _ ⟨rfl, ‹_›⟩).le le_self_add, trivial]
end Counts
theorem costs_translate {α : Type} {A : Player W α} (c : Bytes ⊕ Call W → ℕ) (e : Bytes ⊕ Move W → ℕ) {n b : ℕ} (hA : Costs e A n) (h : ∀ z, c (.inl z) ≤ e (.inl z))
    (one : ∀ x y, passed x y → c (.inr y) + (if twice x then b else 0) ≤ e (.inr x)) (ask : ∀ n, c (.inr (.ask n)) ≤ b) (two : ∀ x, (if twice x then b else 0) ≤ e (.inr x)) :
    Costs c (translate R C C' A) n := by
  refine Costs.map (Costs.map (Costs.serve (c := Sum.elim c fun _ => 0) ?_ (Costs.serve ?_ hA _) _))
  · rintro (x | x) T
    · exact (Costs.call le_rfl).map
    · simp only [Common.keeps, Sum.elim_inr]; split
      · trivial
      · exact (Costs.sample _ 0).bind (fun _ => Costs.pure _ 0) le_rfl
  · rintro (x | x) M
    · exact Costs.map (Costs.call (by exact h x))
    · exact (costs_move (a := e (.inr x) - if twice x then b else 0) (fun _ => rfl) M x (fun y z => by have := one x y z; simp only [Sum.elim_inl]; omega) ask).le
        (by have := two x; omega)
theorem calls_translate {α : Type} {A : Player W α} {h g m u c : ℕ} (hA : A.Calls h g m u c) : (translate R C C' A).Calls h (m + u) c := by
  refine ⟨costs_iff.1 (costs_translate (b := 0) _ _ (costs_iff.2 hA.1) (fun _ => le_rfl) (fun x y _ => by simp) (fun _ => le_rfl) fun _ => by simp),
    costs_iff.1 (costs_translate (b := 1) _ _ ((costs_iff.2 hA.2.2.1).add (costs_iff.2 hA.2.2.2.1)) (fun _ => le_rfl) (fun x y z => ?_) (fun _ => le_rfl) fun x => ?_),
    costs_iff.1 (costs_translate (b := 0) _ _ (costs_iff.2 hA.2.2.2.2) (fun _ => le_rfl) (fun x y z => ?_) (fun _ => le_rfl) fun _ => by simp)⟩
  · cases x <;> first | exact z.elim | simp [twice]
  · cases x <;> simp [twice]
  · cases x <;> first | (obtain ⟨rfl, z⟩ := z; rename_i y; cases y <;> first | exact z.elim | simp) | (cases y <;> first | exact z.elim | simp)

theorem translates_of (board : StepBoard) (ends : StepEnds) : Translates := fun p W _ R C C' Q A h g m u c ok calls => by
  refine ⟨?_, calls_translate calls⟩
  have e : ((2 * g + (p.N + 2) * u) / Fintype.card W.E : ℝ≥0∞) = .ofReal (price W g u) := by
    rw [price, ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast g, ← ENNReal.ofReal_natCast u,
      ← ENNReal.ofReal_natCast p.N, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_ofNat]
  have z := Whole.lift (fun _ : Bytes => unif Out) (game R C C' Q A) (LargeRobust.game C C' Q (translate R C C' A)) (pure False) (pure False) 1
    (.ofReal (price W g u)) fun H => by
    obtain ⟨D, fair, cl, first, last⟩ := ends p W R C C' Q A h g m u c H ok calls
    have b := board p W R C C' _ g u ok (fair_halt fair) ⟨calls_halt cl.1, calls_halt cl.2⟩
    rw [halt_eq _ lean_strict, e] at b
    rw [one_mul, show fixed H (pure False : P Prop) True = 0 from (pure_true False).trans (ind_neg not_false), add_zero, add_zero]
    exact first.trans ((le_halt ..).trans (b.trans (add_le_add_left last _)))
  rw [show lazy _ (pure False) _ True = 0 from (pure_true False).trans (ind_neg not_false), add_zero, add_zero, one_mul] at z
  simp only [← law_eq_lazy] at z
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, ENNReal.ofReal_ne_top⟩) z).trans_eq ?_
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by unfold price; positivity)]; rfl
theorem onMessages_of (t : Translates) : OnMessages := by
  refine ⟨fun p W _ R C C' Q A h g m u c a b hQ hA => ?_, fun p W _ g u hN hE hg => ?_⟩
  · obtain ⟨t, k⟩ := t p W R C C' Q A h g m u c b hA
    obtain ⟨u1, u2⟩ := unforgeable p W C C' Q _ h (m + u) c a b hQ k
    obtain ⟨l1, l2⟩ := toLattices p W C C' Q _ h (m + u) c a b hQ k
    exact ⟨by linarith, by linarith, by linarith, l1⟩
  have e : (2 : ℝ) ^ 256 ≤ Fintype.card W.E := by exact_mod_cast hE
  have a₁ : (g : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hg
  have a₂ : (p.N : ℝ) ≤ 256 := by exact_mod_cast hN
  have s {n : ℕ} (hu : u ≤ 2 ^ n) : price W g u ≤ (2 * 2 ^ 128 + (256 + 2) * 2 ^ n) / 2 ^ 256 := by
    have a₃ : (u : ℝ) ≤ 2 ^ n := by exact_mod_cast hu
    unfold price; gcongr
  exact ⟨fun hu => (s hu).trans (le_trans (by norm_num) (bits_ge (c := 1.01) (a := 1) (n := 127) (by norm_num) (by norm_num) (by norm_num))),
    fun hu => (s hu).trans (le_trans (by norm_num) (bits_ge (c := 1.02) (a := 1) (n := 120) (by norm_num) (by norm_num) (by norm_num)))⟩

end LargeRobust.Wire
