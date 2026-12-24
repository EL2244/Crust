import Graupel.Proof.IdealKeygen.Resharing.Plan
open Common Common.Hop Graupel.Proof Graupel.Proof.Hops Graupel.Proof.Text Graupel.Reshare.Out
/-! # Graupel across resharing after the ideal key generation: fresh coins, new nonces, places and cells of their own -/
noncomputable section
namespace Graupel.Reshare.AfterKeygen
open Classical Function Common Common.Threshold Graupel.Proof.Hops.Tool
open Common (Tab avg Nothing via_call)
open Graupel.Proof.Text (via_twice serve_via serve_kept serve_then serve_map map_twice map_then then_map)
open Graupel.Out (leaves_fixed note freshen read_once)
open Graupel.Tamper (Short)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {Z Z' K : Type} {V : Z → Type} {V' : Z' → Type}
  (F : Prims E L kem.CT) (C : Finset (Seat L))
attribute [local irreducible] rings Short
namespace Upper

/-! ## Tools -/
abbrev Boxes (E : Evaluator) (L : Line) (kem : Kem) (V : Z → Type) :=
  (F : Prims E L kem.CT) → Flags L → Box L kem.CT (Out.Joint V) (Out.Lasting L kem)
/-- A bound at each fixed table holds for drawn tables. -/
theorem lazy_add [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {p p' : Prog Z V Bool} {e : ℝ≥0∞}
    (h : ∀ G, fixed G p true ≤ fixed G p' true + e) : lazy ν p (fun _ => none) true ≤ lazy ν p' (fun _ => none) true + e := by
  have key {a b : ℝ≥0∞} (h : a ≤ 1 * b + PMF.pure false true + e) : a ≤ b + e := by simpa using h
  refine key (lazy_le ν _ _ (pure false) 1 _ fun G => ?_)
  rw [one_mul]
  exact (h G).trans (add_le_add_left le_self_add _)
theorem real_add {p p' : PMF Bool} {n : ℕ} (h : p true ≤ p' true + (2 ^ n)⁻¹) : (p true).toReal ≤ (p' true).toReal + 1 / 2 ^ n := by
  have top : ((2 ^ n)⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.2 (by positivity)
  rw [show (1 / 2 ^ n : ℝ) = ((2 ^ n)⁻¹ : ℝ≥0∞).toReal by simp, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, top⟩) h
/-- Two last steps after one run, where the second is as good as the first unless Good fails. -/
theorem split {α : Type} (G : (z : Z) → V z) (p : Prog Z V α) {l l' : α → Prog Z V Bool} (Good : α → Prop) {e : ℝ≥0∞}
    (h : ∀ r, Good r → fixed G (l r) true ≤ fixed G (l' r) true) (rare : avg (fixed G p) (fun r => fails (Good r)) ≤ e) :
    fixed G (p >>= l) true ≤ fixed G (p >>= l') true + e := by
  rw [fixed_bind, fixed_bind, bind_true, bind_true]
  refine le_trans ?_ (add_le_add le_rfl rare)
  rw [← Hyb.avg_add]
  refine avg_le_avg fun r _ => ?_
  by_cases g : Good r
  · exact le_add_right (h r g)
  · exact le_add_left ((PMF.coe_le_one ..).trans_eq (if_neg g).symm)
/-- A change of the cells of the stores. -/
theorem routed {ρ : (y : Oracles ⊕ Z) → Prog (Oracles ⊕ Z') (Out.Joint V') (Out.Joint V y)} (ora : ∀ z, ρ (.inl z) = cell z) (fin)
    {box : Boxes E L kem V} {box' : Boxes E L kem V'} (e : ∀ F f x t, (box F f x t).via ρ = box' F f x t) (A : Adversary F) :
    (whole F C cell (tail F C box fin) A).via ρ = whole F C cell (tail F C box' fin) A := by
  have e₁ : (fun z => (cell z : Prog _ (Out.Joint V) _).via ρ) = cell := funext fun z => (via_call ..).trans (ora z)
  rw [whole_via, e₁]
  refine congrArg (whole F C cell · A) (funext₂ fun s q => ?_)
  rw [tail, tail, Hop.via_bind, run_via, e₁, funext fun f => funext fun x => funext (e _ f x)]
  exact congrArg _ (funext fun r => by rw [Release.judged, Release.judged, Hop.via_map, via_twice, e₁])
section
variable (key : Oracles ⊕ Z → Option K) (blind : ∀ z, key (.inl z) = none)
include blind
theorem kept (z : Oracles) (l) : (cell z : Prog _ (Out.Joint V) _).serve (note key) l = (·, l) <$> cell z := by
  show Prog.ask _ _ = Prog.ask _ _
  simp only [blind]; rfl
/-- The run with a log of some cells. -/
theorem logged_run (fin : Release.Final F) (box : Flags L → Box L kem.CT (Out.Joint V) (Out.Lasting L kem)) (κ ek x t q) :
    let p := run F C cell (fun f => Law.nest (box f) (note key)) κ ek x (t, []) q
    let j (r : _ × Running F (Out.Lasting L kem × List K)) : Prog _ (Out.Joint V) Bool :=
      Release.judged F fin (r.1, (r.2.1.1, r.2.1.2.1.1, r.2.1.2.2), r.2.2)
    run F C cell box κ ek x t q >>= Release.judged F fin = p >>= j ∧
      (run F C cell box κ ek x t q >>= Release.judged F fin).serve (note key) [] = p >>= fun r => (·, r.2.1.2.1.2) <$> j r := by
  intro p j
  have both := run_serve F C cell box κ (note key) (kept key blind) [] ek x t q
  have last (r l) : (Release.judged F fin r : Prog _ (Out.Joint V) _).serve (note key) l = (·, l) <$> Release.judged F fin r := by
    rw [Release.judged, Text.serve_map, Text.serve_via, serve_kept (r := cell) fun z => kept key blind z l, map_twice, map_twice]
  constructor
  · conv_lhs => rw [← fst_note key (run F C cell box κ ek x t q) []]
    rw [both, map_twice, map_then]
  · rw [serve_then, both, map_then]
    simp only [last]
    rfl
/-- A test of the log costs at most the chance that Good fails, if Good gives the test or a loss. -/
theorem logged_le (P : List K → Prop) {_ : ∀ l, Decidable (P l)} (box : Boxes E L kem V) (fin : (F : Prims E L kem.CT) → Release.Final F)
    (G : (z : Oracles ⊕ Z) → Out.Joint V z) {e : ℝ≥0∞} (Good : ∀ F : Prims E L kem.CT, Running F (Out.Lasting L kem × List K) → Prop)
    (good : ∀ F f r, Good F r → P r.1.2.1.2 ∨ Leaves (· = false) (fin F f r.1.1 r.2))
    (rare : ∀ (F : Prims E L kem.CT) κ x (k : Rings L kem) q, avg (fixed G (run F C cell (fun f => Law.nest (box F f) (note key)) κ k.1 x
      ((k, .start C 6 k.2), []) q)) (fun r => fails (Good F r.2)) ≤ e) (A : Adversary F) :
    fixed G (whole F C cell (tail F C box fin) A) true ≤
      fixed G ((fun r => r.1 && decide (P r.2)) <$> (whole F C cell (tail F C box fin) A).serve (note key) []) true + e := by
  rw [whole_serve F C cell (note key) (fun z => kept key blind z []) _ rfl]
  refine whole_mono F C G (fun s q _ => ?_) A
  obtain ⟨a, b⟩ := logged_run (s.prims F) C key blind (fin _) (box _) s.κ s.k.1 s.x (s.k, .start C 6 s.k.2) q
  rw [tail, b, then_map, a]
  refine split G _ (Good _ ·.2) (fun r g => ?_) (rare ..)
  rcases good _ r.1 r.2 g with g | g
  · simp only [map_twice, g, decide_true, Bool.and_true, id_map', le_refl]
  · refine le_of_eq_of_le ((PMF.apply_eq_zero_iff ..).2 fun m => ?_) zero_le
    cases leaves_fixed G (P := (· = false)) (Text.leaves_then (Text.leaves_via g _) fun _ e => by simp [sound, e]) _ m
end
theorem loses {P : Trace E L → Prop} {f g l} (h : ¬ P g.trace) : Leaves (· = false) (Release.verdict F P f g l) :=
  leaves_map _ fun _ => by simp [h]
end Upper
open Upper

/-! ## The hops -/
theorem coins : Coins := fun _ L kem F C A _ => by
  have e₂ : (fun n o x => (hidden 1 spot n o x).via (freshen (Cells.law (L := L) (CT := kem.CT)) cellSlot)) = hidden 2 spot := by
    funext n o x
    refine (via_call ..).trans ?_
    rcases x with (_ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> rfl
  beta_reduce
  rw [staged, staged, worth, worth, ← routed F C (ρ := freshen Cells.law cellSlot) (fun _ => rfl) apart (box := fun F _ => keeping F C 1)
    (box' := fun F _ => keeping F C 2) fun _ _ x t => (Hop.via_map ..).trans (congrArg _ ((vault_via ..).trans (by rw [e₂]; rfl)))]
  refine real_add (le_trans ?_ (add_le_add (read_once Cells.law cellSlot _ [] (fun _ => none) (fun _ => none) (fun _ _ => rfl)
    fun _ _ _ _ => rfl) le_rfl))
  refine lazy_add _ fun G => logged_le F C cellSlot (fun _ => rfl) List.Nodup _ _ G (fun _ r => ∃ W, Spent W r.1.1 r.1.2.1.2)
    (fun _ _ _ ⟨_, h⟩ => .inl h.nodup) (fun F κ x k q => ?_) A
  refine (run_rare F C cell κ _ G (fun w : Players F × Out.Lasting L kem × List Graupel.Out.Slot => ∃ W, Spent W w.1 w.2.2) started
    (2 ^ 64 + 2 ^ 32) (2 ^ 384)⁻¹ _ _ _ ?_ (spent_step G (named_notes F C G)) q).trans
    ((left_zero (m := 2 ^ 129) (by norm_num)).trans_eq (pow_ratio (n := 255) rfl))
  have none (π : Seat L × Out.Place) (t) : ¬ owed ((start F C k.1 κ.table x).core π.1) π.2 t := by
    obtain ⟨i, a | a | a⟩ := π
    · rintro ⟨s, e, h⟩; simp only [start, begun, cores] at e; split_ifs at e <;> cases e; exact h
    · rintro ⟨s, e, h⟩; simp only [start, begun, cores] at e; split_ifs at e <;> cases e; exact h
    · exact id
  exact ⟨∅, fun π _ t o => (none π t o).elim, fun π t o => (none π t o).elim, List.nodup_nil,
    fun t m => m.elim nofun fun ⟨π, o⟩ => (none π t o).elim, Nat.zero_le _⟩
theorem new : New := fun _ L kem F C A _ => by
  beta_reduce
  rw [staged, staged, worth, worth]
  refine real_add (lazy_add _ fun G => whole_mono F C G (fun s q _ => ?_) A)
  rw [tail, tail]
  generalize s.prims F = F at q ⊢
  have host : keeping F C 2 = fresher F C := Eq.symm <| funext fun x => funext fun t =>
    (boxed_eq _).trans ((Hop.via_map ..).trans (congrArg _ ((vault_via ..).trans (congrArg
      (fun u => vault F C 6 (1 ≤ 2) (means t.1 u) x t.2) (funext fun _ => funext fun _ => funext fun _ => hidden_via ..)))))
  refine split G _ (fun r => Unseen F C (r.2.1.1, r.2.1.2.1)) (fun r ⟨_, _, _, h, _⟩ => le_of_eq ?_) ?_
  · unfold Release.judged apart both Release.verdict
    rw [show Both F r.2.1.1.trace = Apart F r.2.1.1.trace from propext (and_iff_left h.2.1)]
  rw [host]
  refine (run_rare F C cell s.κ (fresher F C) G (Unseen F C) requests (2 ^ 32) (257 * (2 ^ 512)⁻¹) _ _ _ ?_ (unseen_step G) q).trans ?_
  · refine ⟨tidy_begun .., ∅, ∅, ⟨hid_start (by decide) _, List.pairwise_of_forall_mem_list fun _ a _ _ _ e => ?_, fun _ a _ e => ?_⟩,
      nofun, Nat.zero_le _⟩
    · obtain ⟨_, rfl⟩ := mem_first a; cases e
    · obtain ⟨_, rfl⟩ := mem_first a; rcases e with e | ⟨_, _, _, e, -⟩ <;> cases e
  · refine (left_zero (m := 2 ^ 63) (by norm_num)).trans (le_of_le_of_eq ?_ (pow_ratio (a := 72) (b := 512) rfl))
    rw [← mul_assoc]
    exact mul_le_mul_left (by exact_mod_cast (by norm_num : 2 ^ 63 * 257 ≤ 2 ^ 72)) _
open Place in
theorem placed : Placed := fun E L kem F C A _ => by
  have route (n : ℕ) (one : 1 ≤ n) (ρ : (y : Oracles ⊕ Runs.Read L kem.CT) → Prog _ (Cells L kem.CT) (Place.Looks L kem.CT y))
      (use : ∀ a o x, (Place.look a o x).via ρ = hidden n spot a o x) (F : Prims E L kem.CT) (_ : Flags L) (x t) :
      (Place.looking F C x t).via ρ = keeping F C n x t :=
    (Hop.via_map ..).trans (congrArg _ ((vault_via ..).trans (by rw [funext fun a => funext fun o => funext (use a o), decide_eq_true one])))
  beta_reduce
  rw [staged, staged, worth, worth, ← Upper.routed F C (ρ := byName) (fun _ => rfl) _ (box := fun F _ => Place.looking F C)
    (route 2 (by decide) byName fun a o x => by rcases x with (_ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> rfl),
    ← Upper.routed F C (ρ := byPlace Place.sited) (fun _ => rfl) _ (box := fun F _ => Place.looking F C)
    (route 3 (by decide) _ fun a o x => by rcases x with (_ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> rfl)]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (le_trans ?_ (renamed Place.sited Cells.law (fun _ _ _ => rfl) _ [] (fun _ => none)
    (fun _ => none) ⟨fun _ => rfl, fun _ _ _ => rfl, nofun, nofun, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩))
  refine (lazy_add (e := 0) _ fun g => ?_).trans_eq (add_zero _)
  let G : (y : Oracles ⊕ Runs.Read L kem.CT) → Place.Looks L kem.CT y | .inl z => g (.inl z) | .inr e => g (.inr (.inl e.2.1, e.1))
  have pull (q : Prog _ (Place.Looks L kem.CT) Bool) : fixed g (q.via byName) = fixed G q := by
    induction q with
    | ret => rfl
    | draw q k ih => exact congrArg q.bind (funext ih)
    | ask y k ih => cases y <;> exact ih _
  rw [pull, pull]
  refine logged_le F C (Place.mark Place.sited) (fun _ => rfl) _ _ _ G (fun F r => Place.Good F C (r.1.1, r.1.2.1))
    (fun F f r good => ?_) (fun F κ x k q => ?_) A
  · by_cases both : Both F r.1.1.trace
    · obtain ⟨P, table, B, fair⟩ := good.2.2 both
      exact .inl (B.matched both.1 fair)
    · exact .inr (loses F both)
  · refine (run_rare F C cell κ (Place.logged F C) G (Place.Good F C) (fun _ => 0) 0 0 _ _ _ ?_
      (fun w i r x good ok => .inl fun y m => ⟨Place.good_step G w i r x good ok y m, le_rfl⟩) q).trans_eq (mul_zero _)
    refine ⟨fun s c => List.mem_map.2 ⟨s, Finset.mem_toList.2 c, rfl⟩, hid_start (by decide) _, fun _ =>
      ⟨⟨fun _ _ => none, fun _ _ => none, fun _ _ => none⟩, κ.table, ?_, nofun⟩⟩
    exact { Runs.book_start (F := F) (C := C) x k.2 with begun := nofun }
open Relabel Runs in
theorem sorted_ge : Sorted := fun E L kem F C A _ => by
  have route (lab : Runs.Entry L kem.CT → Label L kem.CT) (use : Flags L → Seat L → Name L kem.CT → Option (Site L) →
      (x : PrfIn kem.CT) → Prog _ (Cells L kem.CT) x.Ans) (same : ∀ f s a o x, (Runs.look f s a o x).via (by' lab) = use f s a o x)
      (F : Prims E L kem.CT) (f x t) :
      (Runs.looking F C f x t).via (by' lab) = (fun y => (y.1, t.1, y.2)) <$> vault F C 6 true (means t.1 (use f x.1)) x t.2 :=
    (Hop.via_map ..).trans (congrArg _ ((vault_via ..).trans
      (congrArg (fun u => vault F C 6 true (means t.1 u) x t.2) (funext fun a => funext fun o => funext (same f x.1 a o)))))
  beta_reduce
  rw [staged, AfterKeygen.sorted, worth, worth, ← Upper.routed F C (ρ := by' src) (fun _ => rfl) _ (box := fun F => Runs.looking F C)
    (box' := fun F _ => keeping F C 3)
    (route src (fun _ _ => hidden 3 spot) fun f s a o x => by rcases x with (_ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> rfl),
    ← Upper.routed F C (ρ := by' dst) (fun _ => rfl) _ (box := fun F => Runs.looking F C) (box' := fun F => sorting F C)
    (route dst (fun f s => steered f s spot) fun f s a o x => by rcases x with (_ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> rfl)]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (le_trans ?_ (Relabel.relabelled Runs.sited src dst Cells.law (fun _ _ _ => rfl)
    (fun e h => by simp [src, dst, h]) _ [] (fun _ => none) (fun _ => none)
    ⟨fun _ => rfl, fun _ _ _ => rfl, nofun, nofun, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩))
  refine (lazy_add (e := 0) _ fun g => ?_).trans_eq (add_zero _)
  let G : (y : Oracles ⊕ Runs.Entry L kem.CT) → Runs.Looks L kem.CT y | .inl z => g (.inl z) | .inr e => g (.inr (src e, e.1))
  have pull (q : Prog _ (Runs.Looks L kem.CT) Bool) : fixed g (q.via (by' src)) = fixed G q := by
    induction q with
    | ret => rfl
    | draw q k ih => exact congrArg q.bind (funext ih)
    | ask y k ih => cases y <;> exact ih _
  rw [pull, pull]
  refine logged_le F C (Relabel.mark Runs.sited) (fun _ => rfl) _ _ _ G (fun F r => Runs.Good F C r.1)
    (fun F f r good => ?_) (fun F κ x k q => (fails_none ?_).le) A
  · by_cases both : Both F r.1.1.trace
    · obtain ⟨P, table, -, A, fine⟩ := good.2.2 both
      exact .inl (fine_matched A fine)
    · refine .inr (leaves_bind (loses F both) fun _ e => ?_)
      exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => by simp [e]; rfl
  · refine run_good F C cell (Runs.logged F C) κ G (Runs.Good F C) _ _ _ ?_ (Runs.good_step G) q
    refine ⟨fun s c => List.mem_map.2 ⟨s, Finset.mem_toList.2 c, rfl⟩, hid_start (by decide) _, fun _ =>
      ⟨⟨fun _ _ => none, fun _ _ => none, fun _ _ => none⟩, κ.table, ?_, alive_start x k.2, nofun⟩⟩
    exact { book_start (F := F) (C := C) x k.2 with begun := nofun }
end Graupel.Reshare.AfterKeygen
