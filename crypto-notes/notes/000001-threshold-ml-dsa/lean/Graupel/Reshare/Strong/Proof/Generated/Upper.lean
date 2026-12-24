import Graupel.Proof.IdealKeygen.Resharing.Chain
import Graupel.Proof.IdealKeygen.Resharing.Upper
import Graupel.Reshare.Strong.Proof.Plan
open Common Common.Hop Graupel.Proof Graupel.Proof.Hops Graupel.Proof.Text Graupel.Reshare.Out
/-! # Graupel across resharing after the ideal key generation, by points: tags, coins, nonces, places and cells -/
noncomputable section
namespace Graupel.Reshare.Strong.Generated
open Classical Function Common Common.Threshold Graupel.Proof.Hops.Tool
open Common (avg onBelow via_call)
open Graupel.Out (freshen read_once)
open Graupel.Tamper (Short)
open Graupel.Reshare.AfterKeygen (isOracle worth tail playing picking recording Pairs chain run_rare run_good start)
open Graupel.Reshare.AfterKeygen.Upper (routed real_add lazy_add logged_le split)
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (C : Finset (Seat L))
attribute [local irreducible] rings Short AfterKeygen.dealing
theorem loses {P : Trace E L → Prop} {f g l} (h : ¬ P g.trace) : Leaves (· = false) (verdict F P f g l) :=
  leaves_map _ fun _ => by simp [h]
theorem flat : Flat := fun E L kem F C A _ => by
  have := chain E L kem F C _ _ _ _ (fun c : Spot L kem.CT => c.2.dist) 6 (1 ≤ 1) (hidden 1 fun c => call (Sum.inr c))
    (fun g => verdict (F.naming g) (Apart (F.naming g))) false sound id A (fun _ => rfl) fun _ _ _ => rfl
  rw [id_map, composes] at this
  refine le_of_eq (this.trans (congrArg (fun t => worth F C t A) (funext₂ fun s q => ?_)))
  have : (fun n o x => boxed (hidden 1 (fun c : Spot L kem.CT => call (Sum.inr c)) n o x)) = hidden 1 spot :=
    funext₃ fun _ _ _ => (boxed_eq _).trans (hidden_via ..)
  rw [this]
  rfl
theorem tests : Tests := fun E L kem F C A _ M sends x => by
  let c : StoreCall L kem.CT → Bool := fun y => y.2 matches .test ..
  let o : StoreCall L kem.CT ⊕ Pairs → Bool := fun y => !onBelow c y
  let fin (g : Hashed E L) := verdict (F.naming g) (Apart (F.naming g))
  have steps : (recording F C fin).Steps Move.isOracle (onBelow c) (fun _ => True) 256 := by
    refine Proof.Up.steps_of (fun _ => Law.calls_map.2 (Law.calls_mono (calls_via (k := 0) (Out.calls_none _)
      fun _ => calls_call _ le_rfl) (Nat.zero_le _))) (fun y s hy => Law.calls_map.2 ?_) fun _ _ =>
      Law.calls_mono (calls_via (k := 0) (Out.calls_none _) fun _ => calls_call _ le_rfl) (Nat.zero_le _)
    rcases y with z | ⟨i, n, y⟩ | i | ⟨_, y⟩
    · exact (hy rfl).elim
    · refine Law.calls_map.2 (calls_ite (Law.calls_map.2 (Graupel.Out.Mu.calls_serveBy (fun a u => ?_) (tests_step ..) _)) (calls_pure _))
      rcases a with z | (a | a) | (_ | ⟨_, _, _ | _ | _, _⟩ | _ | _ | _ | _ | _ | _) <;>
        first | exact calls_pure _ | exact Law.calls_map.2 (calls_call _ le_rfl)
    · exact calls_pure _
    · exact y.elim
  have wide : (Tamper.wider (recording F C fin) Pairs).Steps Move.isOracle (onBelow (onBelow c)) (fun _ => True) 256 :=
    ⟨fun i => Tamper.spends_widen (steps.first i), fun x s hx i => Tamper.spends_widen (steps.host x s hx i),
      fun a s i => Tamper.calls_widen (steps.last a s i)⟩
  have all : (playing F C fin false).Steps (isOracle F) (onBelow (!o ·)) (fun _ => True) 256 := by
    simp only [o, Bool.not_not]
    unfold playing
    refine IdealKeygen.steps_drawn (Inv := fun _ => True) (Tamper.steps_late wide fun _ _ _ => ?_) (fun i => ?_) fun _ _ _ _ => ?_
    exacts [⟨Nat.zero_le _, fun _ => trivial⟩, Law.spends_map.2 (Law.spends_map.2 (wide.first i)), fun _ _ => trivial]
  have profile : (playing F C fin false).Profile (isOracle F) o fun _ => 1 := by
    refine IdealKeygen.profile_drawn (Tamper.profile_late ?_)
    rintro (z | _ | _ | _) s hx <;> try cases hx
    exact ⟨call (Sum.inr z), rfl, fun _ => weigh_side _ le_rfl⟩
  have := (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ profile).2.1 A _ ((tools.owns _ _ _ _ _ _ _ _ _ (isOracle F) _ A M sends).1 _ _ all) x
  simp only [o, Bool.not_not] at this
  rw [caller, toStores, composes, AfterKeygen.Chained.picking_run]
  refine Law.calls_map.2 (Graupel.Out.Mu.calls_serveBy (fun y p => ?_) this _)
  rcases y with ⟨s, y⟩ | K
  swap; · exact calls_pure _
  show Law.Calls _ ((AfterKeygen.Chained.own F C p s y).elim _ _) _
  cases AfterKeygen.Chained.own F C p s y
  exacts [Law.calls_map.2 (calls_call _ le_rfl), calls_pure _]
theorem coins : Coins := fun _ L kem F C A _ => by
  have e₂ : (fun n o x => (hidden 1 spot n o x).via (freshen (Cells.law (L := L) (CT := kem.CT)) cellSlot)) = hidden 2 spot := by
    funext n o x
    refine (via_call ..).trans ?_
    rcases x with (_ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> rfl
  beta_reduce
  rw [staged, AfterKeygen.staged, AfterKeygen.staged, worth, worth, ← routed F C (ρ := freshen Cells.law cellSlot) (fun _ => rfl) apart
    (box := fun F _ => keeping F C 1) (box' := fun F _ => keeping F C 2)
    fun _ _ x t => (Hop.via_map ..).trans (congrArg _ ((vault_via ..).trans (by rw [e₂]; rfl)))]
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
  rw [staged, AfterKeygen.staged, AfterKeygen.staged, worth, worth]
  refine real_add (lazy_add _ fun G => AfterKeygen.whole_mono F C G (fun s q _ => ?_) A)
  rw [tail, tail]
  generalize s.prims F = F at q ⊢
  have host : keeping F C 2 = fresher F C := Eq.symm <| funext fun x => funext fun t =>
    (boxed_eq _).trans ((Hop.via_map ..).trans (congrArg _ ((vault_via ..).trans (congrArg
      (fun u => vault F C 6 (1 ≤ 2) (means t.1 u) x t.2) (funext fun _ => funext fun _ => funext fun _ => hidden_via ..)))))
  refine split G _ (fun r => Unseen F C (r.2.1.1, r.2.1.2.1)) (fun r ⟨_, _, _, h, _⟩ => le_of_eq ?_) ?_
  · unfold Release.judged apart both verdict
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
  rw [staged, AfterKeygen.staged, AfterKeygen.staged, worth, worth,
    ← routed F C (ρ := byName) (fun _ => rfl) _ (box := fun F _ => Place.looking F C)
    (route 2 (by decide) byName fun a o x => by rcases x with (_ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> rfl),
    ← routed F C (ρ := byPlace Place.sited) (fun _ => rfl) _ (box := fun F _ => Place.looking F C)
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
  rw [staged, AfterKeygen.staged, Generated.sorted, worth, worth,
    ← routed F C (ρ := by' src) (fun _ => rfl) _ (box := fun F => Runs.looking F C) (box' := fun F _ => keeping F C 3)
    (route src (fun _ _ => hidden 3 spot) fun f s a o x => by rcases x with (_ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> rfl),
    ← routed F C (ρ := by' dst) (fun _ => rfl) _ (box := fun F => Runs.looking F C) (box' := fun F => Runs.sorting F C)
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
end Graupel.Reshare.Strong.Generated
