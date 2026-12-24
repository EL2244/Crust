import Graupel.Proof.Resharing.OutReal
import Graupel.Proof.Resharing.PlaceAll
import Graupel.Proof.Resharing.Release.Base
open Common Common.Hop Graupel.Proof Graupel.Proof.Hops Graupel.Proof.Text Graupel.Reshare.Out
/-! # Graupel across resharing at a true release: the hops above the simulation -/
noncomputable section
namespace Graupel.Reshare.Release
open Classical Function Common Common.Threshold Graupel.Proof.Hops.Tool
open Common (Tab avg avg_pure lazy_map laws right Nothing Layer Game Gains Sends onSide onBelow via_call via_sample via_ite via_self)
open Common.Hop (play val raise logger)
open Graupel.Proof.Text (via_twice serve_via serve_kept serve_then serve_map map_twice map_done map_then then_map then_assoc pure_then lazy_of_fixed leaves_then leaves_via)
open Graupel.Out (leaves_fixed note serve_onto)
open Graupel.Reshare.Runs (flagging flagged flagged_plain flagged_good)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {Q Z Z' τ σ σ' α β : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type}
  (F : Prims E L kem.CT) (C : Finset (Seat L))
attribute [local irreducible] rings
open Graupel.Out (avg_serve freshen read_once)
open Graupel.Reshare.Runs
open Graupel.Out.Mu (fst_logger play_logged logged_chance calls_serveBy spends_more)
theorem marked_rare {ora : (z : Oracles) → Prog Z V z.Ans} {b : Box L kem.CT V τ} {first} (G) (A) (Good : Players F × τ → Prop) :
    avg (fixed G (marked F C ora (fun _ => b) first A)) (fun r => fails (Good (r.2.1.1, r.2.1.2.1))) =
      avg (fixed G (stage F C ora b first A)) fun r => fails (Good r.2) := by
  rw [← marked_plain, fixed_map, Hyb.avg_map]

/-! ## The real game -/
theorem real_le (A : Adversary F) : forge F C A ≤ (lazy Bare.law (marked F C cell (fun _ => direct F C) (starting C 0) A >>= fun r =>
    (verdict F (fun _ => True) r.1 r.2.1.1 r.2.2).via cell) (fun _ => none) true).toReal := by
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [Graupel.Out.law_random]
  have one (p : PMF Prop) : p True ≤ p.map (fun b => decide b) true := by
    rw [map_true]; exact le_of_eq_of_le (by simp [indB]) (ENNReal.le_tsum True)
  refine (one _).trans ?_
  rw [← lazy_map, ← Moment.tables.1 _ _ _ _ Bare Oracles.dist Bare.law Sum.inl (fun _ => id) _ Sum.inl_injective fun _ => PMF.map_id _]
  refine lazy_of_fixed _ fun G => le_of_eq_of_le (congrArg (· true) (fixed_cell G _)) ?_
  simp only [marked, Out.opening, starting, scheme, then_map, map_then, then_assoc, pure_then]
  rw [fixed_bind, fixed_bind, bind_true, bind_true]
  erw [fixed_closed _ G]
  refine avg_le_avg fun k mk => ?_
  have empty := leaves_fixed G (leaves_via rings_empty _) k mk
  have deal := fixed_cell G ((dealt L).via fun z => call (Sum.inl z))
  rw [via_twice] at deal
  rw [fixed_bind, fixed_bind, bind_true, bind_true]
  erw [← deal]
  refine avg_le_avg fun d _ => ?_
  have given : (fun i => if i ∈ C then some (cores F k.1 d.1 d.2 i, k.2 i, k.1) else none) = (begun F C (issued C k) d).1.2 :=
    funext fun i => by simp only [begun, issued]; split_ifs <;> rfl
  erw [given]
  refine (fixed_run _ (fun x (g : Config (scheme F) × List (Entry L)) => (fun r => (r.1, r.2, entries F (fun s => (g.1.state s).1) x r.1 ++ g.2)) <$>
      (model F).answer x g.1) (fun f c => (fun b => decide b) <$> (model F).forged 4 (Unsigned F c.2) f c.1) _ _).trans_le (le_of_le_of_eq ?_
    (fixed_run G (noted F (·.1) (flagging F C cell fun _ => direct F C)) (fun f w => (verdict F (fun _ => True) f w.1.1 w.2).via cell) _ _).symm)
  refine val_le_rel (fun c w => Alike F C c.1 (w.1.1, w.1.2.1) ∧ c.2 = w.2) (fun f c w h => ?_) (fun x c w Φ Φ' h le => ?_) _ _ _
    ⟨⟨rfl, tidy_begun .., fun i _ => ⟨k.2 i, rfl, ⟨rfl, rfl, by rw [(empty i).2]; rfl, fun _ _ => by rw [(empty i).1]; rfl⟩, rfl⟩, fun _ _ => rfl⟩, rfl⟩
  · rw [fixed_cell]
    simp only [Model.forged, Model.valid, verdict, h.1.1, h.2, then_map, then_assoc, pure_then, map_done, fixed_bind, bind_true, fixed_pure]
    exact avg_le_avg fun b _ => pure_true fun v => ⟨v.1, v.2, trivial⟩
  · have core : (fun s => (c.1.state s).1) = w.1.1.core := funext fun s => by
      by_cases m : s ∈ C
      exacts [h.1.2.2.2 s m, let ⟨_, e, _⟩ := h.1.2.2.1 s m; congrArg (·.1) e]
    have a : (fun r => (r.1, r.2.1, r.2.2.1)) <$> flagging F C cell (fun _ => direct F C) x w.1 =
        Out.hosting F cell (direct F C) x (w.1.1, w.1.2.1) := by
      rcases x with z | ⟨i, n, x⟩ | i | ⟨_, x⟩
      · exact map_twice ..
      · simp only [flagging, Out.hosting]
        split_ifs; exacts [map_twice .., rfl]
      · rfl
      · exact x.elim
    rw [noted, fixed_map, fixed_map, Hyb.avg_map, Hyb.avg_map, core]
    refine (move_le F C G x c.1 _ _ (fun r => ⨅ f, Φ' (r.1, (r.2.1, r.2.2, f), entries F w.1.1.core x r.1 ++ w.2)) h.1
      fun r c' w' u => le_iInf fun f => le _ _ _ ⟨u, by rw [h.2]⟩).trans ?_
    rw [← a, fixed_map, Hyb.avg_map]
    exact avg_le_avg fun r _ => iInf_le _ r.2.2.2
theorem layered (A : Adversary F) : forge F C A ≤ collision F ((toCollision F C).run A ()) + 1 / 2 ^ 321 +
    Game.chance (real F C fitting) (caller F C A) := by
  have : ∀ z : Empty, Countable (Nothing z) := fun z => z.elim
  have top : ((2 ^ 321)⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.2 (by positivity)
  have host : (fun x t => boxed ((real F C fitting).host x t)) = direct F C := funext fun x => funext fun t =>
    (boxed_eq _).trans ((Hop.via_map ..).trans (congrArg _ (vault_via ..)))
  have first : boxed ((real F C fitting).first ()) = starting C 0 := (boxed_eq _).trans ((Hop.via_map ..).trans (congrArg _ (closed_via ..)))
  have last (a s) : boxed ((real F C fitting).last a s) = (pure (fitting a s.2) : Prog _ Bare _) := (boxed_eq _).trans (Hop.via_pure ..)
  unfold toCollision caller
  rw [← chance_comp, chain_chance, host, first, collision, odds, fixed_map, real_law, played, ← marked_plain, map_then,
    ← lazy_map, show (1 / 2 ^ 321 : ℝ) = ((2 ^ 321)⁻¹ : ℝ≥0∞).toReal by simp, add_right_comm, add_comm (ENNReal.toReal _)]
  erw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    ← ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) top]
  refine (real_le F C A).trans (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2
    ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩, top⟩) ?_)
  refine (lazy_le Bare.law _ _ _ 1 _ fun G => ?_).trans_eq (by rw [one_mul]; rfl)
  rw [then_map, fixed_bind, fixed_bind]
  erw [fixed_bind G (marked F C cell (fun _ => direct F C) (starting C 0) A)]
  rw [bind_true, bind_true, bind_true, one_mul]
  refine le_trans ?_ (add_le_add le_rfl ((marked_rare F C G A fun w => Firm F C w ∧ Once F w).trans_le (firm_rare F C G A)))
  rw [← Hyb.avg_add, ← Hyb.avg_add]
  refine avg_le_avg fun r _ => ?_
  by_cases firm : Firm F C (r.2.1.1, r.2.1.2.1) ∧ Once F (r.2.1.1, r.2.1.2.1)
  swap; exact le_add_left ((PMF.coe_le_one ..).trans_eq (if_neg firm).symm)
  refine le_add_right ?_
  by_cases apart : Apart F r.2.1.1.trace
  · refine le_add_right (le_of_eq ?_)
    have same : verdict F (fun _ => True) r.1 r.2.1.1 r.2.2 = verdict F (Apart F) r.1 r.2.1.1 r.2.2 := by simp only [verdict, apart]; congr!
    simp only [same, last, fitting, show r.2.1.2.1.2.Fits from firm.1.fits firm.2.1 apart, decide_true, Bool.and_true]
    exact congrArg (fixed G · true) (bind_pure _).symm
  · refine le_add_left ((PMF.coe_le_one ..).trans_eq (Eq.symm ?_))
    exact (congrArg (PMF.pure · true) (decide_eq_true (found_of F apart))).trans (PMF.pure_apply_self _)
theorem tests (fin : Final F) (A : Adversary F) (M : ℕ) (sends : Sends Move.isOracle A M) (x) :
    Law.Calls (·.2 matches .test ..) ((noting F C fin).run A x) (256 * (M + 2)) := by
  let o : StoreCall L kem.CT → Bool := fun y => !(y.2 matches .test ..)
  have side {β : Type} (p : Prog Oracles Oracles.Ans β) (n) :
      Law.Calls (onBelow (!o ·)) (p.via fun z => (call (Sum.inr z) : Over L kem.CT _)) n :=
    Law.calls_mono (calls_via (k := 0) (Out.calls_none p) fun _ => calls_call _ le_rfl) (Nat.zero_le _)
  have steps : (noting F C fin).Steps Move.isOracle (onBelow (!o ·)) (fun _ => True) 256 := by
    refine Proof.Up.steps_of (fun _ => Law.calls_map.2 (Law.calls_map.2 (Law.calls_mono (calls_via (k := 0) (Out.calls_none _)
      fun _ => calls_call _ le_rfl) (Nat.zero_le _)))) (fun y s hy => Law.calls_map.2 ?_) fun _ _ => side ..
    rcases y with z | ⟨i, n, y⟩ | i | ⟨_, y⟩
    · exact (hy rfl).elim
    · refine calls_ite (Law.calls_map.2 (Graupel.Out.Mu.calls_serveBy (fun a u => ?_) (tests_step ..) _)) (calls_pure _)
      rcases a with z | (a | a) | (_ | ⟨_, _, _ | _ | _, _⟩ | _ | _ | _ | _ | _ | _) <;>
        first | exact calls_pure _ | exact Law.calls_map.2 (calls_call _ le_rfl)
    · exact calls_pure _
    · exact y.elim
  have profile : (noting F C fin).Profile Move.isOracle o fun _ => 1 := by
    rintro (z | _ | _ | _) s hx <;> try cases hx
    exact ⟨call (Sum.inr z), rfl, fun _ => weigh_side _ le_rfl⟩
  have := (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ profile).2.1 A _
    ((tools.owns _ _ _ _ _ _ _ _ _ Move.isOracle _ A M sends).1 _ _ steps) x
  simp only [o, Bool.not_not] at this
  exact this

/-! ## Fresh coins, new nonces and places -/
def staged (fin : Final F) (n : ℕ) : Game (Given F) (Moves F) (Forgery (types L kem.EK)) := (noting F C fin).comp (named F C n sound)
theorem empty_log {κ : Type} (key : Oracles ⊕ Z → Option κ) (G : (z : Oracles ⊕ Z) → Joint V z) {k} (m : k ∈ (fixed G ((fun y => (y.1.1, y.1.2, y.2)) <$>
    (starting (kem := kem) C 6).serve (note key) [])).support) : ∃ u, k = (issued C u, (u, .start C 6 u.2), []) := by
  rw [fixed_map] at m
  obtain ⟨y, my, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  have e : y.2 = [] := note_none key (Law.calls_map.2 (calls_via (k := 0) (Out.calls_none _) fun e => e.elim)) G _ y my
  obtain ⟨k, u⟩ : ∃ k, y.1 = (issued C k, k, .start C 6 k.2) := leaves_fixed G (Runs.leaves_served
    (P := fun z => ∃ k, z = (issued C k, k, Vault.start C 6 k.2)) (leaves_map _ fun k => ⟨k, rfl⟩) _ _) y my
  exact ⟨k, by rw [u, e]⟩
theorem coins (fin : Final F) (A : Adversary F) : (staged F C fin 1).chance A ≤ (staged F C fin 2).chance A + 1 / 2 ^ 255 := by
  have e₂ : (fun n o x => (hidden 1 spot n o x).via (freshen (Cells.law (L := L) (CT := kem.CT)) cellSlot)) = hidden 2 spot := by
    funext n o x
    refine (via_call ..).trans ?_
    rcases x with (_ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> rfl
  rw [staged, staged, named_chance, named_chance, ← routed F C (ρ := freshen Cells.law cellSlot) (fun _ => rfl) fin
    (box := fun _ => keeping F C 1) (box' := fun _ => keeping F C 2) (fun _ x t => (Hop.via_map ..).trans (congrArg _ ((vault_via ..).trans (by rw [e₂]; rfl))))]
  have once := read_once Cells.law cellSlot (marked F C cell (fun _ => keeping F C 1) (starting C 6) A >>= judged F fin) []
    (fun _ => none) (fun _ => none) (fun _ _ => rfl) fun _ _ _ _ => rfl
  refine le_trans ?_ (add_le_add (ENNReal.toReal_mono (PMF.apply_ne_top _ true) once) le_rfl)
  obtain ⟨a, b⟩ := logged_run F C cellSlot (fun _ => rfl) fin (fun _ => keeping F C 1) A
  rw [b, then_map, a]
  simp only [map_twice]
  refine split_rare (n := 255) Cells.law _ _ _ (fun r => ∃ W, Spent W r.2.1.1 r.2.1.2.1.2) (fun G r ⟨_, h⟩ => le_of_eq ?_) fun G => ?_
  · simp only [h.nodup, decide_true, Bool.and_true, id_map']
  refine (marked_rare F C G A fun w : Players F × Out.Lasting L kem × List Graupel.Out.Slot => ∃ W, Spent W w.1 w.2.2).trans_le
    ((stage_rare F C _ _ _ G _ started (2 ^ 64 + 2 ^ 32) (2 ^ 384)⁻¹ (fun k m d => ?_)
      (spent_step G (named_notes F C G)) A).trans ((left_zero (m := 2 ^ 129) (by norm_num)).trans_eq (pow_ratio (n := 255) rfl)))
  have none (π : Seat L × Out.Place) (t) : ¬ owed ((begun F C k.1 d).2.core π.1) π.2 t := by
    obtain ⟨i, a | a | a⟩ := π
    · rintro ⟨s, e, h⟩; simp only [begun, cores] at e; split_ifs at e <;> cases e; exact h
    · rintro ⟨s, e, h⟩; simp only [begun, cores] at e; split_ifs at e <;> cases e; exact h
    · exact id
  obtain ⟨u, rfl⟩ := empty_log C cellSlot G m
  exact ⟨∅, fun π _ t o => (none π t o).elim, fun π t o => (none π t o).elim, List.nodup_nil,
    fun t m => m.elim nofun fun ⟨π, o⟩ => (none π t o).elim, Nat.zero_le _⟩
theorem novel (A : Adversary F) :
    (staged F C (verdict F (Apart F)) 2).chance A ≤ (staged F C (verdict F (Both F)) 2).chance A + 1 / 2 ^ 440 := by
  have : ∀ z, Countable ((named F C 2 sound).V z) := fun z => inferInstanceAs (Countable (PrfIn.Ans z.2))
  rw [staged, staged, chain_chance, chain_chance]
  refine split_rare _ _ _ _ (fun r => Unseen F C (r.2.1.1, r.2.1.2.1)) (fun G r ⟨_, _, _, h, _⟩ => le_of_eq ?_) fun G => ?_
  · unfold verdict; rw [show Both F r.2.1.1.trace = Apart F r.2.1.1.trace from propext (and_iff_left h.2.1)]
  refine (marked_rare F C G A (Unseen F C)).trans_le ((stage_rare F C cell (fresher F C) (boxed ((named F C 2 sound).first ())) G (Unseen F C)
    requests (2 ^ 32) (257 * (2 ^ 512)⁻¹) (fun k m d => ?_) (unseen_step G) A).trans ?_)
  · refine ⟨tidy_begun .., ∅, ∅, ⟨?_, List.pairwise_of_forall_mem_list fun _ a _ _ _ e => ?_, fun _ a _ e => ?_⟩, nofun, Nat.zero_le _⟩
    rotate_left
    · obtain ⟨_, rfl⟩ := mem_first a; cases e
    · obtain ⟨_, rfl⟩ := mem_first a; rcases e with e | ⟨_, _, _, e, -⟩ <;> cases e
    exact leaves_fixed G (P := fun y => Hid C y.2.2) (leaves_boxed (leaves_map _ fun _ => hid_start (by decide) _)) k m
  · refine (left_zero (m := 2 ^ 63) (by norm_num)).trans (le_of_le_of_eq ?_ (pow_ratio (a := 72) (b := 512) rfl))
    rw [← mul_assoc]
    exact mul_le_mul_left (by exact_mod_cast (by norm_num : 2 ^ 63 * 257 ≤ 2 ^ 72)) _
open Place in
theorem placed (A : Adversary F) : (staged F C (verdict F (Both F)) 2).chance A ≤ (staged F C (verdict F (Both F)) 3).chance A := by
  have route (n : ℕ) (one : 1 ≤ n) (ρ : (y : Oracles ⊕ Read L kem.CT) → Prog _ (Cells L kem.CT) (Place.Looks L kem.CT y))
      (use : ∀ a o x, (Place.look a o x).via ρ = hidden n spot a o x) (x t) : (Place.looking F C x t).via ρ = keeping F C n x t :=
    (Hop.via_map ..).trans (congrArg _ ((vault_via ..).trans (by rw [funext fun a => funext fun o => funext (use a o), decide_eq_true one])))
  rw [staged, staged, named_chance, named_chance, ← routed F C (ρ := byName) (fun _ => rfl) _ (box := fun _ => Place.looking F C)
    (fun _ => route 2 (by decide) byName fun a o x => by rcases x with (_ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> rfl),
    ← routed F C (ρ := byPlace Place.sited) (fun _ => rfl) _ (box := fun _ => Place.looking F C)
    (fun _ => route 3 (by decide) _ fun a o x => by rcases x with (_ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> rfl)]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (le_trans ?_ (renamed Place.sited Cells.law (fun _ _ _ => rfl) _ [] (fun _ => none) (fun _ => none)
    ⟨fun _ => rfl, fun _ _ _ => rfl, nofun, nofun, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩))
  have key {a b : ℝ≥0∞} (h : a ≤ 1 * b + PMF.pure false true + 0) : a ≤ b := by simpa using h
  refine key (lazy_le _ _ _ (pure false) 1 0 fun g => ?_)
  let G : (y : Oracles ⊕ Read L kem.CT) → Place.Looks L kem.CT y | .inl z => g (.inl z) | .inr e => g (.inr (.inl e.2.1, e.1))
  have pull (q : Prog _ (Place.Looks L kem.CT) Bool) : fixed g (q.via byName) = fixed G q := by
    induction q with
    | ret => rfl
    | draw q k ih => exact congrArg q.bind (funext ih)
    | ask y k ih => cases y <;> exact ih _
  obtain ⟨a, b⟩ := logged_run F C (Place.mark Place.sited) (fun _ => rfl) (verdict F (Both F)) (fun _ => Place.looking F C) A
  have rare := (marked_rare F C G A (Place.Good F C)).trans_le ((stage_rare F C cell (Place.logged F C) ((fun y => (y.1.1, y.1.2, y.2)) <$>
    (starting C 6).serve (note (Place.mark Place.sited)) []) G (Place.Good F C) (fun _ => 0) 0 0 (fun k m d => ?_) (fun w i r x good ok => .inl fun y m =>
      ⟨Place.good_step G w i r x good ok y m, le_rfl⟩) A).trans_eq (mul_zero _))
  · rw [pull, pull, one_mul, add_zero, b, then_map, a]
    refine le_add_right ?_
    simp only [map_twice]
    rw [fixed_bind, fixed_bind, bind_true, bind_true]
    refine le_trans ?_ ((add_le_add le_rfl rare).trans_eq (add_zero _))
    rw [← Hyb.avg_add]
    refine avg_le_avg fun r _ => ?_
    by_cases good : Place.Good F C (r.2.1.1, r.2.1.2.1)
    swap; · exact le_add_left ((PMF.coe_le_one ..).trans_eq (if_neg good).symm)
    refine le_add_right ?_
    by_cases both : Both F r.2.1.1.trace
    · obtain ⟨P, table, B, fair⟩ := good.2.2 both
      simp only [B.matched both.1 fair, decide_true, Bool.and_true, id_map', le_refl]
    · refine le_of_eq_of_le ((PMF.apply_eq_zero_iff ..).2 fun m => ?_) zero_le
      have := leaves_fixed G (P := (· = false)) (p := judged F (verdict F (Both F)) (r.1, (r.2.1.1, r.2.1.2.1.1, r.2.1.2.2), r.2.2)) (by
        rw [judged, verdict, Hop.via_map, map_twice]
        exact leaves_map _ fun _ => by simp [sound, both]) _ m
      cases this
  · obtain ⟨u, rfl⟩ := empty_log C _ G m
    refine ⟨fun s c => List.mem_map.2 ⟨s, Finset.mem_toList.2 c, rfl⟩, hid_start (by decide) _, fun _ =>
      ⟨⟨fun _ _ => none, fun _ _ => none, fun _ _ => none⟩, d.1, ?_, nofun⟩⟩
    exact { Runs.book_start (F := F) (C := C) d.2 u.2 with begun := nofun }

/-! ## Two messages with one μ -/
def strictly (f : Forgery (types L kem.EK)) (g : Players F) (l : List (Entry L)) : Prog Oracles Oracles.Ans Bool := do
  let b ← verdict F (Both F) f g l
  let μ (m : Bytes) : Prog Oracles Oracles.Ans Bytes := digest (fun x => call (Sum.inl (Oracle.H x))) g.log.pub.1.pk m
  let own ← μ f.msg
  let others ← (others F f g.log).mapM μ
  pure (b && decide (own ∉ others))
def first0 : Prog _ (Cells L kem.CT) (Given F × (Players F × Out.Lasting L kem × Flags L) × List (Entry L)) :=
  (fun y => (y.1, (y.2.1, y.2.2, ⟨[], [], []⟩), [])) <$> Out.opening F C cell (starting C 6)
def host0 := noted F (·.1) (flagging F C cell fun _ => keeping F C 3)
def last0 (strict : Bool) (f : Forgery (types L kem.EK)) (w : (Players F × Out.Lasting L kem × Flags L) × List (Entry L)) : Prog _ (Cells L kem.CT) Bool :=
  (verdict F (Both F) f w.1.1 w.2).via cell >>= closing strict (sound · w.1.2.1.2) w.1.1.log.pub.1.pk f.msg (others F f w.1.1.log)
def flat (strict : Bool) : Game (Given F) (Moves F) (Forgery (types L kem.EK)) := .on Cells.law (first0 F C) (host0 F C) (last0 F strict)
theorem play_eq (strict A) : play (first0 F C) (host0 F C) (last0 F strict) A =
    marked F C cell (fun _ => keeping F C 3) (starting C 6) A >>= fun r => last0 F strict r.1 r.2 := by
  simp only [play, first0, marked, map_then, then_assoc]; rfl
theorem mus (A : Adversary F) (v : Gains) (M : ℕ) (gains : v.Bounds Move.isOracle A) (sends : Sends Move.isOracle A M) :
    (staged F C (verdict F (Both F)) 3).chance A ≤ (staged F C (strictly F) 3).chance A + v.collide 1 (2 ^ 14 * (M + 2)) (1 / 2 ^ 512) := by
  have loose : (staged F C (verdict F (Both F)) 3).chance A ≤ (flat F C false).chance A := by
    rw [staged, named_chance, flat, chance_on, play_eq]
    refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_of_fixed _ fun G => le_of_eq ?_)
    simp only [fixed_bind, judged, last0, closing_false, fixed_map]
    rfl
  have strict : (flat F C true).chance A = (staged F C (strictly F) 3).chance A := by
    rw [staged, named_chance, flat, chance_on, play_eq]
    refine congrArg (fun p => (lazy _ (_ >>= p) _ true).toReal) (funext fun r => ?_)
    have one (pk m) : (digest (fun x => call (Sum.inl (Oracle.H x))) pk m : Prog Oracles Oracles.Ans _).via cell = mu (V := Spot.Ans (L := L) (CT := kem.CT)) pk m := rfl
    have all (pk) (l : List Bytes) : (l.mapM fun m => (digest (fun x => call (Sum.inl (Oracle.H x))) pk m : Prog Oracles Oracles.Ans _)).via
        cell = l.mapM (mu (V := Spot.Ans (L := L) (CT := kem.CT)) pk) := by
      induction l with
      | nil => rfl
      | cons a l ih => simp only [List.mapM_cons, Hop.via_bind, ih, one, Hop.via_pure]
    simp only [judged, last0, strictly, Hop.via_bind, then_map, one, all, Hop.via_pure, map_done]
    unfold closing
    simp only [true_imp_iff]
  have split : (flat F C false).chance A ≤ (flat F C true).chance A +
      ((flat F C false).logged Move.isOracle watch fun _ _ l => ¬ Hop.Apart Out.marks l).chance A := by
    have e (b : Bool) := chance_on Cells.law (first0 F C) (host0 F C) (last0 F b) A
    have e' := logged_chance Cells.law (first0 F C) (host0 F C) (last0 F false) Move.isOracle watch (fun _ _ l => ¬ Hop.Apart Out.marks l) A
    refine (e false).trans_le (le_of_le_of_eq ?_ (congrArg₂ (· + ·) (e true) e').symm)
    rw [← play_logged (first0 F C) (host0 F C) (last0 F false) Move.isOracle watch,
      ← play_logged (first0 F C) (host0 F C) (last0 F true) Move.isOracle watch,
      ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
    refine (lazy_le Cells.law _ _ _ 1 0 fun G => ?_).trans_eq (by rw [one_mul, add_zero])
    rw [(fixes _ _ _ _ _ _ _ Cells.law _ _ _ _).1 G, (fixes _ _ _ _ _ _ _ Cells.law _ _ _ _).1 G,
      (fixes _ _ _ _ _ _ _ Cells.law _ _ _ _).1 G, one_mul, add_zero, ← Hyb.avg_add]
    refine avg_le_avg fun y _ => ?_
    unfold val
    rw [← Hyb.avg_add]
    refine avg_le_avg fun r _ => ?_
    obtain ⟨f, w, lg⟩ := r
    have proj : (fixed G (((verdict F (Both F) f w.1.1 w.2).via cell).serve (logger watch) lg)).map Prod.fst =
        fixed G ((verdict F (Both F) f w.1.1 w.2).via cell) := by rw [← fixed_map, fst_logger]
    simp only [last0]
    rw [fixed_bind, fixed_bind, ← proj, PMF.bind_map, PMF.bind_map, serve_then, fixed_map, fixed_bind, PMF.map_bind,
      bind_true, bind_true, bind_true, ← Hyb.avg_add]
    refine avg_le_avg fun r _ => ?_
    simp only [Function.comp_apply, ← fixed_map]
    exact closing_split G _ _ _ _ r.1 (fun _ => others_ne) r.2 fun _ => Classical.propDecidable _
  have host (x : Move (scheme F)) (w) (hx : ¬ x.isOracle) : Law.Calls watch (host0 F C x w) 1792 ∧
      Leaves (fun y => steps F y.2.1.1.log ≤ steps F w.1.1.log + 1) (host0 F C x w) := by
    rcases x with z | ⟨i, run, y⟩ | i | ⟨_, y⟩
    · exact (hx rfl).elim
    · unfold host0 noted flagging
      dsimp only
      split_ifs
      · refine ⟨Law.calls_map.2 (Law.calls_map.2 (calls_serveBy (fun a u => ?_) (hashes_step ..) _)), by
          rw [map_twice]; exact leaves_map _ fun _ => (List.countP_cons_of_pos rfl).le⟩
        rcases a with z | a | a
        · exact Law.calls_map.2 (calls_call _ (congrArg Bool.toNat (watch_cell z)).le)
        · exact calls_pure _
        · refine Law.calls_map.2 (Law.calls_map.2 ?_)
          rw [show means u.2.1 (hidden 3 spot) = means u.2.1 fun n o x => (hidden 3 call n o x).via spot from by simp only [hidden_via, via_call],
            ← vault_via]
          exact calls_via (k := 0) (Out.calls_none _) fun _ => calls_call _ le_rfl
      · exact ⟨calls_pure _, Nat.le_succ _⟩
    · exact ⟨calls_pure _, Nat.le_succ _⟩
    · exact y.elim
  have budget : (flat F C false).Budget Move.isOracle (onSide watch) (fun s m => 1800 * m + 2 * steps F s.1.1.log + 6) M (2 ^ 14 * (M + 2)) :=
    { first _ := spends_more (k := 3) (P := fun y => steps F y.2.1.1.log = 0)
        (calls_lower (Law.calls_map.2 (calls_add (n := 0) (Law.calls_map.2 (calls_via (k := 0) (Out.calls_none _) fun e => e.elim))
          fun _ => Law.calls_map.2 (calls_marked _ calls_dealt))))
        (leaves_via (leaves_then (P := fun y => steps F y.2.1.log = 0) (leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => by
          simp [steps, begun, List.countP_eq_zero]) fun _ => id) _)
        (by omega) fun y r h e => by have : 2 ^ 14 * (M + 2) = 16384 * M + 32768 := (by ring); omega
      host x s m hx := spends_more (calls_lower (host x s (by simpa using hx)).1) (leaves_via (host x s (by simpa using hx)).2 _)
        (by omega) fun y r h e => by omega
      last a s m := Law.calls_mono (calls_lower (calls_add (calls_cell (Law.calls_map.2 (calls_valid F a _))) fun _ =>
        calls_add (calls_mu ..) fun _ => calls_add (m := 0) (calls_mapM ..) fun _ => calls_pure _))
        (by have := others_length F a s.1.1.log; omega) }
  have profile : (flat F C false).Profile Move.isOracle (fun _ => false) (fun _ => 1) := by
    rintro (z | _ | _ | _) s hx <;> try cases hx
    exact ⟨call (Sum.inr (Sum.inl z)), rfl, fun _ => weigh_side _ le_rfl⟩
  have own := (tools.owns _ _ _ _ _ _ _ _ (flat F C false) Move.isOracle (onSide watch) A M sends).2.1 _ _ budget
  exact loose.trans (split.trans (add_le_add strict.le ((((tools.collides _ _ _ _ (flat F C false) Move.isOracle watch A).2 v 1 (2 ^ 14 * (M + 2))
    profile gains).1 (Fin 64 → Fin 256) Out.marks (1 / 2 ^ 512) (by positivity)
      (spread F C .opened (fun _ => True) (named F C 3 sound) fun b _ => b)).1 own)))

/-! ## Cells of their own -/
def sorted : Game (Given F) (Moves F) (Forgery (types L kem.EK)) :=
  .on Cells.law (first0 F C) (noted F (·.1) (sortedHost F C)) fun a w => judged F (strictly F) (a, w)
open Relabel in
theorem sorted_ge (A : Adversary F) : (staged F C (strictly F) 3).chance A ≤ (sorted F C).chance A := by
  have route (lab : Runs.Entry L kem.CT → Label L kem.CT) (use : Flags L → Seat L → Name L kem.CT → Option (Site L) →
      (x : PrfIn kem.CT) → Prog _ (Cells L kem.CT) x.Ans) (same : ∀ f s a o x, (Runs.look f s a o x).via (by' lab) = use f s a o x) (f x t) :
      (Runs.looking F C f x t).via (by' lab) = (fun y => (y.1, t.1, y.2)) <$> vault F C 6 true (means t.1 (use f x.1)) x t.2 :=
    (Hop.via_map ..).trans (congrArg _ ((vault_via ..).trans
      (congrArg (fun u => vault F C 6 true (means t.1 u) x t.2) (funext fun a => funext fun o => funext (same f x.1 a o)))))
  have right : (sorted F C).chance A = (lazy Cells.law (marked F C cell (sorting F C) (starting C 6) A >>= judged F (strictly F)) (fun _ => none) true).toReal := by
    have host : sortedHost F C = flagging F C cell (sorting F C) := funext fun x => funext fun w => by cases x <;> rfl
    rw [sorted, chance_on]
    simp only [play, first0, marked, then_assoc, map_then, host]
  rw [right, staged, named_chance, ← routed F C (ρ := by' src) (fun _ => rfl) _ (box := Runs.looking F C) (box' := fun _ => keeping F C 3)
    (route src (fun _ _ => hidden 3 spot) fun f s a o x => by rcases x with (_ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> rfl),
    ← routed F C (ρ := by' dst) (fun _ => rfl) _ (box := Runs.looking F C) (box' := sorting F C)
    (route dst (fun f s => steered f s spot) fun f s a o x => by rcases x with (_ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> rfl)]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (le_trans ?_ (Relabel.relabelled Runs.sited src dst Cells.law (fun _ _ _ => rfl)
    (fun e h => by simp [src, dst, h]) _ [] (fun _ => none) (fun _ => none)
    ⟨fun _ => rfl, fun _ _ _ => rfl, nofun, nofun, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩))
  have key {a b : ℝ≥0∞} (h : a ≤ 1 * b + PMF.pure false true + 0) : a ≤ b := by simpa using h
  refine key (lazy_le _ _ _ (pure false) 1 0 fun g => ?_)
  let G : (y : Oracles ⊕ Runs.Entry L kem.CT) → Runs.Looks L kem.CT y | .inl z => g (.inl z) | .inr e => g (.inr (src e, e.1))
  have pull (q : Prog _ (Runs.Looks L kem.CT) Bool) : fixed g (q.via (by' src)) = fixed G q := by
    induction q with
    | ret => rfl
    | draw q k ih => exact congrArg q.bind (funext ih)
    | ask y k ih => cases y <;> exact ih _
  obtain ⟨a, b⟩ := logged_run F C (Relabel.mark Runs.sited) (fun _ => rfl) (strictly F) (Runs.looking F C) A
  have all := flagged_good F C cell (Runs.logged F C) ((fun y => (y.1.1, y.1.2, y.2)) <$> (starting C 6).serve (note (Relabel.mark Runs.sited)) [])
    G (Runs.Good F C) (fun k m d => ?_) (Runs.good_step G) A
  · rw [← marked_fst, fixed_map] at all
    rw [pull, pull, one_mul, add_zero, b, then_map, a]
    refine le_add_right ?_
    simp only [map_twice]
    rw [fixed_bind, fixed_bind, bind_true, bind_true]
    refine avg_le_avg fun r m => ?_
    by_cases both : Both F r.2.1.1.trace
    · obtain ⟨P, table, -, A, fine⟩ := (all _ ((PMF.mem_support_map_iff ..).2 ⟨r, m, rfl⟩)).2.2 both
      simp only [fine_matched A fine, decide_true, Bool.and_true, id_map', le_refl]
    · refine le_of_eq_of_le ((PMF.apply_eq_zero_iff ..).2 fun m => ?_) zero_le
      have := leaves_fixed G (P := (· = false)) (p := judged F (strictly F) (r.1, (r.2.1.1, r.2.1.2.1.1, r.2.1.2.2), r.2.2)) (by
        rw [judged, strictly]
        refine Text.leaves_then (P := (· = false)) (Text.leaves_via ?_ _) fun _ e => by simp [sound, e]
        refine leaves_bind (P := (· = false)) (leaves_map _ fun _ => by simp [both]) fun _ e => ?_
        exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => by simp [e]; rfl) _ m
      cases this
  · obtain ⟨u, rfl⟩ := empty_log C _ G m
    refine ⟨fun s c => List.mem_map.2 ⟨s, Finset.mem_toList.2 c, rfl⟩, hid_start (by decide) _, fun _ =>
      ⟨⟨fun _ _ => none, fun _ _ => none, fun _ _ => none⟩, d.1, ?_, alive_start d.2 u.2, nofun⟩⟩
    exact { book_start (F := F) (C := C) d.2 u.2 with begun := nofun }
end Graupel.Reshare.Release
