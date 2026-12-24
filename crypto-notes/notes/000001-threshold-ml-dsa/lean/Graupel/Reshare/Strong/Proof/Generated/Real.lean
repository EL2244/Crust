import Graupel.Proof.IdealKeygen.Resharing.Chain
import Graupel.Proof.IdealKeygen.Resharing.Real
import Graupel.Proof.IdealKeygen.Resharing.Twins
import Graupel.Reshare.Strong.Proof.Plan
open Common Common.Hop Graupel.Proof Graupel.Proof.Hops Graupel.Proof.Text Graupel.Reshare.Out
/-! # Graupel across resharing after the ideal key generation, by points: the real game as players over the real stores -/
noncomputable section
namespace Graupel.Reshare.Strong.Generated
open Classical Function Common Common.Threshold Graupel.Proof.Hops.Tool
open Common (avg Nothing Game Layer via_self)
open Graupel.Proof.Text (serve_along map_twice map_then then_map then_assoc lazy_of_fixed)
open Graupel.Reshare.Runs (flagging)
open Graupel.Tamper (Short)
open Graupel.Tamper.Release (Opens Test)
open Graupel.Reshare.AfterKeygen (Scene Player Tail Records Twins Phase Traced Rings booked booked_moved moved tested scene upfront upfront_le
  serve_phased serve_running serve_moved reconf reevent changed machines_naming title standing dealing entries handles noted entries_sub)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {Q α β : Type} {R : Q → Type} (F : Prims E L kem.CT) (C : Finset (Seat L)) (test : Test E)
attribute [local irreducible] rings Short dealing

/-! ## A run as one program -/
variable {F} in
def closes (G : Course F R) (win : Win E L kem α) (a : α) (s : G.σ) : Prog Oracles Oracles.Ans Bool :=
  (fun b : Prop => decide b) <$> (G.ended s).elim (pure False) fun e => win e.1 e.2.2 a e.2.1
variable {F} in
theorem success_eq (G : Course F R) (win : Win E L kem α) (A) : G.success win A = (lazy Oracles.dist (closed (rings L kem) >>= fun k =>
    (dealing L).via baseOracle >>= fun y => (A (G.start k y.1 y.2).1).serve G.answer (G.start k y.1 y.2).2 >>= fun r => closes G win r.1 r.2)
    (fun _ => none) true).toReal := by
  unfold Course.success Env.Pr
  rw [Graupel.Out.law_random, ← Core.map_decide, ← lazy_map]
  simp only [then_map]
  rfl
theorem lost (x : ℝ≥0∞) : PMF.pure (@decide False (propDecidable _)) true ≤ x :=
  (PMF.pure_apply_of_ne _ _ (by simp)).trans_le zero_le
theorem twins_then {P : α → β → Prop} {p : Prog Q R α} {q : Prog Q R β} (h : Twins P p q) (g : (x : Q) → R x) {f f'}
    (k : ∀ a b, P a b → fixed g (f a) true ≤ fixed g (f' b) true) : fixed g (p >>= f) true ≤ fixed g (q >>= f') true := by
  induction h with
  | ret e => exact k _ _ e
  | draw μ _ ih => exact (bind_true ..).trans_le ((Hyb.avg_mono _ ih).trans_eq (bind_true ..).symm)
  | ask x _ ih => exact ih _
variable {F} in
/-- Of two runs that differ in the record alone, the one with the longer record is won less often. -/
theorem longer_le {G G' : Course F R} (S : G.σ → G'.σ → Prop)
    (start : ∀ k κ x, (G.start k κ x).1 = (G'.start k κ x).1 ∧ S (G.start k κ x).2 (G'.start k κ x).2)
    (step : ∀ x s t, S s t → Twins (fun a b => a.1 = b.1 ∧ S a.2 b.2) (G.answer x s) (G'.answer x t))
    (ends : ∀ s t, S s t → ∀ F' w l', G.ended s = some ⟨F', w, l'⟩ → ∃ l, l ⊆ l' ∧ G'.ended t = some ⟨F', w, l⟩) (A : Lister F R) :
    G.success pointGoal A ≤ G'.success pointGoal A := by
  rw [success_eq, success_eq]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_of_fixed _ fun g => twins_then (.refl _) g ?_)
  rintro k _ rfl
  refine twins_then (.refl _) g ?_
  rintro y _ rfl
  rw [← (start k y.1 y.2).1]
  refine twins_then (Twins.hosts step _ _ _ (start k y.1 y.2).2) g ?_
  rintro ⟨a, s⟩ ⟨_, t⟩ ⟨rfl, h⟩
  unfold closes
  rcases e : G.ended s with _ | ⟨F', w, l'⟩
  · exact lost _
  obtain ⟨l, sub, e'⟩ := ends s t h _ _ _ e
  rw [e', Option.elim, Option.elim, fixed_map, fixed_map, fixed_pointGoal, fixed_pointGoal, PMF.pure_map, PMF.pure_map]
  exact pure_true (Off.anti sub)
variable {F} in
/-- The phases agree, but for a longer record on the left. -/
inductive Later : Phase F → Phase F → Prop
  | same (s) : Later s s
  | running (κ h g f) {l l'} : l ⊆ l' → Later (.running κ h g l' f) (.running κ h g l f)
theorem answered : Answered := fun _ L kem F C A test => by
  have grow {κ core x r} {l l' : List (Release.Entry L)} (sub : l ⊆ l') :
      entries F test κ core x r ++ l ⊆ entries F Tamper.Release.Answered κ core x r ++ l' :=
    List.append_subset.2 ⟨fun _ m => List.mem_append_left _ (entries_sub F test _ _ _ _ m), fun _ m => List.mem_append_right _ (sub m)⟩
  refine longer_le (G := course F C Tamper.Release.Answered) (G' := course F C test) (fun s t => s.1 = t.1 ∧ Later s.2 t.2)
    (fun _ _ _ => ⟨rfl, rfl, .same _⟩) ?_ ?_ A
  · rintro x ⟨k, s⟩ ⟨_, t⟩ ⟨rfl, h⟩
    refine Twins.map (P := fun a b => a.1 = b.1 ∧ Later a.2 b.2) ?_ fun _ _ e => ⟨e.1, rfl, e.2⟩
    have same {p : Prog Oracles Oracles.Ans _} : Twins (fun a b : Reply F x × Phase F => a.1 = b.1 ∧ Later a.2 b.2) p p :=
      by simpa only [id_map] using Twins.maps (P' := fun a b : Reply F x × Phase F => a.1 = b.1 ∧ Later a.2 b.2) p (f := id) (g := id) fun _ => ⟨rfl, .same _⟩
    obtain s | ⟨κ, h, g, f, sub⟩ := h <;> rcases x with (x | d) | c
    · rcases s with _ | _ | _
      exacts [same, same, Twins.maps _ fun _ => ⟨rfl, .running _ _ _ _ (grow (List.Subset.refl _))⟩]
    · rcases s with _ | _ | _ <;> exact same
    · rcases s with _ | _ | _ <;> exact same
    · exact Twins.maps _ fun _ => ⟨rfl, .running _ _ _ _ (grow sub)⟩
    all_goals exact .ret ⟨rfl, .running _ _ _ _ sub⟩
  · rintro ⟨k, s⟩ ⟨_, t⟩ ⟨rfl, s | ⟨κ, h, g, f, sub⟩⟩ F' w l₀ e
    · exact ⟨l₀, List.Subset.refl _, by rcases s with _ | _ | _ <;> exact e⟩
    simp only [course] at e ⊢
    split_ifs at e ⊢
    cases e
    exact ⟨_, sub, rfl⟩

/-! ## The run from the change on -/
/-- The real run after the change, in the game for the primitives of the scene. -/
def played : Tail F Oracles.Ans := fun s q => let F' := s.prims F
  q.serve (booked F' Opens s.κ)
    (⟨⟨(s.κ.table, s.k.1), C.toList.map .corrupt⟩, fun i => (cores F' s.k.1 s.κ.table s.x i, s.k.2 i, s.k.1), ()⟩, [], []) >>= fun r =>
    (fun b => decide ((∀ y ∈ s.handle, y ∉ r.2.2.2) ∧ b)) <$> Strong.beyond F' r.2.2.1 r.1 r.2.1.log
def onward (k : Rings L kem) (x : Party → RQ) (κ : Keys) (h : Option Digest) (q : Player F) (w : Records F) : Prog Oracles Oracles.Ans Bool :=
  q.serve (booked F Opens κ) w >>= fun r => closes (course F C Opens) Strong.beyond r.1 ((k, x), .running κ h r.2.1 r.2.2.1 r.2.2.2)
theorem beyond_upfront (B : Adversary F) : beyond F C B = (lazy Oracles.dist (upfront F C
    (fun k x κ d q => onward F C k x (d.moved κ) d.handle q (changed F C d κ x k, [], [])) B) (fun _ => none) true).toReal := by
  rw [beyond, success_eq]
  refine congrArg (fun p => (lazy _ p _ true).toReal) (bind_congr fun k => bind_congr fun y => ?_)
  refine serve_phased F call (h := (course F C Opens).answer) (l := closes (course F C Opens) Strong.beyond) y.1 ((k, y.2), .dealt y.1)
    (fun κ => ((k, y.2), .drawn κ)) _ (fun x => ?_) (fun _ => congrArg Prog.ret (@decide_eq_false _ (_) id)) (fun _ => map_twice ..)
    (fun κ x => (map_twice ..).trans (congrArg (_ <$> ·) (via_self _).symm)) (fun _ _ => rfl)
    (fun _ _ => congrArg Prog.ret (@decide_eq_false _ (_) id)) (fun κ d p => ?_) _
  · cases x; exacts [(map_twice ..).trans (congrArg (_ <$> ·) (via_self _).symm), rfl]
  · refine (congrArg (· >>= _) (serve_running F (h := (course F C Opens).answer) (h₂ := booked F Opens (d.moved κ))
      (fun w => ((k, y.2), Phase.running (d.moved κ) d.handle w.1 w.2.1 w.2.2)) (fun x w => (map_twice ..).trans (Eq.symm (map_twice ..)))
      (fun _ _ => rfl) (fun _ _ => rfl) p (changed F C d κ y.2 k, [], []))).trans (map_then ..)
theorem played_moved (s : Scene L kem) (q : Player F) (c : Config (scheme F)) (start : reconf (s.prims F) c =
      ⟨⟨(s.κ.table, s.k.1), C.toList.map .corrupt⟩, fun i => (cores (s.prims F) s.k.1 s.κ.table s.x i, s.k.2 i, s.k.1), ()⟩) :
    played F C s (moved _ q) = q.serve (booked F Opens s.κ) (c, [], []) >>= fun r =>
      (fun b => decide ((∀ y ∈ s.handle, y ∉ r.2.2.2) ∧ b)) <$> Strong.beyond F r.2.2.1 r.1 r.2.1.log := by
  have run := serve_along (fun w : Records F => (reconf (s.prims F) w.1, w.2)) (booked_moved F _ Opens s.κ) q (c, [], [])
  rw [serve_moved, start] at run
  show (moved _ q).serve (booked (s.prims F) Opens s.κ) (_, ([], [])) >>= _ = _
  rw [run, map_then]
  exact bind_congr fun r => congrArg (_ <$> ·) (beyond_relog r.2.2.1 r.2.1.log (s.prims F) r.1)
theorem onward_le (k x κ d q T) : lazy Oracles.dist (onward F C k x (d.moved κ) d.handle q (changed F C d κ x k, [], [])) T true ≤
    lazy Oracles.dist (tested F (played F C) (scene C k x κ d) q) T true := by
  by_cases ok : Short (d.moved κ)
  · rw [tested, if_pos (show Short (scene C k x κ d).κ from ok), played_moved F C _ q (changed F C d κ x k)]
    · refine AfterKeygen.then_le _ (fun r T => ?_) T
      by_cases new : ∀ y ∈ d.handle, y ∉ r.2.2.2
      · simp only [closes, course, if_pos (And.intro ok new), Option.elim]
        exact le_of_eq (congrArg (fun f => lazy _ (f <$> _) T true) (funext fun b => (@decide_eq_decide _ _ (_) (_)).2 (and_iff_right new).symm))
      · simp only [closes, course, if_neg fun u : _ ∧ _ => new u.2, Option.elim]
        exact lost _
    · rw [← machines_naming]
      exact congrArg (fun l => (⟨⟨_, l⟩, _, _⟩ : Config (scheme _))) (List.map_map (f := Event.corrupt) (g := reevent _))
  · refine (congrArg (· true) (AfterKeygen.Chained.lazy_false _ (leaves_bind (leaves_true _) fun r _ => ?_) T)).trans_le
      ((PMF.pure_apply_of_ne false true nofun).trans_le zero_le)
    simp only [closes, course, if_neg fun u : _ ∧ _ => ok u.1, Option.elim]
    exact @decide_eq_false _ (_) id
theorem beyond_le (B : Adversary F) :
    beyond F C B ≤ (lazy Oracles.dist (AfterKeygen.whole F C call (played F C) B) (fun _ => none) true).toReal := by
  rw [beyond_upfront]
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) (upfront_le F C (onward_le F C) B _)
variable {F} in
/-- A win in the real run is a win of the players, on a trace with no group key under the picked handle. -/
theorem played_le (G : (z : Oracles ⊕ Empty) → Bare z) (s : Scene L kem) (q : Player (s.prims F))
    (empty : ∀ i, (s.k.2 i).sent = (fun _ _ => none) ∧ (s.k.2 i).made = fun _ _ => 0) :
    fixed G ((played F C s q).via cell) true ≤ avg (fixed G (AfterKeygen.plain (s.prims F) C s.κ s.x s.k q)) fun r =>
      fixed G ((verdict (s.prims F) (fun t => ∃ a l, Traced a l t ∧ ∀ y ∈ s.handle, y ∉ l) r.1 r.2.1.1 r.2.2).via cell) true := by
  rw [fixed_cell, played]
  revert q
  generalize s.prims F = F
  intro q
  refine (fixed_run _ _ (fun f (c : Config (scheme F) × List (Release.Entry L) × List Digest) =>
    (fun b => decide ((∀ y ∈ s.handle, y ∉ c.2.2) ∧ b)) <$> Strong.beyond F c.2.1 f c.1.log) _ _).trans_le
    (le_of_le_of_eq ?_ (Graupel.Out.avg_serve ..).symm)
  refine val_le_rel (fun c w => Alike F C c.1 (w.1.1, w.1.2.1) ∧ c.2.1 = w.2 ∧
      Traced (.sharing s.κ.table.toPublished (L.t 0) (L.n 0)) c.2.2 w.1.1.trace) (fun f c w h => ?_) (fun x c w Φ Φ' h le => ?_) _ _ _
    ⟨⟨rfl, tidy_begun .., fun i _ => ⟨s.k.2 i, rfl, ⟨rfl, rfl, by rw [(empty i).2]; rfl, fun _ _ => by rw [(empty i).1]; rfl⟩, rfl⟩,
      fun _ _ => rfl⟩, rfl, fun _ _ _ => List.mem_singleton.1, fun _ _ _ _ m => by obtain ⟨_, e⟩ := mem_first m; cases e⟩
  · rw [fixed_cell]
    simp only [verdict, h.1.1, h.2.1, fixed_map, fixed_beyond, PMF.pure_map]
    exact pure_true fun v => ⟨v.2, _, _, h.2.2, v.1⟩
  have core : (fun s => (c.1.state s).1) = w.1.1.core := funext fun s => by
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
  rw [noted, booked, fixed_map, fixed_map, Hyb.avg_map, Hyb.avg_map]
  simp only [show ∀ i, (c.1.state i).1 = w.1.1.core i from congrFun core]
  refine (move_le F C G x c.1 _ _ (fun r => if Traced (.sharing s.κ.table.toPublished (L.t 0) (L.n 0))
      (handles F w.1.1.core x r.1 ++ c.2.2) r.2.1.trace then
      ⨅ f, Φ' (r.1, (r.2.1, r.2.2, f), entries F Opens s.κ w.1.1.core x r.1 ++ w.2) else ⊤) h.1 fun r c' w' u => ?_).trans ?_
  · split_ifs with k; exacts [le_iInf fun f => le _ _ _ ⟨u, by rw [h.2.1], k⟩, le_top]
  refine (avg_le_avg fun r m => (if_pos (AfterKeygen.hosting_traced F C G AfterKeygen.steps_silent x _ h.2.2 r m)).le).trans ?_
  rw [← a, fixed_map, Hyb.avg_map]
  exact avg_le_avg fun r _ => iInf_le _ r.2.2.2
theorem layered : Layered := fun E L kem F C A _ => by
  have : ∀ z : Empty, Countable (Nothing z) := fun z => z.elim
  have top : ((2 ^ 321)⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.2 (by positivity)
  beta_reduce
  unfold AfterKeygen.toCollision caller toStores
  refine (beyond_le F C A).trans ?_
  rw [← chance_comp, Game.chance, ← id_map (Layer.run (Layer.comp _ (real F C fitting)) A ()),
    AfterKeygen.real_chain F C AfterKeygen.chain _ _ fitting id A (fun _ => rfl) fun _ _ _ => rfl, collision,
    AfterKeygen.real_chain F C AfterKeygen.chain _ none (fun o _ => o) _ A (fun _ => decide_eq_false nofun) fun _ _ _ => rfl,
    ← Moment.tables.1 _ _ _ _ Bare Oracles.dist Bare.law Sum.inl (fun _ => id) _ Sum.inl_injective fun _ => PMF.map_id _,
    show (1 / 2 ^ 321 : ℝ) = ((2 ^ 321)⁻¹ : ℝ≥0∞).toReal by simp, add_right_comm, add_comm (ENNReal.toReal _),
    ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    ← ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩, top⟩) ?_
  refine (lazy_le Bare.law _ _ _ 1 _ fun G => ?_).trans_eq (by rw [one_mul])
  rw [one_mul]
  refine le_of_eq_of_le (congrArg (fixed G · true) (AfterKeygen.whole_via F C call cell ..))
    (AfterKeygen.whole_le F C G (fun s q _ empty => ?_) A)
  refine (played_le C G s q empty).trans (le_trans ?_ (add_le_add le_rfl (AfterKeygen.plain_rare _ C G s.κ s.x s.k q)))
  rw [fixed_bind, fixed_bind, bind_true, bind_true, ← Hyb.avg_add, ← Hyb.avg_add]
  refine avg_le_avg fun r _ => ?_
  by_cases firm : Firm (s.prims F) C (r.2.1.1, r.2.1.2.1) ∧ Once (s.prims F) (r.2.1.1, r.2.1.2.1)
  swap; exact le_add_left ((PMF.coe_le_one ..).trans_eq (if_neg firm).symm)
  refine le_add_right ?_
  by_cases once : ∀ x ∈ r.2.1.1.trace.hashed.map (standing (title s.handle s.κ.table)),
    ∀ y ∈ r.2.1.1.trace.hashed.map (standing (title s.handle s.κ.table)), F.hash x = F.hash y → x = y
  · refine le_add_right ?_
    simp only [verdict, Hop.via_map, map_twice, fixed_map, map_true]
    refine avg_le_avg fun b _ => ?_
    unfold indB
    split_ifs with u v <;> try simp only [le_refl, zero_le]
    obtain ⟨ok, a, l, h, out⟩ := of_decide_eq_true u
    have apart := h.apart out once
    exact (v (Bool.and_eq_true_iff.2 ⟨decide_eq_true ⟨ok, apart⟩, decide_eq_true (firm.1.fits firm.2.1 apart)⟩)).elim
  · refine le_add_left ((PMF.coe_le_one ..).trans_eq (Eq.symm ?_))
    simp only [not_forall] at once
    obtain ⟨a, ha, b, hb, hit, ne⟩ := once
    exact (congrArg (PMF.pure · true) (decide_eq_true (AfterKeygen.found_in (a := (a, b)) (List.mem_product.2 ⟨ha, hb⟩) ⟨ne, hit⟩))).trans
      (PMF.pure_apply_self _)
end Graupel.Reshare.Strong.Generated
