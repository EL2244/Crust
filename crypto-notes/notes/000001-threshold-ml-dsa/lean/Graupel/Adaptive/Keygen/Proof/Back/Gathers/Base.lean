import Graupel.Adaptive.Keygen.Proof.Back.Gathers.Plan
import Graupel.Adaptive.Keygen.Proof.Plays.Engine
import Graupel.Adaptive.Keygen.Proof.Plays.Others
import Graupel.Adaptive.Keygen.Proof.Plays.OwnParts
/-! # The layer over the code of h against the parties' own code: tables and single calls -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Back.Gather
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names Draw Point Padded View Reply Message Halves Public Stream Reads honest)
open Graupel.Keygen.Whole.Order (Takes Plain takes_of_reads reads_mono)
open Graupel.Adaptive.Keygen.Plays
variable {T N : ℕ} {h : Party} {loads : Table → Prop} {D : Tape} {E : Evaluator} {F : Primitives E} {U : Under T N F}
  {P : Public} {d : Keygen.Whole.Drawn} {b : Halves} {o : Padded}

/-! ## The host below -/
theorem low_left (x) (l : Low U) : low U (.inl x) l = (U.answer x l.2).map fun r => (r.1, l.1, r.2) := by
  simp only [low, under, Common.keeps, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem low_right (z) (l : Low U) : low U (.inr z) l = (ro Stream.dist z l.1).map fun r => (r.1, r.2, l.2) := by
  rcases e : l.1 z with _ | v
  · rw [ro_none _ e]; simp only [low, under, Common.keeps, e, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
  · rw [ro_some _ e]; simp only [low, under, Common.keeps, e, lawWith_pure, PMF.pure_map]
theorem law_pass (x) (l : Low U) : lawWith (low U) (pass T N F x) l = (U.answer (.inl (.inl x)) l.2).map fun r => (r.1, l.1, r.2) :=
  (lawWith_call ..).trans (low_left ..)
variable (P) in
/-- The answers that are fixed below: those that the host recalls, the drawn streams, and the private streams so far. -/
def known (l : Low U) : Keygen.Whole.Answers
  | .inl z => U.seen l.2 z
  | .inr (.projection ω) => if ω = P.coin 1 then some P.bits else l.1 (.projection ω)
  | .inr (.claims ω) => if ω = P.coin 2 then some P.weights else l.1 (.claims ω)
  | .inr (.forms ω) => if ω = P.coin 3 then some P.factors else l.1 (.forms ω)
/-- A call of the code on views. -/
def lift : (z : Oracle ⊕ Stream) → Below T N F (Two Oracle.Ans Stream.Ans z)
  | .inl z => relay T N F P (.inl (.inl z)) | .inr z => relay T N F P (.inr z)
theorem via_views {α : Type} (p : Keygen.Whole.Code α) : (onViews p).via (relay T N F P) = p.via (lift (P := P)) := by
  rw [onViews, via_via]
  exact congrArg p.via (funext fun z => by cases z <;> exact via_call ..)
theorem lift_some {z a} {l : Low U} (e : known P l z = some a) : lawWith (low U) (lift (P := P) z) l = .pure (a, l) := by
  rcases z with z | (ω | ω | ω)
  · exact (law_pass ..).trans ((congrArg _ (U.recalls _ _ _ e)).trans (PMF.pure_map ..))
  all_goals
    simp only [known] at e
    simp only [lift, relay]
    split_ifs at e ⊢
    · cases e; rfl
    · rw [lawWith_call, low_right, ro_some _ e, PMF.pure_map]
/-- Calls that read streams or expand seeds. -/
def Mild : Oracle ⊕ Stream → Prop | .inl z => Expands z | .inr _ => True
theorem lift_mem {z} (m : Mild z) {l : Low U} {r} (hr : r ∈ (lawWith (low U) (lift (P := P) z) l).support) :
    known P r.2 z = some r.1 ∧ Keygen.Whole.Order.Grows (known P l) (known P r.2) ∧ U.fallen r.2.2 = U.fallen l.2 := by
  have stream {z : Stream} {r} (hr : r ∈ (lawWith (low U) (call (Sum.inr z)) l).support) :
      r.2.1 z = some r.1 ∧ Keygen.Whole.Order.Grows (known P l) (known P r.2) ∧ U.fallen r.2.2 = U.fallen l.2 := by
    rw [lawWith_call, low_right] at hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨g, e⟩ := Keygen.Whole.Order.ro_keeps Stream.dist hy
    refine ⟨e, ?_, rfl⟩
    rintro (z' | (ω | ω | ω)) a e'
    · exact e'
    all_goals
      simp only [known] at e' ⊢
      split_ifs at e' ⊢
      exacts [e', g _ _ e']
  rcases z with z | (ω | ω | ω)
  · rw [lift, relay, law_pass] at hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨e, g⟩ := U.learns z _ m y hy
    refine ⟨e, ?_, U.keeps _ _ (fun _ e => by cases e) y hy⟩
    rintro (z' | (ω | ω | ω)) a e'
    exacts [g _ _ e', e', e', e']
  all_goals
    simp only [lift, relay] at hr
    simp only [known]
    split_ifs at hr ⊢
    · rw [mem_lawWith_pure.1 hr]; exact ⟨rfl, fun _ _ => id, rfl⟩
    · exact stream hr
/-- Code that draws nothing and makes mild calls alone. -/
def Gentle {α : Type} : Keygen.Whole.Code α → Prop | .ret _ => True | .draw .. => False | .ask z k => Mild z ∧ ∀ u, Gentle (k u)
theorem take_gentle {v : View} {ι : ℕ} {x : Reply} {p : Keygen.Whole.Code View} (e : v.take ι x = some p) : Gentle p := by
  unfold View.take at e
  split at e <;> cases e <;> first | trivial | exact ⟨trivial, fun _ => trivial⟩ |
    exact ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩⟩
theorem reads_of_mem {α : Type} {p : Keygen.Whole.Code α} (hp : Gentle p) {l : Low U} {r}
    (hr : r ∈ (lawWith (low U) (p.via (lift (P := P))) l).support) :
    Reads (known P r.2) p r.1 ∧ Keygen.Whole.Order.Grows (known P l) (known P r.2) ∧ U.fallen r.2.2 = U.fallen l.2 := by
  induction p generalizing l with
  | ret a => rw [show r = (a, l) from mem_lawWith_pure.1 hr]; exact ⟨rfl, fun _ _ => id, rfl⟩
  | draw q k ih => exact hp.elim
  | ask z k ih =>
    obtain ⟨y, hy, hb⟩ := mem_lawWith_seq.1 (show r ∈ (lawWith (low U) (lift (P := P) z >>= fun u => (k u).via lift) l).support from hr)
    obtain ⟨e, g, f⟩ := lift_mem hp.1 hy
    obtain ⟨e', g', f'⟩ := ih y.1 (hp.2 _) hb
    exact ⟨⟨y.1, g' _ _ e, e'⟩, fun z a u => g' z a (g z a u), f'.trans f⟩
theorem law_of_reads {α : Type} {p : Keygen.Whole.Code α} {l : Low U} {a : α} (e : Reads (known P l) p a) :
    lawWith (low U) (p.via (lift (P := P))) l = .pure (a, l) := by
  induction p with
  | ret b => rw [show b = a from e]; rfl
  | draw q k ih => exact e.elim
  | ask z k ih =>
    obtain ⟨u, e, hu⟩ := e
    refine (lawWith_seq _ (lift (P := P) z) (fun u => (k u).via lift) l).trans ?_
    rw [lift_some e, PMF.pure_bind]; exact ih u hu
theorem takes_of_mem {v : View} {ι : ℕ} {x : Reply} {p} (e : v.take ι x = some p) {l : Low U} {r}
    (hr : r ∈ (lawWith (low U) (p.via (lift (P := P))) l).support) : Takes (known P r.2) v ι x r.1 ∧ U.fallen r.2.2 = U.fallen l.2 :=
  let ⟨a, _, f⟩ := reads_of_mem (take_gentle e) hr; ⟨takes_of_reads e a, f⟩

/-! ## The calls of the layer under the code of h -/
variable (h P d b o) in
abbrev one := alone T N h F P d.made b d.whole o (totalOf d)
section
variable (n : Bool) (z : Solo) (C : Finset Party)
theorem serve_list (i) : (ask T N F (.list i)).serve (one h P d b o) (n, z, C) = pure (z.list i, n, z, C) := serve_call ..
theorem serve_point (i) : (ask T N F (.point i)).serve (one h P d b o) (n, z, C) =
    pure (if i ∈ C then some (z.point i) else none, n, z, C) := serve_call ..
theorem serve_reply (x) : (ask T N F (.reply x)).serve (one h P d b o) (n, z, C) =
    (fun y => (y.1.map (shifted o y.2.round), n, y.2, C)) <$> (z.step T N h C x).via (relay T N F P) := serve_call ..
theorem serve_change (e : Rest) : (ask T N F (.change e)).serve (one h P d b o) (n, z, C) = if z.Ready N h then
    (fun _ => ((), n, { z with changed := true }, C)) <$> call (Sum.inl (Sum.inl (Sum.inr (settle d.made b z.view (totalOf d z.view)
      (fun j => coefficientElement (z.point j).1 + e.shares j) e.keys (some e.handle))))) else pure ((), n, z, C) := serve_call ..
theorem serve_fall (i) : (ask T N F (.move (.corrupt i))).serve (one h P d b o) (n, z, C) = if i = h then pure (none, n, z, C) else
    (·.elim (none, n, z, C) fun u => (some (if z.changed then u else blank T N i), n, z, insert i C)) <$> pass T N F (.corrupt i) :=
  serve_call ..
end
theorem serve_solo {α : Type} (p : Code α) (u : Lone) :
    (p.via (toSolo T N F)).serve (one h P d b o) u = (·, u) <$> p.via (relay T N F P) := by
  rw [serve_via]
  refine Eq.trans (congrArg (Prog.serve · p u) (funext₂ fun z u => ?_)) (serve_still (relay T N F P) p u)
  obtain ⟨n, s, C⟩ := u
  rcases z with z | z <;> exact serve_call ..
theorem played_reply (i x O pad) (k : Desk D) (u : Lone) :
    (playing T N h F loads D (.reply i x O pad) k).serve (one h P d b o) u = if i ∉ honest N k.fallen then pure ((none, k), u) else
      (fetch T N h F k.run i).serve (one h P d b o) u >>= fun w =>
        (w.1.step T N k.fallen loads i (if i = h then undealt x else x) O pad).via (relay T N F P) >>= fun y =>
          (fun r => ((r.1.1, { k with run := r.1.2 }), r.2)) <$> (finish T N h F w.1 i x O y).serve (one h P d b o) w.2 := by
  rw [playing, serve_ite]
  refine ite_congr rfl (fun _ => rfl) fun _ => ?_
  simp only [stepping, serve_map, serve_seq, serve_solo, _root_.map_bind, bind_map_left]
theorem fetch_eq {s : Run} {y K a} (cover : Cover h s y a) {z : Solo} (sync : Sync h s z) (i : Party) (n C) :
    ∃ y', (fetch T N h F (masked h s y K a) i).serve (one h P d b o) (n, z, C) = pure (masked h s y' K a, n, z, C) ∧
      Cover h s y' a ∧ (s.round i = 28 → ∀ v, s.sent h 28 = some v → v.list (y' i) = v.list (s.given h i)) := by
  unfold fetch
  by_cases r : s.round i = 28
  swap
  · exact ⟨y, by rw [if_pos (by exact r)]; rfl, cover, fun e => absurd e r⟩
  rw [if_neg (by exact not_not.2 r), serve_map, serve_list, Solo.list, sync.sent 28 (by omega), sync.given]
  rcases e : s.sent h 28 with _ | v
  · exact ⟨y, rfl, cover, fun _ _ => nofun⟩
  refine ⟨update y i (listed (v.list (s.given h i))), ?_, ⟨fun j => ?_, fun n => by simp [e] at n, fun j hj => ?_, cover.vow, cover.vowed⟩,
    fun _ u hu => ?_⟩
  · simp only [map_pure, Option.map_some, Option.elim_some, masked, update_self, update_idem]
  · rw [update_apply]; split_ifs; exacts [rfl, cover.share j]
  · rw [update_of_ne (by rintro rfl; omega)]; exact cover.lists j hj
  · cases hu; rw [update_self, list_listed]
end Graupel.Adaptive.Keygen.Back.Gather
