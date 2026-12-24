import RobustTables.Proof.Batches.Leaves.SplitMoves
import RobustTables.Proof.Batches.Leaves.SplitLists

/-! # Leaves set late: each move of the game is the move of the caller against its host -/
noncomputable section
namespace RobustTables.Batch.Leaves
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinCores.Wire.Locks (Reads)
open RobustTools (Extra)
open Firm
open scoped ENNReal

variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {Q α β γ : Type} {A : Q → Type}
  {H : (c : Q) → World E → PMF (A c × World E)} {late : Bool} {X : Rules F C C'} {W : Ports E Q A} {e : Stock p} {w : World E}

theorem link_ite {P P' : Prop} {_ : Decidable P} {_ : Decidable P'} {a b : Code Y Q A (α × Home Y)} {a' b' : Ops Y (α × Home Y × World E)} (i : P ↔ P')
    (h : P' → Link H late a a' w e) (h' : ¬ P' → Link H late b b' w e) : Link H late (if P then a else b) (if P' then a' else b') w e := by
  by_cases c : P'
  · rw [if_pos c, if_pos (i.2 c)]; exact h c
  · rw [if_neg c, if_neg (mt i.1 c)]; exact h' c
theorem Alike.link {c : Code Y Q A (α × Home Y)} {c' : Ops Y (α × Home Y)} (h : Alike H late c c' e) :
    Link H late c ((fun r => (r.1, r.2, w)) <$> c') w e := .of_eq (by rw [h w, serve_map, Functor.map_map])
theorem link_ask (R : Reaches X Y H late W) (c : E.Call) {f : Extra.Call.Ans E c → Code Y Q A (α × Home Y)}
    {f' : Extra.Call.Ans E c × World E → Ops Y (α × Home Y × World E)} (k : ∀ r, Link H late (f r.1) (f' r) r.2 e) :
    Link H late (lift (W.ask c) >>= f) (sample (engine E X.profile c w) >>= f') w e := by
  unfold Link
  rw [serve_seq]
  refine ((R.ask c _).left _).trans ?_
  rw [bind_map_left]
  exact .right _ k
/-- The code of the game on plain ports, with the batches as draws. -/
abbrev fed (X : Rules F C C') (c : Code Y E.Call (Extra.Call.Ans E) (α × Home Y)) (w : World E) : Ops Y (α × Home Y × World E) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> c.serve (feed X) w
theorem fed_ask (R : Reaches X Y H late W) (c : E.Call) {f f' : Extra.Call.Ans E c → α × Home Y} (k : ∀ g, f g = ((f' g).1, join (f' g).2 e)) :
    Link H late (f <$> lift (W.ask c)) (fed X (f' <$> lift (call c)) w) w e := by
  rw [← bind_pure_comp]
  exact link_ask R c (f' := fun r => pure ((f' r.1).1, (f' r.1).2, r.2)) fun r => by rw [k]; exact .refl _
theorem fed_pure {a a' : α × Home Y} (k : a = (a'.1, join a'.2 e)) : Link H late (pure a) (fed X (pure a') w) w e := by rw [k]; exact .refl _
theorem fed_ite {P P' : Prop} {_ : Decidable P} {_ : Decidable P'} {a b : Code Y Q A (α × Home Y)} {a' b' : Code Y E.Call (Extra.Call.Ans E) (α × Home Y)}
    (i : P ↔ P') (h : Link H late a (fed X a' w) w e) (h' : Link H late b (fed X b' w) w e) :
    Link H late (if P then a else b) (fed X (if P' then a' else b') w) w e := by
  by_cases c : P'
  · rw [if_pos c, if_pos (i.2 c)]; exact h
  · rw [if_neg c, if_neg (mt i.1 c)]; exact h'

theorem forms_join (s : Home Y) (e : Stock p) (j) (rows : List (Name × Salt × Sent)) :
    (join s e).forms j rows = join s { e with formed := fold (j, ·) rows e.formed } := by
  simp only [Home.forms, join, curry_fold]
theorem leaves_nodup (n : Y.Ok) (o : Request F) (rid j) : (o.leaves Y rid j).Nodup :=
  (((List.nodup_finRange _).filter _).map fun _ _ h => (n.names _ _ _ _ _ _ h).2.2).filter _
variable (key : Key)
/-- The lock. -/
theorem link_rooted (ok : Y.Ok) (R : Reaches X Y H late W) (s : Home Y) (j n rid o) (f : Dig → α) :
    Link H late ((fun r => (f r.1, r.2)) <$> rooted late W key (join s e) j n rid o) ((fun u => (f u.1, u.2, w)) <$> locking key s w j n rid o) w e := by
  have root (b l) : Clear (Y := Y) (early (.root b j l)) := clear_early (by trivial)
  unfold Link rooted locking
  cases late with
  | true =>
    refine .of_eq ?_
    simp only [if_true, serve_map, serve_seq, serve_pure, absorb_draws, absorb_party H (root _ _), keeper_party, keeper_draws, bind_map_left,
      _root_.map_bind, map_pure, Functor.map_map]
    rw [keeper_idle fun a e => keeper_op .., pure_bind]
    simp only [bind_map_left, join, curry_fold]
    rfl
  | false =>
    simp only [Bool.false_eq_true, if_false, serve_map, serve_seq, serve_pure, _root_.map_bind, map_pure, Functor.map_map]
    refine ((R.peek rfl j n _).left _).trans ?_
    rw [pure_bind, absorb_party H (clear_forming ..), keeper_forms (key := key) fun a e => keeper_op .., bind_map_left, bind_map_left]
    refine same_after (leaves_forming ..) fun rows h => .of_eq ?_
    have : (o.leaves Y rid j).map (fun a => ((j, a), fold (j, ·) rows e.formed (j, a))) = rows.map fun x => ((j, x.1), x.2) := by
      rw [← h, List.map_map]
      exact List.map_congr_left fun x m => congrArg ((j, x.1), ·)
        (fold_mem (k := (j, ·)) (fun _ _ e => congrArg Prod.snd e) (h ▸ leaves_nodup ok o rid j) m _)
    simp only [absorb_leaves, keeper_looks, this, absorb_party H (root _ _), keeper_party, bind_map_left, forms_join]
    rfl

theorem turns : Turns := by
  intro p F Y C C' E X N Q A H late W key υ ok R x s w e
  cases x with
  | hash z => exact fed_ask R _ fun _ => rfl
  | key named =>
    refine fed_pure ?_
    by_cases c : s.held.desk.book.keyed
    · exact (if_pos c).trans (by rw [if_pos c]; rfl)
    · exact (if_neg c).trans (by rw [if_neg c]; rfl)
  | fix k marks beside => exact fed_ite Iff.rfl (fed_pure rfl) (fed_ask R _ fun _ => rfl)
  | read rid S => exact fed_pure rfl
  | draw j =>
    refine fed_ite Iff.rfl (fed_pure rfl) (fed_ask R _ fun g => ?_)
    cases g with
    | salt a => cases a <;> rfl
    | _ => rfl
  | start j t =>
    refine fed_ite Iff.rfl (fed_ask R _ fun g => ?_) (fed_pure rfl)
    cases g <;> cases X.request t <;> rfl
  | post j n z =>
    refine link_ask R _ fun r => ?_
    obtain ⟨g, w'⟩ := r
    rw [show (join s e).runs j n = s.runs j n from rfl]
    cases g <;> rcases s.runs j n with _ | ⟨rid, o⟩ <;> try exact .refl _
    rename_i y
    exact link_ite Iff.rfl (fun _ => link_rooted key ok R s j n rid o fun d => ((.locked y : E.Answer), some d)) fun _ => .refl _
  | collect j n =>
    show Link H late ((s.runs j n).elim _ _) ((s.runs j n).elim _ _) w e
    rcases s.runs j n with _ | ⟨rid, o⟩
    · exact .refl _
    refine link_ite Iff.rfl (fun _ => link_ask R _ fun r => ?_) fun _ => .refl _
    obtain ⟨g, w'⟩ := r
    cases g <;> try exact .refl _
    rename_i out
    cases out with
    | none => exact .refl _
    | some out =>
      refine .of_eq ?_
      cases late with
      | true =>
        simp only [if_true, serve_map, serve_seq, serve_pure, absorb_party H (clear_forming ..), bind_map_left, _root_.map_bind, map_pure, forms_join]
        rw [keeper_forms (key := key) fun a e => keeper_op .., bind_map_left]
        rfl
      | false =>
        simp only [Bool.false_eq_true, if_false, serve_seq, serve_pure, pure_bind]
        rw [keeper_idle fun a e => keeper_op ..]
        rfl
  | cover a =>
    refine fed_ite Iff.rfl ?_ (fed_pure rfl)
    exact ((twin_covered key s e a).alike_map (f' := fun r => (some r.2, s)) fun _ => rfl).link
  | move x => exact link_ite Iff.rfl (fun _ => (alike_moving N key x s e).link) fun _ => .refl _

end RobustTables.Batch.Leaves
