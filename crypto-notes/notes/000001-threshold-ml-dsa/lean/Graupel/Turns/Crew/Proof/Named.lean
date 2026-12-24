import Common.Hops.Proof.TableName
import Graupel.Turns.Crew.Proof.NamedStep
/-! # Graupel by turns: openers may be read by party, batch and attempt -/
noncomputable section
namespace Graupel.Turns.Crew
open Classical Function Common Common.Threshold Common.Hop
open Graupel.Proof.Text (via_twice leaves_via leaves_then)
variable {α β : Type} {E : Evaluator} (F : Primitives E) (Z : Sizes) (C : Finset Party)

/-! ## The cells that a run reads -/
def Unnamed : Cells → Prop | .inl (.inr (_, .coins _ _ .wOpener _)) | .inr (.inr _) => False | _ => True
def openerCell (i : Party) (string : Seed) (rid : Digest) (a : Attempt) : Cells :=
  .inl (.inr ((min i i, max i i), .coins i string .wOpener ⟨rid, a, 0⟩))
theorem plain_oracles (z : Oracle) : Only Unnamed (oracles z) := by rcases z with z | q <;> exact only_call trivial
theorem plain_old (p : Secrets) {x : Call E} (h : NoOpener x) : Only Unnamed (answers F C false p (.inl x)) := by
  rcases x with z | x | ⟨j, x⟩
  · exact only_call trivial
  · trivial
  refine Only.ite trivial ?_
  rcases x with _ | _ | ⟨_, _, u, _⟩
  · exact only_call trivial
  · exact only_call trivial
  · cases u <;> first | exact only_call trivial | exact h.elim
theorem plain_new (p : Secrets) (x : Extra) : Only Unnamed (answers F C false p (.inr x)) := by
  rcases x with q | ⟨j, x⟩
  exacts [only_call trivial, Only.ite trivial (only_call trivial)]
/-- The calls of the two new steps. -/
def Fine : Call E ⊕ Extra → Prop | .inl x => NoOpener x | .inr _ => True
theorem plain_fine (p : Secrets) {c : Code E α} (h : Only Fine c) : Only Unnamed (c.via (answers F C false p)) :=
  h.via fun | .inl _, u => plain_old F C p u | .inr x, _ => plain_new F C p x
theorem fine_old {c : Graupel.Code E α} (h : Only NoOpener c) : Only Fine (old c) := h.via fun _ u => only_call u
theorem fine_among {D} {f : Party → Code E Key} (h : ∀ j, Only Fine (f j)) : Only Fine (among D f) :=
  only_each fun _ => Only.ite (h _).map trivial
/-- What a step adds to the list of cells. -/
def AddsName (s : State E) (l : List Cells) (s' : State E) (l' : List Cells) : Prop := ∃ string rid, ∀ c ∈ l', c ∈ l ∨ Unnamed c ∨
  (∃ a, c = openerCell s.secrets.id string rid a) ∧ s.batch rid = none ∧ s'.batch rid ≠ none
theorem Only.adds {s : State E} {p : Here β} (h : Only Unnamed p) (f : β → State E) (l) : Logs (fun y l' => AddsName s l (f y) l') p l :=
  (h.logs l).mono fun _ _ u => ⟨0, 0, fun c m => (u c m).imp_right .inl⟩
theorem adds_old (s : State E) {p : Graupel.Code E (Graupel.Output × State E)} (h : Until NoOpener (Rest s) p) : ∀ l,
    Logs (fun y l' => AddsName s l y.2 l') (p.via fun x => answers F C false s.secrets (.inl x)) l := by
  induction h with
  | here h =>
    intro l
    rcases h with h | ⟨string, rid, new, h, kept⟩
    · exact (h.via fun _ => plain_old F C _).adds (·.2) l
    have := h.via (P₁ := fun c => Unnamed c ∨ ∃ a, c = openerCell s.secrets.id string rid a)
      (f := fun x => answers F C false s.secrets (.inl x)) fun x u => u.elim (fun u => (plain_old F C _ u).mono fun _ => .inl) <| by
        rintro ⟨a, rfl⟩
        exact Only.ite trivial (only_call (.inr ⟨a, rfl⟩))
    exact ((this.logs l).leaves (leaves_via kept _)).mono fun y l' u =>
      ⟨string, rid, fun c m => (u.1 c m).imp_right (·.imp_right (⟨·, new, u.2⟩))⟩
  | draw _ ih => exact fun l b => ih b l
  | ask u _ ih =>
    exact fun l => Logs.bind ((plain_old F C _ u).logs l) fun y l' v => (ih y l').mono fun _ _ ⟨string, rid, w⟩ =>
      ⟨string, rid, fun c m => (w c m).elim (fun m' => (v c m').imp_right .inl) .inr⟩
theorem adds_step (s : State E) (r x l) : Logs (fun y l' => AddsName s l y.2 l' ∧ Stays s y.2 ∧ y.2.secrets = s.secrets)
    ((step Z s r x).via (answers F C false s.secrets)) l := by
  have new {c : Code E (Output × State E)} (h : Only Fine c) (h' : Leaves (fun y => Stays s y.2 ∧ y.2.secrets = s.secrets) c) :=
    ((plain_fine F C s.secrets h).adds (s := s) (·.2) l).leaves (leaves_via h' _)
  have μ (pk m) : Only Fine (old (digest (shake (E := E)) pk m)) := fine_old (only_digest (fun _ => only_call trivial) ..)
  rcases x with ⟨S, rid, I, msg⟩ | ⟨S, rid, D, msg⟩ | x
  · unfold step
    dsimp only
    split
    swap; · exact new trivial ⟨stays_self _, rfl⟩
    split_ifs
    swap; · exact new trivial ⟨stays_self _, rfl⟩
    refine new ((μ ..).bind fun _ => (fine_old (only_call (x := Call.hash _) trivial)).bind fun _ => Only.bind ?_ fun _ =>
      (fine_among fun _ => only_call trivial).bind fun _ => Only.bind (only_each fun a => ?_) fun _ => trivial) ?_
    · exact (fine_among fun _ => only_call trivial).bind fun _ => (fine_among fun _ => only_call trivial).map
    · generalize (if a ∈ I then _ else none : Option (Kept E)) = k
      cases k; exacts [trivial, Only.map (only_call trivial)]
    · iterate 5 refine leaves_bind (leaves_true _) fun _ _ => ?_
      exact ⟨stays_store s r _ _ _, rfl⟩
  · unfold step
    dsimp only
    split_ifs
    swap; · exact new trivial ⟨stays_self _, rfl⟩
    exact new ((μ ..).bind fun _ => (fine_among fun _ => only_call trivial).map)
      (leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => ⟨stays_self _, rfl⟩)
  · refine (congrArg (Logs _ · l) ((Hop.via_map ..).trans (congrArg _ (via_twice ..)))).mpr ?_
    simp only [via_call]
    exact ((((adds_old F C s (until_step s r x) l).leaves (leaves_via (stays_step s r x) _)).leaves
      (leaves_via (old_secrets s r x) _))).map fun _ _ u => ⟨u.1.1, u.1.2, u.2⟩
/-- Each party reads the openers of a batch under one string, and it has stored that batch. -/
def Reads (s : Party → State E) (l : List Cells) : Prop := (∀ i, (s i).secrets.id = i) ∧ ∃ string : Party → Digest → Seed,
  ∀ c ∈ l, Unnamed c ∨ ∃ i rid a, c = openerCell i (string i rid) rid a ∧ (s i).batch rid ≠ none
theorem Reads.plain {s : Party → State E} {l} (h : Reads s l) {p : Here β} (u : Only Unnamed p) : Logs (fun _ l' => Reads s l') p l :=
  (u.logs l).mono fun _ _ v => ⟨h.1, h.2.imp fun _ w c m => (v c m).elim (w c) .inl⟩
theorem Reads.step {s : Party → State E} {l l' i s'} (h : Reads s l) (a : AddsName (s i) l s' l') (b : Stays (s i) s')
    (c : s'.secrets = (s i).secrets) : Reads (update s i s') l' := by
  obtain ⟨id, str, old⟩ := h
  obtain ⟨string, rid, a⟩ := a
  have keep {j d} (u : (s j).batch d ≠ none) : (update s i s' j).batch d ≠ none := by
    by_cases e : j = i
    · subst e; rw [update_self]; exact b d u
    · rwa [update_of_ne e]
  refine ⟨fun j => ?_, fun j d => if j = i ∧ d = rid ∧ (s i).batch rid = none then string else str j d, fun x m => ?_⟩
  · by_cases e : j = i
    · subst e; rw [update_self, c, id]
    · rw [update_of_ne e, id]
  rcases a x m with m | m | ⟨⟨k, rfl⟩, new, kept⟩
  · refine (old x m).imp_right fun ⟨j, d, k, e, u⟩ => ⟨j, d, k, ?_, keep u⟩
    beta_reduce
    rw [if_neg, e]
    rintro ⟨rfl, rfl, n⟩; exact u n
  · exact .inl m
  · exact .inr ⟨i, rid, k, by beta_reduce; rw [if_pos ⟨rfl, rfl, new⟩, id], by rwa [update_self]⟩
variable (aim : Aim F Z α)
/-- The run of the real steps on random functions. -/
def played (named : Bool) (A : Given E → Prog (Move (scheme F Z)) (Moves F Z) α) : Here Bool :=
  play ((fun y => (y.1, y.2, ())) <$> opening F Z C oraCell) (hosting F Z (fun z _ u => (·, u) <$> oracles z)
    fun r x s _ u => (·, u) <$> (step Z s r x).via (answers F C named s.secrets)) (fun a g => verdict F Z aim a g.1.log) A
theorem reads_whole (A) : Logs (fun _ l => ∃ s : Party → State E, Reads s l) (played F Z C aim false A) [] := by
  have ora {γ : Type} (p : Prog Graupel.Oracle Graupel.Oracle.Ans γ) : Only Unnamed (p.via oraCell) :=
    (only_true p).via fun _ _ => only_call trivial
  refine Logs.bind (P := fun y l => Reads y.2.1.state l) ?_ fun y l u => Logs.bind (logs_serve
    (I := fun (g : Conf F Z × Unit) l => Reads g.1.state l) ?_ _ _ _ u) fun z l v => ?_
  · refine ((Only.logs (P := Unnamed) (ora _).map []).leaves (leaves_opening F Z C oraCell)).map fun y l u => ?_
    obtain ⟨_, _, e⟩ := u.2.1.2
    exact ⟨fun i => by rw [show y.2.state = _ from e], 0, fun c m => .inl ((u.1 c m).resolve_left nofun)⟩
  · rintro (z | ⟨i, r, x⟩ | i | ⟨_, x⟩) ⟨g, _⟩ l u
    · exact Logs.map (P := fun _ l' => Reads g.state l') (Logs.map (u.plain (plain_oracles z)) fun _ _ => id) fun _ _ => id
    · rw [hosting_step]
      split_ifs
      swap; · exact u
      cases input Z (g.state i : State E).secrets x with
      | none => exact (congrArg (Reads · l) (update_eq_self ..)).mpr u
      | some y =>
        exact Logs.map (P := fun y l' => Reads (update g.state i y.1.2) l')
          (Logs.map (adds_step F Z C (g.state i) r y l) fun _ _ v => u.step v.1 v.2.1 v.2.2) fun _ _ => id
    · exact u
    · exact x.elim
  · exact Logs.map (v.plain ((only_true _).via (f := fun y => oraCell (.H y)) fun _ _ => only_call trivial)) fun _ _ w => ⟨_, w⟩

/-! ## The two ways to read -/
abbrev Spot := Option ((Party × Party) × Seed × Digest)
abbrev Tagged := Cells × Unit × Spot
def tag : Cells → Tagged
  | .inl (.inr (k, .coins i s .wOpener x)) => (.inr (.inr (i, x.view, x.attempt)), (), some (k, s, x.ciphertexts))
  | c => (c, (), none)
theorem tag_cases (c : Cells) : tag c = (c, (), none) ∨ ∃ k i s x, c = .inl (.inr (k, .coins i s .wOpener x)) := by
  unfold tag; split
  exacts [.inr ⟨_, _, _, _, rfl⟩, .inl rfl]
theorem tag_plain {c : Cells} (h : Unnamed c) : tag c = (c, (), none) :=
  (tag_cases c).resolve_right fun ⟨_, _, _, _, e⟩ => by subst e; exact h
theorem same_kind (c : Cells) : (⟨(tag c).1.Ans, (tag c).1.dist⟩ : Σ Y, PMF Y) = ⟨c.Ans, c.dist⟩ := by
  rcases tag_cases c with e | ⟨_, _, _, _, rfl⟩
  exacts [by rw [e], rfl]
def back (c : Cells) : (tag c).1.Ans → c.Ans := cast (congrArg (·.1) (same_kind c))
theorem map_back (c : Cells) : ((tag c).1.dist).map (back c) = c.dist := by
  have all {a b : Σ Y : Type, PMF Y} (e : a = b) : a.2.map (cast (congrArg (·.1) e)) = b.2 := by subst e; exact PMF.map_id _
  exact all (same_kind c)
def lift (c : Cells) : Prog Tagged (fun c => c.1.Ans) c.Ans := back c <$> call (tag c)
abbrev Spots := Cells × (Unit ⊕ Spot)
def spot (b : Bool) (c : Tagged) : Spots := (c.1, if b then .inl c.2.1 else .inr c.2.2)
def direct (b : Bool) (c : Cells) : Prog Spots (fun z => z.1.Ans) c.Ans := back c <$> call (spot b (tag c))
theorem matched_names {s : Party → State E} {l} (h : Reads s l) : Rename.Matched (l.map tag) := by
  obtain ⟨-, str, h⟩ := h
  simp only [Rename.Matched, List.forall_mem_map, true_iff]
  intro a ha b hb e
  rcases h a ha with u | ⟨i, rid, k, rfl, -⟩ <;> rcases h b hb with v | ⟨j, d, k', rfl, -⟩
  · rw [tag_plain u, tag_plain v]
  · rw [tag_plain u] at e; obtain rfl : a = _ := e; exact u.elim
  · rw [tag_plain v] at e; obtain rfl : _ = b := e; exact v.elim
  · obtain ⟨rfl, rfl, rfl⟩ : i = j ∧ rid = d ∧ k = k' := by simpa [tag, openerCell] using e
    rfl
theorem rest_eq (b : Bool) (p : Here Bool) (l) (h : Logs (fun _ l => Rename.Matched (l.map tag)) p l) :
    Moment.rest (Moment.reading b) Rename.Matched (p.via lift) (l.map tag) = p.via (direct b) := by
  induction p generalizing l with
  | ret a => exact congrArg Prog.ret (by rw [decide_eq_true (show Rename.Matched (l.map tag) from h), Bool.and_true])
  | draw q k ih => exact congrArg _ (funext fun y => ih y l (h y))
  | ask c k ih => exact congrArg (Prog.ask (spot b (tag c))) (funext fun y => ih (back c y) (c :: l) (h _))
theorem place_injective : Injective fun c => spot false (tag c) := fun a b e => by
  beta_reduce at e
  rcases tag_cases a with u | ⟨_, _, _, ⟨_, _, _⟩, rfl⟩ <;> rcases tag_cases b with v | ⟨_, _, _, ⟨_, _, _⟩, rfl⟩
  · simpa [spot, u, v] using e
  · rw [u] at e; simp [spot, tag] at e
  · rw [v] at e; simp [spot, tag] at e
  · simp only [spot, tag, Prod.mk.injEq, Sum.inr.injEq, Bool.false_eq_true, if_false, Option.some.injEq] at e
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ := e
    rfl
/-- Reads an opener by its name. -/
def byName (c : Cells) : Here c.Ans := back c <$> call (R := Cells.Ans) (tag c).1
theorem byName_plain {c : Cells} (h : Unnamed c) : byName c = call c := by
  rcases c with (z | ⟨_, _ | _ | ⟨_, _, u, _⟩⟩) | _ | _ <;> first | rfl | exact h.elim | (cases u <;> first | rfl | exact h.elim)
theorem via_plain {p : Here β} (h : Only Unnamed p) : p.via byName = p := (h.via_eq fun _ => byName_plain).trans (via_self p)
theorem answers_byName (p : Secrets) (x) : (answers F C false p x).via byName = answers F C true p x := by
  rcases x with (z | x | ⟨j, x⟩) | q | ⟨j, x⟩
  · rfl
  · rfl
  · refine (via_ite ..).trans (ite_congr rfl (fun _ => rfl) fun _ => ?_)
    rcases x with _ | _ | ⟨_, _, u, _⟩
    exacts [rfl, rfl, by cases u <;> rfl]
  · rfl
  · exact via_ite ..
theorem whole_byName (A) : (played F Z C aim false A).via byName = played F Z C aim true A := by
  unfold played
  rw [via_play]
  refine congrFun (congr (congr (congrArg play ?_) ?_) ?_) A
  · exact (Hop.via_map ..).trans (congrArg _ (opening_via ..))
  · funext x g
    refine (hosting_via ..).trans ?_
    congr 1
    · funext z _ u; exact (Hop.via_map ..).trans (congrArg _ (via_plain (plain_oracles z)))
    · funext r x s _ u
      exact (Hop.via_map ..).trans (congrArg _ ((via_twice ..).trans (congrArg (Prog.via · _) (funext (answers_byName F C _)))))
  · funext a g
    exact (Hop.via_map ..).trans (congrArg _ (via_twice ..))
theorem named : Named := fun _ F Z C _ aim A => by
  have logs := (reads_whole F Z C aim A).mono fun _ _ ⟨_, u⟩ => matched_names u
  have swap := Moment.rename_eq Cells.dist ((played F Z C aim false A).via lift) [] (fun _ => none) (fun _ => none)
    ⟨by simp, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  rw [show [] = List.map tag [] from rfl, rest_eq false _ _ logs, rest_eq true _ _ logs] at swap
  have one := Moment.tables.1 _ Spots _ _ (fun z => z.1.Ans) Cells.dist (fun z => z.1.dist) _ back (played F Z C aim false A)
    place_injective map_back
  have two := Moment.tables.1 _ Spots _ _ (fun z => z.1.Ans) Cells.dist (fun z => z.1.dist) (fun c => (c, .inl ())) (fun _ => id)
    (played F Z C aim true A) (fun _ _ e => congrArg Prod.fst e) fun _ => PMF.map_id _
  have e : (played F Z C aim false A).via (direct true) = (played F Z C aim true A).via fun c => id <$> call (c, .inl ()) := by
    refine Eq.trans ?_ (congrArg (Prog.via _) (whole_byName F Z C aim A))
    refine Eq.trans ?_ (via_twice byName (fun c => id <$> call (R := fun z : Spots => z.1.Ans) (c, .inl ())) _).symm
    exact congrArg (Prog.via · (played F Z C aim false A)) (funext fun c => rfl)
  refine (chance_on ..).trans_le (le_of_eq (Eq.trans ?_ (chance_on ..).symm))
  exact congrArg ENNReal.toReal ((congrArg (· true) one).symm.trans (swap.trans ((congrArg (lazy _ · _ true) e).trans
    (congrArg (· true) two))))
end Graupel.Turns.Crew
