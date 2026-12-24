import MoulinHelped.Sealed.OnBytes.ChosenMoves.Tables.Flip
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Tables.Unique
import MoulinHelped.Sealed.OnBytes.Tables.Swaps
/-! # How each side reads the tables -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type}
open MoulinHelped.Byte
variable {T : Site} {w : Pinned G} {top top' : Made → Bytes} {μ : Low → Mask} {g : Slots G} {x : Pt G} {f : Fun} {o : (z : Ora) → z.Ans}
variable (g) in
/-- No stream of a run key or of a pad is spent. -/
def Full : Prop := (∀ rk (n : Labels G) u h f, streamIn rk n u h = some f → ¬ (str g f).Spent (modulus h)) ∧
  ∀ k rid (n : Labels G) h f, padIn k rid n h = some f → ¬ (str g f).Spent (modulus h)
theorem str_g (g : Slots G) (l y) : str g (.g l y) = g (.inr (.inl (.g l y))) := funext fun k => dif_pos k.2
def leftOf (o : (z : Ora) → z.Ans) (g : Slots G) : (z : Octet G) → Octet.Ans G z
  | .inl z => o z | .inr (.inl f) => g (.inr (.inl f)) | .inr (.inr x) => g (.inr (.inr x))
def veiledOf (o : (z : Ora) → z.Ans) (μ : Low → Mask) (g : Slots G) : (z : Veiled G) → Veiled.Ans G z | .inl z => leftOf o g z | .inr y => μ y
def rightOf (o : (z : Ora) → z.Ans) (μ : Bool × Low → Mask) (g : Slots G) : (z : Broad G) → Broad.Ans G z
  | .inl (.inl (.inl z)) => o z | .inl (.inl (.inr x)) => g (.inl (.inl x)) | .inl (.inr x) => g (.inl (.inr x))
  | .inr (.inl (.inl f)) => g (.inr (.inl f)) | .inr (.inl (.inr x)) => g (.inr (.inr x)) | .inr (.inr y) => μ y

/-! ## Values on bytes -/
theorem quiet_drawn (p : Option Fun) (h) : NoDraw (drawnAt (G := G) p h) := by cases p; exacts [trivial, fun _ => trivial]
theorem eval_drawn (p : Option Fun) (h) : Hop.eval (leftOf o g) (drawnAt p h) = p.map fun f (n : Fin (2 ^ 21)) => (str g f).draw (modulus h) n := by cases p <;> rfl
theorem drawn_on {m : ℕ} {p : Option Fun} {h} (full : ∀ f, p = some f → ¬ (str g f).Spent (modulus h)) (t s : ZMod m) (k : Fin (2 ^ 21)) :
    ((p.map fun f (n : Fin (2 ^ 21)) => (str g f).draw (modulus h) n).elim s fun d => (d k : ZMod m)) = drawnOn g p h t s k := by
  cases p with
  | none => rfl
  | some f => exact (if_neg (full f rfl)).symm
def valueAt (w : Pinned G) (top : Made → Bytes) : (x : Pt G) → Octets G (Pt.Ans G x) | .inl x => value w.1 x | .inr x => valueMore w.1 top x
theorem value_single (h : Single x) : valueAt w top x = (inp w top x).elim (.ask (.inr (.inr x)) .ret) fun f => (fun y => cutAt x (bytesOf f y)) <$> fn f := by
  rcases x with (_ | ⟨_, _ | _ | _ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ <;> first | rfl | exact h.elim
theorem value_at (h : Full g) (x : Pt G) : NoDraw (valueAt w top x) ∧ Hop.eval (leftOf o g) (valueAt w top x) = flipValue w top g x := by
  by_cases c : Single x
  · rw [value_single c, flipValue_single c]
    cases inp w top x
    exacts [⟨fun _ => trivial, rfl⟩, ⟨fun _ => trivial, rfl⟩]
  obtain ⟨rk, n, rfl⟩ | ⟨k, rid, n, rfl⟩ | ⟨seed, rid, salt, n, c, rfl⟩ | ⟨key, rfl⟩ := many c
  · have two (u) : (Prod.mk <$> drawnAt (streamIn rk n u false) false <*> drawnAt (streamIn rk n u true) true : Octets G _) =
        drawnAt (streamIn rk n u false) false >>= fun y => drawnAt (streamIn rk n u true) true >>= fun z => pure (y, z) := by
      simp only [seq_eq_bind_map, map_eq_pure_bind, LawfulMonad.bind_assoc, pure_bind]
    refine ⟨fun _ => Hop.noDraw_bind (quiet_mapM (fun u => ?_) _) fun _ => trivial, ?_⟩
    · exact two u ▸ Hop.noDraw_bind (quiet_drawn ..) fun _ => Hop.noDraw_bind (quiet_drawn ..) fun _ => trivial
    refine (eval_bind ..).trans ?_
    rw [eval_mapM', eval_pure]
    funext u k
    have hu : u ∈ uses := by simp [uses]
    rw [List.getD_eq_getElem _ _ (by simpa using List.idxOf_lt_length_of_mem hu), List.getElem_map, List.getElem_idxOf]
    erw [two]
    simp only [eval_bind, eval_pure, eval_drawn]
    exact Prod.ext (drawn_on (m := Moulin.P) (h.1 rk n u false) _ _ k) (drawn_on (m := q) (h.1 rk n u true) _ _ k)
  · refine ⟨fun _ => Hop.noDraw_bind (quiet_drawn ..) fun _ => Hop.noDraw_bind (quiet_drawn ..) fun _ => trivial, (eval_bind ..).trans ((eval_bind ..).trans ?_)⟩
    rw [eval_pure, eval_drawn, eval_drawn]
    exact funext fun j => Prod.ext (drawn_on (m := Moulin.P) (h.2 k rid n false) _ _ j) (drawn_on (m := q) (h.2 k rid n true) _ _ j)
  · simp only [valueAt, value, flipValue]; split_ifs
    exacts [⟨noDraw_each fun _ _ => trivial, (eval_each ..).trans (funext fun j => (str_g g ..).symm)⟩, ⟨fun _ => trivial, rfl⟩]
  · exact ⟨noDraw_each fun _ _ => trivial, (eval_each ..).trans (funext fun j => (str_g g ..).symm)⟩

/-! ## The first bytes -/
theorem further_top {k a b h} (e : top h.1 = top' h.1) : further w.1 top (.half k a b h) = further w.1 top' (.half k a b h) := by
  obtain ⟨m, c, c'⟩ := h
  simp only [further, show top m = top' m from e]
variable (w μ) in
/-- Both masks as one table. -/
def maskCells (c : Bool × Low) : Mask := if c.1 then w.2 c.2 else μ c.2
def cellOf (m : Made) : Bool × Low := (decide (m.old = m.new), block 62 m.cx 0)
theorem top_eq (m : Made) : topOf T w μ m = T.top (maskCells w μ (cellOf m)) m := by
  simp only [topOf, Pinned.topAt, Pinned.top, maskCells, cellOf, decide_eq_true_eq]; split_ifs <;> rfl
variable (T) in
/-- The first bytes that the relay reads from the cells l. -/
def partly (ν : Bool × Low → Mask) (l : List (Bool × Low)) (m : Made) : Bytes := T.top (((l.zip (l.map ν)).lookup (cellOf m)).getD 0) m
theorem partly_eq {l m} (h : cellOf m ∈ l) : partly T (maskCells w μ) l m = topOf T w μ m := by
  have (c) (u : c ∈ l) : (l.zip (l.map (maskCells w μ))).lookup c = some (maskCells w μ c) := by
    clear h
    induction l with
    | nil => cases u
    | cons a l ih =>
      by_cases e : c = a
      · subst e; simp
      · rw [List.map_cons, List.zip_cons_cons, List.lookup_cons, beq_false_of_ne e]; exact ih ((List.mem_cons.1 u).resolve_left e)
  rw [partly, this _ h, top_eq]; rfl
theorem names_cells {t : Task G} {parts} (h : ∀ m, cellOf m ∈ cellsOf parts → top m = top' m) : Names top t parts ↔ Names top' t parts :=
  names_congr (fun ρ => h _ (by simp [cellOf, cellsOf, rear])) fun ρ => h _ (by simp [cellOf, cellsOf, rear])
theorem further_cells {y : More G} (l : ∀ m, (top m).length = (top' m).length)
    (h : ∀ m, cellOf m ∈ (match y with | .coins _ d .. => cellsOf d.parts | .context parts .. => cellsOf parts | _ => []) → top m = top' m) :
    (further w.1 top y).isSome = (further w.1 top' y).isSome := by
  rcases y with ⟨_, _, _, m, _, _⟩ | _ | _ | _ | _ | _ <;> try rfl
  · simp only [further, l m]; split_ifs <;> rfl
  · simp only [further, names_cells h]
  · simp only [further, names_cells h]
/-- An atom at the input f reads the masks of f alone. -/
theorem input_congr (hG : G.Ok) {a : Atom G} (e : a.input w.1 top = some f) (h : ∀ m, cellOf m ∈ cellsIn f → top m = top' m) : a.input w.1 top' = some f := by
  obtain ⟨ok, s⟩ := Atom.of_input e
  have good := Atom.good hG ok
  have back {l : List Bytes} (b : Brief l) : decodeParts (encode l) = some l := decode_encode _ (encode_short b.1.le b.2)
  rcases a with _ | _ | _ | (⟨k, a, b, m, c, c'⟩ | ⟨sv, d, i, j⟩ | _ | _ | ⟨parts, ρ, ρ'⟩ | _) | _ | _ <;> try exact e
  · refine (further_top (w := w) (k := k) (a := a) (b := b) (h := (m, c, c')) (h m ?_)).symm.trans e
    have t : (top m).length = 2 := ok.2.2.2.2.2.2
    subst s
    simp only [Atom.spell, Spelt.fn, Spelt.Good] at good ⊢
    rw [cellsIn, if_pos rfl, back good.2]
    have r : rear (top m ++ m.cx) = block 62 m.cx 0 := congrArg (block 62 · 0) (List.drop_left' t)
    refine List.mem_singleton.2 ?_
    by_cases n : m.old = m.new
    · simp only [if_pos n, Option.getD_some, List.getD_cons_zero, List.getD_cons_succ, le_length, r, cellOf, decide_eq_true n, decide_true]
    · simp only [if_neg n, Option.getD_some, List.getD_cons_zero, List.getD_cons_succ, le_length, r, cellOf, decide_eq_false n, Nat.reduceEqDiff, decide_false]
  · subst s
    simp only [Atom.spell, Spelt.fn, Spelt.Good] at good h
    rw [cellsIn, if_neg (by decide +kernel), if_pos rfl, back good.2, Option.getD_some, List.getD_cons_zero, back ok.1.1, Option.getD_some] at h
    simp only [Atom.input, further, ← names_cells h]; exact e
  · obtain ⟨S, key, rfl, n⟩ := ok
    subst s
    have b : decodeParts (encode (label "task" :: parts)) = some (label "task" :: parts) := decode_encode _ (encode_short (by have := n.1.1; simp only [List.length_cons]; omega) fun p m =>
      (List.mem_cons.1 m).elim (fun u => u ▸ (by decide +kernel : (label "task").length < 2 ^ 64)) (n.1.2 p))
    simp only [Atom.spell, Spelt.fn, hashIn] at h
    rw [cellsIn, b, Option.getD_some, List.headD_cons, if_pos rfl, List.tail_cons] at h
    simp only [Atom.input, further, ← names_cells h]; exact e
theorem input_top (hG : G.Ok) (a : Atom G) : a.input w.1 (partly T (maskCells w μ) (cellsIn f)) = some f ↔ a.input w.1 (topOf T w μ) = some f :=
  ⟨fun e => input_congr hG e fun _ => partly_eq, fun e => input_congr hG e fun _ u => (partly_eq u).symm⟩
theorem tops_at (ν) (l : List (Bool × Low)) : NoDraw (tops (G := G) T l) ∧ Hop.eval (rightOf o ν g) (tops T l) = partly T ν l :=
  ⟨noDraw_map _ (quiet_mapM (f := fun c => (.ask (.inr (.inr c)) .ret : Broads G Mask)) (fun _ _ => trivial) _), (eval_map ..).trans (by rw [eval_mapM']; rfl)⟩
theorem context_top {parts ρ ρ'} : further (G := G) w.1 (w.top T) (.context parts ρ ρ') = further w.1 (topOf T w μ) (.context parts ρ ρ') := by
  have {t : Task G} : Names (w.top T) t parts ↔ Names (topOf T w μ) t parts := names_congr (fun _ => (if_pos rfl).symm) fun _ => (if_pos rfl).symm
  simp only [further, this]

/-! ## The relay -/
variable (T w μ) in
/-- What the adversary reads at the tables g. -/
def shown (o : (z : Ora) → z.Ans) (g : Slots G) : (z : Octet G) → Octet.Ans G z
  | .inr (.inl f) => match taskAt T w f with
    | some ρ => masked T f ρ (lowOf f (g (.inr (.inl f)))) (μ (lowOf f (g (.inr (.inl f)))))
    | none => (cohortAt w.1 f).elim (g (.inr (.inl f))) fun ρ => masked T f ρ (lowOf f (g (.inr (.inl f)))) (w.2 (lowOf f (g (.inr (.inl f)))))
  | z => leftOf o g z
theorem spare_all {p : Bool → Option Fun} {t s : Row'} (h : ∀ b, (p b).isSome) : spareOf p t s = s := funext fun _ => Prod.ext (if_pos (h _)) (if_pos (h _))
theorem spare_none {p : Bool → Option Fun} {t s : Row'} (h : ∀ b, ¬ (p b).isSome) : spareOf p t s = t := funext fun _ => Prod.ext (if_neg (h _)) (if_neg (h _))
theorem back_more (y : More G) : NoDraw (back T w.1 (.inr (.inr (.inr y)))) ∧ Hop.eval (rightOf o (maskCells w μ) g) (back T w.1 (.inr (.inr (.inr y)))) =
    if (further w.1 (topOf T w μ) y).isSome ∨ (y matches .wide _) then g (.inr (.inr (.inr y))) else g (.inl (.inr y)) := by
  refine ⟨Hop.noDraw_bind (tops_at (o := o) (g := g) (maskCells w μ) _).1 fun _ => by split_ifs <;> exact fun _ => trivial, (eval_bind ..).trans ?_⟩
  have e := further_cells (w := w) (y := y) (top := partly T (maskCells w μ) _) (top' := topOf T w μ) (fun m => by rw [top_eq]; rfl) fun _ => partly_eq
  rw [(tops_at _ _).2]
  erw [e]
  split_ifs with a b b
  exacts [rfl, (b a).elim, (a b).elim, rfl]
theorem back_dither (seed rid salt n c) : back T w.1 (.inr (.inr (.inl (.dither seed rid salt n c)))) =
    if n < 2 ^ 16 then .ask (.inr (.inl (.inr (.inl (.dither seed rid salt n c))))) .ret else below (.inl (.inr (.dither seed rid salt n c))) := by
  have e : back T w.1 (.inr (.inr (.inl (.dither seed rid salt n c)))) = if (input w.1 (.dither seed rid salt n c)).isSome ∨ (∃ seed' rid' salt' n' c', n' < 2 ^ 16 ∧
      Spot.dither (G := G) seed rid salt n c = .dither seed' rid' salt' n' c') ∨ ∃ k rid' n', Spot.dither (G := G) seed rid salt n c = .keyed k (.pad rid' n') ∧ (inParts n').isSome then
      .ask (.inr (.inl (.inr (.inl (.dither seed rid salt n c))))) .ret else below (.inl (.inr (.dither seed rid salt n c))) := rfl
  rw [e]
  refine if_congr ⟨?_, fun u => .inr (.inl ⟨_, _, _, _, _, u, rfl⟩)⟩ rfl rfl
  rintro (v | ⟨_, _, _, n', _, v', v⟩ | ⟨_, _, _, v, -⟩)
  · exact (Bool.false_ne_true v).elim
  · obtain rfl : n = n' := by injection v
    exact v'
  · cases v
theorem back_pad (k rid n) : back T w.1 (.inr (.inr (.inl (.keyed k (.pad rid n))))) =
    if (inParts n).isSome then .ask (.inr (.inl (.inr (.inl (.keyed k (.pad rid n)))))) .ret else below (.inl (.inr (.keyed k (.pad rid n)))) := by
  have e : back T w.1 (.inr (.inr (.inl (.keyed k (.pad rid n))))) = if (input w.1 (.keyed k (.pad rid n))).isSome ∨ (∃ seed' rid' salt' n' c', n' < 2 ^ 16 ∧
      Spot.keyed (G := G) k (.pad rid n) = .dither seed' rid' salt' n' c') ∨ ∃ k' rid' n', Spot.keyed (G := G) k (.pad rid n) = .keyed k' (.pad rid' n') ∧ (inParts n').isSome then
      .ask (.inr (.inl (.inr (.inl (.keyed k (.pad rid n)))))) .ret else below (.inl (.inr (.keyed k (.pad rid n)))) := rfl
  rw [e]
  refine if_congr ⟨?_, fun u => .inr (.inr ⟨_, _, _, rfl, u⟩)⟩ rfl rfl
  rintro (v | ⟨_, _, _, _, _, -, v⟩ | ⟨_, _, _, v, v'⟩)
  · exact (Bool.false_ne_true v).elim
  · cases v
  · cases v; exact v'
theorem single_more {y : More G} : Single (.inr y) → ¬ (y matches .wide _) := by
  intro c v; cases y <;> first | exact c | exact Bool.false_ne_true v
def Atom.task : Atom G → Option (ℕ × ℕ) | .more (.context _ ρ ρ') => some (ρ, ρ') | _ => none
def Atom.cohort : Atom G → Option (ℕ × ℕ) | .more (.cohort _ ρ) => some (ρ, ρ) | _ => none
variable (hG : G.Ok) (one : ∀ (a a' : Atom G) f, a.input w.1 (topOf T w μ) = some f → a'.input w.1 (topOf T w μ) = some f → a = a')
include one
theorem Full.flip (h : Full g) : Full (flipped w (topOf T w μ) g) :=
  ⟨fun rk n u b f e c => h.1 rk n u b f e ((spent_fill (fills_stream (g := g) one rk n u b f e).1 (fills_stream one rk n u b f e).2).1 c),
    fun k rid n b f e c => h.2 k rid n b f e ((spent_fill (fills_pad (g := g) one k rid n b f e).1 (fills_pad one k rid n b f e).2).1 c)⟩
theorem task_at {a : Atom G} (e : a.input w.1 (topOf T w μ) = some f) : taskAt T w f = a.task := by
  unfold taskAt; split_ifs with c
  · obtain rfl := one (.more (.context c.choose.1 c.choose.2.1 c.choose.2.2)) a f (context_top.symm.trans c.choose_spec) e; rfl
  · unfold Atom.task; split
    exacts [absurd ⟨(_, _, _), context_top.trans e⟩ c, rfl]
include hG
theorem cohort_at {a : Atom G} (e : a.input w.1 (topOf T w μ) = some f) : cohortAt w.1 f = a.cohort := by
  unfold cohortAt; split_ifs with c
  · obtain rfl := one (.more (.cohort c.choose.1 c.choose.2)) a f ((if_pos c.choose_spec.1.1).trans (congrArg some c.choose_spec.2)) e; rfl
  · unfold Atom.cohort; split
    exacts [absurd ⟨(_, _), ⟨(ite_some e).1, lists_short hG (ite_some e).1⟩, (ite_some e).2⟩ c, rfl]
theorem answer_at (h : Full g) {a : Atom G} (e : a.input w.1 (topOf T w μ) = some f) :
    Hop.eval (rightOf o (maskCells w μ) g) (a.answer T f) = shown T w μ o (flipped w (topOf T w μ) g) (.inr (.inl f)) := by
  rw [shown, task_at one e, cohort_at hG one e, flip_atom one e]
  have row (y : Row') (b : Bool) : (fun n : Fin (2 ^ 21) => if b then (nth y n).2.val else (nth y n).1.val) = halfAt y b := funext fun n => by rw [nth, dif_pos n.2]; rfl
  rcases a with x | ⟨rk, n, u, b⟩ | _ | (_ | _ | _ | _ | ⟨parts, ρ, ρ'⟩ | ⟨y, ρ⟩) | _ | ⟨k, rid, n, b⟩
  case stream => exact (congrArg (fun y => ofBytes f (nth ((str g f).fill _ y))) (row ..)).trans (if_neg (h.1 _ _ _ _ _ e)).symm
  case pad => exact (congrArg (fun y => ofBytes f (nth ((str g f).fill _ y))) (row ..)).trans (if_neg (h.2 _ _ _ _ _ e)).symm
  case more.context =>
    have l : lowOf f (atomAt g f (.more (.context parts ρ ρ'))) = g (.inl (.inr (.context parts ρ ρ'))) :=
      cut_fix (x := .inr (.context parts ρ ρ')) _ (by simp [lenAt]) fun k hk v ev =>
        (bytes_of _ (hk.2.trans_le (len_within (x := .inr (.context parts ρ ρ')) e).2)).trans (by rw [ev]; rfl)
    dsimp only [Atom.task]; rw [l]; rfl
  case more.cohort =>
    have l : lowOf f (atomAt g f (.more (.cohort y ρ))) = g (.inl (.inr (.cohort y ρ))) :=
      cut_fix (x := .inr (.cohort y ρ)) _ (by simp [lenAt]) fun k hk v ev =>
        (bytes_of _ (hk.2.trans_le (len_within (x := .inr (.cohort y ρ)) e).2)).trans (by rw [ev]; rfl)
    dsimp only [Atom.task, Atom.cohort, Option.elim]; rw [l]; rfl
  case more.wide => cases e
  all_goals rfl
theorem back_at (h : Full g) (z : Octet G) : NoDraw (back T w.1 z) ∧ Hop.eval (rightOf o (maskCells w μ) g) (back T w.1 z) = shown T w μ o (flipped w (topOf T w μ) g) z := by
  rcases z with z | f | x
  · exact ⟨fun _ => trivial, rfl⟩
  · have q (top : Made → Bytes) : NoDraw (if h : ∃ a : Atom G, a.input w.1 top = some f then h.choose.answer T f else string f) := by
      split_ifs with c
      swap; · exact fun _ => trivial
      generalize c.choose = a
      rcases a with _ | _ | _ | (_ | _ | _ | _ | _ | _) | _ | _ <;> first | exact fun _ _ => trivial | exact fun _ => trivial
    refine ⟨Hop.noDraw_bind (tops_at (o := o) (g := g) (maskCells w μ) _).1 q, (eval_bind ..).trans ?_⟩
    rw [(tops_at _ _).2]
    split_ifs with c
    · exact answer_at hG one h ((input_top hG _).1 c.choose_spec)
    have c' : ¬ ∃ a : Atom G, a.input w.1 (topOf T w μ) = some f := fun ⟨a, e⟩ => c ⟨a, (input_top hG a).2 e⟩
    rw [shown, taskAt, dif_neg fun ⟨y, e⟩ => c' ⟨.more (.context y.1 y.2.1 y.2.2), context_top.symm.trans e⟩, cohortAt,
      dif_neg fun ⟨y, e⟩ => c' ⟨.more (.cohort y.1 y.2), (if_pos e.1.1).trans (congrArg some e.2)⟩]
    exact (show flipped w (topOf T w μ) g (.inr (.inl f)) = g (.inr (.inl f)) from dif_neg c').symm
  show _ ∧ _ = spareAt w (topOf T w μ) g x
  by_cases c : Single x
  · rw [spareAt_single c]
    rcases x with x | x
    · have e : back T w.1 (.inr (.inr (.inl x))) = if (inp w (topOf T w μ) (.inl x)).isSome then .ask (.inr (.inl (.inr (.inl x)))) .ret else below (.inl (.inr x)) := by
        rcases x with _ | ⟨_, _ | _ | _ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | exact c.elim | exact if_congr (or_iff_left (by rintro (⟨_, _, _, _, _, -, v⟩ | ⟨_, _, _, v, -⟩) <;> cases v)) rfl rfl
      rw [e]; split_ifs <;> exact ⟨fun _ => trivial, rfl⟩
    · exact (back_more (o := o) (g := g) (μ := μ) x).imp_right fun e => e.trans (if_congr (or_iff_left (single_more c)) rfl rfl)
  obtain ⟨rk, n, rfl⟩ | ⟨k, rid, n, rfl⟩ | ⟨seed, rid, salt, n, c, rfl⟩ | ⟨key, rfl⟩ := many c
  · exact ⟨fun _ _ => trivial, rfl⟩
  · have p (b) : (padIn k rid n b).isSome = (inParts n).isSome := Option.isSome_map ..
    rw [back_pad, spareAt]; split_ifs with u
    · exact ⟨fun _ => trivial, (spare_all fun b => (p b).trans u).symm⟩
    · exact ⟨fun _ => trivial, (spare_none fun b v => u ((p b).symm.trans v)).symm⟩
  · rw [back_dither, spareAt]; split_ifs
    exacts [⟨fun _ => trivial, rfl⟩, ⟨fun _ => trivial, rfl⟩]
  · exact (back_more (o := o) (g := g) (μ := μ) _).imp_right fun e => e.trans (if_pos (.inr rfl))
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
