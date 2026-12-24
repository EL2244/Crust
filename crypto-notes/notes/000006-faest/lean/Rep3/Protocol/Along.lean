import Rep3.Protocol.Lockstep
/-! A real party follows the steps of a branch as long as it is shown that branch's values. -/
namespace Faest.Rep3.Three
namespace Nw

/-- The number of bits that a step adds to the opened values (`all`) or to the private output of `i`. -/
def adds (all : Bool) (i : Party) : Op → Nat
  | .opening b x => if b = all then ((x i).getD []).length else 0
  | _ => 0

def added (all : Bool) (i : Party) (ops : List Op) : Nat := (ops.map (adds all i)).sum

@[simp] theorem added_nil (b i) : added b i [] = 0 := rfl
@[simp] theorem added_cons (b i op ops) : added b i (op :: ops) = adds b i op + added b i ops := rfl
@[simp] theorem added_append (b i l m) : added b i (l ++ m) = added b i l + added b i m := by simp [added]

theorem shows_opening (b x i) : ((Op.opening b x).shows i).getD 0 = ((x i).getD []).length := by
  simp only [Op.shows]; cases x i <;> rfl

theorem added_ops (b j) (S : Settings) (before i) : added b j (S.ops before i) = if b then i.opens.length else (i.gives j).length := by
  have s : added b j (syncOps before) = 0 := by unfold syncOps; split <;> rfl
  have c (p) (l : List Nat) : added b j (l.flatMap fun s => [.reshare p s, .toss p (s + 1)]) = 0 := by induction l <;> simp [*, adds]
  cases i <;> cases b <;> simp [Settings.ops, Plan.ops, s, c, adds, Instr.opens, Instr.gives]

theorem fit_add (n k l) : fit (n + k) l = fit n l ++ fit k (l.drop n) := by simp [fit, List.range_add]

theorem length_record {op : Op} {i v} (o : Result) (hv : ∀ b x, op = .opening b x → v.length = (op.shows i).getD 0) :
    (op.record v o).1.length = o.1.length + adds true i op ∧ (op.record v o).2.length = o.2.length + adds false i op := by
  cases op with
  | opening b x => cases b <;> simp [Op.record, adds, hv _ _ rfl, shows_opening]
  | _ => exact ⟨rfl, rfl⟩

/-- The output so far. -/
def soFar (i : Party) (out : Result) (ops : List Op) : Result := (fit (added true i ops) out.1, fit (added false i ops) out.2)

theorem target_opening {path r b x} (i out) (e : opAt path r = .opening b x) :
    target path i out r = fit ((x i).getD []).length ((if b then out.1 else out.2).drop (added b i (path.take r))) := by
  have (l : List Op) : let o : Result := l.foldl (fun o op => op.record (fit ((op.shows i).getD 0) []) o) ([], [])
      o.1.length = added true i l ∧ o.2.length = added false i l := by
    induction l using snoc_induction with
    | nil => exact ⟨rfl, rfl⟩
    | snoc l op ih =>
      simp only [List.foldl_append, added_append, ← ih.1, ← ih.2]
      exact length_record _ fun _ _ _ => length_fit ..
  simp only [target, e, (this _).1, (this _).2, shows_opening]
  cases b <;> rfl

theorem record_soFar {path : List Op} {r i out v} (l : r < path.length) (hv : ∀ b x, opAt path r = .opening b x → v = target path i out r) :
    (opAt path r).record v (soFar i out (path.take r)) = soFar i out (path.take (r + 1)) := by
  rw [Paths.take_succ l]
  cases e : opAt path r with
  | opening b x => rw [hv _ _ e, target_opening i out e]; cases b <;> simp [Op.record, soFar, adds, fit_add]
  | _ => simp [Op.record, soFar, adds]

theorem added_run (S : Settings) (j coins masks) (L : Listing) (before s) :
    let o := L.run coins masks s
    added true j (S.opsFrom before (follow L o.opened)) = o.opened.length ∧
      added false j (S.opsFrom before (follow L o.opened)) = (o.given j).length := by
  induction L generalizing before s with
  | done => exact ⟨rfl, rfl⟩
  | step i next ih =>
    have l (x) : (readBits x s).length = x.length := List.length_map _
    simp only [Listing.run, follow, fit_append (l _), List.drop_left' (l _), Settings.opsFrom, added_append, added_ops, (ih ..).1, (ih ..).2,
      List.length_append, l]
    exact ⟨rfl, rfl⟩

theorem soFar_end {C : Choice} {P B} (v : C.Valid P B) (input coins i) :
    soFar i ((P.run input coins).to i) (C.path P.inputs (P.run input coins).opened) = (P.run input coins).to i := by
  rw [← v.listing.computes input coins fun _ => 0]
  simp only [soFar, Choice.path, Settings.path, added_cons, adds, Nat.zero_add, (added_run ..).1, (added_run ..).2, Output.to, fit_self]

def Along (m : Member) (opened : Bits) : List Op → Nat → Local → Proc Result → Prop
  | [], _, l, p => p = .done l.output
  | op :: ops, n, l, p => ∃ k, p = m.steps k [op] l ∧
    ∀ l' : Local, l'.output.1 = fit (n + adds true m.i op) opened → Along m opened ops (n + adds true m.i op) l' (k l')

variable {m : Member} {opened : Bits}

theorem along_steps {k rest} (ops : List Op) {n} {l : Local} (e : l.output.1 = fit n opened)
    (hk : ∀ l' : Local, l'.output.1 = fit (n + added true m.i ops) opened → Along m opened rest (n + added true m.i ops) l' (k l')) :
    Along m opened (ops ++ rest) n l (m.steps k ops l) := by
  induction ops generalizing n l with
  | nil => exact hk l e
  | cons op ops ih => exact ⟨m.steps k ops, rfl, fun l' e' => ih e' (by rwa [Nat.add_assoc])⟩

theorem along_run (L : Listing) {before n} {l : Local} (e : l.output.1 = fit n opened) :
    Along m opened (m.settings.opsFrom before (follow L (opened.drop n))) n l (m.run L before l) := by
  induction L generalizing before n l with
  | done => exact rfl
  | step i next ih =>
    refine along_steps _ e fun l' e' => ?_
    rw [added_ops, ite_eq_left rfl] at e' ⊢
    rw [e, length_fit, e', fit_add, List.drop_left' (length_fit ..), List.drop_drop]
    exact ih _ e'

/-- Party `i` in step `r`, with the shares `s`. -/
def meAt (fixed : Party) (path : List Op) (σ : Party → Stream) (input : Bits) (i : Party) (r : Nat) (s : Share × Share) : Me :=
  ⟨⟨s.1, i, fixed, block path i (σ i) r⟩, ⟨s.2, i + 1, fixed, block path (i + 1) (σ (i + 1)) r⟩, input⟩

theorem meAt_sized {C : Choice} {P B} (v : C.Valid P B) (o fixed σ input i r s) :
    (meAt fixed (C.path P.inputs o) σ input i r s).Sized (opAt (C.path P.inputs o) r) :=
  ⟨rfl, fun _ => Len.draw .., fun _ => Len.draw .., fun _ => Len.folds v⟩

/-- The real parties against scripted ones. `me i r` is party `i` in step `r`, and `reach r i` is any invariant. -/
theorem real_scripted (I : Inst) (E : Setting) (h) (σ input) {o : Output} {inputs coins} (ho : o = I.P.run inputs coins)
    {path} (hp : path = I.C.path I.P.inputs o.opened) (line : Party → Nat → Line) (sh : Party → Nat → Share × Share)
    (me : Party → Nat → Me) (reach : Nat → Party → Prop)
    (hme : ∀ i r, E.corrupt ≠ some i → me i r = meAt I.C.settings.fixed path (I.streams σ) (input i) i r (sh i r))
    (start : ∀ i, E.corrupt ≠ some i → sh i 0 = ({}, {}) ∧ reach 0 i)
    (toPrev : ∀ i r, reach r i → E.corrupt = some (i + 2) → ((opAt path r).sizeToPrev i).isSome → (line i r).message = (me i r).toPrev (opAt path r))
    (toNext : ∀ i r, reach r i → E.corrupt = some (i + 1) → ((opAt path r).sizeToNext i).isSome → (line i r).message = (me i r).toNext (opAt path r))
    (step : ∀ i r a b x, r < path.length → E.corrupt ≠ some i → reach r i →
      Got E h path (i + 2) i r a (reach r (i + 2)) → Got E h path (i + 1) i r b (reach r (i + 1)) →
      (E.corrupt ≠ some (i + 2) → a = (me (i + 2) r).toNext (opAt path r)) → (E.corrupt ≠ some (i + 1) → b = (me (i + 1) r).toPrev (opAt path r)) →
      (E.corrupt = some (i + 2) → x = a) → (E.corrupt = some (i + 1) → x = b) →
      (line i r).accepts x = (me i r).accepts (opAt path r) a b ∧ ((me i r).accepts (opAt path r) a b = true →
        reach (r + 1) i ∧ sh i (r + 1) = (me i r).update (opAt path r) a b ∧
        ∀ all y, opAt path r = .opening all y → (me i r).value (opAt path r) a b = target path i (o.to i) r)) :
    play E (I.real σ input) h = withOutput o (play E (fun i => scripted E.corrupt i (line i) path 0) h) := by
  let m (i : Party) : Member := ⟨I.C.settings, i, input i, I.streams σ i, I.streams σ (i + 1)⟩
  let loc (i : Party) (r : Nat) : Local := ⟨sh i r, (bitsRead (path.take r) i, bitsRead (path.take r) (i + 1)), soFar i (o.to i) (path.take r)⟩
  have len {i} (r) (hi : E.corrupt ≠ some i) : ((me i r).toPrev (opAt path r)).length = ((opAt path r).sizeToPrev i).getD 0 ∧
      ((me i r).toNext (opAt path r)).length = ((opAt path r).sizeToNext i).getD 0 := by
    rw [hme i r hi, hp]; exact ⟨(meAt_sized I.valid ..).toPrev, (meAt_sized I.valid ..).toNext⟩
  refine Like.withOutput (lockstep path (fun r i p p' => reach r i ∧ Along (m i) o.opened (path.drop r) (added true i (path.take r)) (loc i r) p ∧
    p' = scripted E.corrupt i (line i) (path.drop r) r)
    (fun i j r x => reach r i ∧ x = if j = i + 2 then (me i r).toPrev (opAt path r) else (me i r).toNext (opAt path r))
    (fun i hi => ⟨(start i hi).2, ?_, rfl⟩) ?_ ?_)
  · simp only [loc, (start i hi).1, hp]
    exact along_steps (m := m i) [.input I.P.inputs] (n := 0) (l := {}) rfl fun l' e => along_run (m := m i) (n := 0) _ e
  · rintro i p _ ⟨-, a, rfl⟩
    rw [List.drop_length] at a ⊢
    refine ⟨_, _, a, rfl, ?_⟩
    simp only [loc, List.take_length]; rw [hp, ho]; exact soFar_end I.valid ..
  rintro r i p _ l hi ⟨x, al, rfl⟩
  rw [drop_eq l] at al ⊢
  obtain ⟨k, rfl, hk⟩ := al
  have e : (m i).me (opAt path r) (loc i r) = me i r := (hme i r hi).symm
  simp only [Member.steps, e]
  refine ⟨_, _, _, _, _, _, rfl, rfl, fun s => ⟨⟨?_, fun c => ?_⟩, x, by simp⟩, fun s => ⟨⟨?_, fun c => ?_⟩, x, by simp⟩, fun a b a' b' ha hb ea eb => ?_⟩
  · rw [(len r hi).1, length_fit]
  · rw [toPrev i r x c (Len.size_prev .. ▸ s), fit_self (len r hi).1]
  · rw [(len r hi).2, length_fit]
  · rw [toNext i r x c (Len.size_next .. ▸ s), fit_self (len r hi).2]
  have same {z : Option Nat} {u v : Bits} (hu : u.length = z.getD 0) (hv : v.length = z.getD 0) (e : z.isSome → u = v) : u = v := by
    cases z
    · rw [List.eq_nil_of_length_eq_zero hu, List.eq_nil_of_length_eq_zero hv]
    · exact e rfl
  obtain ⟨acc, nxt⟩ := step i r a b (if E.corrupt = some (i + 2) then a' else b') l hi x
    ⟨ha.1, ha.2, fun c s => (ha.3 c s).1⟩ ⟨hb.1, hb.2, fun c s => (hb.3 c s).1⟩
    (fun c => same ha.1 (Len.size_fromPrev .. ▸ (len r c).2) fun s => by simpa using (ha.3 c s).2)
    (fun c => same hb.1 (Len.size_fromNext .. ▸ (len r c).1) fun s => by simpa using (hb.3 c s).2)
    (fun c => by rw [ite_eq_left c, ea c]) (fun c => by simp [c, eb c])
  rw [acc]
  by_cases z : (me i r).accepts (opAt path r) a b = true
  · obtain ⟨x', s', v⟩ := nxt z
    refine .inr ⟨x', ?_, ite_eq_left z⟩
    have n : added true i (path.take (r + 1)) = added true i (path.take r) + adds true i (opAt path r) := by rw [Paths.take_succ l]; simp
    have b (j) : bitsRead (path.take r) j + (opAt path r).reads j = bitsRead (path.take (r + 1)) j := by
      rw [Paths.take_succ l]; simp [bitsRead, -List.map_take]
    rw [ite_eq_left z, ← s', n]
    simp only [loc, m, record_soFar l v, b]
    exact hk _ (congrArg (fit · o.opened) n)
  · exact .inl ⟨ite_eq_right z, ite_eq_right z⟩

/-! ## How much of a stream is read -/

theorem value_length (m : Member) (l) {all x a} (b) (ha : a.length = ((Op.opening all x).sizeToNext (m.i + 2)).getD 0) :
    ((m.me (.opening all x) l).value (.opening all x) a b).length = ((Op.opening all x).shows m.i).getD 0 := by
  refine Me.Sized.value_opening ⟨rfl, fun _ => Len.draw .., fun _ => Len.draw .., nofun⟩ b ?_
  simp only [ha, Op.sizeToNext, p21, Member.me]
  cases (Op.opening all x).shows m.i <;> simp

theorem draw_congr {op : Op} {j B used} {σ τ : Stream} (e : ∀ n, n < B → σ n = τ n) (l : used + op.reads j ≤ B) :
    op.draw j σ used = op.draw j τ used := funext fun u => List.map_congr_left fun n hn => e _ (by
  have := List.mem_range.1 hn
  unfold Op.reads at l
  cases u <;> simp only [Op.start] <;> omega)

/-- After `l`, the steps `ops` stay within `B` bits. -/
def Within (B : Nat) (i : Party) (l : Local) (ops : List Op) : Prop := l.used.1 + bitsRead ops i ≤ B ∧ l.used.2 + bitsRead ops (i + 1) ≤ B

theorem bitsRead_cons (op ops j) : bitsRead (op :: ops) j = op.reads j + bitsRead ops j := rfl

variable {B : Nat} {own nxt : Stream} (same : ∀ n, n < B → m.own n = own n ∧ m.nxt n = nxt n)
include same

theorem steps_congr {k k'} (ops : List Op) {l : Local} {tail} (w : Within B m.i l (ops ++ tail))
    (hk : ∀ l' : Local, (∀ rest, Within B m.i l (ops ++ rest) → Within B m.i l' rest) →
      l'.output.1.length = l.output.1.length + added true m.i ops → k l' = k' l') :
    m.steps k ops l = { m with own, nxt }.steps k' ops l := by
  induction ops generalizing l with
  | nil => exact hk l (fun _ => id) rfl
  | cons op ops ih =>
    have nx (s o rest) (w : Within B m.i l (op :: rest)) : Within B m.i ⟨s, (l.used.1 + op.reads m.i, l.used.2 + op.reads (m.i + 1)), o⟩ rest := by
      simpa only [Within, bitsRead_cons, Nat.add_assoc] using w
    have e : { m with own, nxt }.me op l = m.me op l := by
      simp only [Within, List.cons_append, bitsRead_cons] at w
      simp only [Member.me]
      rw [draw_congr (fun n h => (same n h).1) (by omega), draw_congr (fun n h => (same n h).2) (by omega)]
    simp only [Member.steps, e, Op.round]
    congr 1; funext a b
    refine ite_congr rfl (fun z => ite_congr rfl (fun _ => ?_) fun _ => rfl) fun _ => rfl
    refine ih (nx _ _ _ w) fun l' x y => hk l' (fun rest w => x rest (nx _ _ _ w)) ?_
    rw [y, (length_record (i := m.i) _ fun _ _ e => by subst e; exact value_length m l b z.1).1, added_cons, Nat.add_assoc]

theorem run_congr (L : Listing) {before} {l : Local} (w : ∀ rest, L.Branch rest → Within B m.i l (m.settings.opsFrom before rest)) :
    m.run L before l = { m with own, nxt }.run L before l := by
  induction L generalizing before l with
  | done => rfl
  | step i next ih =>
    refine steps_congr same _ (w _ (Len.branch _ [])) fun l' x y => ih _ fun rest b => x _ (w (i :: rest) (.step _ ?_ b))
    simp [y, added_ops]

end Nw

theorem readsStep : ReadsStep := by
  intro P choice B v i ident input own nxt own' nxt' same
  let m : Member := ⟨(choice ident).settings, i, input, own, nxt⟩
  have w (rest) (b : (choice ident).listing.Branch rest) : Nw.Within B i {} ([.input P.inputs] ++ m.settings.opsFrom [] rest) :=
    ⟨Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) ((v ident).reads rest _ b), Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) ((v ident).reads rest _ b)⟩
  exact Nw.steps_congr (m := m) same _ (w _ (Len.branch _ [])) fun l' x _ => Nw.run_congr (m := m) same _ fun rest b => x _ (w rest b)

end Faest.Rep3.Three
