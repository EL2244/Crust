import MoulinTables.Proof.Two.Engine.Kernel
import MoulinTables.Proof.Two.Sampled.Wire.Frame

/-! # What the left side does not read: streams of names with no record, and the tables of keys -/
noncomputable section
namespace MoulinTables.Two.Run.Unread
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire _root_.MoulinTables.Two.Run.Frame Over Kernel
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (N : ℕ) (X : F.Rules C C') {α β : Type}

/-- The tables of keys. -/
def Table.keyed : Wire.Table F.R → Bool | .coinKeys _ | .keys _ | .deltas _ => true | _ => false
def keyCell : Z F C C' → Bool | .inr z => Table.keyed z | _ => false
/-- Calls that name streams, start a run or read a stream, and at `true` those that read a table of keys. -/
def loud (b : Bool) : ((F.setting C C').Both ⊕ Bytes) ⊕ Wire.Table F.R → Bool
  | .inl (.inl (.inl (.start ..))) | .inl (.inl (.inl (.peek ..))) | .inl (.inl (.inr (.fix _))) => true
  | .inr z => b && Table.keyed z
  | _ => false
/-- The moves that both forms of the left side share. -/
def Shared : Move' F C C' → Prop | .fix _ | .read _ | .start .. => False | _ => True

theorem zero_bind {Q : Type} {A : Q → Type} {o : Q → Bool} {x : Prog Q A α} {f : α → Prog Q A β} (a : x.Calls o 0) (b : ∀ y, (f y).Calls o 0) :
    (x >>= f).Calls o 0 := Prog.Calls.bind a b
theorem zero_each {Q : Type} {A : Q → Type} {o : Q → Bool} {n : ℕ} {f : Fin n → Prog Q A α} (a : ∀ i, (f i).Calls o 0) : (each n f).Calls o 0 := by
  simpa using Prog.Calls.each a
theorem zero_serve {Q Q' σ : Type} {A : Q → Type} {A' : Q' → Type} {o : Q' → Bool} {k : (x : Q) → σ → Prog Q' A' (A x × σ)}
    (h : ∀ x s, (k x s).Calls o 0) (x : Prog Q A α) (s : σ) : (x.serve k s).Calls o 0 := by
  induction x generalizing s with
  | ret a => trivial
  | draw l f ih => exact fun b => ih b s
  | ask z f ih => exact zero_bind (h z s) fun r => ih r.1 r.2
theorem zero_all {Q ι : Type} {Y : Q → Type} [Fintype ι] {o : Q ⊕ Wire.Table F.R → Bool} {f : ι → With F.R Q Y α} (a : ∀ i, (f i).Calls o 0) :
    (all f).Calls o 0 := Prog.Calls.map (zero_each fun _ => a _)
theorem zero_forM {Q ι : Type} {A : Q → Type} {o : Q → Bool} (l : List ι) {g : ι → Prog Q A Unit} (h : ∀ i, (g i).Calls o 0) : (l.forM g).Calls o 0 := by
  induction l with
  | nil => trivial
  | cons i l ih => rw [List.forM_eq_forM, List.forM_cons, ← List.forM_eq_forM]; exact zero_bind (h i) fun _ => ih
theorem send_quiet {Q : Type} {Y : Q → Type} {o : Q ⊕ Wire.Table F.R → Bool} (h : ∀ z, Table.keyed z = false → o (.inr z) = false) (m : Mine F.R)
    (j chals t A y l) : (m.send (Q := Q) (Y := Y) C j chals t A y l).Calls o 0 := by
  have look (z : Wire.Table F.R) (e : Table.keyed z = false) : (look (Q := Q) (A := Y) z).Calls o 0 := Prog.Calls.call_zero (h z e) 0
  refine zero_bind (look _ rfl) fun pads => zero_bind ?_ fun _ => zero_bind ?_ fun _ => trivial
  · cases l
    · exact Prog.Calls.ite (Prog.Calls.map (zero_bind (zero_all fun _ => (look _ rfl).map) fun _ => zero_bind (zero_all fun _ => (look _ rfl).map) fun _ =>
        zero_bind (zero_all fun _ => (look _ rfl).map) fun _ => trivial)) trivial
    · trivial
    · exact Prog.Calls.map (zero_each fun i => Prog.Calls.ite (Prog.Calls.map (look _ rfl)) trivial)
  · cases l
    · exact Prog.Calls.ite (Prog.Calls.map (zero_all fun y : Cell p × p.Party => look (.hash (.row _ j y.1 y.2 _)) rfl)) trivial
    · trivial
    · exact Prog.Calls.map (zero_each fun i => Prog.Calls.ite (look _ rfl) trivial)
theorem loud_off (b : Bool) (z : Wire.Table F.R) (e : Table.keyed z = false) : loud (C := C) (C' := C') b (.inr z) = false := by simp [loud, e]
theorem port_call {b : Bool} (z : (F.setting C C').Both) (e : loud b (.inl (.inl z)) = false) :
    (port (F := F) (call (R := Both.Ans _) z)).Calls (loud b) 0 := by
  rw [port, via_call]; exact Prog.Calls.call_zero e 0
theorem beside_quiet (b : Bool) (key : Key) (x : Two.Code p α) (V) :
    (Frame.beside (F := F) (Q := (F.setting C C').Both) (A := Both.Ans _) key x V).Calls (loud b) 0 := by
  refine zero_serve ?_ _ _
  rintro (z | z) V
  exacts [Prog.Calls.map (Prog.Calls.call_zero rfl 0), Prog.Calls.ite (Prog.Calls.sample _ _) trivial]
variable (key : Key) (υ : F.Dg → F.Rounds) (s : F.Home)
theorem turn_quiet (b : Bool) (x : Move' F C C') (hx : Shared x) (hb : b = true → ∀ j a, x ≠ .commit j a) :
    (turnBy N (F.runPorts C C') key υ x s).Calls (loud b) 0 := by
  cases x with
  | fix | read | start => exact hx.elim
  | hash z => exact Prog.Calls.map (Prog.Calls.call_zero (loud_off b _ rfl) 0)
  | key named ring gram =>
    simp only [turnBy]
    exact Prog.Calls.ite trivial (Prog.Calls.ite (zero_bind (zero_forM _ fun i => port_call _ rfl) fun _ =>
      zero_bind (zero_forM _ fun i => port_call _ rfl) fun _ => trivial) trivial)
  | draw j => exact Prog.Calls.ite trivial (Prog.Calls.map (port_call _ rfl))
  | collect j n =>
    simp only [turnBy]
    cases s.runs j n
    exacts [trivial, Prog.Calls.map (port_call _ rfl)]
  | commit j a =>
    obtain rfl : b = false := by simpa using fun e => hb e j a rfl
    exact Prog.Calls.ite (zero_bind (Prog.Calls.sample _ _) fun _ => zero_bind (Prog.Calls.map (Prog.Calls.call_zero rfl 0)) fun _ =>
      zero_bind (send_quiet (loud_off _) ..) fun _ => trivial) trivial
  | «show» => trivial
  | late x =>
    refine Prog.Calls.ite (zero_bind (beside_quiet ..) fun r => ?_) trivial
    dsimp only
    split
    exacts [zero_bind (beside_quiet ..) fun _ => Prog.Calls.map (send_quiet (loud_off _) ..), trivial]
  | engine z =>
    refine Prog.Calls.map ?_
    cases z
    case fix => trivial
    case enter =>
      show (port (call (R := Both.Ans _) (Sum.inl _) >>= fun _ => call (R := Both.Ans _) (Sum.inr _))).Calls _ _
      rw [port, via_bind]; exact zero_bind (port_call _ rfl) fun _ => port_call _ rfl
    all_goals exact port_call _ rfl
theorem turn_same (x : Move' F C C') (hx : Shared x) : turnBy N (F.runPorts C C') key υ x s = turnBy N (F.runPorts C C') key 0 x s := by
  cases x <;> first | exact hx.elim | rfl
/-- The mark and the runs stay, and a new attempt at a party is an item of one of the runs. -/
def Steady (s s' : F.Home) : Prop := s'.fixed = s.fixed ∧ s'.runs = s.runs ∧ ∀ j a, s'.desk.book.mark j (.attempt a) ≠ none →
  s.desk.book.mark j (.attempt a) ≠ none ∨ ∃ l n rid o i, s.runs l n = some (rid, o) ∧ a = F.name rid i
theorem Steady.refl : Steady s s := ⟨rfl, rfl, fun _ _ => .inl⟩
theorem ends_iff {Q : Type} {A : Q → Type} {P : α → Prop} {x : Prog Q A α} (h : Chained.Ends P x) : Leaves P x := by
  induction x with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask z k ih => exact fun b => ih b (h b)
theorem still_calm (D : Finset p.Party) (B : Book p) (x : Two.Call p) (hx : Chained.Quiet x) : Chained.Calm B (still C D N B x) := by
  have := Chained.leaves_step (C := C) (F := D) (Q := N) B hx
  unfold still
  split
  · next r e => rw [e] at this; exact this
  · exact .refl B
theorem holds_marks (D : Finset p.Party) (j : p.Party) (l : List Item) (B : Book p) (k z) :
    (l.foldl (fun B y => still C D N B (.hold j y)) B).mark k z ≠ none → B.mark k z ≠ none ∨ z ∈ l := by
  induction l generalizing B with
  | nil => exact .inl
  | cons y l ih =>
    intro e
    rcases ih _ e with e | e
    · have : still C D N B (.hold j y) = Chained.held C B j y := by rw [still, Chained.step_hold]; rfl
      replace e : (Chained.held C B j y).mark k z ≠ none := this ▸ e
      exact ((Chained.held_marks B j y).2.2 k z e).imp id fun d => by rw [d.1]; exact List.mem_cons_self
    · exact .inr (List.mem_cons_of_mem _ e)
theorem note_book (W : Desk F.R) (named B) (x : Two.Call p) (r) : (W.note named B x r).1.book = B := by
  unfold Desk.note; split <;> rfl
theorem turn_steady (x : Move' F C C') (hx : Shared x) : Leaves (fun r => Steady s r.2) (turnBy N (F.runPorts C C') key υ x s) := by
  cases x with
  | fix | read | start => exact hx.elim
  | hash z => exact Kernel.leaves_map (Kernel.leaves_all _ fun _ => .refl s)
  | key named ring gram =>
    simp only [turnBy]; split_ifs
    all_goals first | exact Steady.refl s | exact Kernel.leaves_bind (Kernel.leaves_true _) fun _ _ => Kernel.leaves_bind (Kernel.leaves_true _) fun _ _ => Steady.refl s
  | draw j =>
    simp only [turnBy]; split_ifs
    · exact Steady.refl s
    · exact Kernel.leaves_map (Kernel.leaves_all _ fun g => by dsimp only; split_ifs <;> exact Steady.refl s)
  | collect j n =>
    simp only [turnBy]
    rcases e : s.runs j n with _ | ⟨rid, o⟩
    · exact Steady.refl s
    · refine Kernel.leaves_map (Kernel.leaves_all _ fun out => ?_)
      cases out
      · exact Steady.refl s
      · refine ⟨rfl, rfl, fun k a d => (holds_marks N _ j _ _ k _ d).imp_right fun m => ?_⟩
        obtain ⟨i, -, m⟩ := List.mem_flatMap.1 m
        refine ⟨j, n, rid, o, i, e, ?_⟩
        rcases List.mem_append.1 m with m | m <;> split_ifs at m <;> simp_all
  | commit j a =>
    simp only [turnBy]; split_ifs
    all_goals first | exact Steady.refl s | exact (Kernel.leaves_bind (Kernel.leaves_true _) fun _ _ => Kernel.leaves_bind (Kernel.leaves_true _) fun _ _ =>
      Kernel.leaves_bind (Kernel.leaves_true _) fun _ _ => Steady.refl s)
  | «show» j n i k =>
    simp only [turnBy]; split_ifs
    · exact ⟨rfl, rfl, fun l a d => .inl ((still_calm N univ _ (.reclaim j n i) trivial).2.2 l a d)⟩
    · exact Steady.refl s
  | late x =>
    simp only [turnBy]; split_ifs with c
    · have q : Chained.Quiet x := by have := c.1; cases x <;> first | trivial | exact this.elim
      refine Kernel.leaves_bind (Kernel.leaves_serve (ends_iff (Chained.leaves_step (C := C) (F := C'.1) (Q := N) s.desk.book q)) _ _) fun r h => ?_
      have k (V) : Steady s { s with desk := (s.desk.note (fun _ => {}) r.1.2 x r.1.1).1, shifts := V } :=
        ⟨rfl, rfl, fun l a d => .inl (h.2.2 l a (by rwa [note_book] at d))⟩
      split
      exacts [Kernel.leaves_bind (Kernel.leaves_true _) fun _ _ => Kernel.leaves_map (Kernel.leaves_all _ fun _ => k _), k _]
    · exact Steady.refl s
  | engine z => exact Kernel.leaves_map (Kernel.leaves_all _ fun _ => .refl s)

/-! ## Other streams -/
abbrev Known (F : Frame p) := F.Dg → Sets p.Party p.f → F.Sources × F.Values
/-- The functionality with other hidden streams and changed known streams. -/
def refill (t : F.Dg → F.Sources × F.Values) (n : Known F → Known F) (f : (F.setting C C').Func) : (F.setting C C').Func :=
  { f with hid := t, known := f.known.map fun k P => n (k P) }
/-- The change does not touch the names in `S`, which hold all records. -/
structure Off (S : F.Dg → Prop) (t : F.Dg → F.Sources × F.Values) (n : Known F → Known F) (f : (F.setting C C').Func) : Prop where
  records : ∀ rid B, f.records rid = some B → S rid
  streams : ∀ rid, S rid → ∀ P, (refill t n f).streams P rid = f.streams P rid
/-- Streams stay, and no record is new. -/
def Kept (f f' : (F.setting C C').Func) : Prop := f'.hid = f.hid ∧ f'.known = f.known ∧ ∀ rid, (f'.records rid).isSome → (f.records rid).isSome
theorem Kept.refl (f : (F.setting C C').Func) : Kept f f := ⟨rfl, rfl, fun _ => id⟩
theorem Kept.trans {f f' f'' : (F.setting C C').Func} (a : Kept f f') (b : Kept f' f'') : Kept f f'' :=
  ⟨b.1.trans a.1, b.2.1.trans a.2.1, fun rid h => a.2.2 rid (b.2.2 rid h)⟩
theorem Kept.note {f : (F.setting C C').Func} {rid B} (h : f.records rid = some B) (B') : Kept f (f.note rid B') := ⟨rfl, rfl, fun r e => by
  by_cases d : r = rid
  · rw [d, h]; rfl
  · simpa [Func.note, update_of_ne d] using e⟩
theorem Off.kept {S t n} {f f' : (F.setting C C').Func} (o : Off S t n f) (k : Kept f f') : Off S t n f' :=
  ⟨fun rid B e => by obtain ⟨B', e'⟩ := Option.isSome_iff_exists.1 (k.2.2 rid (by rw [e]; rfl)); exact o.records rid B' e', fun rid h P => by
    have := o.streams rid h P
    simp only [Func.streams, refill, k.1, k.2.1] at this ⊢; exact this⟩
variable {t : F.Dg → F.Sources × F.Values} {n : Known F → Known F} {f : (F.setting C C').Func} {S : F.Dg → Prop}
theorem user_refill (c : (F.setting C C').User) (hc : ∀ i m l, c ≠ .peek i m l) :
    user X.profile c (refill t n f) = (fun r => (r.1, refill t n r.2)) <$> user X.profile c f := by
  cases c with
  | peek i m l => exact absurd rfl (hc i m l)
  | draw i =>
    simp only [user, show (refill t n f).known.isSome = f.known.isSome from Option.isSome_map ..]
    split_ifs <;> simp only [Functor.map_map, map_pure] <;> rfl
  | start i x priv =>
    simp only [user]
    split
    · rfl
    · split_ifs with a b b
      · simp only [_root_.map_bind, map_pure]
        refine congrArg _ (funext fun rid => congrArg _ ?_)
        split_ifs with c d d
        exacts [rfl, (d c).elim, (c d).elim, rfl]
      exacts [(b a).elim, (a b).elim, rfl]
  | _ => rfl
theorem user_kept (c : (F.setting C C').User) (hc : ∀ i x y, c ≠ .start i x y) : Leaves (fun r => Kept f r.2) (user X.profile c f) := by
  cases c with
  | start i x y => exact absurd rfl (hc i x y)
  | draw i => simp only [user]; split_ifs; exacts [Kernel.leaves_map (Kernel.leaves_all _ fun _ => Kept.refl f), Kept.refl f]
  | _ => exact Kept.refl f
theorem adv_kept (z : (F.setting C C').Adv) (hz : ∀ k, z ≠ .fix k) : Leaves (fun r => Kept f r.2) (adversary matching z f) := by
  cases z with
  | fix k => exact absurd rfl (hz k)
  | hash z => exact Kernel.leaves_map (Kernel.leaves_all _ fun _ => Kept.refl f)
  | points | «show» => exact Kept.refl f
  | go i m => show Kept f (Prod.snd (_, _)); dsimp only; repeat' split
              all_goals exact Kept.refl f
  | name rid e => show Kept f (Prod.snd (_, _)); dsimp only; repeat' split
                  all_goals first | exact Kept.refl f | exact Kept.note ‹_› _
  | spoil rid => show Kept f (Prod.snd _); repeat' split
                 all_goals first | exact Kept.refl f | exact Kept.note ‹_› _
  | enter i m e o =>
    simp only [adversary]; repeat' split
    all_goals first | exact Kept.refl f | exact Kernel.leaves_map (Kernel.leaves_all _ fun _ => Kept.note ‹_› _)
  | judge i m o => show Kept f (Prod.snd (_, _)); dsimp only; repeat' split
                   all_goals first | exact Kept.refl f | exact Kept.note ‹_› _
theorem adv_refill (o : Off S t n f) (z : (F.setting C C').Adv) (hz : ∀ k, z ≠ .fix k) :
    adversary matching z (refill t n f) = (fun r => (r.1, refill t n r.2)) <$> adversary matching z f := by
  have e (rid B) (h : f.records rid = some B) := o.streams rid (o.records rid B h)
  have r : (refill t n f).records = f.records := rfl
  have st : (refill t n f).stand = f.stand := rfl
  have en : (refill t n f).entry = f.entry := rfl
  cases z with
  | fix k => exact absurd rfl (hz k)
  | hash z => simp only [adversary, Functor.map_map]
  | points => rfl
  | go i m =>
    simp only [adversary, map_pure, r, st]; congr 2
    repeat' split
    all_goals rfl
  | name rid x =>
    simp only [adversary, map_pure, r]; congr 2
    repeat' split
    all_goals rfl
  | «show» rid places =>
    simp only [adversary, map_pure, r]; congr 2
    funext y
    split
    · rw [e _ _ ‹_›]
    · rfl
  | spoil rid =>
    simp only [adversary, map_pure, r]; congr 1
    split
    · rw [e _ _ ‹_›]; split_ifs <;> rfl
    · rfl
  | enter i m x o =>
    simp only [adversary, r, st, en]
    split
    · split
      · rw [e _ _ ‹_›]
        split
        · split_ifs
          · rw [Functor.map_map]; rfl
          · rfl
        · rfl
      · rfl
    · rfl
  | judge i m o =>
    simp only [adversary, map_pure, r, st]; congr 2
    split
    · split
      · rw [e _ _ ‹_›]
        split
        · split_ifs with a b b
          exacts [rfl, (b a).elim, (a b).elim, rfl]
        · rfl
      · rfl
    all_goals rfl

/-- The answers of `serveRuns`. -/
def runs : (x : ((F.setting C C').Both ⊕ Bytes) ⊕ Wire.Table F.R) → (F.setting C C').Func →
    O F C C' (Two (Two (Both.Ans _) fun _ => Out) Table.Val x × (F.setting C C').Func)
  | .inl (.inl (.inl u)), f => port (user X.profile u f)
  | .inl (.inl (.inr z)), f => port (adversary matching z f)
  | .inl (.inr z), f => (·, f) <$> hashed z
  | .inr z, f => (·, f) <$> look z
theorem serveRuns_eq (x : F.Code (F.setting C C').Both (Both.Ans _) α) (f) : serveRuns X x f = x.serve (runs X) f := by
  rw [serveRuns]; congr 1
theorem port_quiet (x : Prog (F.setting C C').Hash (Setting.Hash.Ans _) α) : (port (F := F) x).Calls keyCell 0 := by
  induction x with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask z k ih => exact ⟨le_rfl, ih⟩
theorem runs_quiet {b : Bool} (z) (hz : loud b z = false) (f) : Leaves (fun r => Kept f r.2) (runs X z f) ∧ (b = true → (runs X z f).Calls keyCell 0) ∧
    ∀ S t n, Off S t n f → runs X z (refill t n f) = (fun r => (r.1, refill t n r.2)) <$> runs X z f := by
  rcases z with ((u | z) | z) | z
  · exact ⟨Kernel.leaves_via (user_kept X u fun _ _ _ e => by (subst e; cases hz)) _, fun _ => port_quiet _, fun S t n _ => by
      simp only [runs]; rw [user_refill X u fun _ _ _ e => by (subst e; cases hz), port, via_map]; rfl⟩
  · exact ⟨Kernel.leaves_via (adv_kept z fun _ e => by (subst e; cases hz)) _, fun _ => port_quiet _, fun S t n o => by
      simp only [runs]; rw [adv_refill o z fun _ e => by (subst e; cases hz), port, via_map]; rfl⟩
  · exact ⟨Kernel.leaves_map (Kernel.leaves_all _ fun _ => Kept.refl f), fun _ => Prog.Calls.map (Prog.Calls.call_zero rfl 0), fun _ _ _ _ => by
      simp only [runs, Functor.map_map]⟩
  · exact ⟨Kernel.leaves_map (Kernel.leaves_all _ fun _ => Kept.refl f), fun e => Prog.Calls.map (Prog.Calls.call_zero (o := keyCell) (x := .inr z) (by subst e; exact hz) 0), fun _ _ _ _ => by
      simp only [runs, Functor.map_map]⟩
theorem serve_quiet {b : Bool} (x : F.Code (F.setting C C').Both (Both.Ans _) α) (hx : x.Calls (loud b) 0) (f) :
    Leaves (fun r => Kept f r.2) (x.serve (runs X) f) ∧ (b = true → (x.serve (runs X) f).Calls keyCell 0) ∧
    ∀ S t n, Off S t n f → (x.serve (runs X) (refill t n f)).Same ((fun r => (r.1, refill t n r.2)) <$> x.serve (runs X) f) := by
  induction x generalizing f with
  | ret a => exact ⟨Kept.refl f, fun _ => trivial, fun _ _ _ _ => .refl _⟩
  | draw l k ih => exact ⟨fun c => (ih c (hx c) f).1, fun e c => (ih c (hx c) f).2.1 e, fun S t n o =>
      Prog.Same.right (sample l) fun c => (ih c (hx c) f).2.2 S t n o⟩
  | ask z k ih =>
    have hz : loud b z = false := by simpa using hx.1
    have hk (r) : (k r).Calls (loud b) 0 := by simpa [hz] using hx.2 r
    obtain ⟨a, b', c⟩ := runs_quiet X z hz f
    refine ⟨Kernel.leaves_bind a fun r h => Kernel.leaves_mono (ih r.1 (hk _) r.2).1 fun _ => h.trans, fun e => zero_bind (b' e) fun r => (ih r.1 (hk _) r.2).2.1 e,
      fun S t n o => ?_⟩
    show (runs X z (refill t n f) >>= fun r => (k r.1).serve (runs X) r.2).Same (_ <$> (runs X z f >>= fun r => (k r.1).serve (runs X) r.2))
    rw [c S t n o, bind_map_left, _root_.map_bind]
    exact same_right a fun r h => (ih r.1 (hk _) r.2).2.2 S t n (o.kept h)

end MoulinTables.Two.Run.Unread
