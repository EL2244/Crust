import MoulinTables.Proof.Engine.Kernel

/-! # What the left side does not read: streams of names with no record, and the tables of keys -/
noncomputable section
namespace MoulinTables.Run.Unread
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame Over Kernel
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (N : ℕ) (X : F.Rules C C') {α β : Type}

/-- The tables of keys. -/
def Table.keyed : Wire.Table F.R → Bool | .coinKeys _ | .kitKeys _ => true | _ => false
def keyCell : Z F C C' → Bool | .inr z => Table.keyed z | _ => false
/-- Calls that name streams, start a run, read a stream or read a table of keys. -/
def loud : ((F.setting C C').Both ⊕ Bytes) ⊕ Wire.Table F.R → Bool
  | .inl (.inl (.inl (.start ..))) | .inl (.inl (.inl (.peek ..))) | .inl (.inl (.inr (.fix _))) => true
  | .inr z => Table.keyed z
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
theorem send_quiet {Q : Type} {Y : Q → Type} {o : Q ⊕ Wire.Table F.R → Bool} (h : ∀ z, o (.inr z) = Table.keyed z) (m : Mine F.R) (j chals A y l) :
    (m.send (Q := Q) (Y := Y) C j chals A y l).Calls o 0 := by
  have look (z : Wire.Table F.R) (e : Table.keyed z = false) : (look (Q := Q) (A := Y) z).Calls o 0 := Prog.Calls.call_zero ((h z).trans e) 0
  refine zero_bind (look _ rfl) fun pads => zero_bind ?_ fun _ => trivial
  cases l
  case step v =>
    exact zero_bind (zero_each fun i => Prog.Calls.ite (Prog.Calls.map (look _ rfl)) trivial) fun _ =>
      zero_bind (zero_each fun i => Prog.Calls.ite (look _ rfl) trivial) fun _ => trivial
  all_goals trivial
theorem port_call (z : (F.setting C C').Both) (e : loud (.inl (.inl z)) = false) :
    (port (F := F) (call (R := Both.Ans _) z)).Calls loud 0 := by
  rw [port, via_call]; exact Prog.Calls.call_zero e 0
variable (key : Key) (υ : F.Dg → F.Rounds) (s : F.Home)
theorem turn_quiet (x : Move' F C C') (hx : Shared x) : (turnBy N (F.runPorts C C') key υ x s).Calls loud 0 := by
  cases x with
  | fix | read | start => exact hx.elim
  | hash z => exact Prog.Calls.map (Prog.Calls.call_zero rfl 0)
  | key named ring =>
    simp only [turnBy]
    refine Prog.Calls.ite trivial ?_
    generalize (univ : Finset (F.R.Slot × Entry)).toList = l
    have (g : F.R.Slot × Entry → F.Code (F.setting C C').Both (Both.Ans _) Unit) (h : ∀ i, (g i).Calls loud 0) : (l.forM g).Calls loud 0 := by
      induction l with
      | nil => trivial
      | cons i l ih => rw [List.forM_eq_forM, List.forM_cons, ← List.forM_eq_forM]; exact zero_bind (h i) fun _ => ih
    exact Prog.Calls.ite (zero_bind (this _ fun i => port_call _ rfl) fun _ => trivial) trivial
  | draw j => exact Prog.Calls.ite trivial (Prog.Calls.map (port_call _ rfl))
  | collect j n =>
    simp only [turnBy]
    cases s.runs j n
    exacts [trivial, Prog.Calls.map (port_call _ rfl)]
  | commit j a => exact Prog.Calls.ite (zero_bind (Prog.Calls.sample _ _) fun _ => zero_bind (send_quiet (fun _ => rfl) ..) fun _ => trivial) trivial
  | «show» => trivial
  | late x =>
    refine Prog.Calls.ite (zero_bind (zero_serve ?_ _ _) fun r => ?_) trivial
    · rintro (z | z) V
      exacts [Prog.Calls.map (Prog.Calls.call_zero rfl 0), Prog.Calls.ite (Prog.Calls.sample _ _) trivial]
    · dsimp only
      split
      exacts [Prog.Calls.map (send_quiet (fun _ => rfl) ..), trivial]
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
theorem turn_fixed (x : Move' F C C') (hx : Shared x) : Leaves (fun r => r.2.fixed = s.fixed) (turnBy N (F.runPorts C C') key υ x s) := by
  cases x with
  | fix | read | start => exact hx.elim
  | hash z => exact leaves_map (leaves_all _ fun _ => rfl)
  | key named ring =>
    simp only [turnBy]; split_ifs
    all_goals first | exact rfl | exact leaves_bind (leaves_true _) fun _ _ => rfl
  | draw j =>
    simp only [turnBy]; split_ifs
    · exact rfl
    · exact leaves_map (leaves_all _ fun g => by dsimp only; split_ifs <;> rfl)
  | collect j n =>
    simp only [turnBy]
    cases s.runs j n
    · exact rfl
    · exact leaves_map (leaves_all _ fun o => by cases o <;> rfl)
  | commit j a =>
    simp only [turnBy]; split_ifs
    all_goals first | exact rfl | exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => rfl
  | «show» j n i k => simp only [turnBy]; split_ifs <;> exact rfl
  | late x =>
    simp only [turnBy]; split_ifs
    · refine leaves_bind (leaves_true _) fun r _ => ?_
      split
      exacts [leaves_map (leaves_all _ fun _ => rfl), rfl]
    · exact rfl
  | engine z => exact leaves_map (leaves_all _ fun _ => rfl)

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
  | draw i => simp only [user]; split_ifs; exacts [leaves_map (leaves_all _ fun _ => Kept.refl f), Kept.refl f]
  | _ => exact Kept.refl f
theorem adv_kept (z : (F.setting C C').Adv) (hz : ∀ k, z ≠ .fix k) : Leaves (fun r => Kept f r.2) (adversary matching z f) := by
  cases z with
  | fix k => exact absurd rfl (hz k)
  | hash z => exact leaves_map (leaves_all _ fun _ => Kept.refl f)
  | points | «show» => exact Kept.refl f
  | go i m => show Kept f (Prod.snd (_, _)); dsimp only; repeat' split
              all_goals exact Kept.refl f
  | name rid e => show Kept f (Prod.snd (_, _)); dsimp only; repeat' split
                  all_goals first | exact Kept.refl f | exact Kept.note ‹_› _
  | spoil rid => show Kept f (Prod.snd _); repeat' split
                 all_goals first | exact Kept.refl f | exact Kept.note ‹_› _
  | enter i m e o =>
    simp only [adversary]; repeat' split
    all_goals first | exact Kept.refl f | exact leaves_map (leaves_all _ fun _ => Kept.note ‹_› _)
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
theorem port_quiet (x : Prog (F.setting C C').Hash (Hash.Ans _) α) : (port (F := F) x).Calls keyCell 0 := by
  induction x with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask z k ih => exact ⟨le_rfl, ih⟩
theorem runs_quiet (z) (hz : loud z = false) (f) : Leaves (fun r => Kept f r.2) (runs X z f) ∧ (runs X z f).Calls keyCell 0 ∧
    ∀ S t n, Off S t n f → runs X z (refill t n f) = (fun r => (r.1, refill t n r.2)) <$> runs X z f := by
  rcases z with ((u | z) | z) | z
  · exact ⟨leaves_via (user_kept X u fun _ _ _ e => by (subst e; cases hz)) _, port_quiet _, fun S t n _ => by
      simp only [runs]; rw [user_refill X u fun _ _ _ e => by (subst e; cases hz), port, via_map]; rfl⟩
  · exact ⟨leaves_via (adv_kept z fun _ e => by (subst e; cases hz)) _, port_quiet _, fun S t n o => by
      simp only [runs]; rw [adv_refill o z fun _ e => by (subst e; cases hz), port, via_map]; rfl⟩
  · exact ⟨leaves_map (leaves_all _ fun _ => Kept.refl f), Prog.Calls.map (Prog.Calls.call_zero rfl 0), fun _ _ _ _ => by
      simp only [runs, Functor.map_map]⟩
  · exact ⟨leaves_map (leaves_all _ fun _ => Kept.refl f), Prog.Calls.map (Prog.Calls.call_zero (o := keyCell) (x := .inr z) hz 0), fun _ _ _ _ => by
      simp only [runs, Functor.map_map]⟩
theorem serve_quiet (x : F.Code (F.setting C C').Both (Both.Ans _) α) (hx : x.Calls loud 0) (f) :
    Leaves (fun r => Kept f r.2) (x.serve (runs X) f) ∧ (x.serve (runs X) f).Calls keyCell 0 ∧
    ∀ S t n, Off S t n f → (x.serve (runs X) (refill t n f)).Same ((fun r => (r.1, refill t n r.2)) <$> x.serve (runs X) f) := by
  induction x generalizing f with
  | ret a => exact ⟨Kept.refl f, trivial, fun _ _ _ _ => .refl _⟩
  | draw l k ih => exact ⟨fun b => (ih b (hx b) f).1, fun b => (ih b (hx b) f).2.1, fun S t n o =>
      Prog.Same.right (sample l) fun b => (ih b (hx b) f).2.2 S t n o⟩
  | ask z k ih =>
    have hz : loud z = false := by simpa using hx.1
    have hk (r) : (k r).Calls loud 0 := by simpa [hz] using hx.2 r
    obtain ⟨a, b, c⟩ := runs_quiet X z hz f
    refine ⟨leaves_bind a fun r h => leaves_mono (ih r.1 (hk _) r.2).1 fun _ => h.trans, zero_bind b fun r => (ih r.1 (hk _) r.2).2.1,
      fun S t n o => ?_⟩
    show (runs X z (refill t n f) >>= fun r => (k r.1).serve (runs X) r.2).Same (_ <$> (runs X z f >>= fun r => (k r.1).serve (runs X) r.2))
    rw [c S t n o, bind_map_left, _root_.map_bind]
    exact same_right a fun r h => (ih r.1 (hk _) r.2).2.2 S t n (o.kept h)

end MoulinTables.Run.Unread
