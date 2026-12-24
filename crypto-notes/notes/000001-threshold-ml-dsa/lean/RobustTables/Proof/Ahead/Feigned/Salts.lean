import RobustTables.Proof.Ahead.Feigned.Plan
import RobustTables.Proof.Ahead.Pairs.Front

/-! # The salts of the simulation may be read from cells -/
noncomputable section
namespace RobustTables.Ahead.Feigned
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open RobustTables.After (Hasher)
open MoulinCores.Wire.Locks (Reads)
variable {p : Profile} {X : Firm p} (C C' : Finset p.Party) (Q : ℕ) (ν : Shares → PMF Pair) (key : Key) {τ : Type} (h : Hasher τ)

section General
variable {Z Z' σ α β : Type} {V : Z → Type} {V' : Z' → Type}
theorem via_mapM' (e : (z : Z) → Prog Z' V' (V z)) (f : α → Prog Z V β) (l : List α) : (l.mapM f).via e = l.mapM fun a => (f a).via e := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, via_bind, via_pure, ih]
theorem serve_mapM_still (k : (z : Z) → σ → Prog Z' V' (V z × σ)) {f : α → Prog Z V β} {f' : α → Prog Z' V' β} {s : σ}
    (e : ∀ a, (f a).serve k s = (·, s) <$> f' a) (l : List α) : (l.mapM f).serve k s = (·, s) <$> l.mapM f' := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, serve_seq, e, ih, bind_map_left, _root_.map_bind, serve_pure, map_pure]
theorem reads_serve {D : Z' → Prop} {k : (z : Z) → σ → Prog Z' V' (V z × σ)} (e : ∀ z s, Reads D (k z s)) (q : Prog Z V α) (s : σ) :
    Reads D (q.serve k s) := by
  induction q generalizing s with
  | ret a => trivial
  | draw l f ih => exact fun b => ih b s
  | ask z f ih => exact (e z s).bind fun r => ih r.1 r.2
theorem reads_each' {D : Z → Prop} {n : ℕ} {f : Fin n → Prog Z V α} (e : ∀ i, Reads D (f i)) : Reads D (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (e 0).bind fun _ => (ih fun i => e i.succ).bind fun _ => trivial
end General

abbrev Pairs (X : Firm p) := Prog (Twin (Kind X) (Spot X)) fun w => w.1.Val
/-- The lock, for code that gives the salts and code that reads the tables. -/
def lockWith {Z : Type} {Y : Z → Type} (src : Name → Prog Z Y Salt) (tb : (z : X.Early) → Prog Z Y z.Val) (j : p.Party) (b : Name) (s : Far X τ) :
    Prog Z Y (Option Dig × Far X τ) := if s.1.front.MayLock C j b then do
  let rows ← (X.leaves b j).mapM fun a => do pure (a, ← src a, ← sample (unif Dig))
  let r : Dig ← tb (.root b j (rows.map (·.2.2)))
  pure (some r, lockedGrove s.1 j b rows, s.2)
  else pure (none, s)
theorem lockWith_via {Z Z' : Type} {Y : Z → Type} {Y' : Z' → Type} (e : (z : Z) → Prog Z' Y' (Y z)) (src tb j b) (s : Far X τ) :
    (lockWith C src tb j b s).via e = lockWith C (fun a => (src a).via e) (fun z => (tb z).via e) j b s := by
  unfold lockWith
  split_ifs
  · simp only [via_bind, via_mapM', via_pure, via_sample]
  · rfl
theorem plain_lock (j b) (s : Far X τ) : plain C C' Q ν key h (.inr (.lock j b)) s = lockWith C (fun _ => sample (unif Salt)) table j b s := by
  simp only [plain, runHost, aheadMove, lockWith]
  split_ifs
  · simp only [inside, spread, serve_seq, serve_map]
    rw [serve_mapM_still (f' := fun a => do pure (a, ← sample (unif Salt), ← sample (unif Dig))) _ fun a => rfl, serve_map,
      serve_mapM_still (f' := fun a => do pure (a, ← sample (unif Salt), ← sample (unif Dig))) _ fun a => rfl]
    simp only [bind_map_left, _root_.map_bind]
    rfl
  · rfl
/-- A salt is read from its cell on the left and drawn on the right. -/
def twinned : (x : Bytes ⊕ X.Move) → Far X τ → Pairs X (Two (fun _ => Out) Firm.Move.Reply x × Far X τ)
  | .inr (.lock j b), s => lockWith C (fun a => twin (Y := Kind.Val) .salt (some (.salt j a)) none) (fun z => diag (table z)) j b s
  | x, s => diag (plain C C' Q ν key h x s)
theorem left_twinned (x) (s : Far X τ) : left (Kind.law ν) (twinned C C' Q ν key h x s) = salted C C' Q ν key h x s := by
  rcases x with z | x
  · exact left_diag ..
  cases x with
  | lock j b =>
    show _ = lockWith C (fun a => cell .salt (.salt j a)) table j b s
    exact (lockWith_via C _ _ _ j b s).trans (congrArg₂ (lockWith C · · j b s) (funext fun a => left_twin (Kind.law ν) .salt (some (Spot.salt j a)) none)
      (funext fun z => left_diag (Kind.law ν) (table z)))
  | _ => exact left_diag ..
theorem right_twinned (x) (s : Far X τ) : right (Kind.law ν) (twinned C C' Q ν key h x s) = plain C C' Q ν key h x s := by
  rcases x with z | x
  · exact right_diag ..
  cases x with
  | lock j b =>
    rw [plain_lock]
    exact (lockWith_via C _ _ _ j b s).trans (congrArg₂ (lockWith C · · j b s) (funext fun a => right_twin (Kind.law ν) .salt (some (.salt j a)) none)
      (funext fun z => right_diag (Kind.law ν) (table z)))
  | _ => exact right_diag ..

/-! ## The pairs on a path -/
def NoSalt (c : Cell X) : Prop := c.1 ≠ .salt
theorem reads_table (z : X.Early) : Reads NoSalt (table z) := ⟨by cases z <;> nofun, fun _ => trivial⟩
theorem reads_plain (x) (s : Far X τ) : Reads NoSalt (plain C C' Q ν key h x s) := by
  refine Reads.map _ (reads_serve (fun z t => ?_) _ _)
  rcases z with ((z | z) | z) | z | z
  · exact fun _ => trivial
  · refine Reads.map _ ?_
    cases z with
    | pads l =>
      cases l with
      | commit a => exact Reads.map _ (reads_each' fun _ => ⟨nofun, fun _ => trivial⟩)
      | _ => exact ⟨nofun, fun _ => trivial⟩
    | _ => exact ⟨nofun, fun _ => trivial⟩
  · exact ⟨nofun, fun _ => trivial⟩
  · exact Reads.map _ (reads_table z)
  · exact Reads.map _ (Reads.map _ (reads_each' fun _ => ⟨nofun, fun _ => trivial⟩))
/-- No stage becomes fresh. -/
def Past (F F' : X.Front) : Prop := ∀ j b, F.stage j b ≠ .fresh → F'.stage j b ≠ .fresh
theorem past_move (F : X.Front) (j b) {s} (e : s ≠ .fresh) : Past F (F.move j b s) := fun l n u => by
  rw [RobustTables.Pairs.move_stage]; split_ifs; exacts [e, u]
theorem past_note (F : X.Front) (M x) : Past F (F.note M x) := by
  cases x with
  | name | spoil => simp only [Front.note]; split_ifs <;> exact fun _ _ u => u
  | ready | pass => simp only [Front.note]; split_ifs; exacts [past_move F _ _ nofun, fun _ _ u => u]
  | dismiss => exact past_move F _ _ nofun
  | late x =>
    cases x with
    | call x named =>
      cases x with
      | restart j =>
        intro l n u
        by_cases e : l = j
        · subst e; simp only [Front.note, update_self, if_neg u]; nofun
        · simpa only [Front.note, update_of_ne e] using u
      | _ => exact fun _ _ u => u
    | _ => exact fun _ _ u => u
  | _ => exact fun _ _ u => u
theorem ends_then {Z α β : Type} {V : Z → Type} {P : β → Prop} {q : Prog Z V α} {f : α → Prog Z V β} (e : ∀ a, Ends P (f a)) : Ends P (q >>= f) :=
  (Ends.all q).bind fun a _ => e a
theorem past_ahead (x : X.Move) (G : X.Grove) : Ends (fun r => Past G.front r.2.front) (aheadMove C C' x G) := by
  have same : Past G.front G.front := fun _ _ u => u
  cases x with
  | ask | keys | shown => exact ends_then fun _ => same
  | name y m n => exact ends_then fun W => past_note G.front W.desk.book.made (.name y m n)
  | spoil b => exact past_note G.front ∅ (.spoil b)
  | ready j b => exact past_note G.front ∅ (.ready j b)
  | pass j b K => exact past_note G.front ∅ (.pass j b K)
  | dismiss j b => exact past_note G.front ∅ (.dismiss j b)
  | lock j b =>
    simp only [aheadMove]; split_ifs
    exacts [ends_then fun _ => ends_then fun _ => past_move _ j b nofun, same]
  | hold | single =>
    simp only [aheadMove]; split_ifs
    exacts [ends_then fun _ => same, same]
  | commit j a =>
    simp only [aheadMove]; split_ifs
    · refine ends_then fun _ => ?_
      split
      exacts [ends_then fun _ => ends_then fun _ => same, same]
    · refine ends_then fun _ => ?_
      split <;> exact same
    · exact same
  | audit =>
    simp only [aheadMove]; split_ifs
    exacts [ends_then fun _ => ends_then fun _ => ends_then fun _ => ends_then fun _ => same, same]
  | sums =>
    simp only [aheadMove]; split_ifs
    exacts [ends_then fun _ => ends_then fun _ => ends_then fun _ => same, same]
  | judge j c =>
    simp only [aheadMove]; split_ifs
    · cases c; exacts [ends_then fun _ => same, same]
    · exact same
  | late x =>
    have k := past_note G.front ∅ (.late x)
    cases x with
    | call x named => cases x <;> first | exact same | exact ends_then fun _ => k
    | _ => exact ends_then fun _ => k
theorem past_plain (x) (s : Far X τ) : Ends (fun r => Past s.1.front r.2.1.front) (plain C C' Q ν key h x s) := by
  refine Ends.map (Ends.serve (E := fun r : _ × X.Grove × _ => Past s.1.front r.2.1.front) ?_ _ _)
  rcases x with z | x
  · exact ends_then fun _ _ _ u => u
  · exact Ends.map ((past_ahead C C' x s.1).serve _ _)
/-- Each pair reads one cell on both sides, or is a salt of `T`. -/
def Seen (T : p.Party → Name → Prop) (S : Set (Twin (Kind X) (Spot X))) : Prop :=
  ∀ w ∈ S, (∃ j a, w = (.salt, some (.salt j a), none) ∧ T j a) ∨ w.1 ≠ .salt ∧ ∃ i, w.2 = (some i, some i)
variable {C C' Q ν key h} {g : Values X} {T T' : p.Party → Name → Prop} {S : Set (Twin (Kind X) (Spot X))}
theorem Seen.mono (e : Seen T S) (m : ∀ j a, T j a → T' j a) : Seen T' S := fun w u => (e w u).imp_left fun ⟨j, a, b, c⟩ => ⟨j, a, b, m j a c⟩
theorem walk_diag {β : Type} {q : Code X β} (r : Reads NoSalt q) (e : Seen T S) : Walk (fun _ => False) g (diag q) S fun _ S => Seen T S := by
  refine Walk.diag (fun c S n e => ⟨fun w u k => ?_, fun w u => ?_⟩) r e
  · rcases e w u with ⟨j, a, rfl, -⟩ | ⟨-, i, b⟩
    · exact (n k.symm).elim
    · simp only [b]
  · rcases u with rfl | u
    exacts [.inr ⟨n, _, rfl⟩, e w u]
theorem walk_rows (j : p.Party) (l : List Name) (n : l.Nodup) (f : ∀ a ∈ l, ¬ T j a) (e : Seen T S) :
    Walk (fun _ => False) g (l.mapM fun a => do
      pure (a, (← twin (Y := Kind.Val) .salt (some (.salt j a)) none : Salt), ← sample (unif Dig)) : Pairs X (List (Name × Salt × Dig))) S
      fun _ S => Seen (fun i a => T i a ∨ i = j ∧ a ∈ l) S := by
  induction l generalizing T S with
  | nil => exact e.mono fun _ _ => .inl
  | cons a l ih =>
    rw [List.mapM_cons]
    refine ⟨fun w u k => ?_, nofun, fun _ v b _ => Walk.bind (q := l.mapM _) (f := fun r => pure ((a, v, b) :: r)) ?_⟩
    · rcases e w u with ⟨i, c, rfl, t⟩ | ⟨d, -⟩
      · refine ⟨fun z => ?_, fun z => (z.2 rfl).elim⟩
        cases z.1; exact (f a (by simp) t).elim
      · exact (d k).elim
    · refine (ih (T := fun i c => T i c ∨ i = j ∧ c = a) (List.nodup_cons.1 n).2 (fun c m z => z.elim (f c (by simp [m])) fun z => ?_) fun w u => ?_).mono
        fun _ S e => e.mono fun i c z => ?_
      · exact (List.nodup_cons.1 n).1 (z.2 ▸ m)
      · rcases u with rfl | u
        exacts [.inl ⟨j, a, rfl, .inr ⟨rfl, rfl⟩⟩, e.mono (fun _ _ => .inl) w u]
      · exact z.elim (fun z => z.elim .inl fun z => .inr ⟨z.1, z.2 ▸ List.mem_cons_self⟩) fun z => .inr ⟨z.1, List.mem_cons_of_mem _ z.2⟩

theorem salts_of (R : Rematch) : Salts := fun p X C C' Q ε ν key τ h F α A t => by
  have := R _ _ _ _ (Kind.law ν) (fun _ => False) (A.serve (twinned C C' Q ν key h) ({}, ({}, {}, {}), t)) fun g =>
    (Walk.serve (Inv := fun s S => Seen (fun j a => s.1.front.stage j (X.batch (.attempt a)) ≠ .fresh) S) (fun x s S e => ?_) A
      (fun _ u => u.elim)).mono fun _ _ _ => trivial
  · rwa [left_serve, right_serve, funext₂ (left_twinned C C' Q ν key h), funext₂ (right_twinned C C' Q ν key h)] at this
  have rest : Walk (fun _ => False) g (diag (plain C C' Q ν key h x s)) S
      fun r S => Seen (fun j a => r.2.1.front.stage j (X.batch (.attempt a)) ≠ .fresh) S :=
    ((walk_diag (reads_plain C C' Q ν key h x s) e).ends ((past_plain C C' Q ν key h x s).via _)).mono fun r S u => u.1.mono fun j a => u.2 j _
  rcases x with z | x
  · exact rest
  cases x with
  | lock j b =>
    simp only [twinned, lockWith]
    split_ifs with c
    swap
    · exact e
    have mem {a} (m : a ∈ X.leaves b j) : X.batch (.attempt a) = b := by
      obtain ⟨y, u, v⟩ := List.mem_filterMap.1 (List.mem_filter.1 m).1
      cases y <;> cases v
      exact ((F.ok.items b).2 _).1 u
    have n : (X.leaves b j).Nodup := ((F.ok.items b).1.filterMap fun y z a u v => by cases y <;> cases z <;> cases u <;> cases v; rfl).filter _
    refine Walk.bind ((walk_rows j _ n (fun a m z => z (mem m ▸ c.2.1)) e).mono fun rows S e => Walk.bind ((walk_diag (reads_table _) e).mono fun r S e => ?_))
    refine e.mono fun i a z => z.elim (past_move s.1.front j b (s := .locked) nofun i _) ?_
    rintro ⟨rfl, m⟩
    show (s.1.front.move i b .locked).stage i _ ≠ _
    rw [RobustTables.Pairs.move_stage, if_pos ⟨rfl, mem m⟩]; nofun
  | _ => exact rest

end RobustTables.Ahead.Feigned
