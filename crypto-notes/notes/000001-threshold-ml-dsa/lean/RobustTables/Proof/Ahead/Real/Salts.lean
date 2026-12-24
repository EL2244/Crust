import RobustTables.Proof.Ahead.Real.Defs

/-! # The salts of a lock may be read from cells -/
noncomputable section
namespace RobustTables.Ahead.RealGame
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores.Wire.Locks (Reads)

section General
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {D : Q' → Prop}
theorem via_list (e : (x : Q) → Prog Q' R' (R x)) (f : α → Prog Q R β) (l : List α) : (l.mapM f).via e = l.mapM fun a => (f a).via e := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, via_bind, via_pure, ih]
theorem reads_via {e : (x : Q) → Prog Q' R' (R x)} (h : ∀ x, Reads D (e x)) (q : Prog Q R α) : Reads D (q.via e) := by
  induction q with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact Reads.bind (p := e x) (h x) ih
theorem reads_serve {k : (x : Q) → σ → Prog Q' R' (R x × σ)} (h : ∀ x s, Reads D (k x s)) (q : Prog Q R α) (s : σ) : Reads D (q.serve k s) := by
  induction q generalizing s with
  | ret a => trivial
  | draw l f ih => exact fun b => ih b s
  | ask x f ih => exact Reads.bind (p := k x s) (h x s) fun r => ih r.1 r.2
theorem reads_each {n : ℕ} {f : Fin n → Prog Q' R' α} (h : ∀ i, Reads D (f i)) : Reads D (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
end General

variable {p : Profile} {X : Firm p} (C C' : Finset p.Party) (Q : ℕ) {τ : Type} (h : (x : Bytes) → τ → PMF (Out × τ))

/-! ## The lock under a change of calls -/
section Via
variable {Z Z' : Type} {Y : Z → Type} {Y' : Z' → Type} (e : (z : Z) → Prog Z' Y' (Y z)) (tb : (z : X.Early) → Prog Z Y z.Val)
theorem via_remake (A : Mat) (a : Name) (j : p.Party) (c : X.Claimed) : (remake tb A a j c).via e = remake (fun z => (tb z).via e) A a j c := by
  simp only [remake, via_bind, via_each, via_ite, via_pure]
theorem via_lockBy (ks : Name → Prog Z Y X.Keys) (src : p.Party → Name → Prog Z Y Salt) (key : Key) (j b) (F : X.Front) (V : Vault p) :
    (lockBy C C' tb ks src key j b F V).via e =
      lockBy C C' (fun z => (tb z).via e) (fun a => (ks a).via e) (fun j a => (src j a).via e) key j b F V := by
  simp only [lockBy, via_ite, via_bind, via_list, via_remake, via_pure]
end Via
theorem move_lock (key : Key) (j b) (F : X.Front) (W : X.Held) (V : Vault p) : move C C' Q key (.lock j b) (F, W, V) =
    (fun r => (r.1, r.2, W, V)) <$> lockBy C C' early keysOf (fun _ _ => sample (unif Salt)) key j b F V := by
  simp only [Firm.move, lockBy, truth, bind_map_left]
  split_ifs
  · simp only [_root_.map_bind]; rfl
  · rfl
theorem spread_lock (key : Key) (j b) (F : X.Front) (V : Vault p) (t : τ) :
    spread h false (lockBy C C' early keysOf (fun _ _ => sample (unif Salt)) key j b F V) t =
      (·, t) <$> lockBy C C' table allKeys (fun _ _ => sample (unif Salt)) key j b F V := by
  let base : Prog X.Ahead Firm.Ahead.Val _ := lockBy C C' (fun z => call (R := Firm.Ahead.Val) (.inl z)) (fun a => call (R := Firm.Ahead.Val) (.inr a))
    (fun _ _ => sample (unif Salt)) key j b F V
  let e : (z : X.Ahead) → Code X z.Val := fun | .inl z => table z | .inr a => allKeys a
  have a : lockBy C C' early keysOf (fun _ _ => sample (unif Salt)) key j b F V = base.via fun z => own (V := Firm.Ahead.Val) z := by
    rw [via_lockBy]; simp only [via_call, via_sample]; rfl
  have b : lockBy C C' table allKeys (fun _ _ => sample (unif Salt)) key j b F V = base.via e := by
    rw [via_lockBy]; simp only [via_call, via_sample]; rfl
  rw [a, b, spread, serve_via, ← serve_still]
  congr 1; funext z t
  rcases z with z | a <;> exact serve_call _ _ _

/-! ## The host on pairs -/
abbrev Paired (X : Firm p) := Prog (Twin (Kind X) (Spot X)) fun w => w.1.Val
/-- On the left a salt is drawn, and on the right it is read from its cell. -/
def both (key : Key) : (x : Bytes ⊕ X.Move) → X.State × τ → Paired X (Two (fun _ => Out) Firm.Move.Reply x × X.State × τ)
  | .inl z, s => (fun r => (r.1, s.1, r.2)) <$> sample (h z s.2)
  | .inr (.lock j b), s => (fun r => (r.1, (r.2, s.1.2), s.2)) <$> lockBy C C' (fun z => diag (table z)) (fun a => diag (allKeys a))
      (fun j a => twin (Y := Kind.Val) .salt none (some (.salt j a))) key j b s.1.1 s.1.2.2
  | .inr x, s => (fun r => (r.1.1, r.1.2, r.2)) <$> diag (spread h false (move C C' Q key x s.1) s.2)
variable (ν : Shares → PMF Pair)
theorem right_both (key : Key) (x) (s : X.State × τ) : right (Kind.law ν) (both C C' Q h key x s) = salted C C' Q h key x s := by
  rcases x with z | x
  · rfl
  cases x with
  | lock j b =>
    simp only [both, salted, right_map]
    congr 1
    refine (via_lockBy ..).trans ?_
    exact congr (congr (congr (congr (congr (congr (congr (congrArg _ (funext fun z => right_diag _ _)) (funext fun a => right_diag _ _))
      (funext fun j => funext fun a => right_twin _ _ _ _)) rfl) rfl) rfl) rfl) rfl
  | _ => simp only [both, salted, right_map, right_diag]
theorem left_both (key : Key) (x : X.Move) (s : X.State × τ) : left (Kind.law ν) (both C C' Q h key (.inr x) s) =
    (fun r => (r.1.1, r.1.2, r.2)) <$> spread h false (move C C' Q key x s.1) s.2 := by
  cases x with
  | lock j b =>
    obtain ⟨⟨F, W, V⟩, t⟩ := s
    have a := spread_lock C C' h key j b F V t
    simp only [spread] at a
    simp only [both, left_map, move_lock, spread, serve_map, a, Functor.map_map]
    congr 1
    refine (via_lockBy ..).trans ?_
    exact congr (congr (congr (congr (congr (congr (congr (congrArg _ (funext fun z => left_diag _ _)) (funext fun a => left_diag _ _))
      (funext fun j => funext fun a => left_twin _ _ _ _)) rfl) rfl) rfl) rfl) rfl
  | _ => simp only [both, left_map, left_diag]
theorem spread_played {α : Type} (key : Key) (A : X.Player α) (t : τ) : spread h false (played C C' Q key A) t =
    (fun r => ((r.1, r.2.1), r.2.2)) <$> left (Kind.law ν) (A.serve (both C C' Q h key) (({}, {}, {}), t)) := by
  rw [left_serve, spread, played, serve_serve_pair]
  congr 2; funext x s
  rcases x with z | x
  · rfl
  · exact (left_both C C' Q h ν key x s).symm

/-! ## A preparer locks once -/
theorem move_stage (F : X.Front) (j b s l n) : (F.move j b s).stage l n = if l = j ∧ n = b then s else F.stage l n := by
  by_cases e : l = j <;> simp [Front.move, e, update_apply]
/-- No stage turns fresh again. -/
def Later (F F' : X.Front) : Prop := ∀ j b, F'.stage j b = .fresh → F.stage j b = .fresh
theorem later_move (F : X.Front) (j b) {s : Firm.Stage} (n : s ≠ .fresh) : Later F (F.move j b s) := fun l c e => by
  rw [move_stage] at e; split_ifs at e
  exacts [absurd e n, e]
theorem later_note (F : X.Front) (made : Set Item) (x : X.Move) : Later F (F.note made x) := by
  cases x with
  | name y m n => simp only [Front.note]; split_ifs <;> exact fun _ _ e => e
  | spoil b => simp only [Front.note]; split_ifs <;> exact fun _ _ e => e
  | ready j b => simp only [Front.note]; split_ifs; exacts [later_move F j b nofun, fun _ _ e => e]
  | pass j b K => simp only [Front.note]; split_ifs; exacts [later_move F j b nofun, fun _ _ e => e]
  | dismiss j b => exact later_move F j b nofun
  | late x =>
    cases x with
    | call x named =>
      cases x with
      | restart j =>
        intro l n e
        by_cases c : l = j
        · subst c; simp only [Front.note, update_self] at e; split_ifs at e with u; exact u
        · exact (congrFun (update_of_ne c ..) n).symm.trans e
      | _ => exact fun _ _ e => e
    | _ => exact fun _ _ e => e
  | _ => exact fun _ _ e => e
theorem move_late (key : Key) (x : X.Step) (F W V) : (∃ y, Firm.move C C' Q key (.late x) (F, W, V) = pure (y, F, W, V)) ∨
    Firm.move C C' Q key (.late x) (F, W, V) = (fun r => (r.1, F.note ∅ (.late x), r.2)) <$> lift (step C C' Q key x (W, V)) := by
  cases x with
  | call x named => cases x <;> first | exact .inr rfl | exact .inl ⟨_, rfl⟩
  | _ => exact .inr rfl
theorem later_all (key : Key) (x : X.Move) (s : X.State) (n : ∀ j b, x ≠ .lock j b) : Ends (fun r => Later s.1 r.2.1) (move C C' Q key x s) := by
  obtain ⟨F, W, V⟩ := s
  have any {α β : Type} {P : β → Prop} (q : X.Whole α) {f : α → β} (e : ∀ a, P (f a)) : Ends P (f <$> q) := Ends.map ((Ends.all q).mono fun a _ => e a)
  cases x with
  | lock j b => exact absurd rfl (n j b)
  | ask | keys | judge => exact any _ fun _ _ _ e => e
  | shown => exact fun _ _ e => e
  | name y m k => exact later_note F _ (.name y m k)
  | spoil b => exact later_note F ∅ (.spoil b)
  | ready j b => exact later_note F ∅ (.ready j b)
  | pass j b K => exact later_note F ∅ (.pass j b K)
  | dismiss j b => exact later_note F ∅ (.dismiss j b)
  | hold | audit | sums | single => simp only [Firm.move]; split_ifs; exacts [any _ fun _ _ _ e => e, fun _ _ e => e]
  | commit j a =>
    simp only [Firm.move]
    by_cases c : F.MayHold j (.attempt a) ∧ W.desk.Waits j a
    · rw [if_pos c]
      refine Ends.bind (Ends.all _) fun r _ => ?_
      show Later F _
      split_ifs <;> exact fun _ _ e => e
    · rewrite [if_neg c]; exact fun _ _ e => e
  | late x =>
    rcases move_late C C' Q key x F W V with ⟨y, e⟩ | e <;> rw [e]
    exacts [fun _ _ e => e, any _ fun _ => later_note F ∅ (.late x)]

/-- Each pair reads one cell that holds no salt, or stands for the salt of a leaf in `U`. -/
def Used (U : Set (p.Party × Name)) (S : Set (Twin (Kind X) (Spot X))) : Prop :=
  ∀ w ∈ S, (∃ i, w.2 = (some i, some i) ∧ ∀ j a, i ≠ .salt j a) ∨ ∃ y ∈ U, w.2 = (none, some (.salt y.1 y.2))
def Unsalted (c : Cell X) : Prop := ∀ j a, c.2 ≠ .salt j a
variable {C C' Q h ν} {U U' : Set (p.Party × Name)} {S : Set (Twin (Kind X) (Spot X))} {g : Values X}
theorem Used.mono (u : Used U S) (m : U ⊆ U') : Used U' S := fun w hw => (u w hw).imp_right fun ⟨y, a, b⟩ => ⟨y, m a, b⟩
theorem walk_plain {α : Type} {q : Code X α} (r : Reads Unsalted q) (u : Used U S) : Walk (fun _ => False) g (diag q) S fun _ S => Used U S :=
  Walk.diag (D := Unsalted) (J := Used U) (fun c S d u => ⟨fun w hw _ => by
    obtain ⟨k, a, b⟩ := w
    rcases u _ hw with ⟨i, e, -⟩ | ⟨y, -, e⟩ <;> cases e
    · exact Iff.rfl
    · exact ⟨fun x => (nomatch x.1), fun x => absurd (Option.some.inj x.1) (d _ _)⟩,
    fun w hw => hw.elim (fun e => .inl ⟨c.2, by rw [e], d⟩) (u w)⟩) r u
theorem walk_salt {j a} (n : (j, a) ∉ U) (u : Used U S) : Walk (fun _ => False) g (twin (Y := Kind.Val) .salt none (some (.salt j a))) S
    fun _ S => Used (insert (j, a) U) S := by
  refine ⟨fun w hw _ => ⟨fun x => absurd rfl x.2, fun x => ?_⟩, False.elim, fun _ _ w hw => ?_⟩
  · rcases u w hw with ⟨i, e, d⟩ | ⟨y, m, e⟩ <;> rw [e] at x
    · exact absurd (Option.some.inj x.1).symm (d j a)
    · obtain ⟨l, c⟩ := y
      cases x.1; exact absurd m n
  · exact hw.elim (fun e => .inr ⟨(j, a), Set.mem_insert .., by rw [e]⟩) (u.mono (Set.subset_insert ..) w)
theorem reads_table (z : X.Early) : Reads Unsalted (table z) := ⟨nofun, fun _ => trivial⟩
theorem reads_keys (a : Name) : Reads Unsalted (allKeys (X := X) a) := Reads.map _ (reads_each fun _ => And.intro nofun fun _ => trivial)
theorem reads_spread {β : Type} (c : X.Whole β) (t : τ) : Reads Unsalted (spread h false c t) := by
  refine reads_serve (fun x t => ?_) c t
  rcases x with (⟨x | z⟩ | z) | z | a
  · exact fun _ => trivial
  · refine Reads.map _ ?_
    rcases z with _ | ⟨_ | _ | _⟩ | _ | _ <;> exact ⟨nofun, fun _ => trivial⟩
  · exact ⟨nofun, fun _ => trivial⟩
  · exact (reads_table z).map _
  · exact (reads_keys a).map _
theorem walk_remake (A : Mat) (a : Name) (j : p.Party) (c : X.Claimed) (u : Used U S) :
    Walk (fun _ => False) g (remake (fun z => diag (table z)) A a j c) S fun _ S => Used U S := by
  have e : remake (fun z => diag (table z)) A a j c = diag (remake table A a j c) := (via_remake _ table A a j c).symm
  have e' : remake table A a j c = (remake (call (R := Early.Val)) A a j c).via table := by rw [via_remake]; simp only [via_call]
  rw [e]; exact walk_plain (e' ▸ reads_via reads_table _) u
theorem walk_rows {β : Type} {j : p.Party} {f : Name → Paired X β}
    (one : ∀ a U S, (j, a) ∉ U → Used U S → Walk (fun _ => False) g (f a) S fun _ S => Used (insert (j, a) U) S)
    (l : List Name) (d : l.Nodup) (n : ∀ a ∈ l, (j, a) ∉ U) (u : Used U S) :
    Walk (fun _ => False) g (l.mapM f) S fun _ S => Used (U ∪ {y | y.1 = j ∧ y.2 ∈ l}) S := by
  induction l generalizing U S with
  | nil => exact u.mono Set.subset_union_left
  | cons a l ih =>
    rw [List.mapM_cons]
    obtain ⟨d₁, d₂⟩ := List.nodup_cons.1 d
    refine Walk.bind ((one a U S (n a List.mem_cons_self) u).mono fun _ S u => Walk.bind ((ih d₂ (fun c m x => ?_) u).mono fun _ S u => u.mono ?_))
    · rcases x with x | x
      · cases x; exact d₁ m
      · exact n c (List.mem_cons_of_mem _ m) x
    · rintro y ((rfl | x) | x)
      exacts [.inr ⟨rfl, List.mem_cons_self⟩, .inl x, .inr ⟨x.1, List.mem_cons_of_mem _ x.2⟩]
theorem leaves_batch {ε : ℝ} (ok : X.Ok ε) {b j a} (m : a ∈ X.leaves b j) : X.batch (.attempt a) = b := by
  obtain ⟨y, hy, e⟩ := List.mem_filterMap.1 (List.mem_filter.1 m).1
  cases y <;> cases e
  exact ((ok.items b).2 _).1 hy
theorem leaves_nodup {ε : ℝ} (ok : X.Ok ε) (b j) : (X.leaves b j).Nodup :=
  ((ok.items b).1.filterMap fun y y' a e e' => by cases y <;> cases e; cases y' <;> cases e'; rfl).filter _
/-- The leaves whose batch is past the first stage. -/
def past (F : X.Front) : Set (p.Party × Name) := {y | F.stage y.1 (X.batch (.attempt y.2)) ≠ .fresh}
theorem Later.past {F F' : X.Front} (l : Later F F') : past F ⊆ past F' := fun _ m e => m (l _ _ e)
theorem walk_both {ε : ℝ} (ok : X.Ok ε) (key : Key) (x) (s : X.State × τ) (u : Used (past s.1.1) S) :
    Walk (fun _ => False) g (both C C' Q h key x s) S fun r S => Used (past r.2.1.1) S := by
  rcases x with z | x
  · exact fun _ _ => u
  have other (n : ∀ j b, x ≠ .lock j b) : Walk (fun _ => False) g
      ((fun r => (r.1.1, r.1.2, r.2)) <$> diag (spread h false (move C C' Q key x s.1) s.2)) S fun r S => Used (past r.2.1.1) S :=
    Walk.map (((walk_plain (reads_spread _ _) u).ends (((later_all C C' Q key x s.1 n).serve _ _).via _)).mono fun _ _ e => e.1.mono (Later.past e.2))
  cases x with
  | lock j b =>
    refine Walk.map ?_
    unfold lockBy; split_ifs with m
    swap
    · exact u
    refine Walk.bind ((walk_rows (j := j) (U := past s.1.1) (fun a U S n u => ?_) _ (leaves_nodup ok b j)
      (fun a e x => x (by rw [leaves_batch ok e]; exact m.2.1)) u).mono
      fun rows S u => Walk.bind ((walk_plain (reads_table _) u).mono fun _ S u => u.mono ?_))
    · exact Walk.bind ((walk_plain (reads_keys a) u).mono fun _ S u => Walk.bind ((walk_remake _ _ _ _ u).mono fun _ S u =>
        Walk.bind ((walk_salt n u).mono fun _ S u => Walk.bind ((walk_plain (reads_table _) u).mono fun _ S u => u))))
    · rintro y (x | ⟨rfl, x⟩)
      · exact Later.past (later_move s.1.1 j b (s := .locked) nofun) x
      · intro e
        have : (s.1.1.move y.1 b .locked).stage y.1 (X.batch (.attempt y.2)) = .fresh := e
        rw [move_stage, if_pos ⟨rfl, leaves_batch ok x⟩] at this; cases this
  | _ => exact other nofun

theorem salts_of (r : Rematch) (f : Flat) : Salts := fun p X C C' Q ε ν key α A τ h t F => by
  have e := r _ _ _ _ (Kind.law ν) (fun _ => False) (A.serve (both C C' Q h key) (({}, {}, {}), t)) fun g =>
    (Walk.serve (Inv := fun s S => Used (past s.1.1) S) (fun x s _ u => walk_both F.ok key x s u) A fun _ m => m.elim).mono fun _ _ _ => trivial
  rw [f p X ν τ _ h false, spread_played C C' Q h ν, drawn, Common.lazy_map, e, right_serve]
  simp only [right_both]

end RobustTables.Ahead.RealGame
