import Graupel.Keygen.Links.Proof.SplitTied
import Graupel.Keygen.Links.Proof.SplitSeat
/-! # One session of the later rounds on both sides, where the key stores differ in the names of keys alone -/
noncomputable section
namespace Graupel.Keygen.Links.Split
open Classical Function Common Common.Channels Whole
variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Joint (Program.setup T N C R)} {loads : Table → Prop} {E : Evaluator} {F : Primitives E}
  {c rd : Side J → Prop} {n n' : Party → Party → Option Party} {s : J.late.Name} {i j : Party} {w w' : Ring J.late}

def Rings (n n' : Party → Party → Option Party) (w w' : Ring J.late) : Prop := w.names = n ∧ w' = { w with names := n' }
/-- On the left i names its keys by itself, and on the right by its markers. -/
def Names (c : Side J → Prop) (s : J.late.Name) (i : Party) (n n' : Party → Party → Option Party) : Prop :=
  ∀ j, j ≠ i → j ∉ C → n i j = some i ∧ n' i j = mark c s i j
theorem sorted (i j : Party) : (min i j, max i j) = (min (min i j) (max i j), max (min i j) (max i j)) := by
  rw [min_eq_left min_le_max, max_eq_right min_le_max]
theorem swapped (i j : Party) : (min i j, max i j) = (min j i, max j i) := by rw [min_comm, max_comm]
theorem stream_low (hn : Names c s i n n') (e : Rings n n' w w') (ne : j ≠ i) {x : Input J.late.Name J.late.Hist} (hs : x.2.2.name = s)
    (hx : (min i j, max i j) = (min x.1 x.2.1, max x.1 x.2.1)) : Low c rd Eq (w.stream C i j x) (w'.stream C i j x) := by
  obtain ⟨rfl, rfl⟩ := e
  refine .ite (fun _ => .pure rfl) fun h => ?_
  have := pair_step (c := c) (rd := rd) ne hs hx
  rwa [← (hn j ne h).1, ← (hn j ne h).2] at this
theorem share_low (hn : Names c s i n n') (e : Rings n n' w w') (ι) {h : J.late.Hist} (hs : h.1 = s) :
    Low c rd Eq (w.zeroShare N C i ι h) (w'.zeroShare N C i ι h) :=
  .same (.each fun j => .ite (fun q => .same (stream_low hn e q.2 hs (sorted i j)) fun _ => rfl) fun _ => .pure rfl) fun _ => rfl
/-- Calls that read no key. -/
def Bare : (Oracle ⊕ Stream) ⊕ Prim J.late → Prop | .inl _ | .inr (.G _) => True | _ => False
theorem bare_low (x) (w w' : Ring J.late) (hx : Bare x) (e : Rings n n' w w') :
    Low c rd (fun r r' => r.1 = r'.1 ∧ Rings n n' r.2 r'.2) (below J.late N C x w) (below J.late N C x w') := by
  rcases x with z | x
  · exact Along.same (pub_step (.inl z)) fun _ => ⟨rfl, e⟩
  cases x <;> first | exact hx.elim | exact Along.same (pub_step (.inr _)) fun _ => ⟨rfl, e⟩
theorem fit_low (hn : Names c s i n n') (x) (w w' : Ring J.late) (hx : Fit s i x) (e : Rings n n' w w') :
    Low c rd (fun r r' => r.1 = r'.1 ∧ Rings n n' r.2 r'.2) (below J.late N C x w) (below J.late N C x w') := by
  rcases x with z | x
  · exact bare_low (.inl z) w w' trivial e
  cases x with
  | link => exact hx.elim
  | pad => obtain ⟨rfl, h⟩ := hx; exact Along.same (share_low hn e _ h) fun _ => ⟨rfl, e⟩
  | tag | encrypt => obtain ⟨rfl, ne, h⟩ := hx; exact Along.same (stream_low hn e ne h rfl) fun _ => ⟨rfl, e⟩
  | test | decrypt => obtain ⟨rfl, ne, h⟩ := hx; exact Along.same (stream_low hn e ne h (swapped ..)) fun _ => ⟨rfl, e⟩
  | point _ _ sends =>
    obtain ⟨rfl, ne, h⟩ := hx
    cases sends
    exacts [Along.same (stream_low hn e ne h (swapped ..)) fun _ => ⟨rfl, e⟩, Along.same (stream_low hn e ne h rfl) fun _ => ⟨rfl, e⟩]
  | stored => obtain ⟨rfl, ne, h⟩ := hx; exact Along.same (stream_low hn e ne h (sorted ..)) fun _ => ⟨rfl, e⟩
  | masks | errors | coinKey => exact Along.same (coin_step _) fun _ => ⟨rfl, e⟩
  | G x => exact bare_low (.inr (.G x)) w w' trivial e
  | reveal => exact .pure ⟨by rw [e.2], e⟩
  | vow k h x =>
    obtain ⟨rfl, h⟩ := hx
    have z := share_low (rd := rd) hn e 31 h
    obtain ⟨rfl, rfl⟩ := e
    simp only [below, Ring.answer]
    split
    · exact .pure ⟨rfl, rfl, rfl⟩
    · exact z.seq fun _ => (coin_step _).seq fun _ => (pub_step (.inr _)).seq fun _ => .pure ⟨rfl, rfl, rfl⟩
/-- A pad reads with all honest peers. -/
theorem pad_reads (hn : Names c s i w.names n') (ι) {h : J.late.Hist} (hs : h.1 = s) (x) (u : Left J) :
    ∀ r ∈ (lawWith (R := Z.Ans) low (below J.late N C (.inr (.pad i ι h x)) w) u).support,
      ∀ j, j ≠ i → j ∉ C → ∀ k ∈ pairIn s i j, r.2.1.read (k, decide (j < i)) := by
  intro r hr j ne hj k hk
  obtain ⟨a, ha, rfl⟩ := mem_lawWith_map.1 hr
  obtain ⟨b, hb, rfl⟩ := mem_lawWith_map.1 ha
  refine each_all (g := low) (A := fun j (u : Left J) => Peer N i j → j ∉ C → ∀ k ∈ pairIn s i j, u.1.read (k, decide (j < i)))
    (fun j x u a r hr p q k hk => (left_grows _ u r hr).2 _ (a p q k hk)) (fun j u r hr p q => ?_) u b hb j ⟨?_, ne⟩ hj k hk
  · rw [if_pos p] at hr
    obtain ⟨d, hd, rfl⟩ := mem_lawWith_map.1 hr
    rw [Ring.stream, if_neg q, (hn j p.2 q).1] at hd
    exact pair_reads (x := (min i j, max i j, .pad ι h)) p.2 hs (sorted i j) u d (lawWith_call (R := Z.Ans) low _ u ▸ hd)
  · by_contra l
    simp only [pairIn, Option.mem_def, dif_neg fun a : i.val < N ∧ j.val < N => l a.2, reduceCtorEq] at hk

/-- The party i has its keys, and each of its sides toward an honest peer has read. -/
def Linked (c rd : Side J → Prop) (s : J.late.Name) (n n' : Party → Party → Option Party) (i : Party) (p : Seat J.late) : Prop :=
  Seated s p ∧ Names c s i n n' ∧ ∀ j, j ≠ i → j ∉ C → ∀ k ∈ pairIn s i j, rd (k, decide (j < i))
def Seats (c rd : Side J → Prop) (s : J.late.Name) (n n' : Party → Party → Option Party) (p : Party → Seat J.late) : Prop :=
  ∀ i ∈ honest N C, (p i).me = i ∧ ((p i).round = 22 ∨ Linked c rd s n n' i (p i))
theorem Seats.put {p} (h : Seats c rd s n n' p) {q : Seat J.late} (hq : q.me = i ∧ (q.round = 22 ∨ Linked c rd s n n' i q)) :
    Seats c rd s n n' (update p i q) := fun k hk => by
  by_cases e : k = i
  · subst e; rwa [update_self]
  · rw [update_of_ne e]; exact h k hk
theorem Seats.mono {p rd'} (h : Seats c rd s n n' p) (le : ∀ t, rd t → rd' t) : Seats c rd' s n n' p :=
  fun k hk => ⟨(h k hk).1, (h k hk).2.imp_right fun l => ⟨l.1, l.2.1, fun j a b x hx => le _ (l.2.2 j a b x hx)⟩⟩
theorem mark_congr {c' : Side J → Prop} (h : ∀ k ∈ pairIn s i j, c (k, decide (j < i)) ↔ c' (k, decide (j < i))) : mark c s i j = mark c' s i j :=
  if_congr (exists_congr fun x => and_congr_right (h x)) rfl rfl
theorem Seats.cuts {p} (h : Seats c rd s n n' p) {t} (ht : ¬ rd t) : Seats (fun x => c x ∨ x = t) rd s n n' p :=
  fun k hk => ⟨(h k hk).1, (h k hk).2.imp_right fun l => ⟨l.1, fun j a b => ⟨(l.2.1 j a b).1, (l.2.1 j a b).2.trans (mark_congr
    fun x hx => (or_iff_left fun e : (x, decide (j < k)) = t => ht (e ▸ l.2.2 j a b x hx)).symm)⟩, l.2.2⟩⟩
variable (F) in
def Sess (c rd : Side J → Prop) (s : J.late.Name) (y y' : Floor J.late T N F × Ring J.late) : Prop :=
  y.1 = y'.1 ∧ ∃ n n', Rings n n' y.2 y'.2 ∧ Seats c rd s n n' y.1.1
/-- A step after which more sides have read. -/
def Grow (c rd : Side J → Prop) {α β : Type} (P : (Side J → Prop) → α → β → Prop) (p : Prog (Z J) Z.Ans α) (p' : Prog (Z J) Z.Ans β) : Prop :=
  ∀ u v, Tied c rd u v → Cp (fun r r' => ∃ rd', (∀ t, rd t → rd' t) ∧ P rd' r.1 r'.1 ∧ Tied c rd' r.2 r'.2)
    (lawWith (R := Z.Ans) low p u) (lawWith (R := Z.Ans) low' p' v)
theorem Low.grow {α β : Type} {P : (Side J → Prop) → α → β → Prop} {p p'} (h : Low c rd (P rd) p p') : Grow c rd P p p' :=
  fun u v t => (h u v t).imp fun _ _ e => ⟨rd, fun _ => id, e⟩
theorem Grow.map {α β γ δ : Type} {P : (Side J → Prop) → α → β → Prop} {P' : (Side J → Prop) → γ → δ → Prop} {p p'} {f : α → γ} {f' : β → δ}
    (h : Grow c rd P p p') (k : ∀ rd' a b, (∀ t, rd t → rd' t) → P rd' a b → P' rd' (f a) (f' b)) : Grow c rd P' (f <$> p) (f' <$> p') :=
  fun u v t => (h u v t).seq fun _ _ ⟨rd', le, e, t⟩ => Coupled.pure ⟨rd', le, k _ _ _ le e, t⟩

def IsBegin : Call J.late T N F → Prop | .inr (.inr (.inr (_, .begin ..))) => True | _ => False
theorem plain_low {x : Call J.late T N F} (hx : ¬ IsBegin x) {y y'} (e : Sess F c rd s y y') :
    Low c rd (fun r r' => r.1 = r'.1 ∧ Sess F c rd s r.2 r'.2) ((wire J.late T N C loads F).answer x y) ((wire J.late T N C loads F).answer x y') := by
  obtain ⟨⟨p, g, l⟩, w⟩ := y; obtain ⟨_, w'⟩ := y'
  obtain ⟨rfl, n, n', e, h⟩ := e
  have run {G} (low : ∀ x w w', G x → Rings n n' w w' → Low c rd (fun r r' => r.1 = r'.1 ∧ Rings n n' r.2 r'.2)
      (below J.late N C x w) (below J.late N C x w')) (only : Only G (front J.late T N C loads F x (p, g, l)))
      (ends : Leaves (fun r => Seats c rd s n n' r.2.1) (front J.late T N C loads F x (p, g, l))) :
      Low c rd (fun r r' => r.1 = r'.1 ∧ Sess F c rd s r.2 r'.2) ((wire J.late T N C loads F).answer x ((p, g, l), w))
        ((wire J.late T N C loads F).answer x ((p, g, l), w')) :=
    ((Along.serve low (.of_only only) e).leaves (leaves_serve ends _ _)).map fun a b ⟨⟨q, r⟩, t⟩ =>
      ⟨congrArg (·.1) q, congrArg (·.2) q, n, n', r, t⟩
  rcases x with x | z | x | ⟨i, o⟩
  · exact run bare_low (only_ite (fun _ => .map _ (Only.via (fun _ _ => by exact ⟨trivial, fun _ => trivial⟩) (.all _))) fun _ => trivial)
      (leaves_ite (fun _ => leaves_bind _ fun _ => h) fun _ => h)
  · exact run bare_low ⟨trivial, fun _ => trivial⟩ fun _ => h
  · exact run bare_low ⟨trivial, fun _ => trivial⟩ fun _ => h
  cases o with
  | begin => exact (hx trivial).elim
  | reply x sealed tags =>
    by_cases hi : i ∈ honest N C
    swap; · exact run bare_low (only_ite (fun _ => trivial) fun a => (a hi).elim) (leaves_ite (fun _ => h) fun a => (a hi).elim)
    obtain ⟨me, idle | k⟩ := h i hi
    · refine run bare_low (only_ite (fun _ => trivial) fun _ => ?_) (leaves_ite (fun _ => h) fun _ => ?_) <;> rw [reply_idle idle]
      exacts [trivial, h.put (h i hi)]
    · exact run (fit_low k.2.1) (only_ite (fun _ => trivial) fun _ => .map _ (by have := only_reply (T := T) (N := N) (loads := loads) k.1 x sealed tags; rwa [me] at this))
        (leaves_ite (fun _ => h) fun _ => leaves_map (leaves_imp (leaves_reply k.1 ..) fun _ a => h.put ⟨a.1.trans me, .inr ⟨a.2, k.2⟩⟩))
theorem begin_step {p : Seat J.late} (idle : p.round = 22) (past keys) (e : Rings n n' w w') :
    let m := update n p.me fun _ => some p.me; let m' := update n' p.me (mark c s p.me)
    Grow c rd (fun rd' r r' => r.1 = r'.1 ∧ Rings m m' r.2 r'.2 ∧ r.1.2.2.me = p.me ∧ Linked c rd' s m m' p.me r.1.2.2)
      ((p.step T N loads (.begin s past (fun _ => some p.me) keys)).serve (below J.late N C) w)
      ((p.step T N loads (.begin s past (mark c s p.me) keys)).serve (below J.late N C) w') := by
  intro m m' u v t
  have hn : Names c s p.me m m' := fun j _ _ => by simp only [m, m', update_self, and_self]
  have e₁ : Rings m m' { w with names := update w.names p.me fun _ => some p.me, keys := update w.keys p.me keys }
      { w' with names := update w'.names p.me (mark c s p.me), keys := update w'.keys p.me keys } := by
    obtain ⟨rfl, rfl⟩ := e; exact ⟨rfl, rfl⟩
  rw [step_begin idle, step_begin idle]
  simp only [prim, ← call.eq_1, serve_seq, serve_map, serve_call, below, Ring.answer, pure_bind]
  refine (Along.serve (fit_low hn) (.of_only only_drawing) e₁ u v t).seq ?_
  rintro ⟨⟨f, w⟩, u⟩ ⟨⟨_, w'⟩, v⟩ ⟨⟨rfl, e⟩, t⟩
  refine Cp.seq ((fit_low hn (.inr (.pad p.me 23 (s, past.map .inl) _)) w w' ⟨rfl, rfl⟩ e u v t).left (pad_reads (e.1 ▸ hn) _ rfl _ u)) ?_
  rintro a b ⟨⟨⟨q, e⟩, t⟩, k⟩
  exact Coupled.pure ⟨a.2.1.read, t.grows, ⟨by dsimp only; erw [q], e, rfl, seated_begun .., hn, k⟩, { t with grows := fun _ => id }⟩
theorem begin_grow (i past keys) {y y'} (e : Sess F c rd s y y') :
    Grow c rd (fun rd' (r r' : Option Message × Floor J.late T N F × Ring J.late) => r.1 = r'.1 ∧ Sess F c rd' s r.2 r'.2)
      ((wire J.late T N C loads F).answer (.inr (.inr (.inr (i, .begin s past (fun _ => some i) keys)))) y)
      ((wire J.late T N C loads F).answer (.inr (.inr (.inr (i, .begin s past (mark c s i) keys)))) y') := by
  obtain ⟨⟨p, g, l⟩, w⟩ := y; obtain ⟨_, w'⟩ := y'
  obtain ⟨rfl, n, n', e, h⟩ := e
  refine Grow.map (P := fun rd' r r' => r.1 = r'.1 ∧ ∃ n n', Rings n n' r.2 r'.2 ∧ Seats c rd' s n n' r.1.2.1) ?_
    fun _ a b _ ⟨q, t⟩ => ⟨congrArg (·.1) q, congrArg (·.2) q, t⟩
  simp only [front]
  split_ifs with hi
  swap; · exact Low.grow (.pure ⟨rfl, n, n', e, h⟩)
  by_cases idle : (p i).round = 22
  swap; · rw [begin_idle idle, begin_idle idle]; exact Low.grow (.pure ⟨rfl, n, n', e, h.put (h i hi)⟩)
  have := begin_step (T := T) (loads := loads) (c := c) (rd := rd) (s := s) idle past keys e
  rw [(h i hi).1] at this
  rw [serve_map, serve_map]
  refine this.map fun rd' a b le ⟨q, e, me, k⟩ => ⟨by rw [q], _, _, e, fun j hj => ?_⟩
  by_cases ji : j = i
  · subst ji; simp only [update_self]; exact ⟨me, .inr k⟩
  · have := h.mono le j hj
    simp only [Linked, Names, update_of_ne ji] at this ⊢
    exact this
end Graupel.Keygen.Links.Split
