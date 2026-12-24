import LargeRobust.Witness.Wire
import LargeRobust.Witness.Met
import LargeFew.Proof.Wire.Fresh.Ends
import Common.LowBits.Proof.Prog

/-! # Each end of the game of Steps is reached on messages

Under fixed functions for the hash and the tables, a list of moves that is given the true keys and votes follows each run of the game of Steps. All its requests to
holders are answered, and calls that need no message count whatever they reply. So no branch of the code on messages refuses where the step goes on. The moves name
zero points and are not computed from messages, and the contents of messages are not read. -/
noncomputable section
namespace LargeRobust.Witness
open Common Common.KeyOnly SeedEngine Finset Function Classical LargeRobust.Wire
open LargeTables (Profile)
variable {p : Profile} {W : Wires p} [Fintype W.E] {R : Rings W} {α β : Type} (H : Bytes → Out) (G : (z : Table R) → z.Val) (C C' : Finset p.Party) (Q : ℕ) (key : Key)

/-- The hash and the tables as functions. -/
def both : (z : Bytes ⊕ Table R) → Two (fun _ => Out) Table.Val z | .inl z => H z | .inr z => G z
/-- A request to a holder is answered. Other calls count whatever they reply. -/
def Answered : (x : Move W) → x.Reply → Prop
  | .hash _, _ | .call _, _ => True
  | .hold .., r | .list .., r | .number .., r | .release .., r | .burn .., r | .dispute .., r | .pass .., r | .finish .., r | .show .., r | .help .., r => r ≠ none
/-- The moves lead from D to D', and each is answered. -/
def Runs : List (Move W) → Desk W → Desk W → Prop
  | [], D, D' => D' = D
  | x :: l, D, D' => ∃ r ∈ (fixed (both H G) (move (R := R) C C' Q key x D)).support, Answered x r.1 ∧ Runs l r.2 D'
def gh (B : Book W) (o : Set (View W)) (r : MoulinTables.Name → Option (Record W)) : Book W := { B with opened := o, records := r }
/-- The desk holds the book but for records and the views of (D2), the vault, and zero points. -/
structure Near (D : Desk W) (B : Book W) (V : Vault W) : Prop where
  book : ∃ o r, D.book = gh B o r
  (vault : D.vault = V) (item : ∀ y, D.names.of y = {}) (later : ∀ z, (D.names.later z).getD {} = {})
variable {H G C C' Q key} {D : Desk W} {B : Book W} {V : Vault W}
theorem Runs.append {l l' : List (Move W)} {D D' D''} (a : Runs H G C C' Q key l D D') (b : Runs H G C C' Q key l' D' D'') : Runs H G C C' Q key (l ++ l') D D'' := by
  induction l generalizing D with
  | nil => cases a; exact b
  | cons x l ih => obtain ⟨r, m, e, a⟩ := a; exact ⟨r, m, e, ih a⟩
def NamesSet (S : Finset p.Party) : Bytes ⊕ Ask W → Prop | .inr (.onP _ _ _ _ T _) | .inr (.onB _ _ _ _ T _) => T = S | _ => True
/-- All tests of points name the set S. -/
def Names' (S : Finset p.Party) : Code W α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Names' S (k b)
  | .ask x k => NamesSet S x ∧ ∀ r, Names' S (k r)
omit [Fintype W.E] in
theorem Names'.bind {c : Code W α} {f : α → Code W β} (a : Names' C' c) (b : ∀ y, Names' C' (f y)) : Names' C' (c >>= f) := by
  induction c with
  | ret y => exact b y
  | draw _ _ ih => exact fun y => ih y (a y)
  | ask _ _ ih => exact ⟨a.1, fun y => ih y (a.2 y)⟩
omit [Fintype W.E] in
theorem names_step (x) : Names' C' (Book.step C C' Q x B) := by
  have map {α β : Type} {c : Code W α} {f : α → β} (a : Names' C' c) : Names' C' (f <$> c) := a.bind fun _ => trivial
  have e {α : Type} {n : ℕ} {f : Fin n → Code W α} (a : ∀ i, Names' C' (f i)) : Names' C' (each n f) := by
    induction n with
    | zero => trivial
    | succ n ih => rw [each_succ]; exact (a 0).bind fun _ => (ih fun i => a i.succ).bind fun _ => trivial
  have hs (z) : Names' C' (hash (W := W) z) := ⟨trivial, fun _ => trivial⟩
  have pu {α : Type} (a : α) : Names' C' (pure a : Code W α) := trivial
  have pk (k l t) : Names' C' (pick (W := W) k l t) := Names'.bind (c := vault _) ⟨trivial, fun _ => trivial⟩ fun _ =>
    Names'.bind (c := digest _ _ _) ((hs _).bind fun _ => (hs _).bind fun _ => pu _) fun _ => map (e fun _ => map
      (Names'.bind (c := _ >>= _) ((hs _).bind fun _ => pu _) fun _ => (hs _).bind fun _ => pu _))
  have mt (j v c P) : Names' C' (Book.meets (W := W) C' j v c P) := by unfold Book.meets; split_ifs; exacts [⟨rfl, fun _ => trivial⟩, trivial]
  have el {α β : Type} (o : Option α) {a : Code W β} {f : α → Code W β} (x : Names' C' a) (y : ∀ z, Names' C' (f z)) : Names' C' (o.elim a f) := by cases o; exacts [x, y _]
  have it {α : Type} {c : Prop} [Decidable c] {a b : Code W α} (x : Names' C' a) (y : Names' C' b) : Names' C' (if c then a else b) := by split_ifs; exacts [x, y]
  have v {z : Ask W} (h : NamesSet C' (.inr z)) : Names' C' (vault z) :=
    ⟨h, fun _ => trivial⟩
  unfold Book.step; split
  swap; · split; exacts [it trivial (map (v trivial)), trivial]
  cases x with
  | nonce | kit | coin => exact it trivial (map (v trivial))
  | commit | finish | help => exact it (map (v trivial)) trivial
  | plus => exact map (v trivial)
  | list => exact it (it (map (v trivial)) trivial) trivial
  | number => exact el _ trivial fun _ => it ((pk ..).bind fun _ => el _ trivial fun _ => el _ trivial fun _ => it (map (v trivial)) trivial) trivial
  | release => exact el _ trivial fun _ => el _ trivial fun _ => it (map (mt ..)) trivial
  | ask => exact el _ trivial fun _ => el _ trivial fun _ => el _ trivial fun _ => it (map (v trivial)) trivial
  | burn => exact it trivial (el _ trivial fun _ => el _ trivial fun _ => it (map (mt ..)) trivial)
  | dispute => exact it (it ((v (z := .toss _) trivial).bind fun _ => (el _ (pu _) fun _ => map (v (z := .number ..) trivial)).bind fun _ => pu _) (map (v trivial))) trivial
  | pass => exact it (map (v rfl)) trivial
  | _ => trivial
theorem mem_booked (item : ∀ y, D.names.of y = {}) (later : ∀ z, (D.names.later z).getD {} = {}) {x J see r}
    (m : r ∈ (lawWith (beside H key) (Book.step C C' Q x (see D.book)) D.vault).support) :
    (r.1.1, ({ D with book := { r.1.2 with votes := fun i => if i ∈ J then r.1.2.votes i else D.book.votes i, opened := D.book.opened }, vault := r.2 } : Desk W)) ∈
      (fixed (both H G) (D.booked (R := R) C C' Q key x J see)).support := by
  rw [Desk.booked, fixed_map]
  refine (PMF.mem_support_map_iff ..).2 ⟨r, ?_, rfl⟩
  have n := names_step (C := C) (C' := C') (Q := Q) (B := see D.book) x
  generalize Book.step C C' Q x (see D.book) = c at m n
  generalize D.vault = V at m
  induction c generalizing V with
  | ret a => exact m
  | draw l k ih => obtain ⟨b, u, w⟩ := (PMF.mem_support_bind_iff ..).1 m; exact (PMF.mem_support_bind_iff ..).2 ⟨b, u, ih b (n b) V w⟩
  | ask z k ih =>
    obtain ⟨b, u, w⟩ := (PMF.mem_support_bind_iff ..).1 m
    show r ∈ (fixed _ (_ >>= _)).support
    rw [fixed_bind]
    refine (PMF.mem_support_bind_iff ..).2 ⟨b, ?_, ih _ (n.2 _) _ w⟩
    rcases z with z | z
    · exact u
    · cases z <;> first | (rw [fixed_sample]; exact u) | (obtain rfl := n.1; simp only [item, later]; exact u)
theorem total {c : With R Bytes (fun _ => Out) α} : ∃ a, a ∈ (fixed (both H G) c).support := PMF.support_nonempty _
theorem mem_onward {ρ : Type} {c : With R Bytes (fun _ => Out) (Option ρ × Desk W)} {u} {r} (m : r ∈ (fixed (both H G) c).support) (s : r.1 ≠ none) :
    ∃ y ∈ (fixed (both H G) (c >>= fun r => onward r u)).support, y.1 ≠ none ∧ y.2 = r.2 := by
  obtain ⟨a, ha⟩ := total (H := H) (G := G) (c := u r.2)
  refine ⟨(some a, r.2), ?_, nofun, rfl⟩
  rw [fixed_bind]
  refine (PMF.mem_support_bind_iff ..).2 ⟨r, m, ?_⟩
  rw [onward, if_pos (Option.isSome_iff_ne_none.2 s), fixed_map]
  exact (PMF.mem_support_map_iff ..).2 ⟨a, ha, rfl⟩
theorem fixed_counted (w j) (S : Finset p.Party) : fixed (both H G) (counted (R := R) (X := Bytes) C w j S fun i => G (.vote w i j)) = .pure S := by
  have e : fixed (both H G) (each p.N fun i => if i ∈ S \ C ∧ i ≠ j then look (R := R) (X := Bytes) (.vote w i j) else pure 0) =
      .pure fun i => if i ∈ S \ C ∧ i ≠ j then G (.vote w i j) else 0 := by
    rw [LowBits.fixed_each, ← LargeFew.Wire.Fresh.each_pure']
    exact congrArg _ (funext fun i => by split_ifs <;> rfl)
  rw [counted, fixed_map, e, PMF.pure_map]
  congr 1; ext i; by_cases a : i ∈ S <;> by_cases b : i ∈ C <;> by_cases c : i = j <;> simp [a, b, c]

variable (H G C C' Q key) in
/-- Some answered moves lead from D to a desk near B' and V', and they hold a request for each new (D2). -/
def Follows (D : Desk W) (B B' : Book W) (V' : Vault W) : Prop := ∃ l D', Runs H G C C' Q key l D D' ∧ Near D' B' V' ∧
  ∀ v ∈ B'.opened, v ∈ B.opened ∨ ∃ j S t, .dispute j v S t ∈ l
theorem stay (h : Near D B V) : Follows H G C C' Q key D B B V := ⟨[], D, rfl, h, fun _ => .inl⟩
theorem by_move (x : Move W) {B' V'} (m : ∃ y ∈ (fixed (both H G) (move (R := R) C C' Q key x D)).support, Answered x y.1 ∧ Near y.2 B' V')
    (o : ∀ v ∈ B'.opened, v ∈ B.opened ∨ ∃ j S t, x = .dispute j v S t) : Follows H G C C' Q key D B B' V' :=
  let ⟨y, a, b, c⟩ := m; ⟨[x], y.2, ⟨y, a, b, rfl⟩, c, fun v e => (o v e).imp_right fun ⟨j, S, t, e⟩ => ⟨j, S, t, by simp [e]⟩⟩
theorem counts_heard {S k w j} (c : B.Counts C S k w) (o r) : (heard j S w (gh B o r)).Counts C S k w :=
  ⟨c.1, fun i hi => by by_cases e : i = j <;> simp [heard, gh, e, (mem_sdiff.1 hi).1]; exact e ▸ c.2 i hi⟩
theorem name_zero {N : Names W} (h : ∀ z, (N.later z).getD {} = {}) (v) (z) : ((N.name v {}).later z).getD {} = {} := by
  simp only [Names.name, update_apply]; split_ifs; exacts [h _, h z]
omit [Fintype W.E] in
theorem ite_map {c : Prop} {i i' : Decidable c} {f : α → β} {a b : Code W β} {a' b' : Code W α} (h : a = f <$> a') (h' : b = f <$> b') :
    @ite _ c i a b = f <$> @ite _ c i' a' b' := by by_cases e : c <;> simp only [e, if_true, if_false, h, h']
theorem ite_map' {c : Prop} {i i' : Decidable c} {f : α → β} {a b : β} {a' b' : α} (h : a = f a') (h' : b = f b') : @ite _ c i a b = f (@ite _ c i' a' b') := by
  by_cases e : c <;> simp only [e, if_true, if_false, h, h']
omit [Fintype W.E] in
theorem meets_still {j v c P z} (m : z ∈ (lawWith (beside H key) (Book.meets (W := W) C' j v c P) V).support) : z.2 = V := by
  unfold Book.meets at m; split_ifs at m
  · rw [vault, lawWith_call] at m; rw [(PMF.mem_support_pure_iff ..).1 m]
  · rw [mem_lawWith_pure.1 m]
set_option maxHeartbeats 1000000 in
attribute [local irreducible] pick in
theorem follows_step (h : Near D B V) (x : Call W) {r} (m : r ∈ (lawWith (beside H key) (Book.step C C' Q x B) V).support) : Follows H G C C' Q key D B r.1.2 r.2 := by
  obtain ⟨B₀, V₀, N⟩ := D
  obtain ⟨⟨o, rc, rfl⟩, rfl, item, later⟩ := id h
  dsimp only at item later m h ⊢
  have bk {x J} {see : Book W → Book W} {r} (m : r ∈ (lawWith (beside H key) (Book.step C C' Q x (see (gh B o rc))) V₀).support) :=
    mem_booked (G := G) (D := ⟨gh B o rc, V₀, N⟩) (J := J) item later m
  have plain (c : Plain x) (e : Book.step C C' Q x (gh B o rc) = (fun y => (y.1, gh y.2 o rc)) <$> Book.step C C' Q x B)
      (s : r.1.2.votes = B.votes ∧ r.1.2.opened = B.opened) : Follows H G C C' Q key ⟨gh B o rc, V₀, N⟩ B r.1.2 r.2 :=
    by_move (.call x) ⟨_, by rw [move, if_pos c]; exact bk (see := id) (r := ((r.1.1, gh r.1.2 o rc), r.2)) (by rw [id, e]; exact mem_lawWith_map.2 ⟨r, m, rfl⟩),
      trivial, ⟨o, rc, by simp [gh, ← s.1]⟩, rfl, item, later⟩ fun v e => .inl (s.2 ▸ e)
  rcases hk : B.key with _ | k
  · cases x with
    | key =>
      refine plain trivial (by simp only [Book.step, gh, hk]; split_ifs; exacts [by rw [← hk]; rfl, by simp]) ?_
      simp only [Book.step, hk] at m; split_ifs at m
      · rw [mem_lawWith_pure.1 m]; exact ⟨rfl, rfl⟩
      · obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 m; exact ⟨rfl, rfl⟩
    | _ => simp only [Book.step, hk] at m; rw [mem_lawWith_pure.1 m]; exact stay h
  have st (B' : Book W) (e : B'.key = B.key) (y) : Book.step C C' Q y B' = B'.act C C' Q k y := by unfold Book.step; rw [e, hk]
  have sg := st (gh B o rc) rfl
  have sh (j S w) := st (heard j S w (gh B o rc)) rfl
  have m' := m; rw [st B rfl] at m'
  cases x with
  | key | close | restart => exact plain trivial (by rw [sg, st B rfl]; rfl) (by rw [mem_lawWith_pure.1 m']; exact ⟨rfl, rfl⟩)
  | plus => exact plain trivial (by rw [sg, st B rfl]; simp [Book.act]) (by obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 m'; exact ⟨rfl, rfl⟩)
  | nonce | kit | coin | commit =>
    refine plain trivial (by rw [sg, st B rfl]; simp only [Book.act]; refine ite_map ?_ ?_ <;> first | rfl | (rw [Functor.map_map]; rfl)) ?_
    simp only [Book.act] at m'; split_ifs at m' <;> first | (rw [mem_lawWith_pure.1 m']; exact ⟨rfl, rfl⟩) | (obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 m'; exact ⟨rfl, rfl⟩)
  | take => exact plain trivial (by rw [sg, st B rfl]; exact congrArg pure (ite_map' (f := fun y : _ × Book W => (y.1, gh y.2 o rc)) rfl rfl)) (by rw [mem_lawWith_pure.1 m']; dsimp only; split_ifs <;> exact ⟨rfl, rfl⟩)
  | spend => exact plain trivial (by rw [sg, st B rfl]; simp only [Book.act, map_pure, gh]; split <;> rfl) (by rw [mem_lawWith_pure.1 m']; dsimp only; split <;> exact ⟨rfl, rfl⟩)
  | hold j y =>
    rw [mem_lawWith_pure.1 m']; dsimp only; split_ifs with c
    swap; · exact stay h
    refine by_move (.hold j y {}) ⟨_, by
      rw [move, fixed_map, fixed_map]
      exact (PMF.mem_support_map_iff ..).2 ⟨_, (PMF.mem_support_map_iff ..).2 ⟨_, bk (see := id) (by rw [id, sg]; simp only [Book.act]; rw [if_pos (by exact c)]; exact mem_lawWith_pure.2 rfl), rfl⟩, rfl⟩,
      by simp [Answered], ⟨o, rc, by simp [gh, Book.setMarks]⟩, rfl, fun z => ?_, later⟩ fun _ => .inl
    simp only [Option.map_some, Option.isSome_some, if_true, Names.of, update_apply]; split_ifs; exacts [item y, item z]
  | ask n =>
    simp only [Book.act] at m'
    rcases e₁ : B.records n with _ | r₀ <;> rw [e₁] at m'; · rw [mem_lawWith_pure.1 m']; exact stay h
    rcases e₂ : r₀.numbered with _ | y <;> rw [Option.elim_some, e₂] at m'; · rw [mem_lawWith_pure.1 m']; exact stay h
    rcases e₃ : y.1.chal with _ | c <;> rw [Option.elim_some, e₃] at m'; · rw [mem_lawWith_pure.1 m']; exact stay h
    rw [Option.elim_some] at m'; split_ifs at m'
    swap; · rw [mem_lawWith_pure.1 m']; exact stay h
    obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 m'
    rw [vault, lawWith_call] at hz
    obtain ⟨_, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 (show z ∈ (PMF.map _ (PMF.pure _)).support from hz)
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hw
    exact ⟨[], _, rfl, ⟨⟨o, rc, rfl⟩, rfl, item, later⟩, fun _ => .inl⟩
  | list j l =>
    simp only [Book.act] at m'; split_ifs at m' with c a
    · obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 m'
      obtain ⟨y, u, v, w⟩ := mem_onward (u := sending C C' key j l.coin) (bk (x := .list j l) (J := ∅) (see := id) (by
        rw [id, sg, Book.act, if_pos (by exact c), if_pos (by exact a)]; exact mem_lawWith_map.2 ⟨z, hz, rfl⟩)) (Option.some_ne_none _)
      exact by_move (.list j l) ⟨y, u, v, w ▸ ⟨⟨o, _, by simp [gh, Book.note, Book.send, Book.markAll, Book.setMarks]; rfl⟩, rfl, item, later⟩⟩ fun _ => .inl
    · rw [mem_lawWith_pure.1 m']
      obtain ⟨y, u, v, w⟩ := mem_onward (u := sending C C' key j l.coin) (bk (x := .list j l) (J := ∅) (see := id) (by
        rw [id, sg, Book.act, if_pos (by exact c), if_neg (by exact a)]; exact mem_lawWith_pure.2 rfl)) (Option.some_ne_none _)
      exact by_move (.list j l) ⟨y, u, v, w ▸ ⟨⟨o, rc, by simp [gh, Book.send, Book.markAll, Book.setMarks]⟩, rfl, item, later⟩⟩ fun _ => .inl
    · rw [mem_lawWith_pure.1 m']; exact stay h
  | pass j v P =>
    simp only [Book.act] at m'; split_ifs at m' with c
    swap; · rw [mem_lawWith_pure.1 m']; exact stay h
    obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 m'
    have zV : z.2 = V₀ := by rw [vault, lawWith_call] at hz; rw [(PMF.mem_support_pure_iff ..).1 hz]
    dsimp only; split_ifs with ok
    swap; · rw [zV]; exact stay h
    obtain ⟨y, u, v', w⟩ := mem_onward (u := fun _ => voting C (.pass v P) j) (bk (x := .pass j v P) (J := {j}) (see := id) (by
      rw [id, sg, Book.act, if_pos (by exact c)]; exact mem_lawWith_map.2 ⟨z, hz, rfl⟩)) (by simp [ok])
    exact by_move (.pass j v P) ⟨y, u, v', w ▸ ⟨⟨o, rc, by simp only [if_pos ok, gh, Book.vote]; congr 1; funext i; by_cases e : i = j <;> simp [e]⟩, rfl, item, later⟩⟩ fun _ => .inl
  | finish j v P S =>
    simp only [Book.act] at m'; split_ifs at m' with c
    swap; · rw [mem_lawWith_pure.1 m']; exact stay h
    obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 m'
    obtain ⟨y, u, v', w⟩ := mem_onward (u := baring C C' key .fourth v j) (bk (x := .finish j v P S) (J := ∅) (see := heard j S (.pass v P)) (by
      rw [sh, Book.act, if_pos ⟨by simpa [heard, gh] using c.1, c.2.1, counts_heard c.2.2 o rc⟩]; exact mem_lawWith_map.2 ⟨z, hz, rfl⟩)) (Option.some_ne_none _)
    exact by_move (.finish j v P S fun i => G (.vote (.pass v P) i j)) ⟨y, by rw [move, fixed_bind, fixed_counted, PMF.pure_bind]; exact u, v',
      w ▸ ⟨⟨o, rc, by simp [gh, heard]⟩, rfl, item, later⟩⟩ fun _ => .inl
  | help j v S =>
    simp only [Book.act] at m'; split_ifs at m' with c
    swap; · rw [mem_lawWith_pure.1 m']; exact stay h
    obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 m'
    obtain ⟨y, u, v', w⟩ := mem_onward (u := baring C C' key .long v j) (bk (x := .help j v S) (J := ∅) (see := heard j S (.unlock v)) (by
      rw [sh, Book.act, if_pos ⟨c.1, c.2.1, c.2.2.1, counts_heard c.2.2.2.1 o rc, c.2.2.2.2⟩]; exact mem_lawWith_map.2 ⟨z, hz, rfl⟩)) (Option.some_ne_none _)
    exact by_move (.help j v S fun i => G (.vote (.unlock v) i j)) ⟨y, by rw [move, fixed_bind, fixed_counted, PMF.pure_bind]; exact u, v',
      w ▸ ⟨⟨o, rc, by simp [gh, heard, Book.setMarks]⟩, rfl, item, later⟩⟩ fun _ => .inl
  | dispute j v S =>
    simp only [Book.act] at m'; split_ifs at m' with c a
    · obtain ⟨z, hz, m'⟩ := mem_lawWith_seq.1 m'
      obtain ⟨z', hz', m'⟩ := mem_lawWith_seq.1 m'
      rw [mem_lawWith_pure.1 m']
      obtain ⟨y, u, v', w⟩ := mem_onward (u := baring C C' key (if v.poly = none then .second else .third) v j) (bk (x := .dispute j v S) (J := ∅) (see := heard j S (.burn v)) (by
        rw [sh, Book.act, if_pos ⟨c.1, counts_heard c.2 o rc⟩, if_pos a]
        exact mem_lawWith_seq.2 ⟨z, hz, mem_lawWith_seq.2 ⟨z', hz', mem_lawWith_pure.2 rfl⟩⟩)) (Option.some_ne_none _)
      exact by_move (.dispute j v S fun i => G (.vote (.burn v) i j)) ⟨y, by rw [move, fixed_bind, fixed_counted, PMF.pure_bind]; exact u, v',
        w ▸ ⟨⟨o, rc, by simp [gh, heard]⟩, rfl, item, later⟩⟩ fun _ e => e.symm.imp_right fun e' => ⟨j, S, fun i => G (.vote (.burn v) i j), by cases e'; rfl⟩
    · obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 m'
      obtain ⟨y, u, v', w⟩ := mem_onward (u := baring C C' key (if v.poly = none then .second else .third) v j) (bk (x := .dispute j v S) (J := ∅) (see := heard j S (.burn v)) (by
        rw [sh, Book.act, if_pos ⟨c.1, counts_heard c.2 o rc⟩, if_neg a]; exact mem_lawWith_map.2 ⟨z, hz, rfl⟩)) (Option.some_ne_none _)
      exact by_move (.dispute j v S fun i => G (.vote (.burn v) i j)) ⟨y, by rw [move, fixed_bind, fixed_counted, PMF.pure_bind]; exact u, v',
        w ▸ ⟨⟨o, rc, by simp [gh, heard]⟩, rfl, item, later⟩⟩ fun _ => .inl
    · rw [mem_lawWith_pure.1 m']; exact stay h
  | «show» j n =>
    rw [mem_lawWith_pure.1 m']
    rcases e : B.lists j n with _ | v; · exact stay h
    simp only [Option.elim_some]; split_ifs with c
    swap; · exact stay h
    obtain ⟨a, ha⟩ := total (H := H) (G := G) (c := voting C (.unlock v) j)
    refine by_move (.show j n (G (.key v j))) ⟨(some a, ⟨(gh B o rc).vote j (.unlock v), V₀, N⟩), ?_, Option.some_ne_none _, ⟨o, rc, rfl⟩, rfl, item, later⟩ fun _ => .inl
    rw [move, show (gh B o rc).lists j n = some v from e, Option.elim_some, if_pos c.1, fixed_bind, Wire.look, KeyOnly.fixed_call, PMF.pure_bind, if_pos (by rfl), fixed_map]
    exact (PMF.mem_support_map_iff ..).2 ⟨a, ha, rfl⟩
  | release j n P =>
    simp only [Book.act] at m'
    rcases e : B.lists j n with _ | v <;> rw [e] at m'; · rw [mem_lawWith_pure.1 m']; exact stay h
    rcases e' : v.chal with _ | c <;> rw [Option.elim_some, e'] at m'; · rw [mem_lawWith_pure.1 m']; exact stay h
    rw [Option.elim_some] at m'; split_ifs at m' with a
    swap; · rw [mem_lawWith_pure.1 m']; exact stay h
    obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 m'
    dsimp only; split_ifs with ok
    swap; · rw [meets_still hz]; exact stay h
    obtain ⟨y, u, v', w⟩ := mem_onward (u := sending C C' key j n) (bk (x := .release j n P) (J := ∅) (see := fun B => { B with opened := Set.univ }) (by
      rw [show ({ gh B o rc with opened := Set.univ } : Book W) = gh B Set.univ rc from rfl, st (gh B Set.univ rc) rfl, Book.act, show (gh B Set.univ rc).lists j n = some v from e, Option.elim_some, e', Option.elim_some, if_pos ⟨a.1, a.2.1, .inl trivial⟩]
      exact mem_lawWith_map.2 ⟨z, hz, rfl⟩)) (by simp [ok])
    refine by_move (.release j n P (G (.key v j))) ⟨y, ?_, v', w ▸ ⟨⟨o, rc, by simp [ok, gh, Book.send]⟩, rfl, item, later⟩⟩ fun _ => .inl
    rw [move, show (gh B o rc).lists j n = some v from e, Option.elim_some, if_pos ⟨by simp [e'], a.1, a.2.1⟩, fixed_bind, Wire.look, KeyOnly.fixed_call, PMF.pure_bind, if_pos (by rfl)]
    exact u
  | burn j v S =>
    have bk' {r} (m : r ∈ (lawWith (beside H key) (Book.step C C' Q (.burn j v S) (heard j S (.burn v) (gh B o rc))) V₀).support) :=
      mem_booked (G := G) (D := ⟨gh B o rc, V₀, N.name v {}⟩) (J := {j}) item (name_zero later v) m
    have done {V'} (m : (((heard j S (.burn v) (gh B o rc)).burning j v), V') ∈ (lawWith (beside H key) (Book.step C C' Q (.burn j v S) (heard j S (.burn v) (gh B o rc))) V₀).support) :
        Follows H G C C' Q key ⟨gh B o rc, V₀, N⟩ B (B.burning j v).2 V' := by
      obtain ⟨y, u, v', w⟩ := mem_onward (u := fun _ => voting C (.burn v) j) (bk' m) (Option.some_ne_none _)
      exact by_move (.burn j v S (fun i => G (.vote (.burn v) i j)) {}) ⟨y, by rw [move, fixed_bind, fixed_counted, PMF.pure_bind]; exact u, v', w ▸ ⟨⟨o, rc, by
        simp only [gh, heard, Book.burning, Book.vote, Book.markAll, Book.setMarks]; congr 1; funext i; by_cases e : i = j <;> simp [e]⟩, rfl, item, name_zero later v⟩⟩ fun _ => .inl
    rw [Book.act] at m'
    by_cases a : v.toss ≠ none ∧ B.Holds j v ∨ v.poly = none ∧ B.Witness j v ∧ B.All j v.list .free
    · rw [if_pos a] at m'; rw [mem_lawWith_pure.1 m']; exact done (by rw [sh, Book.act, if_pos (by exact a)]; exact mem_lawWith_pure.2 rfl)
    rw [if_neg a] at m'
    rcases e : v.chal with _ | c <;> rw [e] at m'; · rw [mem_lawWith_pure.1 m']; exact stay h
    rcases e' : v.poly with _ | P <;> rw [Option.elim_some, e'] at m'; · rw [mem_lawWith_pure.1 m']; exact stay h
    rw [Option.elim_some] at m'; split_ifs at m' with b
    swap; · rw [mem_lawWith_pure.1 m']; exact stay h
    obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 m'
    dsimp only; split_ifs with ok
    swap; · rw [meets_still hz]; exact stay h
    refine done ?_
    rw [sh, Book.act, if_neg (by exact a), e, Option.elim_some, e', Option.elim_some, if_pos ⟨b.1, b.2.1, counts_heard b.2.2 o rc⟩]
    exact mem_lawWith_map.2 ⟨z, hz, by rw [if_pos ok]⟩
  | number j n t =>
    simp only [Book.act] at m'
    rcases e : B.lists j n with _ | v <;> rw [e] at m'; · rw [mem_lawWith_pure.1 m']; exact stay h
    rw [Option.elim_some] at m'; split_ifs at m' with a
    swap; · rw [mem_lawWith_pure.1 m']; exact stay h
    obtain ⟨z, hz, m'⟩ := mem_lawWith_seq.1 m'
    have tail (B₁ : Book W) (u : View W) {y : (Option (Shown W) × Book W) × Vault W} (hy : y ∈ (lawWith (beside H key) ((B₁.records n).elim (pure (some {}, B₁)) fun r =>
        u.chal.elim (pure (some {}, B₁)) fun c => if B₁.Agreed C u then (fun y => (some { value := some y },
          B₁.note { r with numbered := some (u, y), live := t = r.toss ∧ u ∉ B₁.opened })) <$> vault (.number u.attempt u.kit c true) else pure (some {}, B₁)) z.2).support) :
        y.1.1 ≠ none ∧ y.2 = z.2 ∧ ∃ rs, y.1.2 = { B₁ with records := rs } := by
      rcases e₁ : B₁.records n with _ | r₀ <;> rw [e₁] at hy; · rw [mem_lawWith_pure.1 hy]; exact ⟨Option.some_ne_none _, rfl, _, rfl⟩
      rcases e₂ : u.chal with _ | c <;> rw [Option.elim_some, e₂] at hy; · rw [mem_lawWith_pure.1 hy]; exact ⟨Option.some_ne_none _, rfl, _, rfl⟩
      rw [Option.elim_some] at hy; split_ifs at hy
      · obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
        rw [vault, lawWith_call] at hw; rw [(PMF.mem_support_pure_iff ..).1 hw]; exact ⟨Option.some_ne_none _, rfl, _, rfl⟩
      · rw [mem_lawWith_pure.1 hy]; exact ⟨Option.some_ne_none _, rfl, _, rfl⟩
    obtain ⟨-, e₂, rs, e₃⟩ := tail (B.send j { v with toss := some t, chal := z.1 }) { v with toss := some t, chal := z.1 } m'
    obtain ⟨y, hy⟩ := PMF.support_nonempty _
    obtain ⟨d₁, d₂, rs', d₃⟩ := tail ((gh B o rc).send j { v with toss := some t, chal := z.1 }) { v with toss := some t, chal := z.1 } hy
    have b := bk (x := .number j n t) (J := ∅) (see := id) (r := y) (by
      rw [id, sg, Book.act, show (gh B o rc).lists j n = some v from e, Option.elim_some, if_pos (by exact a)]; exact mem_lawWith_seq.2 ⟨z, hz, hy⟩)
    obtain ⟨w, u, v', e₄⟩ := mem_onward (H := H) (G := G) (u := sending C C' key j n) (c := pure (y.1.1, ⟨_, y.2, ((y.1.2.lists j n).filter fun _ => y.1.1.isSome).elim N (N.name · {})⟩))
      ((PMF.mem_support_pure_iff ..).2 rfl) d₁
    refine by_move (.number j n t {}) ⟨w, ?_, v', e₄ ▸ ⟨⟨o, rs', ?_⟩, d₂.trans e₂.symm, fun y' => ?_, fun y' => ?_⟩⟩ fun _ e => .inl (by rwa [e₃] at e)
    · rw [move, fixed_bind]; exact (PMF.mem_support_bind_iff ..).2 ⟨_, b, u⟩
    · simp [d₃, e₃, gh, Book.send]
    all_goals dsimp only; generalize Option.filter _ _ = f; cases f
    exacts [item y', item y', later y', name_zero later _ y']
theorem Follows.trans {B' B'' : Book W} {V' V''} (a : Follows H G C C' Q key D B B' V') (b : ∀ D', Near D' B' V' → Follows H G C C' Q key D' B' B'' V'') :
    Follows H G C C' Q key D B B'' V'' := by
  obtain ⟨l, D', r, n, o⟩ := a
  obtain ⟨l', D'', r', n', o'⟩ := b D' n
  refine ⟨l ++ l', D'', r.append r', n', fun v e => (o' v e).elim (fun e => (o v e).imp_right ?_) fun e => .inr ?_⟩
  · exact fun ⟨j, S, t, e⟩ => ⟨j, S, t, List.mem_append_left _ e⟩
  · exact let ⟨j, S, t, e⟩ := e; ⟨j, S, t, List.mem_append_right _ e⟩
/-- **Each end of a script on the game of Steps is reached on messages,** by moves whose requests to holders are all answered. The desk has the same marks, lists, votes, views of (E2), (E4)
and (Z2), signed messages and vault, and each view of (D2) has its request. -/
theorem lifts {l : Steps W} {P : Book W → Vault W → Prop} (a : Plays C C' H key Q l P) (G : (z : Table R) → z.Val) :
    ∃ B V, P B V ∧ Follows H G C C' Q key {} {} B V := by
  obtain ⟨e, m, a⟩ := a
  refine ⟨_, _, a, ?_⟩
  rw [fixed_serve, around] at m
  have n : Near ({} : Desk W) {} {} := ⟨⟨_, _, rfl⟩, rfl, fun _ => rfl, fun _ => rfl⟩
  generalize ({} : Desk W) = D at n ⊢
  generalize ({} : Vault W) = V at n m
  suffices ∀ B₁ B : Book W, Near D B V → e ∈ (lawWith (beside H key) ((script l B₁).serve (σ := Book W)
      (fun | .inl x, B => (·, B) <$> hash x | .inr x, B => (fun r => (r, r.2)) <$> Book.step C C' Q x B) B) V).support → Follows H G C C' Q key D B e.1.2 e.2 from this _ _ n m
  clear n m
  induction l generalizing D V with
  | nil => intro _ B n m; rw [mem_lawWith_pure.1 m]; exact stay n
  | cons x l ih =>
    intro B₁ B n m
    rw [script, serve_seq, serve_call] at m
    obtain ⟨y, u, w⟩ := mem_lawWith_seq.1 m
    obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 u
    exact (follows_step n _ hz).trans fun D' n' => ih D' _ _ _ n' w
omit [Fintype W.E] in
/-- (D2) on the list, on a view of d₂. -/
theorem disputes' {S : Finset p.Party} {h : p.Party} {msg c} (b : Bounded W C C') (hS : #S = p.T) (hh : h ∈ S \ C) (e : Easy H key msg c Q) :
    Plays C C' H key Q (upToNumber (W := W) C S msg h id ++ (burns C S (held S msg h) ∅ ++ [fun B => .dispute h (held S msg h B) univ])) fun B _ =>
    ∃ v ∈ B.opened, v.list = listOf S msg ∧ v.chal = some c ∧ v.poly = none ∧ B.Agreed C v := by
  refine Leads.plays <| toNumber (setting b hS hh) e True id fun B V a _ => ?_
  have own : (second C S msg c (V.base.coins 0) h : Own W).lists 0 = some (viewOf S msg c (V.base.coins 0) none) := by rw [second, if_pos hh]; exact sent_lists ..
  refine burnt a hh (fun B' _ => held_eq own B') (fun j hj B' o' a' z _ _ => ?_) (fun j hj B' o' a' z _ => ?_) fun B' a' => ?_
  · have z := z.trans (if_pos hj)
    exact gives_burn (.inl ⟨nofun, by rw [a'.lists, z]; exact sent_lists .., a'.all.2 (joined_marks (z ▸ rfl))⟩)
  · exact gives_burn (.inr ⟨rfl, (a'.witness hS (z.trans (outside hj)) _).imp_right .inl⟩)
  · have hc := (mem_sdiff.1 hh).2
    have q := a'.counts fun j hj => (burnt_after j hj).2
    refine .gives (B' := { B' with opened := insert _ B'.opened }) a'.key (by
      rw [held_eq own B' (by rw [a'.lists, if_neg hc]; rfl)]; exact gives_open rfl (a'.all.2 (burnt_after h hc).1) (.inl q)) (.nil ⟨_, .inl rfl, rfl, rfl, rfl, fun j hj => ?_⟩)
    change _ ∈ B'.called j
    rw [a'.called, if_neg (mem_sdiff.1 hj).2, second, if_pos (show j ∈ S \ C from hj)]; exact .inl rfl
omit [Fintype W.E] in
/-- The long release, with the votes of (Z1), the spent attempt of (Z2) and no (E2). -/
theorem helps' {S : Finset p.Party} {h k : p.Party} {msg c} (b : Bounded W C C') (hS : #S = p.T) (hh : h ∈ S \ C) (e : Easy H key msg c Q) (hk : k ∈ Cᶜ \ S) :
    Plays C C' H key Q (upToRelease (W := W) C C' S msg h ++ ((fun _ => .ask 0) ::
    ((S \ C).toList.map (fun j _ => .show j 0) ++ [fun B => .help k (held S msg h B) S]))) fun B _ => ∃ v ∈ B.released, v.list = listOf S msg ∧
      (∀ j ∈ S \ C, .unlock v ∈ B.votes j) ∧ B.mark k (.attempt v.attempt) = some .spent ∧ ∀ j, B.told j = ∅ := by
  refine Leads.plays <| toRelease (setting b hS hh) e True fun B V a pass => asked a (pass.2 trivial) fun B₁ x y z a₁ => ?_
  set v : View W := viewOf S msg c (V.base.coins 0) (some (through W.pts W.slot C' (V.value key 0 0 c))) with hv
  refine Leads.loop a₁ _ (fun j => (third C S msg c (V.base.coins 0) (through W.pts W.slot C' (V.value key 0 0 c)) j).vote (.unlock v)) _ (fun j hj B' o' a' u _ _ => ?_) fun B' a' => ?_
  · have hl : B'.lists j 0 = some v := by rw [a'.lists, u, third, if_pos hj]; exact sent_lists ..
    simp only [actBy, Book.act, hl, Option.elim_some]
    rw [if_pos ⟨nofun, x, a'.records ▸ update_self .., y, z⟩]
    exact ⟨_, _, gives_pure _, changes_vote ((a'.own j).trans u)⟩
  · have w := a'.witness (j := k) (msg := msg) (t := V.base.coins 0) (c := c) hS (by simp only [third, if_neg fun m : k ∈ S \ C => (mem_sdiff.1 hk).2 (mem_sdiff.1 m).1, stocks,
      if_neg (mem_compl.1 (mem_sdiff.1 hk).1)]) v.poly
    have vt : ∀ i ∈ S \ C, .unlock v ∈ B'.votes i := fun i hi => by rw [a'.votes, if_pos hi]; exact .inl rfl
    have g : Gives H key (actBy none C C' Q B' key.pub (.help k v S)) V (some { response := some (V.base.masks v.attempt + modq (scale (v.chal.getD 0) key.2.1)) },
        { B'.setMarks k (update (B'.mark k) (.attempt v.attempt) (some .spent)) with released := insert v B'.released }) := by
      simp only [actBy]; rw [if_pos ⟨w.1, nofun, .inr ⟨Subset.rfl, hS ▸ big b, vt⟩, .inl (w.2 _ (mem_all.2 (.inr (.inl rfl))))⟩]; exact (gives_vault rfl).map _
    refine .gives (B' := { B'.setMarks k (update (B'.mark k) (.attempt v.attempt) (some .spent)) with released := insert v B'.released }) a'.key (by rw [held_eq (x := own B' h) (v := v) (by rw [a'.own, if_pos hh, third, if_pos hh]; simp only [Own.vote, hv, sent_lists]) B' rfl]; exact g)
      (.nil ⟨v, .inl rfl, rfl, vt, by simp [Book.setMarks], fun j => ?_⟩)
    change B'.told j = ∅
    rw [a'.told]; simp only [third, stocks]
    split_ifs <;> simp [Own.vote, Own.markAll, Own.send, joined, Own.fresh, Own.blank]
/-- **Plays on messages.** Under the premises of the plays on the steps, answered moves reach a complete Release, (D2), (E2) with (E4), and, with an honest holder outside
the signers, (Z1) and (Z2) with no (E2). -/
theorem playedOnMessages {S : Finset p.Party} {h : p.Party} {msg c} (b : Bounded W C C') (hS : #S = p.T) (hh : h ∈ S \ C) (e : Easy H key msg c Q) (G : (z : Table R) → z.Val) :
    (∃ l D, Runs H G C C' Q key l {} D ∧ ∃ v : View W, v.list = listOf S msg ∧ v.poly ≠ none ∧ D.book.Agreed C v) ∧
    (∃ l D, Runs H G C C' Q key l {} D ∧ ∃ j v T t, .dispute j v T t ∈ l ∧ v.list = listOf S msg ∧ v.chal = some c ∧ v.poly = none ∧ D.book.Agreed C v) ∧
    (∃ l D, Runs H G C C' Q key l {} D ∧ ∃ v ∈ D.book.released, v.list = listOf S msg ∧ ∀ j ∉ C, v ∈ D.book.told j) ∧
    ∀ k ∈ Cᶜ \ S, ∃ l D, Runs H G C C' Q key l {} D ∧ ∃ v ∈ D.book.released, v.list = listOf S msg ∧ (∀ j ∈ S \ C, .unlock v ∈ D.book.votes j) ∧
      D.book.mark k (.attempt v.attempt) = some .spent ∧ ∀ j, D.book.told j = ∅ := by
  refine ⟨?_, ?_, ?_, fun k hk => ?_⟩
  · obtain ⟨B, V, a, l, D, r, ⟨⟨_, _, d⟩, -⟩, -⟩ := lifts (passes b hS hh e) G; exact ⟨l, D, r, d ▸ a.2⟩
  · obtain ⟨B, V, ⟨v, a₁, a₂, a₃, a₄, a₅⟩, l, D, r, ⟨⟨_, _, d⟩, -⟩, o⟩ := lifts (disputes' b hS hh e) G
    obtain ⟨j, T, t, m⟩ := (o v a₁).resolve_left id
    exact ⟨l, D, r, j, v, T, t, m, a₂, a₃, a₄, d ▸ a₅⟩
  · obtain ⟨B, V, a, l, D, r, ⟨⟨_, _, d⟩, -⟩, -⟩ := lifts (finishes b hS hh e) G; exact ⟨l, D, r, d ▸ a⟩
  · obtain ⟨B, V, a, l, D, r, ⟨⟨_, _, d⟩, -⟩, -⟩ := lifts (helps' b hS hh e hk) G; exact ⟨l, D, r, d ▸ a⟩
/-- The premises of these plays hold together at each size, with the field of 2^256 elements. -/
theorem met_wire : ∀ s ∈ sizes, ∃ (W : Wires (row s)) (_ : Fintype W.E) (R : Rings W) (_ : (z : Table R) → z.Val) (C S : Finset (row s).Party) (h k : (row s).Party) (H : Bytes → Out) (key : Key)
    (msg : Bytes) (c : MoulinCores.Chal), Fintype.card W.E = 2 ^ 256 ∧ R.κz = 4 ∧
    key.2 ∈ Stock.key.support ∧ Easy H key msg c 1 ∧ Bounded W C C ∧ #S = s.T ∧ C ⊆ S ∧ h ∈ S \ C ∧ k ∈ Cᶜ \ S := by
  intro s hs
  obtain ⟨W, i, R, cE, kz, -, b⟩ := wire_rows s hs
  obtain ⟨W', C, S, h, k, H, key, msg, c, a, e, b', x, y, z, w, -⟩ := met s hs
  exact ⟨W, i, R, fun z => (PMF.support_nonempty z.law).some, C, S, h, k, H, key, msg, c, cE, kz, a, e, b C C Subset.rfl b'.card, x, y, z, w⟩

end LargeRobust.Witness
