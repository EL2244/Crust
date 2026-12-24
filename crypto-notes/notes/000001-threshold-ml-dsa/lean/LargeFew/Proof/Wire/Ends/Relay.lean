import LargeFew.Proof.Wire.Ends.Twin

/-! # The caller beside the last boards is the translator beside the game on ideal steps -/
noncomputable section
namespace LargeFew.Wire.Ends
open Common Common.KeyOnly Function Classical Finset
variable {p : Profile} {R : Rings p} {α β : Type} {g : Bytes → Out} {C : Finset p.Helper} {Cs : Finset p.Signer} {Q : ℕ} {key : Key}

abbrev Low (R : Rings p) := Coins p × Sums R
/-- The notes of the translator. -/
abbrev notes (s : State R) (w : Low R) : Notes R := ⟨s.book, s.named, s.image, w.1, w.2⟩
variable (C Cs) in
abbrev leans (c : Caller R α) (w : Low R) : OnCells R (α × Low R) := c.serve (both (Toss.lean C Cs) (Sum.lean C Cs)) w
variable (Cs) in
/-- Equal replies, and the notes, the book and the vault are those of the caller. -/
def Kept (r : (α × State R) × Low R) (r' : (α × Notes R) × Book p × Vault p) : Prop :=
  r'.1.1 = r.1.1 ∧ r'.1.2 = notes r.1.2 r.2 ∧ r'.2 = (r.1.2.book, r.1.2.vault) ∧ Good Cs r.1.2.book
variable (g C Cs Q key) in
abbrev Alike (c : Caller R (α × State R)) (c' : Relay R (α × Notes R)) (s : State R) (w : Low R) : Prop :=
  Twin (Kept Cs) (leans C Cs c w) (relayed g C Cs Q key c' (s.book, s.vault))
variable {s : State R} {w : Low R}
theorem relayed_bind (c : Relay R α) (f : α → Relay R β) (u) : relayed g C Cs Q key (c >>= f) u = relayed g C Cs Q key c u >>= fun r => relayed g C Cs Q key (f r.1) r.2 :=
  serve_seq ..
theorem relayed_map (c : Relay R α) (f : α → β) (u) : relayed g C Cs Q key (f <$> c) u = (fun r => (f r.1, r.2)) <$> relayed g C Cs Q key c u := serve_map ..
theorem relayed_pass (M : Notes R) (x : Call p) (u) : relayed g C Cs Q key (M.pass x) u =
    (fun r => ((r.1.1, { M with book := r.1.2 }), r.2)) <$> sample (steps g C Cs Q key (.inr x) u) := by
  rw [Notes.pass, relayed_map, relayed, serve_call]
theorem Alike.stay (h : Good Cs s.book) (a : α) : Alike g C Cs Q key (pure (a, s)) (pure (a, notes s w)) s w := Twin.pure ⟨rfl, rfl, rfl, h⟩
theorem Alike.bind {c : Caller R (α × State R)} {c' : Relay R (α × Notes R)} {f : α × State R → Caller R (β × State R)} {f' : α × Notes R → Relay R (β × Notes R)}
    (h : Alike g C Cs Q key c c' s w) (k : ∀ a s w, Good Cs s.book → Alike g C Cs Q key (f (a, s)) (f' (a, notes s w)) s w) :
    Alike g C Cs Q key (c >>= f) (c' >>= f') s w := by
  unfold Alike leans; rw [serve_seq, relayed_bind]
  refine Twin.bind h ?_
  rintro ⟨⟨a, s⟩, w⟩ ⟨⟨_, _⟩, _⟩ ⟨x, y, z, e⟩
  dsimp only at x y z e; subst x y z
  exact k _ s w e
theorem Alike.map {c : Caller R (α × State R)} {c' : Relay R (α × Notes R)} {f : α × State R → β × State R} {f' : α × Notes R → β × Notes R}
    (h : Alike g C Cs Q key c c' s w) (k : ∀ a s w, f' (a, notes s w) = ((f (a, s)).1, notes (f (a, s)).2 w) ∧ (f (a, s)).2.book = s.book ∧ (f (a, s)).2.vault = s.vault) :
    Alike g C Cs Q key (f <$> c) (f' <$> c') s w := by
  rw [← bind_pure_comp, ← bind_pure_comp]
  refine h.bind fun a s w e => Twin.pure ?_
  obtain ⟨x, y, z⟩ := k a s w
  exact ⟨congrArg (·.1) x, congrArg (·.2) x, by rw [y, z], y ▸ e⟩
/-- A step of the book, where the translator makes a call with the same code. -/
theorem Alike.step' (h : Good Cs s.book) {gate : Prop} {x x' : Call p} {f : x.Reply → α} {f' : x'.Reply → α} (hx : ¬ IsList x')
    (e : (fun r => (f r.1, r.2)) <$> s.book.step C Cs Q gate x = (fun r => (f' r.1, r.2)) <$> s.book.step C Cs Q (s.book.Lets C x') x') (hx' : ¬ IsList x) :
    Alike g C Cs Q key (Prod.map f id <$> s.step g C Cs Q key gate x) (Prod.map f' id <$> (notes s w).pass x') s w := by
  unfold Alike leans
  rw [relayed_map, relayed_pass, State.step, serve_map, serve_sample, (unseeded_step gate hx').law, steps]
  simp only [Functor.map_map]
  refine Twin.map (Twin.draws ?_)
  have e' := congrArg (lawWith (truly g key) · s.vault) e
  simp only [lawWith_map] at e'
  refine Coupled.map (Coupled.mono (Rel := fun a b => (f a.1.1, a.1.2, a.2) = (f' b.1.1, b.1.2, b.2) ∧ Good Cs a.1.2) (fun F F' h1 z => ?_) ?_ le_rfl le_rfl)
  · have c := (Coupled.of_eq e').of_map
    rw [mean_congr _ (g' := fun a => if Good Cs a.1.2 then F a else 0) fun a ha => (if_pos (lawWith_leaves (h.step gate x) _ a ha)).symm]
    refine c _ F' (fun a => ?_) fun a b r => ?_ <;> split_ifs with y
    exacts [h1 a, zero_le, z a b ⟨by simpa only [Prod.mk.injEq, and_assoc] using r, y⟩, zero_le]
  · rintro ⟨⟨a, B⟩, V⟩ ⟨⟨a', B'⟩, V'⟩ ⟨z, y⟩
    simp only [Prod.mk.injEq] at z
    obtain ⟨z, rfl, rfl⟩ := z
    exact ⟨z.symm, rfl, rfl, y⟩
theorem Alike.step (h : Good Cs s.book) {gate : Prop} {x : Call p} (hx : ¬ IsList x) (e : gate ↔ s.book.Lets C x) :
    Alike g C Cs Q key (s.step g C Cs Q key gate x) ((notes s w).pass x) s w := by
  simpa only [Prod.map_id, id_map] using Alike.step' (g := g) (Q := Q) (key := key) (w := w) h (f := id) (f' := id) hx (by rw [propext e]) hx
/-- Code of a board, which the translator runs itself. -/
theorem Alike.toss {x : Toss.Post R} {γ : Type} (q : Bare R γ) {u : γ → x.Reply × Coins p} (e : Toss.lean C Cs x w.1 = u <$> onCells q)
    {f : x.Reply → Caller R (α × State R)} {f' : γ → Relay R (α × Notes R)} (k : ∀ a, Alike g C Cs Q key (f (u a).1) (f' a) s ((u a).2, w.2)) :
    Alike g C Cs Q key (toss x >>= f) (lift q >>= f') s w := by
  unfold Alike leans
  rw [serve_seq, relayed_bind, relayed_lift, Wire.toss, serve_call, both, e]
  simp only [bind_map_left]
  exact Twin.same _ k
theorem Alike.sum {x : Sum.Post R} {γ : Type} (q : Bare R γ) {u : γ → x.Reply × Sums R} (e : Sum.lean C Cs x w.2 = u <$> onCells q)
    {f : x.Reply → Caller R (α × State R)} {f' : γ → Relay R (α × Notes R)} (k : ∀ a, Alike g C Cs Q key (f (u a).1) (f' a) s (w.1, (u a).2)) :
    Alike g C Cs Q key (sum x >>= f) (lift q >>= f') s w := by
  unfold Alike leans
  rw [serve_seq, relayed_bind, relayed_lift, Wire.sum, serve_call, both, e]
  simp only [bind_map_left]
  exact Twin.same _ k
theorem onCells_map (f : α → β) (q : Bare R α) : onCells (f <$> q) = f <$> onCells q := via_map ..
theorem Alike.foldlM {γ : Type} {f : α × State R → γ → Caller R (α × State R)} {f' : α × Notes R → γ → Relay R (α × Notes R)}
    (k : ∀ a s w x, Good Cs s.book → Alike g C Cs Q key (f (a, s) x) (f' (a, notes s w) x) s w) (l : List γ) (a : α) (h : Good Cs s.book) :
    Alike g C Cs Q key (l.foldlM f (a, s)) (l.foldlM f' (a, notes s w)) s w := by
  induction l generalizing a s w with
  | nil => exact .stay h a
  | cons x l ih => rw [List.foldlM_cons, List.foldlM_cons]; exact (k a s w x h).bind fun a s w e => ih a e
/-- Code that returns a state alone. -/
theorem Alike.then {c : Caller R (State R)} {c' : Relay R (Notes R)} {f : State R → Caller R (β × State R)} {f' : Notes R → Relay R (β × Notes R)}
    (h : Alike g C Cs Q key (((), ·) <$> c) (((), ·) <$> c') s w) (k : ∀ s w, Good Cs s.book → Alike g C Cs Q key (f s) (f' (notes s w)) s w) :
    Alike g C Cs Q key (c >>= f) (c' >>= f') s w := by
  simpa only [bind_map_left] using h.bind (f := fun r => f r.2) (f' := fun r => f' r.2) fun _ => k
theorem Alike.void (h : Good Cs s.book) (l : Listing p) (b : Option p.Signer) :
    Alike g C Cs Q key (((), ·) <$> s.void g C Cs Q key l b) (((), ·) <$> b.elim (pure (notes s w)) fun b => (·.2) <$> (notes s w).pass (.void l b)) s w := by
  cases b with
  | none => exact .stay h ()
  | some b =>
    simp only [State.void, Option.elim, Functor.map_map]
    exact (Alike.step h (x := .void l b) id (iff_true_intro trivial).symm).map fun _ _ _ => ⟨rfl, rfl, rfl⟩
theorem Alike.asking (h : Good Cs s.book) (v : View p) : Alike g C Cs Q key (s.asking g C Cs Q key v) ((notes s w).asking v) s w := by
  refine Alike.bind (Alike.foldlM (fun a s w i e => ?_) _ _ h) fun a s w e => Alike.foldlM (fun a s w i e => ?_) _ _ e
  · dsimp only
    rcases v.picks[i.val]?.filter fun _ => decide (Masks v i) with _ | π
    · exact .stay e a
    · exact (Alike.step e (x := .number v.list.coin i π) id (iff_true_intro trivial).symm).map fun _ _ _ => ⟨rfl, rfl, rfl⟩
  · dsimp only
    split_ifs
    · exact (Alike.step e (x := .ask v) id (iff_true_intro trivial).symm).map fun _ _ _ => ⟨rfl, rfl, rfl⟩
    · exact .stay e a
/-- A step with a test, where a failed test has the effect of the call no. -/
theorem Alike.tested (h : Good Cs s.book) {t ok : Prop} {x no : Call p} {f : x.Reply → Prop} (hx : ¬ IsList x) (hn : ¬ IsList no)
    (yes : t → (fun r => (f r.1, r.2)) <$> s.book.step C Cs Q (t ∧ ok) x = (fun r => (f r.1, r.2)) <$> s.book.step C Cs Q (s.book.Lets C x) x)
    (fail : (fun r => (f r.1, r.2)) <$> s.book.step C Cs Q False x = (fun r => (False, r.2)) <$> s.book.step C Cs Q (s.book.Lets C no) no) :
    Alike g C Cs Q key (Prod.map f id <$> s.step g C Cs Q key (t ∧ ok) x) ((notes s w).tested t x no f) s w := by
  unfold Notes.tested
  split_ifs with c
  · exact Alike.step' h hx (yes c) hx
  · exact Alike.step' h (f' := fun _ => False) hn (by rw [show (t ∧ ok) = False from eq_false fun z => c z.1]; exact fail) hx

theorem Alike.filter {j n} {r : Prop} {f : View p → Caller R (Option α × State R)} {f' : View p → Relay R (Option α × Notes R)} (h : Good Cs s.book)
    (k : ∀ v, s.book.lists j n = some v → Alike g C Cs Q key (f v) (f' v) s w) :
    Alike g C Cs Q key (((s.book.lists j n).filter fun _ => decide r).elim (pure (none, s)) f)
      (((s.book.lists j n).filter fun _ => decide r).elim (pure (none, notes s w)) f') s w := by
  rcases e : s.book.lists j n with _ | v
  · exact .stay h none
  · by_cases c : r
    · simpa only [Option.filter, c, decide_true, if_true, Option.elim] using k v e
    · simpa only [Option.filter, c, decide_false, Bool.false_eq_true, if_false, Option.elim] using Alike.stay h none
theorem Alike.last {x : Toss.Post R} {γ : Type} (q : Bare R γ) {u : γ → x.Reply × Coins p} (e : Toss.lean C Cs x w.1 = u <$> onCells q) (h : Good Cs s.book)
    {f : x.Reply → α} {f' : γ → α × Notes R} (k : ∀ a, f' a = (f (u a).1, notes s ((u a).2, w.2))) :
    Alike g C Cs Q key ((fun r => (f r, s)) <$> Wire.toss x) (f' <$> lift q) s w := by
  rw [← bind_pure_comp, ← bind_pure_comp]; exact Alike.toss q e fun a => k a ▸ .stay h _
theorem Alike.last' {x : Sum.Post R} {γ : Type} (q : Bare R γ) {u : γ → x.Reply × Sums R} (e : Sum.lean C Cs x w.2 = u <$> onCells q) (h : Good Cs s.book)
    {f : x.Reply → α} {f' : γ → α × Notes R} (k : ∀ a, f' a = (f (u a).1, notes s (w.1, (u a).2))) :
    Alike g C Cs Q key ((fun r => (f r, s)) <$> Wire.sum x) (f' <$> lift q) s w := by
  rw [← bind_pure_comp, ← bind_pure_comp]; exact Alike.sum q e fun a => k a ▸ .stay h _
theorem unmapped {c : Caller R (Prop × State R)} {c'} (h : Alike g C Cs Q key (Prod.map id id <$> c) c' s w) : Alike g C Cs Q key c c' s w := by
  simpa only [Prod.map_id, id_map] using h

theorem Alike.folds {γ : Type} {f : State R → γ → Caller R (State R)} {f' : Notes R → γ → Relay R (Notes R)}
    (k : ∀ s w x, Good Cs s.book → Alike g C Cs Q key (((), ·) <$> f s x) (((), ·) <$> f' (notes s w) x) s w) (l : List γ) (h : Good Cs s.book) :
    Alike g C Cs Q key (((), ·) <$> l.foldlM f s) (((), ·) <$> l.foldlM f' (notes s w)) s w := by
  induction l generalizing s w with
  | nil => exact .stay h ()
  | cons x l ih => simp only [List.foldlM_cons, _root_.map_bind]; exact (k s w x h).then fun s w e => ih e

theorem step_some {B : Book p} {k} (hk : B.key = some k) (gate x) : B.step C Cs Q gate x = B.act C Cs Q gate k x := by unfold Book.step; rw [hk]
theorem void_left {l b r B} (e : ∀ gate, s.book.step C Cs Q gate (.void l b) = pure (r, B)) (w : Low R) :
    (leans C Cs (s.void g C Cs Q key l (some b)) w).Same (pure ({ s with book := B }, w)) := by
  simp only [State.void, Option.elim, State.step, e, lawWith_pure, PMF.pure_map, serve_map, serve_sample, Functor.map_map]
  rw [← bind_pure_comp]; exact Prog.Same.sample_pure _ _
theorem void_right {l b r B} (e : ∀ gate, s.book.step C Cs Q gate (.void l b) = pure (r, B)) :
    (relayed g C Cs Q key ((·.2) <$> (notes s w).pass (.void l b)) (s.book, s.vault)).Same (pure (notes { s with book := B } w, B, s.vault)) := by
  rw [relayed_map, relayed_pass]
  simp only [steps, e, lawWith_pure, PMF.pure_map, Functor.map_map]
  rw [← bind_pure_comp]; exact Prog.Same.sample_pure _ _

theorem lean_list (j l last) (M : Coins p) : Toss.lean (R := R) C Cs (.list j l last) M = onCells (if last then M.barred Cs l j else pure none) >>= fun b =>
    sample (unif Word) >>= fun e => onCells (M.tie j (l.coin.1.salt j) l.coin.2 e) >>= fun S => pure ((b, fun i => (M.found l i).getD 0, e), S) := by
  rw [Toss.lean]
  split_ifs <;> simp only [onCells, via_bind, via_map, via_sample, via_pure, pure_bind, bind_pure_comp]

theorem leans_list {j l last} (f : Option p.Signer × Seeds p × Word → Caller R α) : leans C Cs (toss (.list j l last) >>= f) w =
    onCells (if last then w.1.barred Cs l j else pure none) >>= fun b => sample (unif Word) >>= fun e =>
      onCells (w.1.tie j (l.coin.1.salt j) l.coin.2 e) >>= fun S => leans C Cs (f (b, fun i => (w.1.found l i).getD 0, e)) (S, w.2) := by
  unfold leans
  rw [serve_seq, Wire.toss, serve_call, both, lean_list]
  simp only [_root_.map_bind, map_pure]
  refine (LawfulMonad.bind_assoc _ _ _).trans (bind_congr fun b => (LawfulMonad.bind_assoc _ _ _).trans (bind_congr fun e => ?_))
  exact (LawfulMonad.bind_assoc _ _ _).trans (bind_congr fun S => rfl)

section Moves
variable (h : Good Cs s.book)
variable (g C Cs Q key s w) in
abbrev Moves (x : Move R) : Prop := Alike g C Cs Q key (s.move g C Cs Q key x) ((notes s w).move C Cs x) s w
include h
theorem moves_hash (z) : Moves g C Cs Q key s w (.hash z) := by
  cases z with
  | commit j n i e =>
    simp only [Moves, State.move, Notes.move]; rw [← lift_read]; exact Alike.last (x := .hash j n i e) (f := id) _ (onCells_map ..) h fun _ => rfl
  | lock v i j k =>
    simp only [Moves, State.move, Notes.move]; rw [← lift_lock]; exact Alike.last' (x := .hash (.lock v i j k)) (f := id) _ (onCells_map ..) h fun _ => rfl
  | body v i j k =>
    simp only [Moves, State.move, Notes.move]; rw [← lift_look]; exact Alike.last' (x := .hash (.body v i j k)) (f := id) _ (onCells_map ..) h fun _ => rfl
  | tell v i j k =>
    simp only [Moves, State.move, Notes.move]; rw [← lift_look]; exact Alike.last' (x := .hash (.tell v i j k)) (f := id) _ (onCells_map ..) h fun _ => rfl
theorem moves_hand (a x ν) : Moves g C Cs Q key s w (.hand a x ν) := by
  simp only [Moves, State.move, Notes.move]
  refine (Alike.step h (x := .hand a x) id (iff_true_intro trivial).symm).bind fun r s w h => ?_
  dsimp only
  split_ifs
  swap; · exact .stay h none
  refine Alike.then (Alike.folds (s := { s with named := update s.named x (some ((s.named x).getD ν)) }) (fun s w z h => ?_) _ h) fun s w h => ?_
  · simp only [Functor.map_map]
    exact (Alike.step h (x := .commit x _ _) id (iff_true_intro trivial).symm).map fun _ _ _ => ⟨rfl, rfl, rfl⟩
  · rw [← lift_handing]
    refine Alike.sum (x := .hand a x _ _ _) _ (id_map _).symm fun u => ?_
    rw [← lift_macs]; exact Alike.last (x := .macs a x) (f := fun c => some (Handed.mk u.1.1 u.1.2 c)) _ (onCells_map ..) h fun _ => rfl
theorem moves_draw (j coins) : Moves g C Cs Q key s w (.draw j coins) := by
  simp only [Moves, State.move, Notes.move]
  refine (Alike.step h (x := .draw j coins) id (iff_true_intro trivial).symm).bind fun r s w h => ?_
  rcases r with _ | n
  · exact .stay h none
  · have e : (each p.most fun i => if i.val < coins then look (.seal j n i) else pure 0 : Relay R (Fin p.most → Digest)) =
        lift (each p.most fun i => if i.val < coins then look (.seal j n i) else pure 0) := by simp only [lift_each, lift_ite, lift_pure]; rfl
    simp only [Option.elim]; rw [e]
    exact Alike.last (x := .draw j n coins) (f := fun c => some (n, c)) _ (onCells_map ..) h fun _ => rfl
theorem moves_take (j x w' mac) : Moves g C Cs Q key s w (.take j x w' mac) := by
  simp only [Moves, State.move, Notes.move]
  split_ifs with t
  swap; · exact .stay h False
  rw [← lift_macsHold]
  refine Alike.toss (x := .take j x mac _) _ (onCells_map ..) fun ok => unmapped (Alike.tested h id id (fun y => by rw [eq_true y, true_and]) ?_)
  obtain ⟨k, hk⟩ : ∃ k, s.book.key = some k := Option.ne_none_iff_exists'.1 fun z => by obtain ⟨y, u, -⟩ := t.2.2.1; simp [(h.2 z j).1] at u
  simp only [Book.step, hk, Book.act, if_pos t, if_false, map_pure, id]
theorem moves_step (j n y count) : Moves g C Cs Q key s w (.step j n y count) := by
  simp only [Moves, State.move, Notes.move]
  rcases ho : s.book.lists j n with _ | v
  · exact .stay h none
  obtain ⟨k, hk⟩ := h.keyed ho
  simp only [Option.elim]
  refine Alike.bind (unmapped ?_) fun r s w h => Alike.filter h fun v _ => ?_
  · have := Alike.tested (g := g) (Q := Q) (key := key) (w := w) (C := C) h (t := Formed R v y) (ok := True) (x := .step j n (numbers R v y) count y)
      (no := .close j n) (f := id) id id (fun c => by rw [eq_true c, true_and]; rfl) (by
        simp only [Book.step, hk, Book.act, ho, Option.elim, false_and, if_false, map_pure, id]; split <;> rfl)
    rwa [and_true] at this
  · dsimp only
    split_ifs
    · simp only [bind_map_left]
      refine (Alike.asking h v).bind fun d s w h => ?_
      dsimp only [Prod.map, id]; rw [← lift_fake]; exact Alike.last' (x := .step j v _ (some d)) (f := some) _ (id_map _).symm h fun _ => rfl
    · simp only [pure_bind]; rw [← lift_fake]; exact Alike.last' (x := .step j v _ none) (f := some) _ (id_map _).symm h fun _ => rfl
theorem moves_respond (j n i) : Moves g C Cs Q key s w (.respond j n i) := by
  simp only [Moves, State.move, Notes.move]
  refine (Alike.step h (x := .respond j n i) id (iff_true_intro trivial).symm).bind fun r s w h => Alike.filter h fun v _ => ?_
  rw [← lift_look]; exact Alike.last' (x := .respond j (home v i) i) (f := some) _ (onCells_map ..) h fun _ => rfl
theorem moves_show (j n i k') : Moves g C Cs Q key s w (.show j n i k') := by
  simp only [Moves, State.move, Notes.move]
  rcases ho : s.book.lists j n with _ | v
  · exact .stay h False
  obtain ⟨k, hk⟩ := h.keyed ho
  have fail : (fun r => (id r.1, r.2)) <$> s.book.step C Cs Q False (.show j n i) =
      (fun r => (False, r.2)) <$> s.book.step C Cs Q (s.book.Lets C (.close j n)) (.close j n) := by
    simp only [Book.step, hk, Book.act, Book.onList, ho, Option.elim, and_false, if_false, map_pure, id]
  simp only [Option.elim]
  split_ifs with c
  · rw [← lift_look, bind_map_left]
    exact Alike.sum (x := .show j (home v i) i k' _) _ (onCells_map ..) fun a => unmapped (Alike.tested h id id (fun y => by rw [eq_true y, true_and]) fail)
  · simp only [pure_bind]
    have := Alike.tested (g := g) (key := key) (w := w) h (t := False) (ok := True) id id False.elim fail
    rw [and_true] at this; exact unmapped this
theorem moves_call (x) : Moves g C Cs Q key s w (.call x) := by
  simp only [Moves, State.move, Notes.move]
  split_ifs with c
  · exact Alike.step h (by cases x <;> first | exact id | exact c.elim) (by cases x <;> first | exact (iff_true_intro trivial).symm | exact c.elim)
  · exact .stay h _
theorem moves_seeds (j n e) : Moves g C Cs Q key s w (.seeds j n e) := by
  simp only [Moves, State.move, Notes.move]
  rcases ho : s.book.lists j n with _ | v
  · exact .stay h False
  obtain ⟨k, hk⟩ := h.keyed ho
  have fail {B : Book p} (hk : B.key = some k) (ho : B.lists j n = some v) : (fun r => (id r.1, r.2)) <$> B.step C Cs Q False (.seeds j n e) =
      (fun r => (False, r.2)) <$> B.step C Cs Q (B.Lets C (.close j n)) (.close j n) := by
    simp only [Book.step, hk, Book.act, Book.onList, ho, Option.elim, and_false, if_false, map_pure, id]
  have no (w : Low R) : Alike g C Cs Q key (s.step g C Cs Q key False (.seeds j n e)) ((notes s w).tested False (.seeds j n e) (.close j n) id) s w := by
    have := Alike.tested (g := g) (key := key) (w := w) h (t := False) (ok := True) id id False.elim (fail hk ho)
    rw [and_true] at this; exact unmapped this
  simp only [Option.elim]
  split_ifs with c
  swap; · simpa only [pure_bind, if_false] using no w
  rw [← lift_test]
  refine Alike.toss (x := .test j v.list _ e _) _ (onCells_map ..) ?_
  rintro ⟨t, S⟩
  dsimp only
  by_cases ht : t
  swap; · simpa only [eq_false ht, false_and, if_false, pure_bind] using no (S, w.2)
  simp only [eq_true ht, true_and, if_true]
  have called := (h.1.opened j n v ho).listed
  by_cases a : s.absent Cs v.list ≠ none ∧ s.book.barred v.list = none
  · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 a.1
    have mb := mem_filter.1 (mem_of_min hb)
    have e₁ (gate) : s.book.step C Cs Q gate (.void v.list b) = pure (True, s.book.barring v.list b) := by
      rw [step_some hk]; simp only [Book.act]; rw [if_pos ⟨fun z => mb.2 (z b mb.1), a.2, mb.1⟩]; rfl
    have good : Good Cs (s.book.barring v.list b) := by have := h.step (C := C) (Q := Q) True (.void v.list b); rwa [e₁] at this
    have lets : (s.book.barring v.list b).Lets C (.seeds j n e) := fun u hu => by
      cases ho.symm.trans hu
      simp only [Book.barring, update_self, Option.elim]
      rintro rfl; exact mb.2 called
    rw [if_pos (Or.inl a), show ({i ∈ v.list.signers \ Cs | ({ list := v.list } : View p) ∉ s.book.called i}.min : Option p.Signer) = some b from hb,
      eq_true (Or.inl a), hb]
    simp only [Option.elim, Notes.tested, if_true, Prod.map_id, id_map]
    unfold Alike leans
    rw [serve_seq, relayed_bind]
    exact Twin.of_same ((void_left e₁ _).left _) ((void_right e₁).left _) (Alike.step (g := g) (Q := Q) (key := key)
      (s := { s with book := s.book.barring v.list b }) (w := (S, w.2)) good (x := .seeds j n e) (gate := True) id (iff_true_intro lets).symm)
  · have e₁ (gate) (b) (hb : s.absent Cs v.list = some b) : s.book.step C Cs Q gate (.void v.list b) = pure (False, s.book) := by
      simp only [Book.step, hk, Book.act]; rw [if_neg fun z => a ⟨by simp [hb], z.2.1⟩]
    have left : (leans C Cs (s.void g C Cs Q key v.list (s.absent Cs v.list)) (S, w.2)).Same (pure (s, S, w.2)) := by
      rcases hb : s.absent Cs v.list with _ | b
      · rfl
      · exact void_left (e₁ · b hb) _
    have right : (relayed g C Cs Q key ((s.absent Cs v.list).elim (pure (notes s w)) fun b => (·.2) <$> (notes s w).pass (.void v.list b)) (s.book, s.vault)).Same
        (pure (notes s w, s.book, s.vault)) := by
      rcases hb : s.absent Cs v.list with _ | b
      · rfl
      · exact void_right (e₁ · b hb)
    have rest := Alike.step (g := g) (Q := Q) (key := key) (w := (S, w.2)) h (x := .seeds j n e) (gate := s.book.Lets C (.seeds j n e)) id Iff.rfl
    simp only [eq_false a, false_or, Notes.tested, if_true, Prod.map_id, id_map]
    unfold Alike
    rw [relayed_bind]
    split_ifs with ok
    · unfold leans; rw [serve_seq]
      exact Twin.of_same (left.left _) (right.left _) rest
    · exact Twin.of_same (.refl _) (right.left _) rest
theorem moves_list (j n msg root pairs) : Moves g C Cs Q key s w (.list j n msg root pairs) := by
  simp only [Moves, State.move, Notes.move]
  by_cases t : s.book.Lists j (s.book.listing j n msg root pairs)
  swap; · rw [if_neg t, if_neg fun z => t z.2]; exact .stay h none
  have hk : s.book.key ≠ none := fun z => by have := t.1; rw [(h.2 z j).2.1] at this; exact this
  rw [if_pos t, if_pos ⟨hk, t⟩]
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 hk
  set l := s.book.listing j n msg root pairs with hl
  -- After ⊥ is named or not.
  have tail (b : Option p.Signer) : Twin (Kept Cs) (sample (unif Word) >>= fun e => onCells (w.1.tie j (n.1.salt j) n.2 e) >>= fun S =>
      leans C Cs (s.void g C Cs Q key l b >>= fun s => s.step g C Cs Q key True (.list j n msg root pairs fun i => (w.1.found l i).getD 0) e) (S, w.2))
      (relayed g C Cs Q key ((b.elim (pure (notes s w)) fun b => (·.2) <$> (notes s w).pass (.void l b)) >>= fun M => do
        let (e, M) ← M.pass (.list j n msg root pairs fun i => (M.coins.found l i).getD 0)
        e.elim (pure (none, M)) fun e => (fun S => (some e, { M with coins := S })) <$> M.coins.tie j (n.1.salt j) n.2 e) (s.book, s.vault)) := by
    obtain ⟨B, good, hB, tB, left, right⟩ : ∃ B : Book p, Good Cs B ∧ B.key = some k ∧ B.Lists j (B.listing j n msg root pairs) ∧
        (∀ w', (leans C Cs (s.void g C Cs Q key l b) w').Same (pure ({ s with book := B }, w'))) ∧
        (relayed g C Cs Q key (b.elim (pure (notes s w)) fun b => (·.2) <$> (notes s w).pass (.void l b)) (s.book, s.vault)).Same
          (pure (notes { s with book := B } w, B, s.vault)) := by
      rcases b with _ | b
      · exact ⟨s.book, h, hk, t, fun _ => .refl _, .refl _⟩
      obtain ⟨r, B, e₁, hB, tB⟩ : ∃ r B, (∀ gate, s.book.step C Cs Q gate (.void l b) = pure (r, B)) ∧ B.key = some k ∧ B.Lists j (B.listing j n msg root pairs) := by
        by_cases c : ¬ s.book.Agreed Cs { list := l } ∧ s.book.barred l = none ∧ b ∈ l.signers \ Cs
        · exact ⟨True, s.book.barring l b, fun _ => by rw [step_some hk]; simp only [Book.act]; rw [if_pos c]; rfl, hk, t⟩
        · exact ⟨False, s.book, fun _ => by simp only [Book.step, hk, Book.act]; rw [if_neg c], hk, t⟩
      exact ⟨B, by have := h.step (C := C) (Q := Q) True (.void l b); rwa [e₁] at this, hB, tB, void_left e₁, void_right e₁⟩
    have good' (e named) : Good Cs (afterList Cs B j (B.listing j n msg root pairs) named e) := by
      have := lawWith_leaves (h := whole g key e) (good.step (C := C) (Q := Q) True (.list j n msg root pairs named)) s.vault
      rw [list_whole hB tB] at this
      exact this _ (PMF.mem_support_pure_iff .. |>.2 rfl)
    rw [relayed_bind]
    refine Twin.of_same (Prog.Same.right _ fun e => Prog.Same.right _ fun S => (Prog.Same.of_eq (serve_seq ..)).trans ((left _).left _)) (right.left _) ?_
    simp only [pure_bind, State.step, list_whole hB tB, PMF.pure_map, serve_sample]
    rw [relayed_bind, relayed_pass, steps]
    dsimp only
    rw [list_truly hB tB, PMF.map_comp, bind_map_left]
    refine Twin.of_same (.refl _) (Prog.Same.sample_map _ _ _) (Twin.same _ fun e => ?_)
    simp only [comp_apply, Option.elim]
    rw [← lift_tie (X := Bytes ⊕ Call p), relayed_map, relayed_lift, Functor.map_map, ← bind_pure_comp _ (onCells (w.1.tie ..))]
    refine Twin.same _ fun S => ?_
    rw [← bind_pure_comp]
    exact Twin.of_same (Prog.Same.sample_pure _ _) (.refl _) (Twin.pure ⟨rfl, rfl, rfl, good' _ _⟩)
  unfold Alike
  rw [leans_list]
  split_ifs with last
  · rw [← lift_barred (X := Bytes ⊕ Call p), relayed_bind, relayed_lift, bind_map_left]
    exact Twin.same _ fun b => tail b
  · exact tail none
theorem moves (x : Move R) : Moves g C Cs Q key s w x := by
  cases x with
  | hash => exact moves_hash h _
  | hand => apply moves_hand h
  | draw => apply moves_draw h
  | take => apply moves_take h
  | list => apply moves_list h
  | seeds => apply moves_seeds h
  | step => apply moves_step h
  | respond => apply moves_respond h
  | «show» => apply moves_show h
  | call => exact moves_call h _
end Moves

theorem partRelay : PartRelay := fun p R C C' Cs Q A g _ => by
  rw [win_outer, fixed_translated]
  refine mean_mono _ fun key _ => score_twin (fun u u' => u'.1 = notes u.1 u.2 ∧ u'.2 = (u.1.book, u.1.vault) ∧ Good Cs u.1.book) ?_ ⟨rfl, rfl, .first⟩ A
    (fun _ _ => last_le ..) fun a u u' z => by rw [z.2.1]
  rintro x ⟨s, w⟩ ⟨M, u⟩ ⟨y, z, h⟩
  dsimp only at y z h; subst y z
  rcases x with x | x
  · exact Twin.pure ⟨rfl, rfl, rfl, h⟩
  · exact Twin.map ((moves h x).mono fun _ _ e => ⟨e.1.symm, e.2⟩)

end LargeFew.Wire.Ends
