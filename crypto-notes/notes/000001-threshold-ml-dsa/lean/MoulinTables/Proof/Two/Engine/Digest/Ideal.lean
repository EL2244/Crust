import MoulinTables.Proof.Two.Engine.Digest.IdealTurn

/-! # The ideal form of the program is the game on keys at the translated adversary -/
noncomputable section
namespace MoulinTables.Two.Run.Hashing
open Common Common.KeyOnly Common.Prog Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Opened Forest
open _root_.MoulinTables.Two.Wire _root_.MoulinTables.Two.Run.Frame Digests Layer Digest
open MoulinCores.Run.Swap (lift aside_serve)
open MoulinTables.Run.Local (leaves_map leaves_map' leaves_seq leaves_ite leaves_bind bind_leaves)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {V : Build (F.setting C C')} {L : Layers V} (G : Digests L) {α : Type}

/-! ## The translator and the game on keys, with names for their parts -/
abbrev LMove (L : Layers V) := Bytes ⊕ {x : F.Turn C C' L.Post // L.Allows x}
abbrev LAns : LMove L → Type := Two (fun _ : Bytes => Out) fun x => x.1.Reply (p.Party → F.Mac) (Layers.Post.Ans L)
abbrev UAns : LMove L ⊕ Digests.Ask L → Type := Two LAns G.Ans
abbrev UCode := Prog (LMove L ⊕ Digests.Ask L) (UAns G)
def out (x : F.Turn C C' L.Post) (h : L.Allows x) : UCode G (x.Reply (p.Party → F.Mac) (Layers.Post.Ans L)) := call (R := UAns G) (.inl (.inr ⟨x, h⟩))
theorem okHash (z) : L.Allows (.hash z) := trivial
theorem okLate (x) : L.Allows (.late x) := trivial
theorem okAsk (z) : L.Allows (.engine (.inr z)) := trivial
theorem okShow (j n i k) : L.Allows (.show j n i k) := trivial
def ownU (z : Digests.Ask L) : UCode G (G.Ans z) := call (R := UAns G) (.inr z)
/-- The move for a label. -/
def labelled : (u : Use L) → Z u → UCode G (u.Val G)
  | .body i, y => out G (.hash (.body y.1 i y.2.1 y.2.2)) (okHash _)
  | .lock i j, y => out G (.hash (.lock y.1 i j y.2)) (okHash _)
  | .shift κ i, l => Prod.fst <$> out G (.late (.plus κ l i)) (okLate _)
  | .pad k false a, l => (G.same _).symm <$> out G (.engine (.inr (.pad k (.list l) a))) (okAsk _)
  | .pad k true a, v => (G.same _).symm <$> out G (.engine (.inr (.pad k (.step v) a))) (okAsk _)
def streamU (f : Option (Forest F.Tag)) (ds : List F.Dg) (u : Use L) : UCode G (u.Val G) :=
  if h : ∃ z, Good u z ∧ f = some (wood u z) then labelled G u h.choose else ownU G (.inr u, ds)
abbrev Notes (L : Layers V) := Seen F.Tag F.Dg × Prop × Lists p
def hostU : (x : Bytes ⊕ Digests.Move L) → Notes L → UCode G (MoveAns G x × Notes L)
  | .inl z, s => (·, s) <$> call (R := UAns G) (.inl (.inl z))
  | .inr (.inl ⟨.key a b c, h⟩), s => (fun k : Option Public => (k, s.1, k ≠ none, s.2.2)) <$> out G (.key a b c) h.1
  | .inr (.inl ⟨.late x, h⟩), s => (fun r => (r, s.1, s.2.1, noted s.2.2 x r.1)) <$> out G (.late x) h.1
  | .inr (.inl x), s => (·, s) <$> out G x.1 x.2.1
  | .inr (.inr (.inl (.inl t, ds))), s => (fun d : F.Dg => (d, s.1.note t ds d, s.2)) <$> ownU G (.inl t, ds)
  | .inr (.inr (.inl (.inr (.shift κ i), ds))), s => (·, s) <$> if s.2.1 then streamU G (s.1.read ds) ds (.shift κ i) else pure 0
  | .inr (.inr (.inl (.inr u, ds))), s => (·, s) <$> streamU G (s.1.read ds) ds u
  | .inr (.inr (.inr (j, n, i, d))), s => (·, s) <$>
    if h : ∃ ρ, ∃ l ∈ s.2.2 j n, s.1 d = some (.key (attemptAt { list := l } i) j true ρ, nil) then out G (.show j n i h.choose) (okShow ..) else pure False
theorem undigested_eq (P : G.Player α) :
    G.undigested P = aside G.law (Prod.fst <$> P.serve (hostU G) (fun _ => none, False, fun _ _ => none)) := by
  rw [undigested]
  congr 3; funext x s
  rcases x with z | ⟨x, h⟩ | ⟨t | u, ds⟩ | ⟨j, n, i, d⟩
  · rfl
  · cases x
    case late x => cases x <;> rfl
    all_goals rfl
  · rfl
  · rcases u with _ | _ | _ | ⟨_, _ | _, _⟩ <;> rfl
  · rfl
variable (N : ℕ) (key : Key)
def hostP : (x : LMove L) → St L → F.Code L.Call L.Ans (LAns x × St L) | .inl z, s => (·, s) <$> hashed z | .inr x, s => L.turn N key 0 x.1 s
def hostR (x : Bytes ⊕ Digests.Move L) (u : Notes L × St L) : Code4 G (MoveAns G x × Notes L × St L) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (hostU G x u.1).serve (lift (hostP N key)) u.2
def hostL (x : Bytes ⊕ Digests.Move L) (u : St L × Held L) : Code4 G (MoveAns G x × St L × Held L) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (hostD G N key x u.1).serve (low G) u.2
def toLeft (u : Notes L × St L) : St L × Held L := ((clear u.2.1, u.2.2), u.1.1, u.2.1.shifts)
def Noted (u : Notes L × St L) : Prop := (u.1.2.1 ↔ u.2.1.desk.book.key ≠ none) ∧ Tracks u.2.1.desk.book u.1.2.2
theorem serve_out (x h) (s : St L) : (out G x h).serve (lift (hostP N key)) s = up G (L.turn N key 0 x s) := serve_call ..
theorem serve_own (z) (s : St L) : (ownU G z).serve (lift (hostP N key)) s = (·, s) <$> mine G z := serve_call ..
theorem low_raw (u : Use L) (ds) (k : Held L) : (rawD G (.inr u, ds)).serve (low G) k = if h : ∃ z, Good u z ∧ k.1.read ds = some (wood u z) then
    (own G u h.choose).serve (low G) k else (·, k) <$> mine G (.inr u, ds) := by
  simp only [rawD, own, serve_call, low, Scheme.idealTop, Digest.Scheme.ideal, Scheme.label]
  split_ifs
  · simp only [Option.elim, via_map, serve_map, Functor.map_map]
  · simp only [Option.elim, Scheme.raw, via_map, via_call, back, serve_map, serve_call, Common.keeps, Functor.map_map, mine]
/-- A label other than a shift leaves the memory as it is. -/
theorem labelled_still (u : Use L) (hu : ∀ κ i, u ≠ .shift κ i) (z : Z u) : ∃ y : Code4 G (u.Val G),
    (∀ s : St L, (labelled G u z).serve (lift (hostP N key)) s = (·, s) <$> y) ∧ ∀ k, (own G u z).serve (low G) k = (·, k) <$> y := by
  rcases u with i | ⟨i, j⟩ | ⟨κ, i⟩ | ⟨κ, _ | _, a⟩
  · exact ⟨_, fun s => rfl, low_route G (.inr (.hash (.body z.1 i z.2.1 z.2.2)))⟩
  · exact ⟨_, fun s => rfl, low_route G (.inr (.hash (.lock z.1 i j z.2)))⟩
  · exact absurd rfl (hu κ i)
  · exact ⟨(G.same _).symm <$> call (R := Ans4 G) (.inl (.inl (.inl (.inr (.pad κ (.list z) a))))), fun s => rfl, fun k => rfl⟩
  · exact ⟨(G.same _).symm <$> call (R := Ans4 G) (.inl (.inl (.inl (.inr (.pad κ (.step z) a))))), fun s => rfl, fun k => rfl⟩
theorem stream_still (u : Use L) (hu : ∀ κ i, u ≠ .shift κ i) (ds) (k : Held L) : ∃ y : Code4 G (u.Val G),
    (∀ s : St L, (streamU G (k.1.read ds) ds u).serve (lift (hostP N key)) s = (·, s) <$> y) ∧ (rawD G (.inr u, ds)).serve (low G) k = (·, k) <$> y := by
  rw [low_raw, streamU]
  split_ifs with h
  · obtain ⟨y, a, b⟩ := labelled_still G N key u hu h.choose
    exact ⟨y, a, b k⟩
  · exact ⟨_, serve_own G N key _, rfl⟩
theorem leaves_serve {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {J : α → Prop} {x : Prog Q R α} (hx : Leaves J x) (h : (c : Q) → σ → Prog Q' R' (R c × σ)) (s : σ) :
    Leaves (fun r => J r.1) (x.serve h s) := by
  induction x generalizing s with
  | ret a => exact hx
  | draw l k ih => exact fun b => ih b (hx b) s
  | ask c k ih => exact leaves_seq _ fun r => ih r.1 (hx r.1) r.2
/-- The memory after a call that comes after Commit. -/
def later (s : F.Home) (B : Book p) (W : Vault p) : F.Home := { s with desk := { s.desk with book := B }, shifts := W.shifts }
theorem late_right {x : Two.Call p} {s : F.Home} (e : Late x ∧ s.desk.Admits x) (k : L.Rings) : L.turn N key 0 (.late x) (s, k) =
    Frame.beside key (Book.step C C'.1 N x s.desk.book) { shifts := s.shifts } >>= fun r => (Keying.sends r.1.2 x r.1.1).elim
      (pure ((r.1.1, none), later s r.1.2 r.2, k)) fun y => Frame.beside key (Desk.picks { s.desk with book := r.1.2 } y.2) r.2 >>= fun c =>
        (fun u => ((r.1.1, some ⟨y.2, u⟩), later s r.1.2 c.2, k)) <$> L.send (s.mine y.1) (k.at y.1) y.1 c.1 0 key.1.2 0 y.2 := by
  simp only [Layers.turn]
  rw [if_pos e]
  refine congrArg _ (funext fun r => ?_)
  simp only [Keying.note_eq e.1]
  cases Keying.sends r.1.2 x r.1.1 <;> rfl
theorem late_left {x : Two.Call p} {s : F.Home} (e : Late x ∧ s.desk.Admits x) (k : L.Rings) : turnD G N key (.late x) (clear s, k) =
    shiftedD G (Book.step C C'.1 N x s.desk.book) >>= fun r => (Keying.sends r.2 x r.1).elim
      (pure ((r.1, none), clear (later s r.2 {}), k)) fun y => shiftedD G (Desk.picks { s.desk with book := r.2 } y.2) >>= fun c =>
        (fun u => ((r.1, some ⟨y.2, u⟩), clear (later s r.2 {}), k)) <$> (L.send (s.mine y.1) (k.at y.1) y.1 c 0 key.1.2 0 y.2).via (routeD G) := by
  simp only [turnD]
  rw [if_pos (show Late x ∧ (clear s).desk.Admits x from e)]
  refine congrArg _ (funext fun r => ?_)
  simp only [Keying.note_eq e.1]
  cases Keying.sends r.2 x r.1 <;> rfl
theorem late_keeps (x : Two.Call p) (s : F.Home) (k : L.Rings) {u : Lists p} (h : Tracks s.desk.book u) :
    Leaves (fun r => r.2.1.desk.book.key = s.desk.book.key ∧ Tracks r.2.1.desk.book (noted u x r.1.1)) (L.turn N key 0 (.late x) (s, k)) := by
  by_cases e : Late x ∧ s.desk.Admits x
  · rw [late_right N key e]
    refine leaves_bind (leaves_serve (tracks_step (.inl e.1) h) _ _) fun r a => ?_
    cases Keying.sends r.1.2 x r.1.1
    exacts [a, leaves_seq _ fun _ => leaves_map _ fun _ => a]
  · simp only [Layers.turn]
    rw [if_neg e]
    cases x <;> exact ⟨rfl, h⟩
theorem late_same (x : Two.Call p) (s : F.Home) (k : L.Rings) (n : Seen F.Tag F.Dg) : ((turnD G N key (.late x) (clear s, k)).serve (low G) (n, s.shifts)).Same
    ((fun r => ((r.1, clear r.2.1, r.2.2), n, r.2.1.shifts)) <$> up G (L.turn N key 0 (.late x) (s, k))) := by
  by_cases e : Late x ∧ s.desk.Admits x
  · rw [late_right N key e, late_left G N key e, serve_seq, up, via_bind, _root_.map_bind]
    refine ((low_shifted G key (Late.lite_step (h := .inl e.1) ..) n { shifts := s.shifts }).left _).trans ?_
    rw [bind_map_left]
    refine .right _ fun r => ?_
    dsimp only
    cases Keying.sends r.1.2 x r.1.1
    · exact .of_eq rfl
    · simp only [Option.elim, serve_seq, via_bind, _root_.map_bind]
      refine ((low_shifted G key (Late.lite_picks ..) n r.2).left _).trans ?_
      rw [bind_map_left]
      refine .right _ fun c => .of_eq ?_
      simp only [serve_map, low_routed, via_map, Functor.map_map, up]; rfl
  · simp only [Layers.turn, turnD]
    rw [if_neg e, if_neg (show ¬ (Late x ∧ (clear s).desk.Admits x) from e)]
    exact .of_eq rfl
theorem plus_same (κ l i) (s : F.Home) (k : L.Rings) (e : s.desk.book.key ≠ none) : (up G (L.turn N key 0 (.late (.plus κ l i)) (s, k))).Same
    ((fun r => ((r.1, none), { s with shifts := r.2 }, k)) <$> cell G (κ, l, i) s.shifts) := by
  obtain ⟨k₀, e⟩ := Option.ne_none_iff_exists'.1 e
  have a : Book.step C C'.1 N (.plus κ l i) s.desk.book = (·, s.desk.book) <$> vault (.plus κ l i) := by unfold Book.step; rw [e]; rfl
  rw [late_right N key (x := .plus κ l i) ⟨trivial, trivial⟩, a]
  refine Prog.Same.trans ?_ ((cell_same G _ _).map _).symm
  exact Prog.Same.sample_map (lookUp s.shifts (κ, l, i)) (fun r => (r.1, ({ shifts := r.2 } : Vault p))) fun r => pure ((r.1, none), later s s.desk.book r.2, k)
theorem show_eq {u : Notes L} {s : F.Home} (t : Tracks s.desk.book u.2.2) (k : L.Rings) (j n i d) :
    (hostU G (.inr (.inr (.inr (j, n, i, d)))) u).serve (lift (hostP N key)) (s, k) =
      pure (if ∃ a ∈ s.desk.sentAt j n i, u.1 d = some (.key a j true ((s.mine j).keys a true), nil) then
        ((True, u), { s with desk := { s.desk with book := still C univ N s.desk.book (.reclaim j n i) } }, k) else ((False, u), s, k)) := by
  have at' {a} (h : a ∈ s.desk.sentAt j n i) : ∃ l ∈ u.2.2 j n, a = attemptAt { list := l } i := by
    obtain ⟨o, ho, e⟩ := Option.bind_eq_some_iff.1 h
    split_ifs at e
    exact ⟨_, t j n o ho, (Option.some.inj e).symm⟩
  simp only [hostU, serve_map]
  split_ifs with h g g
  · obtain ⟨a, ha, e⟩ := g
    obtain ⟨l, hl, e'⟩ := h.choose_spec
    have : h.choose = (s.mine j).keys a true := by have := e'.symm.trans e; simp only [Option.some.injEq, Prod.mk.injEq, Tag.key.injEq] at this; exact this.1.2.2.2
    rw [serve_out]; simp only [Layers.turn, Frame.turn]
    rw [if_pos ⟨a, ha, this⟩]; rfl
  · rw [serve_out]; simp only [Layers.turn, Frame.turn]
    rw [if_neg]; · rfl
    rintro ⟨a, ha, e⟩
    obtain ⟨l, hl, e'⟩ := h.choose_spec
    obtain ⟨l', hl', rfl⟩ := at' ha
    obtain rfl : l = l' := Option.some.inj (hl.symm.trans hl')
    exact g ⟨_, ha, e ▸ e'⟩
  · obtain ⟨a, ha, e⟩ := g
    obtain ⟨l, hl, rfl⟩ := at' ha
    exact absurd ⟨_, l, hl, e⟩ h
  · rfl
theorem left_shift (κ i ds) (s : St L) : hostD G N key (.inr (.inr (.inl (.inr (.shift κ i), ds)))) s =
    if s.1.desk.book.key = none then pure (0, s) else (·, s) <$> rawD G (.inr (.shift κ i), ds) := by
  split_ifs with b
  exacts [congrArg (_ <$> ·) (if_pos b), congrArg (_ <$> ·) (if_neg b)]
theorem right_shift (κ i ds) (u : Notes L) : hostU G (.inr (.inr (.inl (.inr (.shift κ i), ds)))) u =
    if u.2.1 then (if h : ∃ l, Good (.shift κ i : Use L) l ∧ u.1.read ds = some (wood (.shift κ i : Use L) l) then
      (fun r => (r.1, u)) <$> out G (.late (.plus κ h.choose i)) (okLate _) else (·, u) <$> ownU G (.inr (.shift κ i), ds)) else pure (0, u) := by
  split_ifs with b c
  exacts [(congrArg (_ <$> ·) ((if_pos b).trans (dif_pos c))).trans (Functor.map_map ..), congrArg (_ <$> ·) ((if_pos b).trans (dif_neg c)), congrArg (_ <$> ·) (if_neg b)]
theorem early_of {x : F.Turn C C' L.Post} (h : Digests.Allows L x) (n : ∀ y, x ≠ .late y) : Early x := by
  cases x <;> first | trivial | exact h.1.elim | exact h.2.elim | exact absurd rfl (n _)
theorem keeps_noted (x : Bytes ⊕ Digests.Move L) (u : Notes L × St L) (h : Noted u) : Leaves (fun r => Noted r.2) (hostR G N key x u) := by
  obtain ⟨u, s, k⟩ := u
  have still' {β : Type} {y : Code4 G β} {z : UCode G β} (e : z.serve (lift (hostP N key)) (s, k) = (·, s, k) <$> y) :
      Leaves (fun r : β × Notes L × St L => Noted r.2) ((fun r => (r.1.1, r.1.2, r.2)) <$> ((·, u) <$> z).serve (lift (hostP N key)) (s, k)) := by
    rw [serve_map, e, Functor.map_map, Functor.map_map]; exact leaves_map _ fun _ => h
  rcases x with z | ⟨x, a⟩ | ⟨t | v, ds⟩ | ⟨j, n, i, d⟩
  · exact leaves_map (call (R := Ans4 G) (.inl (.inl (.inr z)))) (f := fun r => (r, u, s, k)) fun _ => h
  · by_cases c : ∃ y, x = .late y
    · obtain ⟨y, rfl⟩ := c
      simp only [hostR, hostU, serve_map, serve_out, Functor.map_map]
      exact leaves_map' (MoulinTables.Run.Local.leaves_via (late_keeps N key y s k h.2) _) fun r e => ⟨by rw [show r.2.1.desk.book.key = _ from e.1]; exact h.1, e.2⟩
    · have e := MoulinTables.Run.Local.leaves_via (turn_keeps N key (early_of a fun y d => c ⟨y, d⟩) s k) fun c => call (R := Ans4 G) (.inl c)
      have t {B : Book p} (b : B.lists = s.desk.book.lists) : Tracks B u.2.2 := fun j n o d => h.2 j n o (b ▸ d)
      cases x
      case late y => exact absurd ⟨y, rfl⟩ c
      case key =>
        simp only [hostR, hostU, serve_map, Functor.map_map]
        erw [serve_out]
        exact leaves_map' e fun r b => ⟨by rw [show r.2.1.desk.book.key = r.1 from b.2.2], t b.2.1⟩
      all_goals
        simp only [hostR, hostU, serve_map, serve_out, Functor.map_map]
        exact leaves_map' e fun r b => ⟨by rw [show r.2.1.desk.book.key = s.desk.book.key from b.2.2]; exact h.1, t b.2.1⟩
  · exact leaves_map (mine G (.inl t, ds)) (f := fun d => (d, (u.1.note t ds d, u.2), s, k)) fun _ => h
  · by_cases c : ∃ κ i, v = .shift κ i
    · obtain ⟨κ, i, rfl⟩ := c
      rw [hostR, right_shift]
      split_ifs with a b
      · simp only [serve_map, Functor.map_map]
        erw [serve_out]
        exact leaves_map' (MoulinTables.Run.Local.leaves_via (late_keeps N key (.plus κ b.choose i) s k h.2) _) fun r e => ⟨by rw [show r.2.1.desk.book.key = _ from e.1]; exact h.1, e.2⟩
      · exact still' (serve_own G N key _ _)
      · exact h
    · obtain ⟨y, e, -⟩ := stream_still G N key v (fun κ i d => c ⟨κ, i, d⟩) ds (u.1, s.shifts)
      cases v
      case shift κ i => exact absurd ⟨κ, i, rfl⟩ c
      all_goals exact still' (e _)
  · rw [hostR, show_eq G N key h.2]
    split_ifs
    · have := tracks_still (C := C) (D := univ) (N := N) h.2 j n i
      exact ⟨by rw [show (still C univ N s.desk.book (.reclaim j n i)).key = _ from this.1]; exact h.1, this.2⟩
    · exact h
theorem step_same (x : Bytes ⊕ Digests.Move L) (u : Notes L × St L) (h : Noted u) :
    (hostL G N key x (toLeft u)).Same ((fun r => (r.1, toLeft r.2)) <$> hostR G N key x u) := by
  obtain ⟨u, s, k⟩ := u
  rcases x with z | ⟨x, a⟩ | ⟨t | v, ds⟩ | ⟨j, n, i, d⟩
  · exact .of_eq rfl
  · by_cases c : ∃ y, x = .late y
    · obtain ⟨y, rfl⟩ := c
      simp only [hostL, hostD, hostR, hostU, toLeft, serve_map, serve_out, Functor.map_map]
      refine ((late_same G N key y s k u.1).map _).trans (.of_eq ?_)
      rw [Functor.map_map]
    · have ea := early_of a fun y d => c ⟨y, d⟩
      have e := MoulinTables.Run.Local.leaves_via (turn_keeps N key ea s k) fun c => call (R := Ans4 G) (.inl c)
      have l : hostL G N key (.inr (.inl ⟨x, a⟩)) (toLeft (u, s, k)) =
          (fun r => (r.1, (clear r.2.1, r.2.2), u.1, r.2.1.shifts)) <$> up G (L.turn N key 0 x (s, k)) := by
        have : turnD G N key x (clear s, k) = (L.turn N key 0 x (clear s, k)).via (routeD G) := by
          cases x <;> first | rfl | exact absurd ⟨_, rfl⟩ c
        simp only [hostL, hostD, toLeft, this, low_routed]
        simp only [turn_clear N key ea, up, via_map, Functor.map_map]
        exact bind_leaves e fun r b => by show Prog.ret _ = Prog.ret _; beta_reduce; rw [b.1]
      rw [l]
      cases x
      case late y => exact absurd ⟨y, rfl⟩ c
      case key => exact .of_eq (by simp only [hostR, hostU, toLeft, serve_map, Functor.map_map]; erw [serve_out])
      all_goals exact .of_eq (by simp only [hostR, hostU, toLeft, serve_map, serve_out, Functor.map_map])
  · exact .of_eq rfl
  · by_cases c : ∃ κ i, v = .shift κ i
    · obtain ⟨κ, i, rfl⟩ := c
      rw [hostL, hostR, left_shift, right_shift]
      by_cases b : s.desk.book.key = none
      · rw [if_pos (show (toLeft (u, s, k)).1.1.desk.book.key = none from b), if_neg fun d => h.1.1 d b]; exact .of_eq rfl
      rw [if_neg (show ¬ (toLeft (u, s, k)).1.1.desk.book.key = none from b), if_pos (h.1.2 b), serve_map, low_raw]
      by_cases g : ∃ l, Good (.shift κ i : Use L) l ∧ u.1.read ds = some (wood (.shift κ i : Use L) l)
      · rw [dif_pos g, dif_pos (show ∃ l, Good (.shift κ i : Use L) l ∧ (toLeft (u, s, k)).2.1.read ds = some (wood (.shift κ i : Use L) l) from g), low_shift, serve_map,
          serve_out]
        simp only [Functor.map_map]
        refine Prog.Same.trans (.of_eq ?_) ((plus_same G N key κ g.choose i s k b).map _).symm
        rw [Functor.map_map]; rfl
      · rw [dif_neg g, dif_neg (show ¬ ∃ l, Good (.shift κ i : Use L) l ∧ (toLeft (u, s, k)).2.1.read ds = some (wood (.shift κ i : Use L) l) from g)]
        exact .of_eq rfl
    · obtain ⟨y, e, e'⟩ := stream_still G N key v (fun κ i d => c ⟨κ, i, d⟩) ds (u.1, s.shifts)
      cases v
      case shift κ i => exact absurd ⟨κ, i, rfl⟩ c
      all_goals exact .of_eq (by simp only [hostL, hostD, hostR, hostU, toLeft, serve_map, e, e', Functor.map_map])
  · rw [hostR, show_eq G N key h.2]
    refine .of_eq ?_
    simp only [hostL, hostD, showsD, toLeft, show (clear s).desk = s.desk from rfl, show (clear s).mine = s.mine from rfl]
    rcases s.desk.sentAt j n i with _ | a
    · rw [if_neg (by simp)]; rfl
    · by_cases g : u.1 d = some (.key a j true ((s.mine j).keys a true), nil)
      · rw [if_pos ⟨a, rfl, g⟩]
        simp only [Option.elim, serve_map, serve_seq, serve_call, low, Scheme.idealTop, Digest.Scheme.ideal, via_pure, serve_pure, map_pure, pure_bind]
        rw [if_pos (show u.1 d = some (.key a j true (((clear s).mine j).keys a true), nil) from g)]; rfl
      · rw [if_neg (by simpa using g)]
        simp only [Option.elim, serve_map, serve_seq, serve_call, low, Scheme.idealTop, Digest.Scheme.ideal, via_pure, serve_pure, map_pure, pure_bind]
        rw [if_neg (show ¬ u.1 d = some (.key a j true (((clear s).mine j).keys a true), nil) from g)]; rfl

theorem aside_same {Q Y : Type} {R : Q → Type} {A : Y → Type} (ν : (z : Y) → PMF (A z)) {x y : Prog (Q ⊕ Y) (Two R A) α} (e : x.Same y) : (aside ν x).Same (aside ν y) :=
  (e.serve _ _).map _
theorem idealIs : IdealIs := by
  intro p F C C' V L G N P W
  rw [flat5, Layers.play]
  refine (aside_same _ (aside_same _ (aside_same _ ?_))).env_law W
  have left : aside (fun _ : Sh p => unif Plus) ((Prod.fst <$> (bodyD G N P).serve (scheme G).idealTop fun _ => none).via (back G)) =
      sample (ideal Stock.key) >>= fun key => sample (maskedKey key.2) >>= fun w =>
        (P w).serve (hostL G N key) (toLeft ((fun _ => none, False, fun _ _ => none), { fixed := True }, fun _ => none)) >>= fun r =>
          up G (last key r.1 r.2.1.1.desk.book) := by
    have e : aside (fun _ : Sh p => unif Plus) ((Prod.fst <$> (bodyD G N P).serve (scheme G).idealTop fun _ => none).via (back G)) =
        Prod.fst <$> (bodyD G N P).serve (low G) (fun _ => none, fun _ => none) := by
      rw [aside, via_map, via_serve, serve_map, serve_serve_pair, Functor.map_map, Functor.map_map]; rfl
    rw [e]
    simp only [bodyD, serve_seq, serve_sample, bind_map_left, _root_.map_bind, serve_serve_pair, low_routed, Functor.map_map, id_map']
    rfl
  have right (key : Key) (w) : ((G.undigested (P w)).serve (hostP N key) ({ fixed := True }, fun _ => none) >>= fun r => last key r.1 r.2.1.desk.book) =
      aside G.law ((P w).serve (hostR G N key) ((fun _ => none, False, fun _ _ => none), { fixed := True }, fun _ => none) >>= fun r =>
        up G (last key r.1 r.2.2.1.desk.book)) := by
    rw [undigested_eq, aside_serve, aside_bind, serve_map, serve_serve_pair, bind_map_left, bind_map_left]; rfl
  rw [left]
  refine Prog.Same.trans (p' := sample (ideal Stock.key) >>= fun key => sample (maskedKey key.2) >>= fun w =>
    (G.undigested (P w)).serve (hostP N key) ({ fixed := True }, fun _ => none) >>= fun r => last key r.1 r.2.1.desk.book) ?_ (.of_eq ?_)
  · simp only [right]
    refine .right (sample _) fun key => .right (sample _) fun w => aside_same _ ?_
    refine ((Top.same_through toLeft Noted (step_same G N key) (keeps_noted G N key) (P w) _ ⟨by simp, fun _ _ _ e => by cases e⟩).left _).trans (.of_eq ?_)
    rw [bind_map_left]; rfl
  · congr 1

end MoulinTables.Two.Run.Hashing
