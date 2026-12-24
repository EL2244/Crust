import Block.Late.Witness.Lift
import Block.Late.Proof.Exact
/-! # The paths -/
noncomputable section
namespace Block.Late.Witness
open Common Common.Threshold Common.Channels Moulin Finset Classical Function Middle Block.Witness
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit Slot)
set_option linter.unusedSectionVars false
section
variable [kit : Kit] [Path] {msg : Bytes}

abbrev early : List (ℕ × Note τ) := [(3, .release []), (1, .token ()), (0, .key key0)]
attribute [local irreducible] pick in
theorem can_upTo (zero : Vanishes Path.k) {c : Config (Block.scheme caps)} (A : At (cmd msg) c 0 [] .init .empty (.init _)) :
    Can table (upTo a₀ msg) c fun k c' => ∃ v B, k = ⟨key0, 0, bat, true, 0, [.v v, .W 0, load0], 0, sig0 0⟩ ∧ Fresh B 28 ∧
      At (cmd msg) c' 4 early (om msg (pick0 0) [.v v, .W 0]) prep1 B := by
  have z : (0 : Val) .load = 0 ∧ (0 : Val) .dw = 0 ∧ (0 : Val) .W = 0 ∧ (0 : Val) .masked = 0 := ⟨rfl, rfl, rfl, rfl⟩
  refine .bind (.bind ((can_keygen (one msg) rfl A).mono ?_))
  rintro _ c ⟨rfl, B, F, A⟩
  refine .bind ((can_go (one msg) A (.inr ⟨rfl, rfl, rfl⟩) (mem_join (by rw [stored_0]; rfl))).mono fun _ _ ⟨_, A⟩ => ?_)
  refine .bind ((Stops.sure_coin A tosses Path.k).can.mono ?_)
  rintro _ _ ⟨rfl, A⟩
  refine .bind ((can_name A 1 bat).mono fun _ _ A => .bind ((can_round (o := none) (l := []) (m' := bm []) (b' := prep1) (v := 0)
    (one msg) A (.inr ⟨rfl, rfl, rfl⟩) (pair1 _ _) F rfl ?_).mono ?_))
  · simp only [cmd, Machine.step, Machine.start, stored_0, Option.elim]
    refine mem_fetch ?_ ?_ (mem_map batch0 (zero_batch zero) rfl) ?_
    · erw [name1]; rw [prepT, prep0, name0]; simp [Prep.may, Prep.toss, Prep.join, Prep.give, Prep.empty, bad, Task.S]
    · erw [name1]; rw [prepT, prep0, name0]; simp [Prep.toss, Prep.join, Prep.give, Prep.empty]
    · rw [deliver1]; exact mem_of_eq (b₀ ..)
  rintro _ _ ⟨rfl, B, F, A⟩
  simp only [z]
  refine .bind ((can_vow (one msg) A (pair1 _ _) F rfl rfl (b₁ ..) b₂).mono ?_)
  rintro _ _ ⟨B, p, F, A⟩
  refine .bind ((can_go (one msg) A (.inl ⟨rfl, rfl⟩) (mem_of_eq (b₃ _ _ p))).mono fun _ c ⟨_, A⟩ => .pure ?_)
  refine .bind (.map ((can_reply (n := 3) (one msg) A (.inr ⟨rfl, rfl, rfl⟩) (mem_of_eq (o₀ ..))).mono ?_))
  rintro _ _ ⟨rfl, -, A⟩
  obtain ⟨s, F⟩ := sent_sum (B := (Board.act bad 0 (.follow 2) _).2) (pair1 (some (a₀, msg)) [load0]) (k := 25) (F.mono (by decide)) rfl 0
  refine .bind (.bind ((can_look A _).mono ?_))
  rintro _ _ ⟨rfl, A⟩
  simp only [s, Option.join, Option.bind, id, Option.getD, z]
  obtain ⟨v, h⟩ := o₁ (prep1, 0) _ msg
  refine .bind ((can_round (one msg) A (.inl ⟨rfl, rfl⟩) (pair1 _ _) F rfl (mem_of_eq h)).mono ?_)
  rintro _ _ ⟨rfl, B, F, A⟩
  simp only [Field.of_self]
  refine .bind ((can_round (one msg) A (.inl ⟨rfl, rfl⟩) (pair1 _ _) F rfl (mem_of_eq (o₂ ..))).mono ?_)
  rintro _ _ ⟨rfl, B, F, A⟩
  refine .pure (.bind (.bind ((can_oracle _).mono ?_))); rintro _ _ ⟨rfl, rfl⟩
  refine .bind ((can_plain (p := digest (fun y => call (Oracle.hash y)) _ _) (fun _ _ => trivial) _).mono ?_); rintro _ _ ⟨-, rfl⟩
  refine .bind ((can_oracle _).mono ?_); rintro _ c ⟨rfl, rfl⟩
  exact .pure (.pure ⟨v, B, rfl, F, A⟩)
theorem honest_of {R v w k l h c} (T : Told (cmd msg) v k l) (H : Held R v w) (b : ¬ bad c) : (model caps).Honest w h c :=
  ⟨⟨c, rfl, trivial⟩, fun ⟨_, e, q, _⟩ => b (T.corrupt ▸ H.1.1 ▸ e ▸ q)⟩
theorem stay {R v w k l new} (T : Told (cmd msg) v k l) (H : Held R v w) : ¬ (model caps).Agreed w true hold0 new := fun ⟨aux, a⟩ =>
  not_le.2 (bears fun x p => p.elim (fun ⟨i, _, n, e⟩ => by
    have := ((T.started ..).1 (H.1.2 ▸ e)).2.2; rcases n with _ | _ | _ | _ | n <;> cases this) fun p => by_contra fun b => p (honest_of T H b)).1 a
theorem guards {R v w k l} (T : Told (cmd msg) v k l) (H : Held R v w) (hk : 0 < k) (hl : (0, .key key0) ∈ l) : (model caps).Protects w true hold0 := by
  refine ⟨.inr ⟨0, mem_insert_self .., 0, rfl, 0, _, H.1.2 ▸ (T.started ..).2 ⟨rfl, hk, rfl⟩, (H.2.1 _ _ _ (by nofun)).1 ((T.noted ..).2 ⟨rfl, hl⟩)⟩, fun x r => ?_⟩
  obtain rfl : x = hold0 := by
    induction r with
    | first => rfl
    | next _ a ih => subst ih; exact absurd a (stay T H)
  exact bears fun c p => by_contra fun b => p (honest_of T H b)
abbrev Cfg := Config (scheme caps)
def begin (s : Pair) : Cfg := ⟨⟨(), ({1} : Finset ℕ).toList.map .corrupt⟩, fun _ => .init, (.empty, s), .init _⟩
/-- Along the table, the program can go from the state c to a result that meets P. -/
def Goes {α : Type} (p : Prog (Move (scheme caps)) Move.Reply α) (c : Cfg) (P : α → Cfg → Prop) : Prop :=
  ∃ r ∈ (fixed table (p.serve (model caps).answer c)).support, P r.1 r.2
theorem Goes.bind {α β : Type} {p : Prog (Move (scheme caps)) Move.Reply α} {f : α → Prog _ _ β} {c P} (h : Goes p c fun a c' => Goes (f a) c' P) :
    Goes (p >>= f) c P := by
  obtain ⟨r, hr, u, hu, h⟩ := h
  exact ⟨u, by rw [serve_seq]; exact mem_then r hr hu, h⟩
theorem pos_of {α : Type} {goal : Goal (scheme caps) α} {A : Adversary (scheme caps) α}
    (h : ∀ i, Goes (A i) (begin 0) fun a c => True ∈ (fixed table (goal a c)).support) : 0 < chance goal A := by
  refine ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)
  rw [Env.law_random]
  refine mem_lazy (g := table) (fun z => by cases z <;> exact mem_unif _) ?_ _ nofun
  obtain ⟨r, hr, w⟩ := h _
  exact mem_bind 0 zero_key ((fixed_bind' table _ _).symm ▸ (PMF.mem_support_bind_iff ..).2 ⟨r, hr, w⟩)
/-- The late state beside an early state. -/
def Near (R : ℕ → ℕ → Bytes → Prop) (c : Config (Block.scheme caps)) (c' : Cfg) : Prop := c' = ⟨c'.log, c.state, c.shared⟩ ∧ Held R c.log c'.log
theorem Near.goes {α : Type} {R c c' P} {p : Relay α} (n : Near R c c') (b : Blind p) (h : Can table p c P) :
    Goes (p.via toLate) c' fun a d' => ∃ d, P a d ∧ Near R d d' := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨w, m, H⟩ := lift b n.2 r hr
  exact ⟨(r.1, ⟨w, r.2.state, r.2.shared⟩), by rw [n.1]; exact m, r.2, h, rfl, H⟩
theorem goes_upTo (zero : Vanishes Path.k) : Goes ((upTo a₀ msg).via toLate) (begin 0) fun k c' => ∃ c, (∃ v B,
    k = ⟨key0, 0, bat, true, 0, [.v v, .W 0, load0], 0, sig0 0⟩ ∧ Fresh B 28 ∧ At (cmd msg) c 4 early (om msg (pick0 0) [.v v, .W 0]) prep1 B) ∧
      Near (fun _ _ _ => False) c c' :=
  Near.goes (c := ⟨⟨(), ({1} : Finset ℕ).toList.map .corrupt⟩, fun _ => .init, (.empty, 0), .init _⟩)
    ⟨rfl, ⟨funext fun i => by simp [begin, Log.Corrupt], funext fun _ => funext fun _ => funext fun _ => by simp [begin, Log.Started]⟩,
      fun _ _ _ _ => by simp [begin, Log.Noted], fun _ _ _ => by simp [begin, Log.Noted]⟩ (blind_upTo _ _)
    (can_upTo zero ⟨⟨funext fun i => by simp [Log.Corrupt, bad], fun _ _ _ => by simp [Log.Started], fun _ _ _ => by simp [Log.Noted]⟩, rfl, rfl⟩)
theorem goes_last {v B c c'} {k : Known} (e : k.σ = 0) (A : At (cmd msg) c 4 early (om msg (pick0 0) [.v v, .W 0]) prep1 B)
    (n : Near (fun _ _ _ => False) c c') : Goes (last k) c' fun z d' => (∃ o ∈ z, ∃ y, .release y ∈ o.2) ∧ ∃ d,
      At (cmd msg) d 4 early (lm.set 3 none) prep1 (B.act bad 0 (.send (Place.at ⟨1, bat, some (a₀, msg), [.sum 0, .v v, .W 0, load0]⟩) 0)).2 ∧
      Near (fun i n y => i = 0 ∧ n = 3 ∧ y = take 48 ans) d d' := by
  obtain ⟨r, hr, e₁, lg, A'⟩ := can_reply (n := 3) (one msg) A (.inl ⟨rfl, rfl⟩) (mem_of_eq (o₃ _ _ msg v (pick0 0)))
  have rel : releases 3 (.inr (.sum 0)) (c.state 0) = some (take 48 ans) := by
    rw [A.state]; simp only [releases, om, set_runs]; exact congrArg (Option.map _) loaded_1
  rw [serve_call] at hr
  refine ⟨(mend c.state (.step 0 3 (.inr (.sum 0))) r.1, ⟨grow c.state c'.log (.step 0 3 (.inr (.sum 0))) r.1, r.2.state, r.2.shared⟩), ?_, ?_, r.2, A', rfl, ?_⟩
  · rw [last, e, serve_call, n.1, show (model caps).answer _ _ = _ from answer_renote caps n.2.1 (.step 0 3 (.inr (.sum 0))), Core.fix_map]
    exact (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩
  · rw [e₁]; exact ⟨_, rfl, _, by simp [notes, rel]; rfl⟩
  · rw [lg, e₁]; exact n.2.step fun _ _ _ => by simp [rel, eq_comm]
attribute [local irreducible] pick in
theorem can_assembling {v B c} {k : Known} (e : k = ⟨key0, 0, bat, true, 0, [.v v, .W 0, load0], 0, sig0 0⟩) (F : Fresh B 28)
    (A : At (cmd msg) c 4 early (lm.set 3 none) prep1 (B.act bad 0 (.send (Place.at ⟨1, bat, some (a₀, msg), [.sum 0, .v v, .W 0, load0]⟩) 0)).2) :
    Can table (assembling a₀ msg k) c fun _ c' => Told (cmd msg) c'.log 5 ((4, .signature (sig0 (pick0 0).offset)) :: early) := by
  subst e
  obtain ⟨s, -⟩ := sent_sum (pair1 (some (a₀, msg)) [.sum 0, .v v, .W 0, load0]) F rfl 0
  refine .bind ((can_look A _).mono ?_)
  rintro _ _ ⟨rfl, A⟩
  refine .bind ((can_plain (noDraw_pickOn _ _ _) _).mono ?_)
  rintro p _ ⟨-, rfl⟩
  simp only [s, Option.join, Option.bind, id, Option.getD, show (0 : Val) .z = 0 from rfl, modq_zero, smul_zero, scale_zero,
    show embed 0 = 0 from funext fun _ => by simp [embed], add_zero]
  generalize (Board.look bad _ _).2 = B' at A
  refine .bind ((can_go (one msg) A (.inr ⟨rfl, rfl, rfl⟩) (mem_pure _)).mono fun _ _ ⟨_, A⟩ => ?_)
  exact .bind ((can_go (n := 4) (o := none) (l := [.signature (sig0 (pick0 0).offset)])
    (m' := ((lm.set 3 none).set 4 (Run.gathering key0 msg)).set 4 none) (b' := prep1) (B' := B') (one msg) A (.inl ⟨rfl, rfl⟩)
    (mem_of_eq (by simp only [Machine.step, set_runs]; exact g₁ ..))).mono fun _ _ h => .pure h.2.told)
theorem mem_notes {w : Log (scheme caps)} {i n y} : y ∈ w.notes i n ↔ w.Noted i n y := by
  rw [Log.notes, List.mem_flatMap]
  constructor
  · rintro ⟨_ | _, h, m⟩
    · dsimp only at m; split_ifs at m with e
      · obtain ⟨rfl, rfl⟩ := e; exact ⟨_, _, _, h, m⟩
      · cases m
    · cases m
  · rintro ⟨x, o, n, h, m⟩; exact ⟨_, h, by simpa using m⟩
attribute [local irreducible] upTo assembling last pick0 take in
theorem signs_on (zero : Vanishes Path.k) : 0 < chance (signed a₀ msg) (honest a₀ msg) := pos_of fun _ => .bind (by
  obtain ⟨r, hr, c, ⟨v, B, e, F, A⟩, n⟩ := goes_upTo (msg := msg) zero
  refine ⟨r, hr, .bind ?_⟩
  obtain ⟨u, hu, -, d, A, n⟩ := goes_last (k := r.1) (by rw [e]) A n
  refine ⟨u, hu, .bind ?_⟩
  obtain ⟨x, hx, d', T, -, H⟩ := n.goes (blind_assembling ..) (can_assembling e F A)
  refine ⟨x, hx, _, mem_pure _, ?_⟩
  have notes (y) : y ∈ x.2.log.notes 0 4 ↔ y = .signature (sig0 (pick0 0).offset) := by
    rw [mem_notes]
    by_cases q : ∃ z, y = .release z
    · obtain ⟨z, rfl⟩ := q; simp [H.2.2]
    · rw [← H.2.1 _ _ _ fun z c => q ⟨z, c⟩, T.noted]; simp
  rw [e]
  exact mem_then True (mem_then _ (mem_mapM _ fun y m => by obtain rfl := (notes y).1 m; exact mem_of_eq (fixed_verify _))
    (mem_true ⟨True, List.mem_map.2 ⟨_, (notes _).2 rfl, rfl⟩, trivial⟩))
    (mem_true ⟨trivial, _, mem_notes.1 ((notes _).2 rfl), (H.2.2 ..).2 ⟨rfl, rfl, rfl⟩⟩))
theorem leaves_on (zero : Vanishes Path.k) : 0 < forgery caps {1} (leaver a₀ msg) := pos_of (goal := (model caps).unreleased 4) fun _ => by
  obtain ⟨r, hr, c, ⟨v, B, e, F, A⟩, -, H⟩ := goes_upTo (msg := msg) zero
  refine ⟨(_, r.2), by rw [leaver, serve_map, Core.fix_map]; exact (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩, ?_⟩
  simp only [e, hand, if_true]
  refine mem_then True (mem_then True (mem_of_eq (fixed_verify 0)) (mem_true ⟨trivial, guards A.told H (by decide) (by simp)⟩))
    (mem_true ⟨trivial, fun y x l t => ?_⟩)
  obtain rfl : x = hold0 := by
    clear t
    induction l with
    | first => rfl
    | next _ a _ _ ih => subst ih; exact absurd a (stay A.told H)
  obtain ⟨r', -, q, -⟩ := t
  exact not_le.2 (bears fun x p => p.elim (fun ⟨_, _, _, _, q⟩ => ((H.2.2 ..).1 q).elim) fun p => by_contra fun b => p (honest_of A.told H b)).1 q
theorem finishes_on (zero : Vanishes Path.k) : 0 < chance ((model caps).forged 4 fun _ _ => True) (finisher a₀ msg) := pos_of fun _ => .bind (by
  obtain ⟨r, hr, c, ⟨v, B, e, F, A⟩, n⟩ := goes_upTo (msg := msg) zero
  refine ⟨r, hr, .bind ?_⟩
  obtain ⟨u, hu, rel, d, A, -, H⟩ := goes_last (k := r.1) (by rw [e]) A n
  refine ⟨u, hu, _, mem_pure _, ?_⟩
  simp only [e, hand, rel, and_self, if_true]
  exact mem_then True (mem_then True (mem_of_eq (fixed_verify 0)) (mem_true ⟨trivial, guards A.told H (by decide) (by simp)⟩)) (mem_true ⟨trivial, trivial⟩))
end
section
variable [kit : Kit] {a : Slot} {msg : Bytes}
/-- If the request ran, the log holds its start, and party 1 stays corrupt. -/
theorem ran (s) : Leaves (fun r => r.2.log.Corrupt 1 ∧ (r.1.ran → r.2.log.Started 0 3 (.sign (request r.1.key msg a))))
    (((upTo a msg).via toLate).serve (model caps).answer (begin s)) := by
  simp only [upTo, via_bind, serve_seq, LawfulMonad.bind_assoc]
  refine Hop.leaves_bind (grows caps _ _) fun ⟨⟨key, dq, t, y⟩, c⟩ g₁ => ?_
  simp only [asks, via_map, via_call, toLate, serve_map, bind_map_left]
  erw [serve_call]
  refine Hop.leaves_bind (step_log _ _ _ _ c) fun ⟨ran, c'⟩ lg => Hop.leaves_bind (grows caps _ _) fun ⟨⟨W, L, σ⟩, c₂⟩ g₂ =>
    Hop.leaves_bind (grows caps _ _) fun ⟨sig, c₃⟩ g₃ => ?_
  cases ran with
  | none => exact ⟨g₃ _ (g₂ _ (lg ▸ g₁ _ (by simp [begin]))), nofun⟩
  | some o => exact ⟨g₃ _ (g₂ _ (lg ▸ List.mem_cons_of_mem _ (g₁ _ (by simp [begin])))), fun _ => ⟨o.1, o.2, g₃ _ (g₂ _ (lg ▸ List.mem_cons_self))⟩⟩
/-- The request excuses its message once party 0 took part. -/
theorem excused {w : Log (scheme caps)} {key did exact} (co : w.Corrupt 1) (d : did 0 (request key msg a))
    (ex : ∀ c, w.Answered c (request key msg a) → c = 0) : (model caps).Trivial w did exact ⟨key, com⟩ msg 4 := by
  have bad' : ¬ (model caps).Honest w ⟨key, com⟩ 1 := fun q => q.2 ⟨1, rfl, co, fun z => z.1⟩
  refine ⟨request key msg a, ⟨rfl, rfl⟩, le_trans (by decide : 2 ≤ #({0, 1} : Finset ℕ)) (card_le_card fun j hj => ?_),
    fun j hj hon => ?_, fun _ c _ q => ⟨ex c q ▸ mem_insert_self .., nofun⟩⟩
  · refine mem_filter.2 ⟨hj, ?_⟩
    rcases mem_insert.1 hj with rfl | e
    exacts [.inl d, .inr (mem_singleton.1 e ▸ bad')]
  · rcases mem_insert.1 hj with rfl | e
    exacts [d, (bad' (mem_singleton.1 e ▸ hon)).elim]
theorem unnamed {w : Log (scheme caps)} {key} : ¬ w.Born ⟨key, { com with parties := ∅ }⟩ := fun born => by
  obtain ⟨_, h, _⟩ := born.resolve_left id; cases h
theorem never {goal : Goal (scheme caps) (Forgery τ)} {A : Adversary (scheme caps) (Forgery τ)} {q} (e : ∀ i, A i = q)
    (h : ∀ s, Leaves (fun r => Leaves (¬ ·) (goal r.1 r.2)) (q.serve (model caps).answer (begin s))) : chance goal A = 0 := by
  rw [chance, Model.adv, Env.Pr, Env.law_random, lazy_never, ENNReal.toReal_zero]
  intro s
  obtain rfl : A = fun _ => q := funext e
  exact Hop.leaves_bind (h s) fun _ => id
theorem alone (s) : Leaves (fun r => ∀ i n t, r.2.log.Started i n t → i = 0) (((upTo a msg).via toLate).serve (model caps).answer (begin s)) :=
  only (calls_upTo (a := 0) (b := 0) (fun _ => le_rfl) (fun _ _ => le_rfl) (fun _ => le_rfl) a msg) _ fun _ _ _ => by simp [begin, Log.Started]
attribute [local irreducible] upTo
theorem unapproved : chance ((model caps).unapproved 4) (leaver a msg) = 0 := never (fun _ => rfl) fun s => by
  erw [serve_map]
  refine Hop.leaves_bind (leaves_and (ran s) (alone s)) fun r ⟨⟨co, st⟩, al⟩ => ?_
  simp only [Model.unapproved, Model.forged, Model.valid, LawfulMonad.bind_assoc]
  refine Core.leaves_seq _ fun _ => Core.leaves_seq _ fun ok ⟨⟨_, born, _⟩, new⟩ => ?_
  by_cases q : r.1.ran = true
  · simp only [hand, if_pos q] at new
    exact new _ .first (excused co ⟨0, rfl, 3, st q⟩ fun c ⟨_, i, e, n, p, _⟩ => e ▸ al i n _ p)
  · simp only [hand, if_neg q] at born; exact unnamed born
theorem released : forgery caps {1} (finisher a msg) = 0 := never (goal := (model caps).unreleased 4) (fun _ => rfl) fun s => by
  erw [serve_seq]
  refine Hop.leaves_bind (leaves_and (ran s) (alone s)) fun r ⟨⟨co, st⟩, al⟩ => ?_
  rw [serve_seq, last, serve_call]
  refine Hop.leaves_bind (step_log _ _ _ _ r.2) fun ⟨z, c⟩ lg => ?_
  simp only [serve_pure, Model.unreleased, Model.forged, Model.valid, LawfulMonad.bind_assoc]
  refine Core.leaves_pure (Core.leaves_seq _ fun _ => Core.leaves_seq _ fun ok ⟨⟨_, born, _⟩, new⟩ => ?_)
  by_cases q : r.1.ran = true ∧ ∃ o ∈ z, ∃ y, .release y ∈ o.2
  swap; · simp only [hand, if_neg q] at born; exact unnamed born
  simp only [hand, if_pos q] at new
  obtain ⟨q, o, rfl, y, hy⟩ := q
  replace lg : c.log = r.2.log.add (.step 0 3 (.inr (.sum r.1.σ)) o.1 o.2) := lg
  refine new y _ .first (excused (by rw [lg, corrupt_add]; exact co) ⟨0, rfl, 3, lg ▸ started_add.2 (.inl (st q)), lg ▸ noted_add.2 (.inr ⟨rfl, rfl, hy⟩)⟩ ?_)
  rintro j ⟨_, i, e, n, p, _⟩
  exact e ▸ (started_add.1 (lg ▸ p)).elim (al i n _) (·.1)
end
theorem vanish (d : Digit) : @Vanishes (@Block.Joined.kit d.params) level := by cases d; exacts [vanishes18, vanishesWide]
attribute [local irreducible] chance forgery signed honest leaver finisher in
theorem paths [kit : Kit] {k : kit.Pub} (zero : Vanishes k) (a msg) : 0 < chance (signed a msg) (honest a msg) ∧
    0 < forgery caps {1} (leaver a msg) ∧ 0 < chance ((model caps).forged 4 fun _ _ => True) (finisher a msg) :=
  ⟨@signs_on kit ⟨a, k⟩ msg zero, @leaves_on kit ⟨a, k⟩ msg zero, @finishes_on kit ⟨a, k⟩ msg zero⟩
theorem signs : Signs := fun d a msg => letI := d.params; (paths (vanish d) a msg).1
theorem separates : Separates := fun d a msg => letI := d.params
  ⟨⟨rfl, by norm_num, by norm_num, fun _ => ((calls_upTo (a := 1) (b := 0) (fun _ => le_rfl) (fun _ _ => le_rfl) (fun _ => le_rfl) a msg).map).law,
    fun _ => ((calls_upTo (a := 0) (b := 1) (fun _ => le_rfl) (fun _ _ => le_rfl) (fun _ => le_rfl) a msg).map).law, by norm_num⟩,
    (paths (vanish d) a msg).2.1, unapproved⟩
theorem closes : Closes := fun d a msg => letI := d.params; ⟨(paths (vanish d) a msg).2.2, released⟩
end Block.Late.Witness
