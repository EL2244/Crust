import Block.Sets.Late.Witness.Lift
/-! # The paths -/
noncomputable section
namespace Block.Sets.Late.Witness
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function Sets.Witness
open IdealSigner (Oracle)
open MoulinTracked.Signer (lines18)
open Block.Witness (com bad key0 hold0 held level load0 sig0 ans named0 mem_pure mem_bind mem_map mem_unif mem_of_eq mem_lazy zero_key batch0 Fresh Pair01
  sent_sum set_runs stored_0)
open Block.Late (releases notes Twin un mend grow answer_renote started_add noted_add corrupt_add release_mem leaves_imp leaves_and)
open Block.Late.Witness (step_log other_log grows other_mem lazy_never)
set_option linter.unusedSectionVars false
attribute [local instance] lines18
open Common.Threshold.Refused.Proof (new_bearing protects_bearing)
section
variable [U : Rules] {sid : ℕ} {a : Slot} {msg : Bytes}

abbrev early (sid : ℕ) : List (ℕ × Note τ) := [(sid + 3, .release []), (sid + 1, .token ()), (0, .key key0)]
abbrev runs3 (sid : ℕ) (a : Slot) (msg : Bytes) : Runs := (runs1 sid a msg runs0).tail
abbrev known (v : Fp) : Known := ⟨key0, 0, blk, true, 0, [.v v, .W 0, load0], 0, sig0 0⟩
attribute [local irreducible] pick in
theorem can_upTo (sp : Spread U.D U.R) (h : Holds sid held) (o : Opens sid prep0) {K} {c : Config (Sets.scheme caps)} (A : At K c [] [] .init .empty (.init _)) :
    Can table (upTo sid a msg) c fun k c' => ∃ v B, k = known v ∧ Fresh B (16 * sid + 12) ∧
      At K c' (runs3 sid a msg) (early sid) (om sid a msg held pick0 [.v v, .W 0]) (prep1 sid prep0) B := by
  have z : (0 : Val) .load = 0 ∧ (0 : Val) .dw = 0 ∧ (0 : Val) .W = 0 ∧ (0 : Val) .masked = 0 := ⟨rfl, rfl, rfl, rfl⟩
  have pos := h.pos
  have pair (a L) : Pair01 ⟨sid, blk, a, L⟩ := ⟨rfl, empty_subset _⟩
  refine .bind (.bind ((sure_keygen A).can.mono ?_))
  rintro _ c ⟨rfl, B, F, A⟩
  refine .bind ((sure_go (R' := (sid + 1, .other (.coin sid 0)) :: runs0) A ⟨Nat.zero_le _, .inr ⟨_, rfl, by simp, rfl⟩⟩
    (mem_join (by rw [h.stored]; rfl))).can.mono fun _ _ ⟨_, A⟩ => ?_)
  refine .bind ((sure_coin A ⟨Set.mem_insert .., o.coin, o.allowed⟩ level).can.mono ?_)
  rintro _ _ ⟨rfl, A⟩
  refine .bind ((sure_name A sid blk).can.mono fun _ _ A => .bind ((sure_round (o := none) (l := []) (m' := bm sid held []) (b' := prep1 sid prep0) (v := 0)
    (R' := (sid + 2, .other (.batch sid 0 {0, 1} level)) :: (sid + 1, .other (.coin sid 0)) :: runs0) A ⟨Nat.zero_le _, .inr ⟨_, rfl, by simp, rfl⟩⟩ (pair _ _)
    (j := 16 * sid) (F.mono (by omega)) rfl ?_).can.mono ?_))
  · simp only [step, start, h.stored, Option.elim, name1 o]
    refine mem_fetch ?_ (o.new _ le_rfl).2 (mem_map batch0 (zero_block sid) rfl) ?_
    · have : (0, sid, false) ∉ prep0.fetched := fun e => lt_irrefl _ (o.fetched _ e)
      simp [Prep.may, named1, Prep.toss, Prep.join, bad, Task.S, this]
    · rw [show deliver _ _ _ _ _ 0 = _ from given_0 sid]; exact mem_of_eq (b₀ _ _ h)
  rintro _ _ ⟨rfl, B, -, F, A⟩
  simp only [z]
  refine .bind ((sure_vow A (Nat.zero_le _) (pair _ _) F rfl rfl (b₁ ..) b₂).can.mono ?_)
  rintro _ _ ⟨B, p, F, A⟩
  refine .bind ((sure_go A (.same (Nat.zero_le _)) (mem_of_eq (b₃ (a := a) _ _ p))).can.mono fun _ c ⟨_, A⟩ => .pure ?_)
  have few : (tried (runs3 sid a msg)).length ≤ 2 := one_le_two
  refine .bind (.map ((can_reply (n := sid + 3) (R' := runs3 sid a msg) A ⟨few, .inr ⟨_, rfl, by simp, rfl⟩⟩ (mem_of_eq (o₀ _ _ h)) (by simp)).mono ?_))
  rintro _ _ ⟨rfl, A⟩
  obtain ⟨s, F⟩ := sent_sum (B := (Board.act bad 0 (.follow (sid + 2)) _).2) (pair (some (a, msg)) [load0]) (k := 16 * sid + 9) (F.mono (by omega)) rfl 0
  refine .bind (.bind ((sure_look A _ (by rw [s]; nofun)).can.mono ?_))
  rintro _ _ ⟨rfl, A⟩
  simp only [s, Option.join, Option.bind, id, Option.getD, z]
  obtain ⟨v, e⟩ := o₁ sp (sid := sid) (a := a) (msg := msg) (m := held) (prep1 sid prep0, 0) _
  refine .bind ((sure_round A (.same few) (pair _ _) F rfl (mem_of_eq e)).can.mono ?_)
  rintro _ _ ⟨rfl, B, -, F, A⟩
  simp only [Field.of_self]
  refine .bind ((sure_round A (.same few) (pair _ _) F rfl (mem_of_eq (o₂ ..))).can.mono ?_)
  rintro _ _ ⟨rfl, B, -, F, A⟩
  refine .pure (.bind (.bind ((can_oracle _).mono ?_))); rintro _ _ ⟨rfl, rfl⟩
  refine .bind ((sure_plain (p := digest (fun y => call (Oracle.hash y)) _ _) (fun _ _ => trivial) _).can.mono ?_); rintro _ _ ⟨-, rfl⟩
  refine .bind ((can_oracle _).mono ?_); rintro _ c ⟨rfl, rfl⟩
  exact .pure (.pure ⟨v, B, rfl, F, A⟩)
theorem honest_of {R v w k l h c} (T : Told v k l) (H : Held R v w) (b : ¬ bad c) : (model caps).Honest w h c :=
  ⟨⟨c, rfl, trivial⟩, fun ⟨_, e, q, _⟩ => b (T.corrupt ▸ H.1.1 ▸ e ▸ q)⟩
theorem stay {R v w k l new} (C : Still k) (T : Told v k l) (H : Held R v w) : ¬ (model caps).Agreed w true hold0 new := fun ⟨aux, a⟩ =>
  not_le.2 (bears fun x p => p.elim (fun ⟨i, _, n, e⟩ => (C.2 _ _ _ _ ((T.started ..).1 (H.1.2 ▸ e)).2).elim)
    fun p => by_contra fun b => p (honest_of T H b)).1 a
theorem guards {R v w k l} (C : Still k) (T : Told v k l) (H : Held R v w) (hl : (0, .key key0) ∈ l) : (model caps).bearing.Protects w true hold0 :=
  protects_bearing.2 (.inr ⟨0, mem_insert_self .., 0, rfl, 0, _, H.1.2 ▸ (T.started ..).2 ⟨rfl, C.1⟩, (H.2.1 _ _ _ (by nofun)).1 ((T.noted ..).2 ⟨rfl, hl⟩)⟩)
theorem still3 : Still (runs3 sid a msg) := ⟨by simp [runs3, runs1], by simp [runs3, runs1]⟩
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
  exact mem_bind 0 zero_key ((Block.Middle.fixed_bind' table _ _).symm ▸ (PMF.mem_support_bind_iff ..).2 ⟨r, hr, w⟩)
/-- The late state beside an early state. -/
def Near (R : ℕ → ℕ → Bytes → Prop) (c : Config (Sets.scheme caps)) (c' : Cfg) : Prop := c' = ⟨c'.log, c.state, c.shared⟩ ∧ Held R c.log c'.log
theorem Near.goes {α : Type} {R c c' P} {p : Relay α} (n : Near R c c') (b : Blind p) (h : Can table p c P) :
    Goes (p.via toLate) c' fun a d' => ∃ d, P a d ∧ Near R d d' := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨w, m, H⟩ := raise b n.2 r hr
  exact ⟨(r.1, ⟨w, r.2.state, r.2.shared⟩), by rw [n.1]; exact m, r.2, h, rfl, H⟩
abbrev begin₀ : Config (Sets.scheme caps) := ⟨⟨(), ({1} : Finset ℕ).toList.map .corrupt⟩, fun _ => .init, (.empty, 0), .init _⟩
theorem near_begin : Near (fun _ _ _ => False) begin₀ (begin 0) :=
  ⟨rfl, ⟨funext fun i => by simp [begin, Log.Corrupt], funext fun _ => funext fun _ => funext fun _ => by simp [begin, Log.Started]⟩,
    fun _ _ _ _ => by simp [begin, Log.Noted], fun _ _ _ => by simp [begin, Log.Noted]⟩
theorem at_begin : At (.init _) begin₀ [] [] .init .empty (.init _) :=
  ⟨⟨funext fun i => by simp [Log.Corrupt, bad], fun _ _ _ => by simp [Log.Started], fun _ _ _ => by simp [Log.Noted], fun _ _ _ _ _ _ => by simp⟩,
    rfl, rfl, fun _ _ => id⟩
/-- With no release noted, the bet wins. -/
theorem bet_wins {v} {c : Cfg} (T : Told v (runs3 sid a msg) (early sid)) (H : Held (fun _ _ _ => False) v c.log) :
    True ∈ (fixed table ((model caps).bearing.unreleased 4 ⟨hold0, msg, sig0 0⟩ c)).support := by
  refine mem_then True (mem_then True (mem_of_eq (fixed_verify 0)) (mem_true ⟨trivial, guards still3 T H (by simp)⟩))
    (mem_true ⟨trivial, fun y => new_bearing.2 fun x l t => ?_⟩)
  obtain rfl : x = hold0 := by
    clear t
    induction l with
    | first => rfl
    | next _ a _ _ ih => subst ih; exact absurd a (stay still3 T H)
  obtain ⟨r', -, q, -⟩ := t
  exact not_le.2 (bears fun x p => p.elim (fun ⟨_, _, _, _, q⟩ => ((H.2.2 ..).1 q).elim) fun p => by_contra fun b => p (honest_of T H b)).1 q
variable (sp : Spread U.D U.R) (h : Holds sid held) (o : Opens sid prep0)
include sp h o in
theorem goes_upTo : Goes ((upTo sid a msg).via toLate) (begin 0) fun k c' => ∃ c, (∃ v B, k = known v ∧ Fresh B (16 * sid + 12) ∧
    At (.init _) c (runs3 sid a msg) (early sid) (om sid a msg held pick0 [.v v, .W 0]) (prep1 sid prep0) B) ∧ Near (fun _ _ _ => False) c c' :=
  near_begin.goes (blind_upTo sid a msg) (can_upTo sp h o at_begin)
include h in
theorem goes_last {K v B c c'} {k : Known} (e : k.σ = 0) (A : At K c (runs3 sid a msg) (early sid) (om sid a msg held pick0 [.v v, .W 0]) (prep1 sid prep0) B)
    (n : Near (fun _ _ _ => False) c c') : Goes (last sid k) c' fun z d' => (∃ o ∈ z, ∃ y, .release y ∈ o.2) ∧ ∃ d,
      At K d (runs3 sid a msg) (early sid) ((lm sid a held).set (sid + 3) none) (prep1 sid prep0)
        (B.act bad 0 (.send (Place.at ⟨sid, blk, some (a, msg), [.sum 0, .v v, .W 0, load0]⟩) 0)).2 ∧
      Near (fun i n y => i = 0 ∧ n = sid + 3 ∧ y = take 48 ans) d d' := by
  obtain ⟨r, hr, e₁, A'⟩ := can_reply (n := sid + 3) A (.same one_le_two) (mem_of_eq (o₃ _ _ h v pick0)) (by simp)
  have rel : releases (sid + 3) (.inr (.sum 0)) (c.state 0) = some (take 48 ans) := by
    rw [A.state]; simp only [releases, om, set_runs]; exact congrArg (Option.map _) (loaded_1 (a := a))
  rw [serve_call] at hr
  have lg := Core.fix_leaves table (step_log (Sets.model caps) 0 (sid + 3) (.inr (In.sum 0)) c) r hr
  refine ⟨(mend c.state (.step 0 (sid + 3) (.inr (.sum 0))) r.1, ⟨grow c.state c'.log (.step 0 (sid + 3) (.inr (.sum 0))) r.1, r.2.state, r.2.shared⟩),
    ?_, ?_, r.2, A', rfl, ?_⟩
  · rw [last, e, serve_call, n.1, show (model caps).answer _ _ = _ from answer_renote caps n.2.1 (.step 0 (sid + 3) (.inr (.sum 0))), Core.fix_map]
    exact (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩
  · rw [e₁]; exact ⟨_, rfl, _, by simp [notes, rel]; rfl⟩
  · rw [lg, e₁]; exact n.2.step fun _ _ _ => by simp [rel, eq_comm]
include sp h in
attribute [local irreducible] pick in
theorem can_assembling {K v B c} (F : Fresh B (16 * sid + 12)) (A : At K c (runs3 sid a msg) (early sid) ((lm sid a held).set (sid + 3) none) (prep1 sid prep0)
      (B.act bad 0 (.send (Place.at ⟨sid, blk, some (a, msg), [.sum 0, .v v, .W 0, load0]⟩) 0)).2) :
    Can table (assembling sid a msg (known v)) c fun _ c' => Told c'.log (runs1 sid a msg runs0) ((sid, .signature (sig0 pick0.offset)) :: early sid) := by
  have pos := h.pos
  obtain ⟨s, -⟩ := sent_sum (p := ⟨sid, blk, some (a, msg), [.sum 0, .v v, .W 0, load0]⟩) ⟨rfl, empty_subset _⟩ F rfl 0
  refine .bind ((sure_look A _ (by rw [s]; nofun)).can.mono ?_)
  rintro _ _ ⟨rfl, A⟩
  refine .bind ((sure_plain (noDraw_pickOn' _ _ _ _) _).can.mono ?_)
  rintro p _ ⟨-, rfl⟩
  simp only [s, Option.join, Option.bind, id, Option.getD, show (0 : Val) .z = 0 from rfl, own_zero, add_zero]
  generalize (Board.look bad _ _).2 = B' at A
  refine .bind ((sure_go (R' := runs1 sid a msg runs0) A ⟨one_le_two, .inr ⟨_, rfl, by simp [runs3, runs1]; omega, rfl⟩⟩ (mem_pure _)).can.mono fun _ _ ⟨_, A⟩ => ?_)
  exact .bind ((sure_go (o := none) (l := [.signature (sig0 pick0.offset)]) (m' := fm sid a msg held) (b' := prep1 sid prep0) (B' := B') A
    (.same one_le_two) (mem_of_eq (by simp only [step, set_runs]; exact g₁ sp ..)) fun _ _ => rfl).can.mono fun _ _ h => .pure h.2.told)
theorem mem_notes {w : Log (scheme caps)} {i n y} : y ∈ w.notes i n ↔ w.Noted i n y := by
  rw [Log.notes, List.mem_flatMap]
  constructor
  · rintro ⟨_ | _, h, m⟩
    · dsimp only at m; split_ifs at m with e
      · obtain ⟨rfl, rfl⟩ := e; exact ⟨_, _, _, h, m⟩
      · cases m
    · cases m
  · rintro ⟨x, o, n, h, m⟩; exact ⟨_, h, by simpa using m⟩
include sp h o
attribute [local irreducible] upTo assembling last pick0 take in
theorem signs_on : 0 < chance (signed sid a msg) (honest sid a msg) := pos_of fun _ => .bind (by
  obtain ⟨r, hr, c, ⟨v, B, e, F, A⟩, n⟩ := goes_upTo (a := a) (msg := msg) sp h o
  refine ⟨r, hr, .bind ?_⟩
  obtain ⟨u, hu, -, d, A, n⟩ := goes_last h (k := r.1) (by rw [e]) A n
  refine ⟨u, hu, .bind ?_⟩
  rw [e]
  obtain ⟨x, hx, d', T, -, H⟩ := n.goes (blind_assembling ..) (can_assembling sp h F A)
  refine ⟨x, hx, _, mem_pure _, ?_⟩
  have notes (y) : y ∈ x.2.log.notes 0 sid ↔ y = .signature (sig0 pick0.offset) := by
    rw [mem_notes]
    by_cases q : ∃ z, y = .release z
    · obtain ⟨z, rfl⟩ := q; simp [H.2.2]
    · rw [← H.2.1 _ _ _ fun z c => q ⟨z, c⟩, T.noted]; simp [h.pos.ne']
  exact mem_then True (mem_then _ (mem_mapM _ fun y m => by obtain rfl := (notes y).1 m; exact mem_of_eq (fixed_verify _))
    (mem_true ⟨True, List.mem_map.2 ⟨_, (notes _).2 rfl, rfl⟩, trivial⟩))
    (mem_true ⟨trivial, _, mem_notes.1 ((notes _).2 rfl), (H.2.2 ..).2 ⟨rfl, rfl, rfl⟩⟩))
theorem goes_leaver (i) : Goes (leaver sid a msg i) (begin 0) fun f c => True ∈ (fixed table ((model caps).bearing.unreleased 4 f c)).support := by
  obtain ⟨r, hr, c, ⟨v, B, e, F, A⟩, -, H⟩ := goes_upTo (a := a) (msg := msg) sp h o
  refine ⟨(_, r.2), by rw [leaver, serve_map, Core.fix_map]; exact (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩, ?_⟩
  simp only [e, hand, if_true]
  exact bet_wins A.told H
theorem leaves_on : 0 < forgery caps {1} (leaver sid a msg) := pos_of (goal := (model caps).bearing.unreleased 4) (goes_leaver sp h o)
end
section
variable [U : Rules] {sid : ℕ} {a : Slot} {msg : Bytes}
/-- If the request ran, the log holds its start, and party 1 stays corrupt. -/
theorem ran (s) : Leaves (fun r => r.2.log.Corrupt 1 ∧ (r.1.ran → r.2.log.Started 0 (sid + 3) (.sign (request r.1.key sid a msg))))
    (((upTo sid a msg).via toLate).serve (model caps).answer (begin s)) := by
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
theorem excused {w : Log (scheme caps)} {key did exact} (co : w.Corrupt 1) (d : did 0 (request key sid a msg))
    (ex : ∀ c, w.Answered c (request key sid a msg) → c = 0) : (model caps).Trivial w did exact ⟨key, com⟩ msg 4 := by
  have bad' : ¬ (model caps).Honest w ⟨key, com⟩ 1 := fun q => q.2 ⟨1, rfl, co, fun z => z.1⟩
  refine ⟨request key sid a msg, ⟨rfl, rfl⟩, le_trans (by decide : 2 ≤ #({0, 1} : Finset ℕ)) (card_le_card fun j hj => ?_),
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
theorem alone (s) : Leaves (fun r => ∀ i n t, r.2.log.Started i n t → i = 0) (((upTo sid a msg).via toLate).serve (model caps).answer (begin s)) :=
  only (calls_upTo (a := 0) (b := 0) (fun _ => le_rfl) (fun _ _ => le_rfl) (fun _ => le_rfl) sid a msg) _ fun _ _ _ => by simp [begin, Log.Started]
end
theorem signs : Signs := fun D R sp _ pos _ _ => letI := rules D R; signs_on sp (holds0 pos) (opens0 D R pos)
theorem reached : Reached := fun D R sp sid pos a msg => letI := rules D R
  ⟨⟨fun _ => ((calls_upTo (a := 1) (b := 0) (fun _ => le_rfl) (fun _ _ => le_rfl) (fun _ => le_rfl) sid a msg).map).law,
    fun _ => ((calls_upTo (a := 0) (b := 1) (fun _ => le_rfl) (fun _ _ => le_rfl) (fun _ => le_rfl) sid a msg).map).law⟩,
    leaves_on sp (holds0 pos) (opens0 D R pos)⟩
open _root_.Quantum Block.Quantum.Witness in
theorem probes : Probes := fun D R sp sid pos a msg => by
  letI := rules D R
  have sh (i) : ∃ p : Prog (Move (scheme caps)) Move.Reply (Bool → ZMod 2), Live.Marked Move.isOracle p ∧
      (probing sid a msg).shadow i = p >>= fun _ => leaver sid a msg i :=
    ⟨every (S := oneSlot) fun x => .ask (.oracle (.hash [if x then 1 else 0])) fun o => .ret ((o 0).val : ZMod 2),
      Live.marked_every fun _ => ⟨rfl, fun _ => trivial⟩, congrArg (Prog.bind _) (funext fun _ => (shadow_after ..).trans (bind_ret _))⟩
  obtain ⟨⟨c, s⟩, -⟩ := reached D R sp sid pos a msg
  refine ⟨⟨⟨mass_both, fun i => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl,
    caps_after.2 (Law.spends_of_calls (c i) le_rfl fun _ _ _ => trivial)⟩⟩, fun i => ?_⟩,
    ⟨rfl, Nat.zero_le _, show 238 * ∑ _k ∈ D.sets, 1 ≤ 2 ^ 64 by clear * -; cases D <;> decide, by simp [caps], .inl ⟨le_rfl, by norm_num, by norm_num⟩⟩,
    pos_of (goal := (model caps).bearing.unreleased 4) fun i => ?_⟩ <;> obtain ⟨p, m, e⟩ := sh i <;> rw [e] <;> clear e
  · induction p with
    | ret => exact s i
    | draw => exact m.elim
    | ask x k ih => exact ⟨by simp [m.1], fun r => law_mono (ih r (m.2 r)) (by simp [m.1])⟩
  · induction p with
    | ret => exact goes_leaver sp (holds0 pos) (opens0 D R pos) i
    | draw => exact m.elim
    | ask x k ih =>
      obtain ⟨h, n⟩ := m
      cases x <;> cases h
      exact Goes.bind (p := call (Move.oracle (S := scheme caps) _)) ⟨(table _, begin 0), mem_pure _, ih _ (n _)⟩
end Block.Sets.Late.Witness
