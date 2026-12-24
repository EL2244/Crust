import Block.Late.Witness.Proof
/-! # One relay that reads no note, in the game with late notes and in the game with early notes -/
noncomputable section
namespace Block.Late.Witness
open Common Common.Threshold Common.Channels Moulin Finset Classical Function Middle Block.Witness
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit Slot)
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
variable [kit : Kit] (a : Slot) (msg : Bytes)
/-! Never with early notes -/
theorem lsf {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} {p : Prog Q R α} (l : Leaves P p)
    (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s) : Leaves (fun r => P r.1) (p.serve h s) := by
  induction p generalizing s with
  | ret => exact l
  | draw d k ih => exact fun b => ih b (l b) s
  | ask x k ih => exact Core.leaves_seq _ fun r => ih r.1 (l r.1) r.2
theorem lvia {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} {p : Prog Q R α} (l : Leaves P p)
    (h : (x : Q) → Prog Q' R' (R x)) : Leaves P (p.via h) := by
  induction p with
  | ret => exact l
  | draw d k ih => exact fun b => ih b (l b)
  | ask x k ih => exact Core.leaves_seq _ fun r => ih r (l r)
theorem sign_cases (m : Machine) (key) : m.step 0 3 (.inl (.sign (request key msg a))) = m.quiet ∨
    Leaves (fun r => Note.release [] ∈ r.1.2) (m.step 0 3 (.inl (.sign (request key msg a)))) := by
  simp only [Machine.step, Machine.start, request]
  split_ifs with h
  · obtain ⟨⟨b, hb, -⟩, -⟩ := h
    right
    rw [Machine.online, show ({ m with spent := insert (1, a) m.spent } : Machine).loaded 1 = some b from hb]
    exact fun _ _ _ => List.mem_singleton_self _
  · exact .inl rfl
theorem seen_leaves (p : Place) (c : Config (Block.scheme caps)) :
    Leaves (fun r => r.1 = (c.shared.2.look c.log.Corrupt (.sum p.at)).1.isSome ∧ r.2 = c) ((seen p).serve (Block.model caps).answer c) := by
  rw [seen, serve_map, Block.Witness.look, serve_call]
  simp only [Model.answer, Option.not_mem_none, false_imp_iff, implies_true, if_true]
  exact ⟨rfl, rfl⟩
theorem asks_leaves (key) (c : Config (Block.scheme caps)) :
    Leaves (fun r => (∀ e ∈ c.log.events, e ∈ r.2.log.events) ∧ r.2.log.Corrupt = c.log.Corrupt ∧ (r.2.shared = c.shared ∨
      r.2.log.Released [] 0 (request key msg a))) ((asks a msg key).serve (Block.model caps).answer c) := by
  rw [asks, serve_map, serve_call]
  simp only [Model.answer]
  split_ifs
  swap; · exact ⟨fun _ => id, rfl, .inl rfl⟩
  have H : Leaves (fun r => r.2 = c.shared ∨ Note.release [] ∈ r.1.1.2)
      ((((c.state 0).step 0 3 (.inl (.sign (request key msg a)))).via (protocol caps).route).serve ((Block.scheme caps).link c.log.Corrupt 0) c.shared) := by
    rcases sign_cases a msg (c.state 0) key with q | q
    · rw [q]; exact .inl rfl
    · exact leaves_imp (lsf (lvia q _) _ _) fun _ => .inr
  refine Hop.leaves_bind (P := fun r : Option (Shown × List (Note τ)) × Config (Block.scheme caps) => (∀ e ∈ c.log.events, e ∈ r.2.log.events) ∧ r.2.log.Corrupt = c.log.Corrupt ∧ (r.2.shared = c.shared ∨
      r.2.log.Released [] 0 (request key msg a))) (Core.leaves_seq _ fun _ => Hop.leaves_bind H fun r hr => ?_) fun r hr => hr
  exact ⟨fun _ => List.mem_cons_of_mem _, corrupt_add, hr.imp id fun hr =>
    ⟨0, rfl, 3, started_add.2 (.inr ⟨rfl, rfl, rfl⟩), noted_add.2 (.inr ⟨rfl, rfl, hr⟩)⟩⟩
def begin' (s : Pair) : Config (Block.scheme caps) := ⟨⟨(), ({1} : Finset ℕ).toList.map .corrupt⟩, fun _ => .init, (.empty, s), .init _⟩
theorem ranP (s) : Leaves (fun r => r.2.log.Corrupt 1 ∧ ∃ key sig, ∃ yes : Prop, r.1 = hand msg key yes sig ∧ (yes → r.2.log.Released [] 0 (request key msg a)))
    ((parter a msg).serve (Block.model caps).answer (begin' s)) := by
  simp only [parter, serve_seq]
  refine Hop.leaves_bind (grows caps _ _) fun ⟨⟨key, dq, t, y⟩, c⟩ g₁ => ?_
  simp only [serve_seq]
  refine Hop.leaves_bind (seen_leaves _ _) fun ⟨s₀, c₀⟩ ⟨e₀, e₀'⟩ => ?_
  dsimp only at e₀ e₀' g₁; subst e₀'
  refine Hop.leaves_bind (asks_leaves a msg key _) fun ⟨_, c₁⟩ ⟨g₂, co, rel⟩ => ?_
  refine Hop.leaves_bind (seen_leaves _ _) fun ⟨s₁, c₁'⟩ ⟨e₁, e₁'⟩ => ?_
  dsimp only at e₁ e₁' g₂ co rel; subst e₁'
  refine Hop.leaves_bind (grows caps _ _) fun ⟨⟨W, L, σ⟩, c₂⟩ g₃ => ?_
  simp only [serve_seq]
  refine Hop.leaves_bind (grows caps _ _) fun ⟨s₃, c₃⟩ g₄ => Hop.leaves_bind (grows caps _ _) fun ⟨sig, c₄⟩ g₅ => ?_
  refine ⟨g₅ _ (g₄ _ (g₃ _ (g₂ _ (g₁ _ (by simp [begin']))))), key, sig, _, rfl, fun ⟨h₀, h₁, _⟩ => ?_⟩
  rcases rel with rel | ⟨i, e, n, ⟨o, l, st⟩, x, o', l', nt, m⟩
  · rw [e₀, ← rel, ← co, ← e₁, h₁] at h₀; cases h₀
  · exact ⟨i, e, n, ⟨o, l, g₅ _ (g₄ _ (g₃ _ st))⟩, x, o', l', g₅ _ (g₄ _ (g₃ _ nt)), m⟩
def others' : Move (Block.scheme caps) → Bool | .step (_ + 1) .. => true | _ => false
theorem only' {α : Type} {p : Relay α} (h : p.Calls others' 0) (c) (hc : ∀ i n t, c.log.Started i n t → i = 0) :
    Leaves (fun r => ∀ i n t, r.2.log.Started i n t → i = 0) (p.serve (Block.model caps).answer c) := by
  induction p generalizing c with
  | ret a => exact hc
  | draw d k ih => exact fun b => ih b (h b) c hc
  | ask x k ih =>
    have : Leaves (fun r => ∀ i n t, r.2.log.Started i n t → i = 0) ((Block.model caps).answer x c) := by
      by_cases e : ∀ i n y, x ≠ .step i n y
      · exact leaves_imp (other_log caps x e c) fun r e => e ▸ hc
      push Not at e
      obtain ⟨i, n, y, rfl⟩ := e
      obtain rfl : i = 0 := by cases i; · rfl
                               exact absurd h.1 (by simp [others'])
      refine leaves_imp (step_log _ 0 n y c) fun r e => ?_
      rw [e]; cases r.1; exacts [hc, fun j m t q => (started_add.1 q).elim (hc _ _ _) (·.1)]
    exact Hop.leaves_bind this fun r q => ih r.1 ((h.2 _).mono (Nat.sub_le ..)) r.2 q
theorem calls_parter : (parter a msg).Calls others' 0 := by
  have b {α β : Type} {p : Relay α} {f : α → Relay β} (h : p.Calls others' 0) (h' : ∀ a, (f a).Calls others' 0) : (p >>= f).Calls others' 0 :=
    Prog.Calls.bind h h'
  have g (n x) : (go n x).Calls others' 0 := ⟨le_rfl, fun _ => trivial⟩
  have l (y) : (Block.Witness.look y).Calls others' 0 := ⟨le_rfl, fun _ => trivial⟩
  have sn (p) : (seen p).Calls others' 0 := ⟨le_rfl, fun _ => trivial⟩
  have nm (s t) : (name s t).Calls others' 0 := ⟨le_rfl, fun _ => trivial⟩
  have r (n x p) : (round n x p).Calls others' 0 := b (g ..) fun _ => b (l _) fun _ => trivial
  have v (n x p) : (vow n x p).Calls others' 0 := b (g ..) fun _ => b (l _) fun _ => b (g ..) fun _ => trivial
  have kg : keygen.Calls others' 0 := b (nm ..) fun _ => b (r ..) fun _ => b (r ..) fun _ => b (v ..) fun _ => b (r ..) fun _ => b (v ..) fun _ => b (g ..) fun _ => trivial
  have one : before.Calls others' 0 := b kg fun _ => b (g ..) fun _ => b (p := coin 1) ⟨le_rfl, fun _ => trivial⟩ fun _ => b (nm ..) fun _ => b (r ..) fun _ =>
    b (v ..) fun _ => b (g ..) fun _ => trivial
  have two (t y) : (middle a msg t y).Calls others' 0 := b (l _) fun _ => b (r ..) fun _ => b (r ..) fun _ => trivial
  have three (key) : (bet msg key).Calls others' 0 := ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩
  exact b one fun _ => b (sn _) fun _ => b (p := asks ..) ⟨le_rfl, fun _ => trivial⟩ fun _ => b (sn _) fun _ => b (two ..) fun _ => b (sn _) fun _ =>
    b (three _) fun _ => trivial
attribute [local irreducible] parter in
theorem never_early : Block.forgery caps {1} (fun _ => parter a msg) = 0 := by
  rw [Block.forgery, Model.adv, Env.Pr, Env.law_random, lazy_never, ENNReal.toReal_zero]
  intro s
  refine Hop.leaves_bind (leaves_and (ranP a msg s) (only' (calls_parter a msg) (begin' s) fun _ _ _ => by simp [begin', Log.Started])) ?_
  rintro ⟨f, g⟩ ⟨⟨co, key, sig, yes, e, st⟩, al⟩
  dsimp only at e co st al
  subst e
  simp only [Model.unanswered, Model.forged, Model.valid, LawfulMonad.bind_assoc]
  refine Core.leaves_seq _ fun _ => Core.leaves_seq _ fun ok ⟨⟨_, born, _⟩, new⟩ => ?_
  by_cases q : yes
  · simp only [hand, if_pos q] at new
    have bad' : ¬ (Block.model caps).Honest g.log ⟨key, com⟩ 1 := fun q => q.2 ⟨1, rfl, co, fun z => z.1⟩
    have d : g.log.Answered 0 (request key msg a) := ⟨[], st q⟩
    refine new _ .first ⟨request key msg a, ⟨rfl, rfl⟩, le_trans (by decide : 2 ≤ #({0, 1} : Finset ℕ)) (card_le_card fun j hj => ?_), fun j hj hon => ?_,
      fun _ c _ ⟨_, i, e, n, p, _⟩ => ⟨(e ▸ al i n _ p : c = 0) ▸ mem_insert_self .., nofun⟩⟩
    · refine mem_filter.2 ⟨hj, ?_⟩
      rcases mem_insert.1 hj with rfl | e
      exacts [.inl d, .inr (mem_singleton.1 e ▸ bad')]
    · rcases mem_insert.1 hj with rfl | e
      exacts [d, (bad' (mem_singleton.1 e ▸ hon)).elim]
  · simp only [hand, if_neg q] at born
    obtain ⟨_, h, _⟩ := born.resolve_left id; cases h
/-! A positive chance with late notes -/
section
variable [Path] {msg}
attribute [local irreducible] pick in
theorem can_parter (zero : Vanishes Path.k) {c : Config (Block.scheme caps)} (A : At (cmd msg) c 0 [] .init .empty (.init _)) :
    Can table (parter a₀ msg) c fun f c' => f = ⟨hold0, msg, sig0 0⟩ ∧ Told (cmd msg) c'.log 4 early := by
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
  have n₀ : ((B.act bad 0 (.passes (Place.at ⟨1, bat, none, [load0]⟩))).2.look bad (.sum (Place.at ⟨1, bat, some (a₀, msg), [load0]⟩))).1 = none := by
    have := (F (Place.at ⟨1, bat, some (a₀, msg), [load0]⟩) (by show _ ≤ 16 * 1 + 1 + 8; decide)).1
    simp only [Board.look, Channels.total]
    rw [if_neg]
    intro H
    have h := H 0 (by rw [show (Place.at ⟨1, bat, some (a₀, msg), [load0]⟩).2 = {0, 1} from rfl, honest_eq]; exact mem_singleton_self _)
    rw [this] at h; cases h
  refine .bind (.map ((can_look A _).mono ?_))
  rintro _ _ ⟨rfl, A⟩
  rw [n₀]
  refine .bind (.map ((can_reply (n := 3) (one msg) A (.inr ⟨rfl, rfl, rfl⟩) (mem_of_eq (o₀ ..))).mono ?_))
  rintro _ _ ⟨rfl, -, A⟩
  obtain ⟨s, F⟩ := sent_sum (B := (Board.act bad 0 (.follow 2) _).2) (pair1 (some (a₀, msg)) [load0]) (k := 25) (F.mono (by decide)) rfl 0
  refine .bind (.map ((can_look A _).mono ?_))
  rintro _ _ ⟨rfl, A⟩
  erw [s]
  refine .bind (.bind ((can_look A _).mono ?_))
  rintro _ _ ⟨rfl, A⟩
  erw [s]
  simp only [Option.join, Option.bind, id, Option.getD, z]
  obtain ⟨v, h⟩ := o₁ (prep1, 0) _ msg
  refine .bind ((can_round (one msg) A (.inl ⟨rfl, rfl⟩) (pair1 _ _) F rfl (mem_of_eq h)).mono ?_)
  rintro _ _ ⟨rfl, B, F, A⟩
  simp only [Field.of_self]
  refine .bind ((Stops.sure_round (one msg) A (.inl ⟨rfl, rfl⟩) (pair1 _ _) F rfl (mem_of_eq (o₂ ..))).can.mono ?_)
  rintro _ _ ⟨rfl, B, ⟨s₃, -⟩, F, A⟩
  refine .pure (.bind (.map ((can_look A _).mono ?_)))
  rintro _ _ ⟨rfl, A⟩
  erw [Stops.shows (pair1 _ _) s₃]
  refine .bind (.bind ((can_oracle _).mono ?_)); rintro _ _ ⟨rfl, rfl⟩
  refine .bind ((can_plain (p := digest (fun y => call (Oracle.hash y)) _ _) (fun _ _ => trivial) _).mono ?_); rintro _ _ ⟨-, rfl⟩
  refine .bind ((can_oracle _).mono ?_); rintro _ c ⟨rfl, rfl⟩
  exact .pure (.pure ⟨by simp [hand]; rfl, A.told⟩)
theorem blind_parter : Blind (parter a msg) := by
  have nm (sid t) : Blind (name sid t) := fun _ => trivial
  have sn (p) : Blind (seen p) := fun _ => trivial
  have k : Blind keygen := .bind (nm _ _) fun _ => .bind (blind_round (by nofun)) fun _ => .bind (blind_round (by nofun)) fun _ =>
    .bind (blind_vow (by nofun)) fun _ => .bind (blind_round (by nofun)) fun _ => .bind (blind_vow (by nofun)) fun _ =>
    .bind (blind_go (by nofun)) fun _ => trivial
  have b : Blind before := .bind k fun _ => .bind (blind_go (by nofun)) fun _ => .bind (p := coin 1) (fun _ => trivial) fun _ =>
    .bind (nm _ _) fun _ => .bind (blind_round (by nofun)) fun _ => .bind (blind_vow (by nofun)) fun _ => .bind (blind_go (by nofun)) fun _ => trivial
  have m (t y) : Blind (middle a msg t y) := .bind (p := look _) (fun _ => trivial) fun _ => .bind (blind_round (by nofun)) fun _ =>
    .bind (blind_round (by nofun)) fun _ => trivial
  exact .bind b fun _ => .bind (sn _) fun _ => .bind (p := asks ..) ⟨nofun, fun _ _ _ => rfl, fun _ => trivial⟩ fun _ => .bind (sn _) fun _ =>
    .bind (m _ _) fun _ => .bind (sn _) fun _ => .bind (p := bet ..) (fun _ _ _ _ => trivial) fun _ => trivial
theorem late_wins (zero : Vanishes Path.k) : 0 < forgery caps {1} fun _ => (parter a₀ msg).via toLate := pos_of (goal := (model caps).unreleased 4) fun _ => by
  obtain ⟨r, hr, c, ⟨e, T⟩, -, H⟩ := Near.goes (R := fun _ _ _ => False) (c' := begin 0)
    (c := ⟨⟨(), ({1} : Finset ℕ).toList.map .corrupt⟩, fun _ => .init, (.empty, 0), .init _⟩)
    ⟨rfl, ⟨funext fun i => by simp [begin, Log.Corrupt], funext fun _ => funext fun _ => funext fun _ => by simp [begin, Log.Started]⟩,
      fun _ _ _ _ => by simp [begin, Log.Noted], fun _ _ _ => by simp [begin, Log.Noted]⟩ (blind_parter a₀ (msg := msg))
    (can_parter zero ⟨⟨funext fun i => by simp [Log.Corrupt, bad], fun _ _ _ => by simp [Log.Started], fun _ _ _ => by simp [Log.Noted]⟩, rfl, rfl⟩)
  refine ⟨r, hr, ?_⟩
  rw [e]
  refine mem_then True (mem_then True (mem_of_eq (fixed_verify 0)) (mem_true ⟨trivial, guards T H (by decide) (by simp)⟩))
    (mem_true ⟨trivial, fun y x l t => ?_⟩)
  obtain rfl : x = hold0 := by
    clear t
    induction l with
    | first => rfl
    | next _ a _ _ ih => subst ih; exact absurd a (stay T H)
  obtain ⟨r', -, q, -⟩ := t
  exact not_le.2 (bears fun x p => p.elim (fun ⟨_, _, _, _, q⟩ => ((H.2.2 ..).1 q).elim) fun p => by_contra fun b => p (honest_of T H b)).1 q
end
end Block.Late.Witness
namespace Block.Late.Witness
open Block.Witness Block.Joined
theorem parts : Parts := fun d a msg => letI := d.params
  ⟨@late_wins _ msg ⟨a, level⟩ (vanish d), never_early a msg⟩
end Block.Late.Witness
