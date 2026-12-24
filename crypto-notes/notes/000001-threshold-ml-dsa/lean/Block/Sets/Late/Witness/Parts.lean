import Block.Sets.Late.Witness.Proof
/-! # One relay that wins with late notes and never with early notes -/
noncomputable section
namespace Block.Sets.Late.Witness
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function Sets.Witness
open IdealSigner (Oracle)
open MoulinTracked.Signer (lines18)
open Block.Witness (com bad key0 hold0 held level load0 sig0 ans named0 mem_pure mem_bind mem_map mem_unif mem_of_eq mem_lazy zero_key batch0 Fresh Pair01
  sent_sum set_runs stored_0 honest_eq)
open Block.Late (releases notes Twin un mend grow answer_renote started_add noted_add corrupt_add release_mem leaves_imp leaves_and)
open Block.Late.Witness (step_log other_log grows other_mem lazy_never)
set_option linter.unusedSectionVars false
attribute [local instance] lines18
open Common.Threshold.Refused.Proof (new_bearing protects_bearing)
variable [U : Rules] (sid : ℕ) (a : Slot) (msg : Bytes)

/-! ## Never with early notes -/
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
theorem sign_cases (m : Machine) (key) : step 0 (sid + 3) m (.inl (.sign (request key sid a msg))) = m.quiet ∨
    Leaves (fun r => Note.release [] ∈ r.1.2) (step 0 (sid + 3) m (.inl (.sign (request key sid a msg)))) := by
  simp only [step, start, request]
  split_ifs with h
  · obtain ⟨⟨b, hb, -⟩, -⟩ := h
    right
    rw [online, show ({ m with spent := insert (sid, a) m.spent } : Machine).loaded sid = some b from hb]
    exact fun _ _ _ => List.mem_singleton_self _
  · exact .inl rfl
theorem seen_leaves (p : Place) (c : Config (Sets.scheme caps)) :
    Leaves (fun r => r.1 = (c.shared.2.look c.log.Corrupt (.sum p.at)).1.isSome ∧ r.2 = c) ((seen p).serve (Sets.model caps).answer c) := by
  rw [seen, serve_map, Sets.Witness.look, serve_call]
  simp only [Model.answer, Option.not_mem_none, false_imp_iff, implies_true, if_true]
  exact ⟨rfl, rfl⟩
theorem asks_leaves (key) (c : Config (Sets.scheme caps)) :
    Leaves (fun r => (∀ e ∈ c.log.events, e ∈ r.2.log.events) ∧ r.2.log.Corrupt = c.log.Corrupt ∧ (r.2.shared = c.shared ∨
      r.2.log.Released [] 0 (request key sid a msg))) ((asks sid a msg key).serve (Sets.model caps).answer c) := by
  rw [asks, serve_map, serve_call]
  simp only [Model.answer]
  split_ifs
  swap; · exact ⟨fun _ => id, rfl, .inl rfl⟩
  have H : Leaves (fun r => r.2 = c.shared ∨ Note.release [] ∈ r.1.1.2)
      (((step 0 (sid + 3) (c.state 0) (.inl (.sign (request key sid a msg)))).via (protocol caps).route).serve ((Sets.scheme caps).link c.log.Corrupt 0) c.shared) := by
    rcases sign_cases sid a msg (c.state 0) key with q | q
    · rw [q]; exact .inl rfl
    · exact leaves_imp (lsf (lvia q _) _ _) fun _ => .inr
  refine Hop.leaves_bind (P := fun r : Option (Shown × List (Note τ)) × Config (Sets.scheme caps) => (∀ e ∈ c.log.events, e ∈ r.2.log.events) ∧ r.2.log.Corrupt = c.log.Corrupt ∧ (r.2.shared = c.shared ∨
      r.2.log.Released [] 0 (request key sid a msg))) (Core.leaves_seq _ fun _ => Hop.leaves_bind H fun r hr => ?_) fun r hr => hr
  exact ⟨fun _ => List.mem_cons_of_mem _, corrupt_add, hr.imp id fun hr =>
    ⟨0, rfl, sid + 3, started_add.2 (.inr ⟨rfl, rfl, rfl⟩), noted_add.2 (.inr ⟨rfl, rfl, hr⟩)⟩⟩
def begin' (s : Pair) : Config (Sets.scheme caps) := ⟨⟨(), ({1} : Finset ℕ).toList.map .corrupt⟩, fun _ => .init, (.empty, s), .init _⟩
theorem ranP (s) : Leaves (fun r => r.2.log.Corrupt 1 ∧ ∃ key sig, ∃ yes : Prop, r.1 = hand msg key yes sig ∧ (yes → r.2.log.Released [] 0 (request key sid a msg)))
    ((parter sid a msg).serve (Sets.model caps).answer (begin' s)) := by
  simp only [parter, serve_seq]
  refine Hop.leaves_bind (grows caps _ _) fun ⟨⟨key, dq, t, y⟩, c⟩ g₁ => ?_
  simp only [serve_seq]
  refine Hop.leaves_bind (seen_leaves _ _) fun ⟨s₀, c₀⟩ ⟨e₀, e₀'⟩ => ?_
  dsimp only at e₀ e₀' g₁; subst e₀'
  refine Hop.leaves_bind (asks_leaves sid a msg key _) fun ⟨_, c₁⟩ ⟨g₂, co, rel⟩ => ?_
  refine Hop.leaves_bind (seen_leaves _ _) fun ⟨s₁, c₁'⟩ ⟨e₁, e₁'⟩ => ?_
  dsimp only at e₁ e₁' g₂ co rel; subst e₁'
  refine Hop.leaves_bind (grows caps _ _) fun ⟨⟨W, L, σ⟩, c₂⟩ g₃ => ?_
  simp only [serve_seq]
  refine Hop.leaves_bind (grows caps _ _) fun ⟨s₃, c₃⟩ g₄ => Hop.leaves_bind (grows caps _ _) fun ⟨sig, c₄⟩ g₅ => ?_
  refine ⟨g₅ _ (g₄ _ (g₃ _ (g₂ _ (g₁ _ (by simp [begin']))))), key, sig, _, rfl, fun ⟨h₀, h₁, _⟩ => ?_⟩
  rcases rel with rel | ⟨i, e, n, ⟨o, l, st⟩, x, o', l', nt, m⟩
  · rw [e₀, ← rel, ← co, ← e₁, h₁] at h₀; cases h₀
  · exact ⟨i, e, n, ⟨o, l, g₅ _ (g₄ _ (g₃ _ st))⟩, x, o', l', g₅ _ (g₄ _ (g₃ _ nt)), m⟩
def others' : Move (Sets.scheme caps) → Bool | .step (_ + 1) .. => true | _ => false
theorem only' {α : Type} {p : Relay α} (h : p.Calls others' 0) (c) (hc : ∀ i n t, c.log.Started i n t → i = 0) :
    Leaves (fun r => ∀ i n t, r.2.log.Started i n t → i = 0) (p.serve (Sets.model caps).answer c) := by
  induction p generalizing c with
  | ret a => exact hc
  | draw d k ih => exact fun b => ih b (h b) c hc
  | ask x k ih =>
    have : Leaves (fun r => ∀ i n t, r.2.log.Started i n t → i = 0) ((Sets.model caps).answer x c) := by
      by_cases e : ∀ i n y, x ≠ .step i n y
      · exact leaves_imp (other_log caps x e c) fun r e => e ▸ hc
      push Not at e
      obtain ⟨i, n, y, rfl⟩ := e
      obtain rfl : i = 0 := by cases i; · rfl
                               exact absurd h.1 (by simp [others'])
      refine leaves_imp (step_log _ 0 n y c) fun r e => ?_
      rw [e]; cases r.1; exacts [hc, fun j m t q => (started_add.1 q).elim (hc _ _ _) (·.1)]
    exact Hop.leaves_bind this fun r q => ih r.1 ((h.2 _).mono (Nat.sub_le ..)) r.2 q
theorem calls_parter : (parter sid a msg).Calls others' 0 := by
  have b {α β : Type} {p : Relay α} {f : α → Relay β} (h : p.Calls others' 0) (h' : ∀ a, (f a).Calls others' 0) : (p >>= f).Calls others' 0 :=
    Prog.Calls.bind h h'
  have g (n x) : (go n x).Calls others' 0 := ⟨le_rfl, fun _ => trivial⟩
  have l (y) : (Sets.Witness.look y).Calls others' 0 := ⟨le_rfl, fun _ => trivial⟩
  have sn (p) : (seen p).Calls others' 0 := ⟨le_rfl, fun _ => trivial⟩
  have nm (s t) : (name s t).Calls others' 0 := ⟨le_rfl, fun _ => trivial⟩
  have r (n x p) : (round n x p).Calls others' 0 := b (g ..) fun _ => b (l _) fun _ => trivial
  have v (n x p) : (vow n x p).Calls others' 0 := b (g ..) fun _ => b (l _) fun _ => b (g ..) fun _ => trivial
  have kg : keygen.Calls others' 0 := b (nm ..) fun _ => b (r ..) fun _ => b (r ..) fun _ => b (v ..) fun _ => b (r ..) fun _ => b (v ..) fun _ => b (g ..) fun _ => trivial
  have one : (before sid).Calls others' 0 := b kg fun _ => b (g ..) fun _ => b (p := coin sid) ⟨le_rfl, fun _ => trivial⟩ fun _ => b (nm ..) fun _ => b (r ..) fun _ =>
    b (v ..) fun _ => b (g ..) fun _ => trivial
  have two (t y) : (middle sid a msg t y).Calls others' 0 := b (l _) fun _ => b (r ..) fun _ => b (r ..) fun _ => trivial
  have three (key) : (bet msg key).Calls others' 0 := ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩
  exact b one fun _ => b (sn _) fun _ => b (p := asks ..) ⟨le_rfl, fun _ => trivial⟩ fun _ => b (sn _) fun _ => b (two ..) fun _ => b (sn _) fun _ =>
    b (three _) fun _ => trivial
attribute [local irreducible] parter in
theorem never_early : Sets.forgery caps {1} (fun _ => parter sid a msg) = 0 := by
  rw [Sets.forgery, Model.adv, Env.Pr, Env.law_random, lazy_never, ENNReal.toReal_zero]
  intro s
  refine Hop.leaves_bind (leaves_and (ranP sid a msg s) (only' (calls_parter sid a msg) (begin' s) fun _ _ _ => by simp [begin', Log.Started])) ?_
  rintro ⟨f, g⟩ ⟨⟨co, key, sig, yes, e, st⟩, al⟩
  dsimp only at e co st al
  subst e
  simp only [Model.unanswered, Model.forged, Model.valid, LawfulMonad.bind_assoc]
  refine Core.leaves_seq _ fun _ => Core.leaves_seq _ fun ok ⟨⟨_, born, _⟩, new⟩ => ?_
  by_cases q : yes
  · simp only [hand, if_pos q] at new
    have bad' : ¬ (Sets.model caps).Honest g.log ⟨key, com⟩ 1 := fun q => q.2 ⟨1, rfl, co, fun z => z.1⟩
    have d : g.log.Answered 0 (request key sid a msg) := ⟨[], st q⟩
    refine new_bearing.1 new _ .first ⟨request key sid a msg, ⟨rfl, rfl⟩, le_trans (by decide : 2 ≤ #({0, 1} : Finset ℕ)) (card_le_card fun j hj => ?_), fun j hj hon => ?_,
      fun _ c _ ⟨_, i, e, n, p, _⟩ => ⟨(e ▸ al i n _ p : c = 0) ▸ mem_insert_self .., nofun⟩⟩
    · refine mem_filter.2 ⟨hj, ?_⟩
      rcases mem_insert.1 hj with rfl | e
      exacts [.inl d, .inr (mem_singleton.1 e ▸ bad')]
    · rcases mem_insert.1 hj with rfl | e
      exacts [d, (bad' (mem_singleton.1 e ▸ hon)).elim]
  · simp only [hand, if_neg q] at born
    obtain ⟨_, h, _⟩ := born.resolve_left id; cases h

/-! ## A positive chance with late notes -/
variable {sid a msg}
theorem can_look {K c R N m b B} (A : At K c R N m b B) (y) :
    Can table (look y) c fun r c' => r = some (B.look bad y).1 ∧ At K c' R N m b (B.look bad y).2 := by
  obtain ⟨w, st, z⟩ := c
  obtain ⟨T, rfl, rfl, kp⟩ := A
  refine ⟨(some (B.look bad y).1, ⟨w, st, (b, 0), (B.look bad y).2⟩), ?_, rfl, T, rfl, rfl, by cases y <;> exact kp⟩
  rw [Sets.Witness.look, serve_call, ← show w.Corrupt = bad from T.corrupt]
  simp only [Model.answer, Option.not_mem_none, false_imp_iff, implies_true, if_true]; exact mem_pure _
attribute [local irreducible] pick in
theorem can_parter (sp : Spread U.D U.R) (h : Holds sid held) (o : Opens sid prep0) {K} {c : Config (Sets.scheme caps)} (A : At K c [] [] .init .empty (.init _)) :
    Can table (parter sid a msg) c fun f c' => f = ⟨hold0, msg, sig0 0⟩ ∧ Told c'.log (runs3 sid a msg) (early sid) := by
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
  have n₀ : ((B.act bad 0 (.passes (Place.at ⟨sid, blk, none, [load0]⟩))).2.look bad (.sum (Place.at ⟨sid, blk, some (a, msg), [load0]⟩))).1 = none := by
    have := (F (Place.at ⟨sid, blk, some (a, msg), [load0]⟩) (by show _ ≤ 16 * sid + 1 + 8; omega)).1
    simp only [Board.look, Channels.total]
    rw [if_neg]
    intro H
    have h := H 0 (by rw [show (Place.at ⟨sid, blk, some (a, msg), [load0]⟩).2 = {0, 1} from rfl, honest_eq]; exact mem_singleton_self _)
    rw [this] at h; cases h
  refine .bind (.map ((can_look A _).mono ?_))
  rintro _ _ ⟨rfl, A⟩
  rw [n₀]
  have few : (tried (runs3 sid a msg)).length ≤ 2 := one_le_two
  refine .bind (.map ((can_reply (n := sid + 3) (R' := runs3 sid a msg) A ⟨few, .inr ⟨_, rfl, by simp, rfl⟩⟩ (mem_of_eq (o₀ _ _ h)) (by simp)).mono ?_))
  rintro _ _ ⟨rfl, A⟩
  obtain ⟨s, F⟩ := sent_sum (B := (Board.act bad 0 (.follow (sid + 2)) _).2) (pair (some (a, msg)) [load0]) (k := 16 * sid + 9) (F.mono (by omega)) rfl 0
  refine .bind (.map ((can_look A _).mono ?_))
  rintro _ _ ⟨rfl, A⟩
  erw [s]
  refine .bind (.bind ((can_look A _).mono ?_))
  rintro _ _ ⟨rfl, A⟩
  erw [s]
  simp only [Option.join, Option.bind, id, Option.getD, z]
  obtain ⟨v, e⟩ := o₁ sp (sid := sid) (a := a) (msg := msg) (m := held) (prep1 sid prep0, 0) _
  refine .bind ((sure_round A (.same few) (pair _ _) F rfl (mem_of_eq e)).can.mono ?_)
  rintro _ _ ⟨rfl, B, -, F, A⟩
  simp only [Field.of_self]
  refine .bind ((sure_round A (.same few) (pair _ _) F rfl (mem_of_eq (o₂ ..))).can.mono ?_)
  rintro _ _ ⟨rfl, B, ⟨s₃, -⟩, F, A⟩
  refine .pure (.bind (.map ((can_look A _).mono ?_)))
  rintro _ _ ⟨rfl, A⟩
  erw [Block.Witness.Stops.shows (pair _ _) s₃]
  refine .bind (.bind ((can_oracle _).mono ?_)); rintro _ _ ⟨rfl, rfl⟩
  refine .bind ((sure_plain (p := digest (fun y => call (Oracle.hash y)) _ _) (fun _ _ => trivial) _).can.mono ?_); rintro _ _ ⟨-, rfl⟩
  refine .bind ((can_oracle _).mono ?_); rintro _ c ⟨rfl, rfl⟩
  exact .pure (.pure ⟨by simp [hand]; rfl, A.told⟩)
theorem blind_parter : Blind (parter sid a msg) :=
  have sn (p) : Blind (seen p) := fun _ => trivial
  .bind (blind_before sid) fun _ => .bind (sn _) fun _ => .bind (p := asks ..) ⟨nofun, fun _ _ _ => rfl, fun _ => trivial⟩ fun _ => .bind (sn _) fun _ =>
    .bind (blind_middle sid a msg _ _) fun _ => .bind (sn _) fun _ => .bind (p := bet ..) (fun _ _ _ _ => trivial) fun _ => trivial
theorem late_wins (sp : Spread U.D U.R) (h : Holds sid held) (o : Opens sid prep0) : 0 < forgery caps {1} fun _ => (parter sid a msg).via toLate :=
  pos_of (goal := (model caps).bearing.unreleased 4) fun _ => by
  obtain ⟨r, hr, c, ⟨e, T⟩, -, H⟩ := near_begin.goes blind_parter (can_parter (a := a) (msg := msg) sp h o at_begin)
  refine ⟨r, hr, ?_⟩
  rw [e]
  exact bet_wins T H
omit U in
theorem parts : Parts := fun D R sp sid pos a msg => letI := rules D R; ⟨late_wins sp (holds0 pos) (opens0 D R pos), never_early sid a msg⟩
end Block.Sets.Late.Witness
