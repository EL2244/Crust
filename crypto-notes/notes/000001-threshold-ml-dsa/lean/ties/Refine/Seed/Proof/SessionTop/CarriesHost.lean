import Refine.Seed.Proof.SessionTop.CarriesFollow

/-! # The wrapper under the game with a real KEM answers as the machine on bytes does -/

set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.SessionTop.Proof.Wrap

open Aeneas Aeneas.Std varve Classical Common Refine.Seed.Session Refine.Seed.SessionTop Refine.Seed.Session.Proof
open _root_.Seed.Session (Member Body Ctx Step Inbox Post Part Joins Dealing File dom members runOf round_tells
  context_env listIn)
open _root_.Seed.Session.Frame (Safe Book)
open _root_.Seed.Session.Real (Draws In Secrets Tab Read Counts Parses Signed joinList KCall State answerAt step askKem
  withSecrets cut plan env out out_eq list_eq)

variable {Pr : Type} [Fintype Pr] {st : setup.Setup} {G : Given Pr} {vk : Pr ⊕ Party → Vk} {T : Posts} {π : Pr}
  {real : Bool} {x : Secrets (frame st G)} {z : Z st G} {g : Ghost x} {sd : Pr ⊕ Party → Key}

/-- Each tested row keeps the rule. -/
def SafeBook (b : (secured x).Book) : Prop := (∀ y ∈ b.seedTests, Safe b y.1 ((model st).row y.2) false) ∧
  ∀ y ∈ b.tailTests, Safe b y.1 y.2 true
theorem book_step {b : (secured x).Book} (h : SafeBook b) (c : (secured x).Call) : SafeBook (b.step Safe c) ∧
    (b.step Safe c).wiped = match c with | .erase ρ _ => insert ρ b.wiped | _ => b.wiped := by
  unfold Book.step
  split_ifs with k
  · refine ⟨k, ?_⟩
    cases c <;> first | rfl | (simp only [Book.move]; split_ifs <;> rfl)
  · refine ⟨h, ?_⟩
    cases c <;> first | rfl | exact absurd h k
theorem step_other {σ : State (secured x) Dig} (h : SafeBook σ.book) (u : _root_.Seed.Session.Real.Call (frame st G) Dig)
    (hu : ¬ KCall.Bare (.game u)) : (step (z.to _) σ Safe (u.to _)).mem = σ.mem ∧
    SafeBook (step (z.to _) σ Safe (u.to _)).book ∧
    (step (z.to _) σ Safe (u.to _)).book.wiped = match u with | .erase ρ _ => insert ρ σ.book.wiped | _ => σ.book.wiped := by
  cases u with
  | round => exact absurd trivial hu
  | fix => exact absurd trivial hu
  | hash i => cases i <;> exact ⟨rfl, h, rfl⟩
  | corrupt a => exact ⟨rfl, book_step h (.corrupt a)⟩
  | erase ρ a => exact ⟨rfl, book_step h (.erase ρ a)⟩
  | vote r v j k c => exact ⟨rfl, book_step h (.vote r v j k c)⟩
  | tail r v => exact ⟨rfl, book_step h (.tail r v)⟩
  | testSeed r u => exact ⟨rfl, book_step h (.testSeed r u)⟩
  | testTail r v => exact ⟨rfl, book_step h (.testTail r v)⟩
  | _ => exact ⟨rfl, h, rfl⟩

variable (vk z) in
/-- The wrapper's shadow follows the machine's state. -/
structure Follows (s : Shadow st G) (g : Ghost x) : Prop where
  spent : s.spent = g.spent
  wiped : s.wiped = g.σ.book.wiped
  safe : SafeBook g.σ.book
  near : ∀ π, Near (g.σ.mem π) (s.mem π)
  ctx : ∀ π, s.ctx π = contextAt z π g
  tidy : ∀ π, Tidy (G := G) vk (g.σ.mem π)
  run : ∀ π, (g.σ.mem π).last ≠ none → (g.σ.mem π).last ≠ some .join →
    s.z.hash (.run ((), (g.σ.mem π).joins)) = z.hash (.run ((), (g.σ.mem π).joins))

theorem Follows.same {s s' : Shadow st G} {g' : Ghost x} (h : Follows vk z s g) (h1 : s'.spent = g'.spent)
    (h2 : s'.wiped = g'.σ.book.wiped) (h3 : SafeBook g'.σ.book) (h4 : s'.mem = s.mem) (h5 : s'.ctx = s.ctx)
    (h6 : g'.σ.mem = g.σ.mem) (h7 : Keeps z s.z s'.z) : Follows vk z s' g' where
  spent := h1
  wiped := h2
  safe := h3
  near π := by rw [h4, h6]; exact h.near π
  ctx π := by rw [h5, h.ctx]; unfold contextAt; rw [h6]
  tidy π := by rw [h6]; exact h.tidy π
  run π := by rw [h6]; exact fun a b => h7 _ (h.run π a b)

variable (z g π) in
/-- The machine's round on the inbox i. -/
abbrev roundOn (i : Inbox (model st) (τ st G)) := _root_.Seed.Session.round (plan (w := secured x) (z.to _))
  (env (w := secured x) (z.to _) π (if (g.σ.mem π).last = some .join then joinList (w := frame st G) () i else
    (g.σ.mem π).joins)) (g.σ.mem π) i
variable (g π) in
def Closed : Prop := (model st).party () (G.point π) ∈ g.σ.book.corrupt ∨ π ∈ g.spent ∨
  (π ∈ g.σ.book.wiped ∧ (g.σ.mem π).last ≠ some .gather)
theorem out_open {i : Inbox (model st) (τ st G)} (hc : ¬ Closed π g)
    (hi : ∀ j y, i j = some y → Counts (z.to (secured x)) g.σ π j y.1 ∧ Parses (w := secured x) (z.to _) () y.1) :
    out (w := secured x) (z.to _) g.σ π i = roundOn π z g i := by
  have e : (fun j => (i j).filter fun y => Counts (z.to (secured x)) g.σ π j y.1 ∧
      Parses (w := secured x) (z.to _) ((secured x).attempt π) y.1) = i := by
    funext j
    rcases hy : i j with _ | y
    · rfl
    · exact Option.filter_eq_some_iff.2 ⟨rfl, decide_eq_true (hi j y hy)⟩
  rw [out_eq, e, if_pos ⟨fun c => hc (.inl c), by_contra fun c => hc (.inr (.inr (not_or.1 c |>.imp not_not.1 id)))⟩,
    ← list_eq]

theorem tidy_round {i m y} (ht : Tidy (G := G) vk (g.σ.mem π)) (h : roundOn π z g i = some (m, y))
    (hi : ∀ j ek ρ, joinList (w := frame st G) () i j = some (ek, .inl ρ) → (joinKey st G vk ρ).isSome) :
    Tidy (G := G) vk m := by
  have t := (round_tells h).joins
  refine ⟨fun j hj => ?_, fun k hk => (round_held h k hk).elim (ht.2.1 k) id, fun j ek ρ e => ?_⟩ <;>
    rcases ite_eq_iff.1 t.symm with ⟨-, u⟩ | ⟨-, u⟩
  · exact _root_.Seed.Session.Real.listIn_mem (u ▸ hj)
  · exact ht.1 j (u ▸ hj)
  · exact hi j ek ρ (by rw [list_eq]; exact u ▸ e)
  · exact ht.2.2 j ek ρ (u ▸ e)

theorem plain_host (c : CCall st G) (s : Shadow st G) : Plain (host T sd c s) := by
  cases c with
  | kem k => exact Plain.ite trivial (Plain.map (Plain.call _))
  | round ρ b =>
    refine (Plain.call _).bind fun _ => Plain.ite trivial (Plain.ite trivial ((plain_hashes _ _).bind fun _ =>
      (plain_hashes _ _).bind fun _ => ?_))
    split
    · trivial
    refine (Plain.call _).bind fun o => ?_
    split
    · trivial
    exact (Plain.call _).bind fun _ => (plain_follow _ _ _ _ _).bind fun _ =>
      (plain_hashes _ _).bind fun _ => (plain_hashes _ _).bind fun _ => trivial
  | fix t b => exact (Plain.call _).bind fun _ => Plain.ite (Plain.map (Plain.call _)) trivial
  | signSeed a => exact Plain.map (Plain.call _)
  | _ => trivial

variable (G real z T sd g) in
/-- The machine's answer, and its next state, with proofs tested by their signatures. -/
def mReply (c : CCall st G) : c.Reply := answer (keysOf G sd) z T g real sd
  ((asked (keysOf G sd) z T g c).map (signWith G sd)).join c
variable (vk z T g) in
def mNext (c : CCall st G) : Ghost x := moved vk z T g (Proof st G vk T) c

theorem host_round (hn : st.n.val ≤ 128) (hl : KeyLen (keysOf G sd)) {s : Shadow st G}
    (h : Follows (keysOf G sd) z s g) {b : Slice U8} (hf : ∀ a, ¬ Forged (keysOf G sd) z T g a (.round π b))
    (hm : ¬ (mNext (keysOf G sd) T z g (.round π b)).met) :
    ∃ s', ev (kS real x z) (host T sd (.round π b) s) g.σ = ((mReply G T real z g sd (.round π b), s'),
      (mNext (keysOf G sd) T z g (.round π b)).σ) ∧ Follows (keysOf G sd) z s' (mNext (keysOf G sd) T z g (.round π b)) := by
  have near := h.near π
  have gate : ((if Read (secured x) g.σ.book (.inr ((model st).party () (G.point π))) then
      some ((secured x).seed (.inr ((model st).party () (G.point π)))) else none).isSome = true ∨ π ∈ s.spent ∨
      (π ∈ s.wiped ∧ (s.mem π).last ≠ some .gather)) ↔ Closed π g := by
    rw [h.spent, h.wiped, near.last]
    refine or_congr_left ?_
    split_ifs with c
    · exact iff_of_true rfl c
    · exact iff_of_false nofun c
  unfold mReply mNext at *
  unfold host
  dsimp only
  have k0 : ∀ a, kS real x z (.keySeed a) g.σ = (if Read (secured x) g.σ.book a then some ((secured x).seed a) else none,
    g.σ) := fun _ => rfl
  rw [ev_bind, askKem, ev_call, k0, ev_ite]
  dsimp only
  by_cases c1 : Closed π g
  · have o : outcome (keysOf G sd) z T π g (Rust.nats b.val) = .closed := if_pos c1
    rw [if_pos (gate.2 c1)]
    simp only [answer, moved, o]
    exact ⟨s, rfl, h⟩
  rw [if_neg (mt gate.1 c1), ev_ite, near.last]
  by_cases c2 : (g.σ.mem π).last = none ∧ joinKey st G (keysOf G sd) π = none
  · have o : outcome (keysOf G sd) z T π g (Rust.nats b.val) = .stop .TooFew True := (if_neg c1).trans (if_pos c2)
    rw [if_pos c2]
    simp only [answer, moved, o]
    exact ⟨_, rfl, h.same (by simp [h.spent]) h.wiped h.safe rfl rfl rfl fun _ e => e⟩
  rw [if_neg c2, ev_bind]
  rw [show ev (kS real x z) (hashes [.part none, .part (some (none, some 0)), .part (some (none, none)), .slice none] s.z)
    g.σ = (learnH z (marks st G) s.z, g.σ) from
      ev_hashes noRun_marks _]
  dsimp only
  have k1 := knows_learn (z := z) (marks st G) s.z
  have p1 := keeps_learn (z := z) (marks st G) s.z
  generalize learnH z (marks st G) s.z = z₁ at k1 p1 ⊢
  have ei := entryInputs_eq (vk := keysOf G sd) (c := s.ctx π) (b := Rust.nats b.val) k1 near
  conv at ei => lhs; unfold entryInputs
  rw [ei, ev_bind, ev_hashes noRun_entries]
  dsimp only
  have k2 := knows_learn (z := z) (entryInputs (keysOf G sd) z (g.σ.mem π) (s.ctx π) (Rust.nats b.val)) z₁
  have p2 := keeps_learn (z := z) (entryInputs (keysOf G sd) z (g.σ.mem π) (s.ctx π) (Rust.nats b.val)) z₁
  generalize learnH z _ z₁ = z₂ at k2 p2 ⊢
  replace k1 := p2.knows k1
  replace p2 := p1.trans p2
  rw [messages_eq k1 near k2, h.ctx]
  rcases hms : messages (keysOf G sd) z T (g.σ.mem π) π (contextAt z π g) (Rust.nats b.val) with _ | ms
  · have o : outcome (keysOf G sd) z T π g (Rust.nats b.val) = .stop .Malformed False :=
      (if_neg c1).trans ((if_neg c2).trans (by rw [hms]))
    simp only [answer, moved, o]
    exact ⟨_, rfl, h.same (by simp [h.spent]) h.wiped h.safe rfl rfl rfl p2⟩
  dsimp only
  rw [inboxUp_eq k1 near, refused_eq k1 near]
  have oc : outcome (keysOf G sd) z T π g (Rust.nats b.val) =
      match roundOn π z g (inboxUp (keysOf G sd) z T (g.σ.mem π) π ms) with
      | none => .stop (refused (keysOf G sd) z T (g.σ.mem π) π ms)
          ((g.σ.mem π).last = some .state ∨ (g.σ.mem π).last = some .answer)
      | some (m', y) => .post m' y := (if_neg c1).trans ((if_neg c2).trans (by rw [hms]; rfl))
  have nm : ¬ Meets (keysOf G sd) z T π g (Rust.nats b.val) := fun c => hm (by
    simp only [moved]
    split
    · rename_i o
      rw [oc] at o
      split at o <;> cases o
    · exact .inr c
    · exact .inr c)
  have oo := out_open (z := z) (i := inboxUp (keysOf G sd) z T (g.σ.mem π) π ms) c1 fun j y hy =>
    ⟨counts_of hn hl (h.tidy π) hf nm hms hy, parses_of hy⟩
  have names := fun j ek ρ => joinList_names (vk := keysOf G sd) (z := z) (T := T) (m := g.σ.mem π) (π := π) (ms := ms)
    (j := j) (ek := ek) (ρ := ρ)
  generalize inboxUp (keysOf G sd) z T (g.σ.mem π) π ms = i at oo names oc ⊢
  have ks : kS real x z (.game (.round π i)) g.σ = ((roundOn π z g i).map (·.2),
      step (w := secured x) (z.to _) g.σ Safe (.round π i)) := by rw [← oo]; rfl
  rw [ev_bind, askKem, ev_call, ks]
  simp only [step, oo]
  rcases hr : roundOn π z g i with _ | ⟨m₁, y⟩ <;> rw [hr] at oc
  · simp only [answer, moved, oc]
    exact ⟨_, rfl, h.same (by simp [h.spent]) h.wiped h.safe rfl rfl rfl p2⟩
  dsimp only [Option.map_some] at oc ⊢
  simp only [answer, moved, asked, oc, Option.map_some, Option.join_some]
  generalize hσ : (State.mk _ _ _ _ _ _ _ : State (secured x) Dig) = σ₁
  obtain ⟨z₃, m₃, e3, p3, near₁⟩ := follow_spec (real := real) (σ := σ₁) (z' := z₂) hn near (h.tidy π) hr
    fun a b => p2 _ (h.run π a b)
  rw [ev_bind, askKem, ev_call, ev_bind]
  erw [e3]
  dsimp only
  have t := round_tells hr
  obtain ⟨l1, l2, l3, l4⟩ := round_last hr
  have cx : digestOf G y.1 = digestOf G (_root_.Seed.Session.context (plan (w := secured x) (z.to _))
      (env (w := secured x) (z.to _) π m₁.joins) m₁) := congrArg _ (t.ctx.trans (context_env rfl))
  generalize hz : (if m₃.last = some Step.deal then _ else z₃) = z₄
  have p4 : Keeps z z₃ z₄ ∧ (m₁.last = some .deal → z₄.hash (.run ((), m₁.joins)) = z.hash (.run ((), m₁.joins))) := by
    rw [← hz, near₁.last, near₁.joins]
    split_ifs with l
    · have e : digestOf G y.1 = z.hash (.run ((), m₁.joins)) := by
        rw [cx]; unfold _root_.Seed.Session.context; rw [l]; rfl
      refine ⟨fun u hu => ?_, fun _ => by dsimp only; rw [Function.update_self]; exact e⟩
      dsimp only
      by_cases d : u = .run ((), m₁.joins)
      · subst d; rw [Function.update_self]; exact e
      · rw [Function.update_of_ne d]; exact hu
    · exact ⟨fun _ e => e, fun c => absurd c l⟩
  replace k1 := p4.1.knows (p3.knows k1)
  rw [ev_bind, ev_hashes noRun_parts, partsOf_eq k1 near₁, partIn_eq near₁]
  dsimp only
  have k5 := knows_learn (z := z) ((partsOf (keysOf G sd) z T m₁ π y).map (partIn m₁)) z₄
  have p5 := keeps_learn (z := z) ((partsOf (keysOf G sd) z T m₁ π y).map (partIn m₁)) z₄
  generalize learnH z _ z₄ = z₅ at k5 p5 ⊢
  replace k1 := p5.knows k1
  rw [ev_bind, ev_hashes noRun_post, postIn_eq k1 near₁, headOf_eq k1 near₁ k5]
  dsimp only
  have k6 := knows_learn (z := z) (postIn (keysOf G sd) z m₁ (digestOf G y.1) (G.point π).val
    (headOf (keysOf G sd) z T m₁ π y)).toList z₅
  have p6 := keeps_learn (z := z) (postIn (keysOf G sd) z m₁ (digestOf G y.1) (G.point π).val
    (headOf (keysOf G sd) z T m₁ π y)).toList z₅
  generalize learnH z _ z₅ = z₆ at k6 p6 ⊢
  rw [ev_pure, sealed_eq (p6.knows k1) near₁ (p6.knows k5), toSign_eq (p6.knows k1) near₁ (p6.knows k5) k6]
  refine ⟨_, rfl, ?_⟩
  subst hσ
  have pa := (p2.trans p3).trans (p4.1.trans (p5.trans p6))
  refine ⟨h.spent, h.wiped, h.safe, fun ρ => ?_, fun ρ => ?_, fun ρ => ?_, fun ρ => ?_⟩ <;> by_cases e : ρ = π
  · subst e; simp only [Function.update_self]; exact near₁
  · simp only [Function.update_of_ne e]; exact h.near ρ
  · subst e; unfold contextAt; simp only [Function.update_self]; exact cx
  · unfold contextAt; simp only [Function.update_of_ne e]; exact h.ctx ρ
  · subst e; simp only [Function.update_self]; exact tidy_round (h.tidy _) hr names
  · simp only [Function.update_of_ne e]; exact h.tidy ρ
  · subst e
    simp only [Function.update_self]
    intro _ a
    by_cases l : m₁.last = some .deal
    · exact (p5.trans p6) _ (p4.2 l)
    · have j : m₁.joins = (g.σ.mem ρ).joins := t.joins.trans (if_neg (mt l1.1 l))
      rw [j]
      exact pa _ (h.run ρ (mt l3.2 a) (mt l2.2 l))
  · simp only [Function.update_of_ne e]; exact fun a b => pa _ (h.run ρ a b)

theorem host_step (hn : st.n.val ≤ 128) (hl : KeyLen (keysOf G sd)) {s : Shadow st G}
    (h : Follows (keysOf G sd) z s g) {c : CCall st G} (hf : ∀ a, ¬ Forged (keysOf G sd) z T g a c)
    (hm : ¬ (mNext (keysOf G sd) T z g c).met) :
    ∃ s', ev (kS real x z) (host T sd c s) g.σ = ((mReply G T real z g sd c, s'), (mNext (keysOf G sd) T z g c).σ) ∧
      Follows (keysOf G sd) z s' (mNext (keysOf G sd) T z g c) := by
  have keep : ∀ l, Follows (keysOf G sd) z s { g with signed := l } := fun l =>
    h.same h.spent h.wiped h.safe rfl rfl rfl fun _ e => e
  cases c with
  | round ρ b => exact host_round hn hl h hf hm
  | kem k =>
    unfold mReply mNext host
    simp only [answer]
    by_cases hb : k.Bare
    · rw [if_pos hb, if_pos hb]
      cases k with
      | game u => simp only [moved, if_pos hb]; exact ⟨s, rfl, h⟩
      | _ => exact hb.elim
    · rw [if_neg hb, if_neg hb, ev_map, askKem, ev_call]
      cases k with
      | game u =>
        simp only [moved, if_neg hb]
        obtain ⟨e1, e2, e3⟩ := step_other (z := z) h.safe u hb
        refine ⟨_, rfl, h.same ?_ ?_ e2 ?_ ?_ e1 ?_⟩
        · cases u <;> exact h.spent
        · rw [e3, ← h.wiped]; cases u <;> rfl
        · cases u <;> rfl
        · cases u <;> rfl
        · cases u <;> exact fun _ e => e
      | _ => exact ⟨s, rfl, keep _⟩
  | fix t b =>
    unfold mReply mNext host at *
    rw [ev_bind, askKem, ev_call, kS_hash fun _ e => (by cases e), ev_ite]
    simp only [moved] at hm ⊢
    by_cases hp : Proof st G (keysOf G sd) T (z.hash (.root t)) b
    · rw [if_pos hp, if_pos hp, ev_map, askKem, ev_call]
      refine ⟨s, ?_, h.same h.spent h.wiped h.safe rfl rfl rfl fun _ e => e⟩
      have := signers_of hn hf (fun c => hm (.inr c)) hp
      refine Prod.ext rfl ((if_pos this).trans ?_)
      congr
    · rw [if_neg hp, if_neg hp]
      exact ⟨s, rfl, h.same h.spent h.wiped h.safe rfl rfl rfl fun _ e => e⟩
  | signSeed a =>
    refine ⟨s, ?_, keep _⟩
    unfold mReply host
    rw [ev_map, askKem, ev_call]
    simp only [answer, kS, answerAt]
    split_ifs <;> rfl
  | _ => exact ⟨s, rfl, keep _⟩

end Refine.Seed.SessionTop.Proof.Wrap
