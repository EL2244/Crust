import Refine.Glaze.Proof.Pairs.Moves
/-! # Masks are read at a response, and a block responds once -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
open Common (Leaves)
open Common.Ladder (calls_mono)
variable {Y : Setup} {α β σ Q Q' : Type} {A : Q → Type} {A' : Q' → Type} {o : Q → Bool} {o' : Q' → Bool} {G : Prop}

/-! ## Marked calls under a guard -/
/-- A path makes a marked call only if G holds and its result meets P. -/
def Unless (o : Q → Bool) (G : Prop) (P : α → Prop) : Prog Q A α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Unless o G P (k b)
  | .ask x k => if o x then G ∧ ∀ r, Leaves P (k r) else ∀ r, Unless o G P (k r)
theorem Unless.of_leaves {P : α → Prop} (g : G) (p : Prog Q A α) (h : Leaves P p) : Unless o G P p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => rw [Unless]; split; exacts [⟨g, h⟩, fun r => ih r (h r)]
theorem Unless.after {P : β → Prop} (p : Prog Q A α) {f : α → Prog Q A β} (h : p.Calls o 0) (hf : ∀ a, Unless o G P (f a)) :
    Unless o G P (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    have n : ¬ o x := fun c => by have := h.1; simp [c] at this
    show Unless o G P (.ask x fun r => k r >>= f)
    rw [Unless, if_neg n]
    exact fun r => ih r (calls_mono (h.2 r) (Nat.sub_le ..))
theorem Unless.none {P : α → Prop} (p : Prog Q A α) (h : p.Calls o 0) : Unless o G P p := by
  simpa using Unless.after (G := G) (P := P) p (f := pure) h fun _ => trivial
theorem Unless.then {P : α → Prop} {P' : β → Prop} {G' : Prop} {p : Prog Q A α} {f : α → Prog Q A β} (h : Unless o G P p) (g : G → G')
    (hf : ∀ a, (f a).Calls o 0) (i : ∀ a, P a → Leaves P' (f a)) : Unless o G' P' (p >>= f) := by
  induction p with
  | ret a => exact .none _ (hf a)
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    show Unless o G' P' (.ask x fun r => k r >>= f)
    rw [Unless] at h ⊢
    split <;> rename_i c
    · rw [if_pos c] at h; exact ⟨g h.1, fun r => leaves_bind (h.2 r) i⟩
    · rw [if_neg c] at h; exact fun r => ih r (h r)
theorem Unless.map {P : α → Prop} {P' : β → Prop} {p : Prog Q A α} {f : α → β} (h : Unless o G P p) (i : ∀ a, P a → P' (f a)) :
    Unless o G P' (f <$> p) := h.then id (fun _ => trivial) i
theorem Unless.serve {P : α → Prop} {c : ℕ} {h : (x : Q) → σ → Prog Q' A' (A x × σ)} (hh : ∀ x s, (h x s).Calls o' (c * (o x).toNat))
    (p : Prog Q A α) : ∀ s, Unless o G P p → Unless o' G (P ·.1) (p.serve h s) := by
  induction p with
  | ret a => exact fun _ _ => trivial
  | draw l k ih => exact fun s u b => ih b s (u b)
  | ask x k ih =>
    intro s u
    rw [Unless] at u
    split at u <;> rename_i c
    · exact .of_leaves u.1 _ (leaves_next _ fun r => leaves_serve h _ r.2 (u.2 r.1))
    · exact .after _ (by simpa [c] using hh x s) fun r => ih r.1 r.2 (u r.1)
theorem leaves_via {P : α → Prop} (h : (x : Q) → Prog Q' A' (A x)) (p : Prog Q A α) (c : Leaves P p) : Leaves P (p.via h) := by
  induction p with
  | ret a => exact c
  | draw l k ih => exact fun b => ih b (c b)
  | ask x k ih => exact leaves_next _ fun r => ih r (c r)
theorem Unless.via {P : α → Prop} {h : (x : Q) → Prog Q' A' (A x)} (hh : ∀ x, (h x).Calls o' (o x).toNat) (p : Prog Q A α)
    (u : Unless o G P p) : Unless o' G P (p.via h) := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (u b)
  | ask x k ih =>
    rw [Unless] at u
    split at u <;> rename_i c
    · exact .of_leaves u.1 _ (leaves_next _ fun r => leaves_via h _ (u.2 r))
    · exact .after _ (by simpa [c] using hh x) fun r => ih r (u r)
theorem spends_leaves {P : α → Prop} (p : Prog Q A α) : ∀ k n, Common.Law.Calls o p k → k ≤ n → Leaves P p →
    Common.Law.Spends o p n fun a m => P a ∧ n - k ≤ m := by
  induction p with
  | ret a => exact fun _ _ _ _ l => ⟨l, Nat.sub_le ..⟩
  | draw d f ih => exact fun k n c e l b hb => ih b k n (c b hb) e (l b)
  | ask x f ih => exact fun k n c e l => ⟨c.1.trans e, fun r => (ih r _ _ (c.2 r) (Nat.sub_le_sub_right e _) (l r)).imp fun a m h =>
      ⟨h.1, by have := c.1; have := h.2; omega⟩⟩
theorem leaves_and {P P' : α → Prop} (p : Prog Q A α) (a : Leaves P p) (b : Leaves P' p) : Leaves (fun r => P r ∧ P' r) p := by
  induction p with
  | ret _ => exact ⟨a, b⟩
  | draw _ _ ih => exact fun v => ih v (a v) (b v)
  | ask _ _ ih => exact fun v => ih v (a v) (b v)
theorem Unless.spends {P L : α → Prop} {k n : ℕ} (g : G → k ≤ n) (p : Prog Q A α) (c : Common.Law.Calls o p k) (u : Unless o G P p)
    (l : Leaves L p) : Common.Law.Spends o p n fun a m => L a ∧ (n ≤ m ∨ G ∧ P a ∧ n - k ≤ m) := by
  induction p with
  | ret a => exact ⟨l, .inl le_rfl⟩
  | draw d f ih => exact fun b hb => ih b (c b hb) (u b) (l b)
  | ask x f ih =>
    rw [Unless] at u
    split at u <;> rename_i e
    · exact (spends_leaves (.ask x f) k n c (g u.1) (leaves_and _ l (show Leaves P (.ask x f) from u.2))).imp fun a m h =>
        ⟨h.1.1, .inr ⟨u.1, h.1.2, h.2⟩⟩
    · have z : (o x).toNat = 0 := by simp [e]
      exact ⟨z.trans_le (Nat.zero_le _), fun r => by
        rw [z]; exact ih r (Common.Law.calls_mono (c.2 r) (Nat.sub_le ..)) (u r) (l r)⟩

/-! ## Used blocks -/
def UsedAt (l : Ledger Y.G) (x : B32 × ℕ) : Prop := ∃ p ∈ l.pools x.1, p.stage x.2 = .used
def Stays (l l' : Ledger Y.G) : Prop := ∀ x, UsedAt l x → UsedAt l' x
/-- A used block stays used, and a response leaves its block used. -/
def Spent₉ (l : Ledger Y.G) (x : Command (types Y.G) ⊕ In Y.G) (r : Said Y.G × Ledger Y.G) : Prop :=
  Stays l r.2 ∧ ∀ id b v, x = .inr (.answer id b) → r.1 = .response v → UsedAt r.2 (id, b)
theorem Stays.put {l : Ledger Y.G} {id} {p' : Glaze.Game.Held Y.G} (a) (e : ∀ p ∈ l.pools id, ∀ b, p.stage b = .used → p'.stage b = .used) :
    Stays l ⟨a, update l.pools id (some p')⟩ := fun x ⟨p, hp, s⟩ => by
  by_cases c : x.1 = id
  · exact ⟨p', by simp [c], e p (c ▸ hp) _ s⟩
  · exact ⟨p, by simpa only [update_of_ne c] using hp, s⟩
theorem Stays.staged {l : Ledger Y.G} {id p} (h : l.pools id = some p) {b} {s : Stage Y.G} (n : p.stage b ≠ .used ∨ s = .used) :
    Stays l (l.staged id p b s) := .put _ fun q hq b' e => by
  obtain rfl : p = q := Option.some.inj (h.symm.trans hq)
  by_cases x : b' = b
  · subst x; simpa using n.resolve_left fun c => c e
  · simpa only [update_of_ne x] using e
theorem control_spent (k i run x l) : Leaves (Spent₉ l x) (Glaze.Game.control (Γ := Y.G) k i run x l) := by
  have same (a) : Stays (Y := Y) l ⟨a, l.pools⟩ := fun _ h => h
  rcases x with (_ | _ | _ | _ | _) | (_ | _ | _ | _ | _ | _ | _)
  all_goals simp only [Glaze.Game.control]
  all_goals repeat' first
    | exact ⟨same _, nofun⟩ | exact ⟨Stays.staged ‹_› (.inr rfl), fun _ _ _ e _ => by cases e <;> exact ⟨_, update_self .., update_self ..⟩⟩
    | exact ⟨Stays.staged ‹_› (.inl (by simp [*])), nofun⟩
    | exact ⟨Stays.put _ fun p hp => by simp_all, nofun⟩
    | (with_reducible refine leaves_next _ fun _ => ?_) | split | (show Spent₉ _ _ _; split)
theorem control_unless (k i run id b l) : Unless atOp (provedAt l id b ≠ none) (fun r => ∃ v, r.1 = .response v)
    (Glaze.Game.control (Γ := Y.G) k i run (.inr (.answer id b)) l) := by
  simp only [Glaze.Game.control]
  repeat' split
  any_goals trivial
  refine .after _ (c_members fun _ => c_call le_rfl) fun _ => ?_
  split
  · exact .of_leaves (by simp [provedAt, *]) _ (leaves_next _ fun _ => ⟨_, rfl⟩)
  · trivial

/-! ## One step -/
def answering₉ : Command (types Y.G) ⊕ In Y.G → Bool | .inr (.answer ..) => true | _ => false
theorem step₂_none (hN : Y.ρ.N ≤ 20) (u : Streams.Supply (Γ := Y.G) Y.N) (i run x s t) (n : ∀ id b y, x ≠ .inr (.answer id b y)) :
    (Streams.step₂ u i run x s t).Calls at₂ 0 := by
  refine c_serve (c := 19) (o := fun y => y.elim at₂ fun y => answering₉ y.2.1) (fun y t => ?_) _ 0 t (c_feed _ _ _ _ ?_)
  · rcases y with y | ⟨sent, y, s⟩
    · exact c_map (c_call (by show (at₂ y).toNat ≤ 19 * (at₂ y).toNat; omega))
    · refine c_map (calls_mono (c_serve (c := 1) (o := at₁) (h := fun z p => feed u.secrets (adapt i s.1.2.2.pair sent z p) 0)
        (fun z p => c_feed _ _ _ _ (adapt_calls _ _ _ z p)) _ (19 * (answering₉ y).toNat) _ (c_serve (operate_calls hN u _ i) _ _ _ ?_)) (Nat.one_mul _).le)
      by_cases c : ∃ id b, y = .inr (.answer id b)
      · obtain ⟨id, b, rfl⟩ := c; exact control_calls ..
      · exact calls_mono (control_plain _ _ _ _ _ fun id b e => c ⟨id, b, e⟩) (Nat.zero_le _)
  have pool (id x) : (Prog.via (fun y => call (R := Steps.Ans Y.G) (.inl y)) (roundProg i s id x)).Calls
      (fun y => y.elim at₂ fun y => answering₉ y.2.1) 0 := by
    refine c_via (o := at₂) (h := fun y => call (R := Steps.Ans Y.G) (.inl y)) (fun y => ⟨le_rfl, fun _ => trivial⟩) _ 0 ?_
    unfold roundProg
    cases x <;> simp only [Round.next, ora₂, ask₂, Option.elim] <;> spare_walk
  rcases x with _ | x
  · exact c_map (c_call le_rfl)
  cases x
  case answer => exact (n _ _ _ rfl).elim
  case pool7 => exact c_bind (pool ..) fun _ => c_map (c_call le_rfl)
  all_goals first | exact pool _ _ | exact c_map (c_call le_rfl)
theorem step₂_spent (u : Streams.Supply (Γ := Y.G) Y.N) (i run x) (s : State₂ Y.G) (w) :
    Leaves (fun r => Stays s.1.2.1 r.1.2.1.2.1 ∧ ∀ id b y v, x = .inr (.answer id b y) → r.1.1 = .inner (.response v) → UsedAt r.1.2.1.2.1 (id, b))
      (Streams.step₂ u i run x s w) := by
  have inner (sent y) (s : State₂ Y.G) : Leaves (fun r => Spent₉ s.1.2.1 y (r.1.1, r.1.2.1.2.1)) (inner₅ i u run sent y s w) :=
    leaves_map (leaves_serve _ _ _ (leaves_serve _ _ _ (control_spent ..))) fun _ c => c
  have round (id x) : Leaves (fun r => r.2.1 = s.1) (roundProg i s id x) := by
    unfold roundProg
    cases s.2 id
    · rfl
    · exact leaves_next _ fun _ => leaves_map (leaves_all _) fun r _ => by cases r <;> rfl
  have pool (id x) (e : outer i (.inr x) s = (roundProg i s id x).via fun y => call (R := Steps.Ans Y.G) (.inl y)) :
      Leaves (fun r => Stays s.1.2.1 r.1.2.1.2.1) (Streams.step₂ u i run (.inr x) s w) := by
    rw [step₂_round _ _ _ _ _ id _ e]
    exact leaves_map (leaves_feed _ _ _ (round id x)) fun r e => by simp only [e]; exact fun _ h => h
  rcases x with x | x
  · exact leaves_map (inner _ (.inl x) s) fun _ c => ⟨c.1, nofun⟩
  cases x
  case pool1 id S B => exact leaves_map (inner _ (.inr (.join id S B)) s) fun _ c => ⟨c.1, nofun⟩
  case prove id b k os => exact leaves_map (inner _ (.inr (.prove id b k os)) s) fun _ c => ⟨c.1, nofun⟩
  case pool7 id x =>
    have nd : Common.NoDraw (roundProg i s id (.pool7 id x)) := by
      unfold roundProg
      cases s.2 id
      · trivial
      · exact noDraw_bind (by exact fun _ => trivial) fun _ => noDraw_bind (noDraw_bind (noDraw_members _ _ _ (by exact fun _ _ => trivial))
          fun _ => trivial) fun _ => trivial
    rw [step₂_ready _ _ _ _ _ _ _ nd]
    exact leaves_bind (round id _) fun r e => leaves_map (inner _ (.inr (.ready id)) r.2) fun _ c => ⟨e ▸ c.1, nofun⟩
  case commit id b => exact leaves_map (inner _ (.inr (.commit id b)) s) fun _ c => ⟨c.1, nofun⟩
  case reveal id b x y => exact leaves_map (inner _ (.inr (.reveal id b x y)) s) fun _ c => ⟨c.1, nofun⟩
  case score id b x => exact leaves_map (inner _ (.inr (.score id b x)) s) fun _ c => ⟨c.1, nofun⟩
  case answer id b x =>
    exact leaves_map (inner _ (.inr (.answer id b)) s) fun _ c => ⟨c.1, fun _ _ _ v e r => by cases e; exact c.2 _ _ v rfl (Said₂.inner.inj r)⟩
  all_goals exact leaves_mono _ (pool _ _ rfl) fun _ c => ⟨c, nofun⟩
/-- The input asks for the response of a proved block. -/
def Due (s : Y.S.State) (x : Command (types Y.G) ⊕ Y.S.In) : Prop :=
  ∃ id b y os, x = .inr (.answer id b y, os) ∧ provedAt s.1.1.1.2.1 id b ≠ none
theorem step_due (hN : Y.ρ.N ≤ 20) (i run x seed) (s : Y.S.State) :
    Unless at₅ (Due s x) (fun r => ∃ v, r.1.1.1 = .inner (.response v)) (Y.S.step i run x seed s) ∧
    Leaves (fun r => Stays s.1.1.1.2.1 r.2.1.1.1.2.1 ∧ ∀ id b y os v, x = .inr (.answer id b y, os) → r.1.1.1 = .inner (.response v) →
      UsedAt r.2.1.1.1.2.1 (id, b)) (Y.S.step i run x seed s) := by
  show Unless _ _ _ (if Empty₃ x then _ else _) ∧ Leaves _ (if Empty₃ x then _ else _)
  split
  · exact ⟨trivial, fun _ h => h, nofun⟩
  refine ⟨.after _ ?_ fun u => Unless.map (P := fun r => ∃ v, r.1.1.1 = .inner (.response v))
      (Unless.serve (P := fun r : (Said₂ Y.G × State₂ Y.G) × _ => ∃ v, r.1.1 = .inner (.response v)) (argue_calls u i _) _ _ ?_) fun _ c => c,
    leaves_next _ fun u => leaves_map (leaves_serve _ _ _ (step₂_spent u i run _ s.1.1 s.2)) fun _ c =>
      ⟨c.1, fun id b y os v e r => c.2 id b y v (by rw [e]; rfl) r⟩⟩
  · unfold Streams.supply
    split <;> first | exact c_map (c_call le_rfl) | trivial
  by_cases c : ∃ id b y os, x = .inr (.answer id b y, os)
  · obtain ⟨id, b, y, os, rfl⟩ := c
    exact Unless.then (P := fun r => ∃ v, r.1.1 = .response v) (Unless.map (Unless.serve (c := 1)
      (h := fun z p => feed u.secrets (adapt i s.1.1.1.2.2.pair (received i s.1.1 id b y) z p) 0) (fun z p => c_feed _ _ _ _ (adapt_calls _ _ _ z p)) _ _
      (Unless.serve (operate_calls hN u _ i) _ _ (control_unless ..))) fun _ c => c) (fun g => ⟨id, b, y, os, rfl, g⟩) (fun _ => trivial)
      fun _ ⟨v, e⟩ => ⟨v, congrArg _ e⟩
  · refine .none _ (step₂_none hN u i run _ _ _ fun id b y e => c ?_)
    rcases x with _ | ⟨x, os⟩ <;> cases e
    exact ⟨_, _, _, _, rfl⟩

end Refine.Glaze.Play
