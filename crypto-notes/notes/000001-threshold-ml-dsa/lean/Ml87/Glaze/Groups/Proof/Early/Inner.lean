import Ml87.Glaze.Groups.Proof.Early.Board
import Ml87.Glaze.Groups.Proof.Early.Ledger
-- A copy of `Ml87.Glaze.Joined.Proof.Early.Inner` for keys on small groups.
/-! # The steps over the check, with shares and with shares kept back -/
noncomputable section
namespace Glaze.Game.Joined.Delay
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical
open Common.Channels (Twin)

section
variable {Q α β α' β' σ₁ σ₂ : Type} {R : Q → Type}
theorem twin_map {Rel : α → β → Prop} {Rel' : α' → β' → Prop} {p p'} (h : Twin Rel p p') {f : α → α'} {g : β → β'} (k : ∀ a b, Rel a b → Rel' (f a) (g b)) : Twin Rel' (p.map f) (p'.map g) :=
  h.bind fun a b r => .pure (k a b r)
theorem twin_run {P : Q → Prop} {T : α → Prop} {Inv : σ₁ → σ₂ → Prop} {h₁ : (x : Q) → σ₁ → PMF (R x × σ₁)} {h₂ : (x : Q) → σ₂ → PMF (R x × σ₂)}
    (step : ∀ x s t, P x → Inv s t → Twin (fun a b => a.1 = b.1 ∧ Inv a.2 b.2) (h₁ x s) (h₂ x t)) {p : Prog Q R α} (hp : Only P p) (hT : Leaves T p) {s t} (i : Inv s t) :
    Twin (fun a b => a.1 = b.1 ∧ T a.1 ∧ Inv a.2 b.2) (lawWith h₁ p s) (lawWith h₂ p t) := by
  induction p generalizing s t with
  | ret a => exact .pure ⟨rfl, hT, i⟩
  | draw d f ih => exact Twin.bind (Rel := fun a b => a = b ∧ a ∈ d.support) (by simpa only [PMF.map_id] using Twin.maps d (f := id) (g := id) fun c hc => ⟨rfl, hc⟩) fun a b e => e.1 ▸ ih a (hp a e.2) (hT a) i
  | ask x f ih => exact (step x s t hp.1 i).bind fun a b r => by rw [← r.1]; exact ih _ (hp.2 _) (hT _) r.2
end

variable {Γ : Setting} {τ : Testing} {S : Session Γ} {C : Finset (Party Γ.ρ)} {σ : Type} (E : (x : Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) → σ → PMF (Hashes₂ Γ x × σ))
abbrev Memos (Γ : Setting) := Sid × Party Γ.ρ → Memo Γ
/-- The round of a party that gets its shares at the pass. -/
def lower (p : Round Γ) : Round Γ := { p with late := true, coins := if p.step = 5 then p.coins else 0 + p.pads }
def lowered (s : Rounds Γ) : Rounds Γ := fun id => (s id).map lower
theorem lowered_update (s : Rounds Γ) (id p) : lowered (update s id (some p)) = update (lowered s) id (some (lower p)) := by
  funext j; by_cases e : j = id
  · subst e; simp [lowered]
  · simp [lowered, update_of_ne e]
structure Seated (m : Memo Γ) (p : Round Γ) : Prop where
  flag : p.late = false
  took : ∃ u, m.took = some (p.order.quartets, u) ∧ p.coins = u + p.pads
  sealed : m.sealed ↔ 2 ≤ p.step
  lam : m.lam = if 3 ≤ p.step then some p.lam else none
  vouched : m.vouched ↔ 4 ≤ p.step
structure Holds (i : Party Γ.ρ) (mem : Memos Γ) (co : Shares Γ) (has : Sid × Party Γ.ρ → Prop) (l : Ledger Γ) (s : Rounds Γ) : Prop where
  empty : ∀ id, s id = none → mem (id, i) = {} ∧ ¬ has (id, i)
  seat : ∀ id p, s id = some p → Seated (mem (id, i)) p ∧ co (id, i) = p.coins
  new : ∀ id, l.pools id = none → s id = none
  ready : ∀ id, Ready l id → ∃ p ∈ s id, p.step = 5
  staged : Staged l
def Low (C : Finset (Party Γ.ρ)) (mem : Memos Γ) (co : Shares Γ) (has : Sid × Party Γ.ρ → Prop) (x : Ideal S × σ) (x' : Ideal (deferred S) × σ) : Prop :=
  x'.1.1 = (x.1.1, mem) ∧ x'.2 = x.2 ∧ x.1.2 = raise C co x'.1.2 ∧ Owned C has x'.1.2
variable {i : Party Γ.ρ} {mem mem' : Memos Γ} {co : Shares Γ} {has : Sid × Party Γ.ρ → Prop} {l l' : Ledger Γ} {s : Rounds Γ} {x : Ideal S × σ} {x' : Ideal (deferred S) × σ}
/-- A round moves, and the other pools stay. -/
theorem Holds.put (h : Holds i mem co has l s) {id p q} (e : s id = some p) (other : ∀ id' ≠ id, mem' (id', i) = mem (id', i)) (seat : Seated (mem' (id, i)) q) (coins : q.coins = p.coins)
    (five : p.step = 5 → q.step = 5) : Holds i mem' co has l (update s id (some q)) := by
  refine ⟨fun j z => ?_, fun j r z => ?_, fun j z => ?_, fun j z => ?_, h.staged⟩ <;> by_cases c : j = id
  · subst c; simp at z
  · rw [update_of_ne c] at z; rw [other j c]; exact h.empty j z
  · subst c; rw [update_self] at z; cases z; exact ⟨seat, (h.seat _ p e).2.trans coins.symm⟩
  · rw [update_of_ne c] at z; rw [other j c]; exact h.seat j r z
  · subst c; cases e.symm.trans (h.new _ z)
  · rw [update_of_ne c]; exact h.new j z
  · subst c; obtain ⟨r, hr, t⟩ := h.ready _ z; cases e.symm.trans hr; exact ⟨q, update_self .., five t⟩
  · rw [update_of_ne c]; exact h.ready j z
theorem Holds.steady (h : Holds i mem co has l s) (e : Steady l l') : Holds i mem co has l' s :=
  ⟨h.empty, h.seat, fun id z => h.new id (by simpa [z] using (e.1 id).symm), fun id ⟨p, hp, t⟩ => h.ready id (by
    have := e.1 id; rw [hp] at this; obtain ⟨q, hq, z⟩ := Option.map_eq_some_iff.1 this.symm; exact ⟨q, hq, z ▸ t⟩), e.2⟩

/-! ## Calls that are alike on both sides -/
def Easy : (Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) ⊕ Ask₂ Γ → Prop | .inl _ => True | .inr (.inr x) => Blind x | _ => False
theorem twin_easy (y) (x : Ideal S × σ) (x') (hy : Easy y) (h : Low C mem co has x x') :
    Twin (fun a b => a.1 = b.1 ∧ Low C mem co has a.2 b.2) (below (C := C) E τ S i y x) (below (C := C) E τ (deferred S) i y x') := by
  rcases y with y | y | y
  · rw [below, below, h.2.1]; exact .maps _ fun _ _ => ⟨rfl, h.1, rfl, h.2.2⟩
  · exact hy.elim
  · rw [below, below, h.2.2.1]; exact twin_map (twin_blind h.2.2.2 hy) fun a b r => ⟨r.1, h.1, h.2.1, r.2⟩
theorem easy_bind {α β β' : Type} {p : Calls₂ Γ α} (hp : Only Easy p) (h : Low C mem co has x x') {f : α → Calls₂ Γ β} {g : α → Calls₂ Γ β'}
    {Rel : β × Ideal S × σ → β' × Ideal (deferred S) × σ → Prop}
    (k : ∀ a z z', Low C mem co has z z' → Twin Rel (lawWith (below (C := C) E τ S i) (f a) z) (lawWith (below (C := C) E τ (deferred S) i) (g a) z')) :
    Twin Rel (lawWith (below (C := C) E τ S i) (p >>= f) x) (lawWith (below (C := C) E τ (deferred S) i) (p >>= g) x') :=
  Twin.seq (twin_run (T := fun _ => True) (twin_easy E) hp (Witness.leaves_all _ fun _ => trivial) h) fun a b r => by rw [← r.1]; exact k _ _ _ r.2.2
theorem easy_ora (z : Ora₂ Γ) : Only Easy (ora₂ z) := only_call (R := Two (Hashes₂ Γ) Ask₂.Ans) trivial
theorem easy_hash (z : Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) : Only Easy (call (R := Two (Hashes₂ Γ) Ask₂.Ans) (.inl z)) := only_call (R := Two (Hashes₂ Γ) Ask₂.Ans) trivial
theorem easy_post {z : Post Γ} (h : Blind z) : Only Easy (post₂ z) := only_call (R := Two (Hashes₂ Γ) Ask₂.Ans) h
theorem easy_claim (p : Round Γ) (y) : Only Easy (p.claim ora₂ y) := only_bind (easy_ora _) fun _ => only_bind (easy_ora _) fun _ => only_bind (easy_ora _) fun _ => trivial

theorem twin_proving (low : Low C mem co has x x') (r : Node Γ) (c : FullClaim Γ) (radius : ℤ) {mine mine'} (m : mine = none) (m' : mine' = some (co (r.1, r.2.1) (c.n / 4))) : Twin (fun a b => a.1 = b.1 ∧ Low C mem co has a.2 b.2)
    (lawWith (below (C := C) E τ S i) (post₂ (.prove r c radius mine)) x) (lawWith (below (C := C) E τ (deferred S) i) (post₂ (.prove r c radius mine')) x') := by
  rw [post₂, post₂, lawWith_call, lawWith_call, below, below, low.2.2.1]
  exact twin_map (twin_prove (co := co) (c := some i) (r := r) (s := c) (mine := mine) (mine' := mine') low.2.2.2 fun _ => ⟨m, m'⟩) fun a b r => ⟨r.1, low.1, low.2.1, r.2⟩

/-! ## The calls of the check -/
def Inv (C : Finset (Party Γ.ρ)) (i : Party Γ.ρ) (mem : Memos Γ) (co : Shares Γ) (has : Sid × Party Γ.ρ → Prop) (l : Ledger Γ)
    (a : Rounds Γ × Ideal S × σ) (b : Rounds Γ × Ideal (deferred S) × σ) : Prop := b.1 = lowered a.1 ∧ Holds i mem co has l a.1 ∧ Low C mem co has a.2 b.2
theorem twin_adapt (hi : i ∉ C) {pair marked} (y) (a : Rounds Γ × Ideal S × σ) (b) (ok : AskOk (Ready l) y) (h : Inv C i mem co has l a b) :
    Twin (fun r r' => r.1 = r'.1 ∧ Inv C i mem co has l r.2 r'.2) (under (below (C := C) E τ S i) (adapt false i pair marked) y a)
      (under (below (C := C) E τ (deferred S) i) (adapt true i pair marked) y b) := by
  obtain ⟨s, x⟩ := a; obtain ⟨_, x'⟩ := b; obtain ⟨rfl, h, low⟩ := h
  refine twin_map (Rel := fun r r' => r.1.1 = r'.1.1 ∧ Inv C i mem co has l (r.1.2, r.2) (r'.1.2, r'.2)) ?_ fun _ _ r => r
  have still {α : Type} (v : α) {z : Ideal S × σ} {z'} (low : Low C mem co has z z') : Twin (fun r r' => r.1.1 = r'.1.1 ∧ Inv C i mem co has l (r.1.2, r.2) (r'.1.2, r'.2))
      (lawWith (below (C := C) E τ S i) (pure (v, s)) z) (lawWith (below (C := C) E τ (deferred S) i) (pure (v, lowered s)) z') := .pure ⟨rfl, rfl, h, low⟩
  rcases y with (y | y) | y
  · exact easy_bind E (easy_hash _) low fun v _ _ low => still v low
  · exact easy_bind E (easy_hash _) low fun v _ _ low => still v low
  have five {id p} (e : s id = some p) (r : Ready l id) : (lower p).coins = p.coins := by
    obtain ⟨q, hq, t⟩ := h.ready id r; cases e.symm.trans hq; exact if_pos t
  cases y
  case join | enter => exact ok.elim
  case toss | name => exact still _ low
  all_goals
    dsimp only
    unfold adapt
    simp only [Ask.pool, lowered]
    cases e : s _ with
    | none => exact still _ low
    | some p => ?_
  all_goals simp only [Option.map_some]
  case inr.tag.some => exact still _ low
  case inr.spin.some => exact easy_bind E (easy_ora _) low fun _ _ _ low => easy_bind E (only_each fun k => by exact easy_ora _) low fun _ _ _ low => still _ low
  case inr.share.some => rw [five e ok]; exact still _ low
  case inr.link.some => simp only [Round.link, five e ok]; exact still _ low
  case inr.check.some =>
    split
    · exact still _ low
    · exact easy_bind E (easy_claim p _) low fun _ _ _ low => easy_bind E (easy_post (by trivial)) low fun _ _ _ low => still _ low
  case inr.prove.some =>
    rename_i id y r
    obtain ⟨seat, coins⟩ := h.seat id p e
    simp only [Round.claim, LawfulMonad.bind_assoc, pure_bind]
    refine easy_bind E (easy_ora _) low fun _ _ _ low => easy_bind E (easy_ora _) low fun _ _ _ low => easy_bind E (easy_ora _) low fun _ z z' low => ?_
    refine Twin.seq (Rel := fun a b => a.1 = b.1 ∧ Low C mem co has a.2 b.2) ?_ fun a b q => ?_
    · exact twin_proving E low (p.node id i y.n) _ r (if_neg (by rw [seat.flag]; nofun)) ((if_pos rfl).trans (by rw [five e ok, ← coins]; rfl))
    · rw [← q.1]
      exact .pure ⟨rfl, by dsimp only; rw [lowered_update]; rfl, h.put e (fun _ _ => rfl) { seat with } rfl fun t => t, q.2⟩
/-- The results of a step over the check. -/
def Ends (C : Finset (Party Γ.ρ)) (i : Party Γ.ρ) (mem : Memos Γ) (co : Shares Γ) (has : Sid × Party Γ.ρ → Prop)
    (a : (Said Γ × State₂ Γ) × Ideal S × σ) (b : (Said Γ × State₂ Γ) × Ideal (deferred S) × σ) : Prop :=
  b.1 = (a.1.1, a.1.2.1, lowered a.1.2.2) ∧ Holds i mem co has a.1.2.1.2.1 a.1.2.2 ∧ Low C mem co has a.2 b.2
theorem twin_inner (hi : i ∉ C) {run marked y} (nj : ∀ id T B, y ≠ .inr (.join id T B)) (nr : ∀ id, y ≠ .inr (.ready id)) {s : State₂ Γ} (h : Holds i mem co has s.1.2.1 s.2)
    (low : Low C mem co has x x') : Twin (Ends C i mem co has) (lawWith (below (C := C) E τ S i) (inner false i run marked y s) x)
      (lawWith (below (C := C) E τ (deferred S) i) (inner true i run marked y (s.1, lowered s.2)) x') := by
  rw [inner, inner, lawWith_map, lawWith_map, lawWith_serve, lawWith_serve, PMF.map_comp, PMF.map_comp]
  exact twin_map (twin_run (twin_adapt E hi) (step_only h.staged nj) (step_steady h.staged nj nr) (s := (s.2, x)) (t := (lowered s.2, x')) ⟨rfl, h, low⟩)
    fun a b r => ⟨by simp only [comp_apply, ← r.1, r.2.2.1], r.2.2.2.1.steady r.2.1, r.2.2.2.2⟩
theorem twin_ready {run marked id} {s : State₂ Γ} (h : Holds i mem co has s.1.2.1 s.2) (low : Low C mem co has x x') :
    Twin (Ends C i mem co has) (lawWith (below (C := C) E τ S i) (inner false i run marked (.inr (.ready id)) s) x)
      (lawWith (below (C := C) E τ (deferred S) i) (inner true i run marked (.inr (.ready id)) (s.1, lowered s.2)) x') := by
  simp only [inner, control]
  cases e : s.1.2.1.pools id with
  | none => exact .pure ⟨rfl, h, low⟩
  | some p =>
  simp only [op, serve_seq, serve_call, serve_map, serve_pure, operate, ask, _root_.map_bind, map_pure, bind_map_left]
  unfold adapt
  simp only [Ask.pool, lowered]
  cases e' : s.2 id with
  | none => exact .pure ⟨rfl, by rw [if_neg fun c => c.2 rfl]; exact h, low⟩
  | some q =>
  refine .pure ⟨rfl, ?_, low⟩
  show Holds i mem co has (ite _ _ _ : Said Γ × Ledger Γ).2 s.2
  by_cases c : p.tag = none ∧ (if q.step = 5 then some (q.seed, q.lam) else none).map (·.1) ≠ none
  swap; · rw [if_neg c]; exact h
  rw [if_pos c]
  have five : q.step = 5 := by by_contra z; exact c.2 (by rw [if_neg z]; rfl)
  refine ⟨h.empty, h.seat, fun j z => h.new j ?_, fun j z => ?_, fun j r hr => ?_⟩ <;> by_cases w : j = id
  · subst w; simp at z
  · simpa only [update_of_ne w] using z
  · subst w; exact ⟨q, e', five⟩
  · exact h.ready j (by simpa only [Ready, update_of_ne w] using z)
  · subst w; obtain rfl := Option.some_inj.1 ((update_self j _ s.1.2.1.pools).symm.trans hr); exact fun _ _ => c.2
  · exact h.staged j r ((update_of_ne w ..).symm.trans hr)

end Glaze.Game.Joined.Delay
