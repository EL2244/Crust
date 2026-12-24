import Ml87.Glaze.Joined.Proof.Argument.Argues.Ops
-- A copy of `Glaze.Joined.Proof.Argument.Argues.Keeps` at the constants of ML-DSA-87.
/-! # How the invariants pass over a change of one block, one round or the notes -/
noncomputable section
namespace Glaze.Game.Joined.Arguing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Common.Hop Glaze.Game.Argument.Host Matrix
open Finset hiding image
variable {Γ : Setting} {S : Session Γ} {g : Fixed Γ} {k : Public} {i : Party Γ.ρ} {s t : State₂ Γ} {o : Own} {n n' : Noted Γ} {id : Sid}

theorem Rises.refl (n : Noted Γ) : Rises n n := ⟨fun _ _ h => h, subset_rfl, subset_rfl⟩
theorem Grows.refl (n : Noted Γ) : Grows i n n := ⟨.refl n, fun _ _ => ⟨fun _ h => h, fun _ _ _ h => h⟩⟩
theorem Grows.trans {n'' : Noted Γ} (a : Grows i n n') (b : Grows i n' n'') : Grows i n n'' :=
  ⟨⟨fun id K h => b.size id K (a.size id K h), a.committed.trans b.committed, a.accepted.trans b.accepted⟩, fun l h =>
    ⟨fun id x => (a.others l h).1 id ((b.others l h).1 id x), fun κ id m x => (a.others l h).2 κ id m ((b.others l h).2 κ id m x)⟩⟩
theorem Placed.grow {p} (h : Placed i id p o n) (a : Rises n n') : Placed i id p o n' :=
  ⟨h.early, h.length, h.key, a.size _ _ h.size, a.committed h.committed, h.member, h.low,
    fun l => ⟨(h.lines l).1, fun m hm => ⟨a.accepted ((h.lines l).2 m hm).1, ((h.lines l).2 m hm).2⟩⟩⟩
theorem Sound.other {l} (h : Sound l k s o n) (a : Grows i n n') (ne : l ≠ i) : Sound l k s o n' :=
  ⟨h.key, h.short, fun id p e => (h.round id p e).grow a.toRises, h.held, fun id x => h.committed id ((a.others l ne).1 id x),
    fun id b x => h.proved id b ((a.others l ne).2 _ id b x), fun id x => h.tied id ((a.others l ne).2 _ id 0 x)⟩
theorem Sized.move {f} {z z' : S.State} (h : Sized f z n) (keep : ∀ id, ∀ B ∈ f z id, f z' id = some B) : Sized f z' n := fun id K e =>
  let ⟨B, m, e⟩ := h id K e; ⟨B, keep id B m, e⟩
theorem sum_update {ι β : Type} [Fintype ι] [DecidableEq ι] (f : β → ℕ) (r : ι → β) (a : ι) (q : β) :
    ∑ j, f (update r a q j) + f (r a) = ∑ j, f (r j) + f q := by
  rw [← add_sum_erase _ (fun j => f (r j)) (mem_univ a), ← add_sum_erase _ _ (mem_univ a), update_self,
    sum_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)]]
  omega
theorem owed_update (r : Rounds Γ) (q) : owed (update r id q) + due (r id) = owed r + due q := sum_update due r id q
theorem due_le (r : Rounds Γ) : due (r id) ≤ owed r := by
  have : owed (update r id none) + due (r id) = owed r + 0 := owed_update r none
  omega

/-! ## One pool of the ledger -/
/-- The state with the pool `x` in the ledger and the secrets `v`. -/
def holds (s : State₂ Γ) (id : Sid) (x : Held Γ) (v : Vault Γ) : State₂ Γ :=
  ((s.1.1, { s.1.2.1 with pools := update s.1.2.1.pools id (some x) }, v), s.2)
theorem Sound.holds {x : Held Γ} {v} (h : Sound i k s o n) (a : Rises n n') (hv : v.key = s.1.2.2.key)
    (hc : ∀ id', (id', i) ∈ n'.committed → id' = id ∨ (id', i) ∈ n.committed) (hx : ∃ p, s.2 id = some p ∧ Fits x p)
    (hp : ∀ id' b, (.block, id', i, b) ∈ n'.proved → if id' = id then Spent (x.stage b) else (.block, id', i, b) ∈ n.proved)
    (ht : ∀ id', (.key, id', i, 0) ∈ n'.proved → (.key, id', i, 0) ∈ n.proved) : Sound i k (holds s id x v) o n' := by
  refine ⟨h.key, hv ▸ h.short, fun id p e => (h.round id p e).grow a, fun id' y e => ?_, fun id' m => ?_, fun id' b m => ?_, fun id m => h.tied id (ht id m)⟩ <;>
    by_cases e' : id' = id
  · subst e'; obtain rfl : x = y := by simpa [Arguing.holds] using e
    exact hx
  · exact h.held id' y (by simpa [Arguing.holds, update_of_ne e'] using e)
  · subst e'; simp [Arguing.holds]
  · simpa [Arguing.holds, update_of_ne e'] using h.committed id' ((hc id' m).resolve_left e')
  · subst e'; exact ⟨x, update_self .., by simpa using hp id' b m⟩
  · obtain ⟨y, e, sp⟩ := h.proved id' b (by simpa [e'] using hp id' b m); exact ⟨y, (update_of_ne e' ..).trans e, sp⟩
/-- The state with block `b` at the stage `y`. -/
abbrev staged (s : State₂ Γ) (id : Sid) (x : Held Γ) (b : ℕ) (y : Stage Γ) (v : Vault Γ) : State₂ Γ :=
  holds s id { x with stage := update x.stage b y } v
theorem Sound.staged {x : Held Γ} {b y v} (h : Sound i k s o n) (e : s.1.2.1.pools id = some x) (a : Rises n n') (hv : v.key = s.1.2.2.key)
    (hc : n'.committed = n.committed) (hb : x.stage b ≠ .fresh ∨ x.tag ≠ none ∧ b < x.order.blocks)
    (hy : ∀ v kept o, y = .scored v kept o → ∀ m c, kept m = some c → ∀ t, |c.2 t| ≤ 1) (hy' : ∀ ct m c os ℓ, y = .proved ct m c os ℓ → m < x.order.K)
    (hp : ¬ Spent (x.stage b) ∧ n'.proved = n.proved ∨ Spent y ∧ n'.proved ⊆ insert (.block, id, i, b) n.proved) :
    Sound i k (staged s id x b y v) o n' := by
  obtain ⟨p, e₁, f⟩ := h.held id x e
  have old (b') (m : (.block, id, i, b') ∈ n.proved) : Spent (x.stage b') := by
    obtain ⟨x', e', sp⟩ := h.proved id b' m; rwa [Option.some_inj.1 (e.symm.trans e')]
  refine h.holds a hv (fun id m => .inr (hc ▸ m)) ⟨p, e₁, f.set, f.order, f.tag, fun b' => ?_, fun b' => ?_, fun b' => ?_⟩ (fun id' b' m => ?_) fun id' m => ?_
  iterate 3
    by_cases e' : b' = b
    · subst e'; simp only [update_self]; first | exact fun _ => hb.elim (f.begun b') fun h => h | exact hy | exact hy'
    · simp only [update_of_ne e']; first | exact f.begun b' | exact f.scored b' | exact f.proved b'
  · obtain ⟨sp, hp⟩ | ⟨sp, hp⟩ := hp
    · rw [hp] at m; split
      · subst id'; simp only [update_of_ne fun e' : b' = b => sp (e' ▸ old b' m)]; exact old b' m
      · exact m
    · split
      · subst id'
        by_cases e' : b' = b
        · subst e'; simpa using sp
        · simp only [update_of_ne e']; exact old b' ((hp m).resolve_left fun e'' => e' (by simpa using e''))
      · exact (hp m).resolve_left fun e'' => ‹¬ _› (congrArg (·.2.1) e'')
  · obtain ⟨-, hp⟩ | ⟨-, hp⟩ := hp
    · exact hp ▸ m
    · exact (hp m).resolve_left nofun

/-! ## One round -/
theorem Sound.turn {p p' : Round Γ} (h : Sound i k s o n) (e : s.2 id = some p) (a : Rises n n') (hc : n'.committed = n.committed)
    (hp : n'.proved = n.proved ∨ 3 ≤ p'.step ∧ n'.proved = insert (.key, id, i, 0) n.proved) (pl : Placed i id p' o n')
    (set : p'.set = p.set) (order : p'.order = p.order) (up : p.step ≤ p'.step) (five : p.step = 5 → p'.step = 5) :
    Sound i k (s.1, update s.2 id (some p')) o n' := by
  refine ⟨h.key, h.short, fun id' q m => ?_, fun id' x m => ?_, fun id m => h.committed id (hc ▸ m), fun id' b m => h.proved id' b ?_, fun id' m => ?_⟩
  · by_cases e' : id' = id
    · subst e'; obtain rfl : p' = q := by simpa using m
      exact pl
    · exact (h.round id' q (by simpa [update_of_ne e'] using m)).grow a
  · by_cases e' : id' = id
    · subst e'; obtain ⟨q, e₁, f⟩ := h.held id' x m
      obtain rfl := Option.some_inj.1 (e.symm.trans e₁)
      exact ⟨p', update_self .., f.set.trans set.symm, f.order.trans order.symm, fun m => five (f.tag m), f.begun, f.scored, f.proved⟩
    · simpa [update_of_ne e'] using h.held id' x m
  · obtain hp | ⟨-, hp⟩ := hp <;> rw [hp] at m
    exacts [m, m.resolve_left nofun]
  · by_cases e' : id' = id
    · subst e'
      refine ⟨p', update_self .., hp.elim (fun hp => ?_) (·.1)⟩
      obtain ⟨q, e₁, l⟩ := h.tied id' (hp ▸ m)
      obtain rfl := Option.some_inj.1 (e.symm.trans e₁)
      omega
    · refine (by simpa [update_of_ne e'] using h.tied id' ·) ?_
      obtain hp | ⟨-, hp⟩ := hp <;> rw [hp] at m
      exacts [m, m.resolve_left fun e'' => e' (congrArg (·.2.1) e'')]
theorem face_eq {p q : Round Γ} (f : face q = face p) : q.set = p.set ∧ q.order = p.order ∧ q.own = p.own ∧ q.lines = p.lines ∧
    q.seed = p.seed ∧ q.lam = p.lam ∧ q.tie = p.tie ∧ q.ties = p.ties ∧ min q.step 4 = min p.step 4 := by simpa only [face, Prod.mk.injEq] using f
theorem Shadow.of {p : Round Γ} (h : Shadow s t) (e : s.2 id = some p) : ∃ q, t.2 id = some q ∧ face q = face p :=
  Option.map_eq_some_iff.1 ((h.rounds id).trans (by rw [e]; rfl))
theorem Shadow.back {q : Round Γ} (h : Shadow s t) (e : t.2 id = some q) : ∃ p, s.2 id = some p ∧ face p = face q :=
  Option.map_eq_some_iff.1 ((h.rounds id).symm.trans (by rw [e]; rfl))
theorem Shadow.turn {p' : Round Γ} {r : Rounds Γ} (h : Shadow s t) (hr : ∀ id', id' ≠ id → r id' = t.2 id') (e : (r id).map face = some (face p')) :
    Shadow (s.1, update s.2 id (some p')) (t.1, r) := by
  refine ⟨h.key, h.ledger, fun id' => ?_⟩
  by_cases e' : id' = id
  · subst e'; simpa only [update_self, Option.map_some] using e
  · simpa only [update_of_ne e', hr id' e'] using h.rounds id'
theorem number_mod {B : Order Γ} (b : ℕ) {n : ℕ} (h : n < B.K) : B.number b n % B.K = n := by
  rw [Order.number, Nat.mul_add_mod_of_lt h]
theorem number_div {B : Order Γ} (b : ℕ) {n : ℕ} (h : n < B.K) : B.number b n / B.K = b := by
  rw [Order.number, add_comm, Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt h), Nat.div_eq_of_lt h, zero_add]

end Glaze.Game.Joined.Arguing
