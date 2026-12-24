import Gyre.Party.Witness.HonestKept
import Gyre.Engine.Proof.Maps
/-! # A member of a signing batch stores nothing, logs each attempt that it opens, and logs no more than the batch holds -/
noncomputable section
namespace Gyre.Party.Many.Witness
open Common Classical
open Gyre.Engine (Plan bySums byShows fold folds check together spend afterSet)
open Gyre.Circuit (Circ)
open Gyre.Party.Witness (answer_eq)
variable {α : Type} {n : ℕ}

/-- The program begins at most `n` attempts and stores nothing, and no opening follows at once on shares for the coordinator. -/
def Within : ℕ → Plan Fq → Prop
  | n, .sum _ k => ∀ o, Within n (k o)
  | n, .coin k => ∀ γ, Within n (k γ)
  | n, .echo k | n, .lock k => Within n k
  | n, .tell _ k => Within n k ∧ ∀ v note g, k ≠ .show v note g
  | n, .show _ note k => note.length ≤ n ∧ ∀ o, Within (n - note.length) (k o)
  | n, .ask k => ∀ m, Within n (k m)
  | _, .store .. => False
  | _, .stop => True
theorem within_byShows {k : α → Plan Fq} (h : ∀ a, Within n (k a)) : ∀ c : Circ Fq α, Within n (byShows k c)
  | .ret _ => h _
  | .ask _ c => ⟨Nat.zero_le _, fun o => within_byShows h (c o)⟩
theorem within_together {k : List (Circ Fq α) → List (Engine.Claim Fq) → Plan Fq} {m : ℕ} (h : ∀ l cs, l.length = m → Within n (k l cs)) (g : Bool) :
    ∀ j (l : List (Circ Fq α)) cs, l.length = m → Within n (bySums k (together g j l) cs)
  | 0, _, _, e => h _ _ e
  | j + 1, l, cs, e => by
    rw [together]
    split_ifs
    · exact h _ _ e
    all_goals exact fun _ => within_together h g j _ _ (List.length_mapIdx.trans e)
theorem within_ite {c : Prop} [Decidable c] {a b : Plan Fq} (ha : Within n a) (hb : Within n b) : Within n (if c then a else b) := by
  split <;> assumption
theorem within_folds {τ : ℕ → Fq} {k : Plan Fq} (h : Within n k) (i : ℕ) : ∀ m w X Y Z, Within n (folds τ k i m w X Y Z) := by
  have one {a m w l X Y Z k} (h : ∀ r A B C, Within n (k r A B C)) : Within n (fold a m w l X Y Z k) := fun _ _ => h ..
  have last {v} {c : List Fq → Prop} {d : ∀ o, Decidable (c o)} (r : Engine.Ext Fq) : Within n (if r = 0 then .stop else .echo <| .show v [] fun o =>
      @ite _ (c o) (d o) (.lock k) .stop) := within_ite (a := .stop) trivial ⟨Nat.zero_le _, fun o => @within_ite _ _ (d o) (.lock k) .stop h trivial⟩
  induction i with
  | zero => exact fun _ _ _ _ _ => one fun r _ _ _ => last r
  | succ i ih =>
    rintro (_ | _ | m) w X Y Z
    exacts [one fun r _ _ _ => last r, one fun r _ _ _ => last r, one fun _ => ih _ _]
theorem within_spend (Γ : Engine.Suite) (H pk t) (s1 : Vec 5 Fq) (w j : ℕ) : ∀ m rs n, rs.length ≤ n → Within n (spend Γ H pk t s1 w j m rs) := by
  induction j with
  | zero => intro m rs n _; rw [Engine.spend_zero]; trivial
  | succ j ih =>
    intro m rs n len
    by_cases ne : rs = []
    · rw [ne, Engine.spend_nil]; trivial
    obtain _ | m := m
    · rw [Engine.spend_none _ _ _ _ _ _ _ ne]; exact fun m => ih (some m) rs n len
    have after (a : List (Circ Fq (Option Sig))) (n') (e : (rs.drop (w + 1)).length ≤ n') : Within n' (afterSet (spend Γ H pk t s1 w j none (rs.drop (w + 1)))
        (spend Γ H pk t s1 w j (some m) (rs.drop (w + 1))) a) := by
      unfold afterSet
      split
      · refine ⟨ih _ _ _ e, fun v note g x => ?_⟩
        revert x
        cases j <;> cases rs.drop (w + 1) <;> simp [spend]
      · exact ih _ _ _ e
    rw [Engine.spend_some _ _ _ _ _ _ _ _ ne]
    generalize together (S := Fq) false Γ.joint _ = T
    have : (rs.take (w + 1)).length + (rs.drop (w + 1)).length = rs.length := by rw [← List.length_append, List.take_append_drop]
    cases T with
    | ret a => exact after a n (by omega)
    | ask r c => exact ⟨by rw [List.length_map]; omega, fun o => within_byShows (fun a => after a _ (by rw [List.length_map]; omega)) _⟩
theorem within_program (H : Bytes → Out) (E : Rho → Mat) {x : Task} (kind : x.kind = .sign) (v s1 τ) : Within x.attempts (x.program H E v s1 τ) := by
  unfold Task.program
  rw [kind]
  split
  any_goals first | contradiction | trivial
  unfold Engine.sign
  refine within_together (m := x.fit v) (fun l cs e => ?_) _ _ _ _ (by simp)
  unfold check
  exact within_ite (a := .stop) trivial fun _ => within_folds (within_spend _ _ _ _ _ _ _ _ _ _
    ((List.length_filterMap_le ..).trans (e.le.trans (Nat.min_le_left ..)))) ..

variable {O : Oracles} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {x₀ : Task} {x y : Member} {N : ℕ}
/-- A property that each message keeps is kept by each delivery. -/
theorem step_keeps {I : Member → Prop} (same : ∀ x a b c, I x → I { x with last := a, seen := b, calls := c })
    (keep : ∀ x me kind b rep y, I x → x.handle O H E Ends me kind b = .ok (rep, y) → I y) (h : I x) (me b) : I (x.step O H E Ends me b).2 := by
  have all (me) (n) : ∀ (x : Member) last (b : Bytes), I x → I (Member.frames O H E Ends me n x last b).2 := by
    induction n with
    | zero => exact fun x _ _ h => h
    | succ n ih =>
      intro x last b h
      obtain _ | ⟨a, l⟩ := b
      · exact h
      rw [Member.frames]
      dsimp only
      split_ifs
      any_goals first | exact h | exact ih _ _ _ h
      have h' := same x ((a :: l).length = 8 + number (cut (a :: l) 4 4)) x.seen x.calls h
      split
      · next e => exact ih _ _ _ (same _ _ _ _ (keep _ _ _ _ _ _ h' e))
      · exact h'
  have := all (me.map fun id => { id with fresh := O.hedge x.hedge ((x.calls + 1) % 2 ^ 64) }) b.length { x with calls := (x.calls + 1) % 2 ^ 64 }
    (if b = [] then pure (9 :: word x.seen) else throw .outOfTurn) b (same x _ _ _ h)
  unfold Member.step
  dsimp only
  split <;> first | (next e => rw [e] at this; exact this) | exact this
/-- The attempts in the log. -/
def tally (x : Member) : ℕ := (x.log.map (·.2)).sum
/-- What is left of the program at a node, whose own opening is in the log already. -/
def After (n : ℕ) : Plan Fq → Prop
  | .show _ _ k => ∀ o, Within n (k o)
  | P => Within n P
variable (N x₀) in
structure Counted (x : Member) : Prop where
  task : x.task = x₀
  stored : x.stored = none
  early : (∀ r, x.phase ≠ .running r) → x.log = []
  plan : ∀ r, x.phase = .running r → ∃ n, tally x + n ≤ N ∧ After n r.plan
  noted : ∀ r, x.phase = .running r → r.locked = true → ∀ v note k, r.plan = .show v note k → (r.view, note.length) ∈ x.log
theorem Counted.le (h : Counted x₀ N x) : tally x ≤ N := by
  by_cases e : ∃ r, x.phase = .running r
  · obtain ⟨r, e⟩ := e; obtain ⟨n, a, -⟩ := h.plan r e; omega
  · rw [tally, h.early fun r c => e ⟨r, c⟩]; exact Nat.zero_le _
theorem counted_enter (t : x.task = x₀) (st : x.stored = none) (me req) : ∀ (P : Plan Fq) (r : Run) {n}, tally x + n ≤ N → Within n P →
    Counted x₀ N (x.enter O E Ends me req r P).2
  | .coin k, _, _, a, c => counted_enter t st me req (k _) _ a (c _)
  | .lock k, _, _, a, c => counted_enter t st me req k _ a c
  | .store .., _, _, _, c => c.elim
  | .tell _ k, _, n, a, c => by
    have af : ∃ m ≤ n, After m k := by cases k <;> first | exact ⟨n, le_rfl, c.1⟩ | exact absurd rfl (c.2 _ _ _)
    obtain ⟨m, le, af⟩ := af
    unfold Member.enter; split_ifs
    · exact ⟨t, st, fun e => absurd rfl (e _), by rintro _ ⟨⟩; exact ⟨m, (Nat.add_le_add_left le _).trans a, af⟩, by rintro _ ⟨⟩ _ _ _ _ e; exact absurd e (c.2 _ _ _)⟩
    · exact ⟨t, st, fun e => absurd rfl (e _), by rintro _ ⟨⟩; exact ⟨m, (show 0 + tally x + m ≤ _ by omega), af⟩,
        by rintro _ ⟨⟩ _ _ _ _ e; exact absurd e (c.2 _ _ _)⟩
  | .show v note k, r, n, a, c => by
    refine ⟨t, st, fun e => absurd rfl (e _), ?_, ?_⟩
    · rintro _ ⟨⟩
      refine ⟨n - note.length, ?_, c.2⟩
      have := c.1
      unfold Member.enter tally at *
      dsimp only
      split
      · rw [List.map_cons, List.sum_cons]; dsimp only; omega
      · omega
    · rintro _ ⟨⟩ lk _ _ _ ⟨⟩
      unfold Member.enter
      dsimp only at lk ⊢
      rw [if_pos lk]; exact List.mem_cons_self
  | .sum .., _, n, a, c | .echo _, _, n, a, c | .ask _, _, n, a, c | .stop, _, n, a, c =>
    ⟨t, st, fun e => absurd rfl (e _), by rintro _ ⟨⟩; exact ⟨n, a, c⟩, by rintro _ ⟨⟩ _ _ _ _ ⟨⟩⟩
theorem Counted.run (h : Counted x₀ N x) {me r kind b rep} (p : x.phase = .running r) (e : x.run O E Ends me r kind b = .ok (rep, y)) :
    Counted x₀ N y := by
  obtain ⟨n, a, t⟩ := h.plan r p
  have en : ∀ {z : Member} {req r P}, z.task = x₀ ∧ z.stored = none ∧ tally z + n ≤ N → Within n P →
      (pure (z.enter O E Ends me req r P) : Reply) = .ok (rep, y) → Counted x₀ N y := fun hz tP e => by
    obtain rfl : _ = y := congrArg Prod.snd (Except.ok.inj e)
    exact counted_enter hz.1 hz.2.1 _ _ _ _ hz.2.2 tP
  have nt := h.noted r p
  unfold Member.run at e
  simp only [bind, Except.bind, Option.elim] at e
  repeat' split at e
  all_goals first | (cases e; done) | exact answer_eq e ▸ h | (cases e; exact h) |
    (cases e; exact ⟨h.task, h.stored, fun e => absurd rfl (e _), by rintro _ ⟨⟩; exact ⟨n, a, t⟩, by rintro _ ⟨⟩; exact nt⟩) |
    (refine en (by exact ⟨h.task, h.stored, a⟩) ?_ e; simp only [*] at t; first | exact t | exact t _)
theorem Counted.handle (kind₀ : x₀.kind = .sign) (hN : x₀.attempts ≤ N) (h : Counted x₀ N x) {me kind b rep}
    (e : x.handle O H E Ends me kind b = .ok (rep, y)) : Counted x₀ N y := by
  have bg : ∀ {own got failed D b req}, (∀ r, x.phase ≠ .running r) → (pure (x.begin O H E Ends me own got failed D b req) : Reply) = .ok (rep, y) →
      Counted x₀ N y := fun q e => by
    obtain rfl : _ = y := congrArg Prod.snd (Except.ok.inj e)
    refine counted_enter h.task h.stored _ _ _ _ (n := x₀.attempts) (by rw [tally, h.early q]; simpa using hN) ?_
    rw [h.task]
    have (o : Option (List (List Fq))) (f : List (List Fq) → Plan Fq) (hf : ∀ v, Within x₀.attempts (f v)) : Within x₀.attempts (o.elim .stop f) := by
      cases o; exacts [trivial, hf _]
    exact this _ _ fun _ => within_ite trivial (within_program H E kind₀ ..)
  unfold Member.handle Member.start Member.test Member.answered at e
  simp only [bind, Except.bind] at e
  repeat' split at e
  all_goals first | (cases e; done) | exact answer_eq e ▸ h | exact h.run (by assumption) e | exact bg (fun _ c => by simp_all) e |
    (have a := h.plan _ ‹x.phase = _›; have c := h.noted _ ‹x.phase = _›; cases e
     exact ⟨h.task, h.stored, fun e => absurd rfl (e _), by rintro _ ⟨⟩; exact a, by rintro _ ⟨⟩; exact c⟩) |
    (cases e; exact ⟨h.task, h.stored, fun _ => h.early fun _ c => by simp_all, nofun, nofun⟩)
theorem Counted.step (kind₀ : x₀.kind = .sign) (hN : x₀.attempts ≤ N) (h : Counted x₀ N x) (me b) : Counted x₀ N (x.step O H E Ends me b).2 :=
  step_keeps (fun _ _ _ _ h => ⟨h.task, h.stored, h.early, h.plan, h.noted⟩) (fun _ _ _ _ _ _ h e => h.handle kind₀ hN e) h me b
theorem Counted.approve (h : Counted x₀ N x) (ctx m) : Counted x₀ N (x.approve O ctx m) := ⟨h.task, h.stored, h.early, h.plan, h.noted⟩
theorem counted_join {me i link held fresh z} (h : join O me x₀ i link held fresh = some z) : Counted x₀ N z.1 := by
  simp only [join] at h
  split_ifs at h
  cases h
  exact ⟨rfl, rfl, fun _ => rfl, nofun, nofun⟩
/-- The member runs its program in the batch `B`, and its log holds `a`. -/
def Past (B : Batch) (a : Bytes × ℕ) (x : Member) : Prop := (∃ r, x.phase = .running r) ∧ x.batch = B ∧ a ∈ x.log
variable {B : Batch} {a : Bytes × ℕ}
theorem past_enter (h : x.batch = B ∧ a ∈ x.log) (me req) : ∀ (P : Plan Fq) (r : Run), Past B a (x.enter O E Ends me req r P).2
  | .coin k, _ => past_enter h me req (k _) _
  | .lock k, _ => past_enter h me req k _
  | .tell .., _ => by
    unfold Member.enter; split_ifs
    exacts [⟨⟨_, rfl⟩, h⟩, ⟨⟨_, rfl⟩, h.1, List.mem_cons_of_mem _ h.2⟩]
  | .show .., _ => ⟨⟨_, rfl⟩, h.1, by
      unfold Member.enter
      dsimp only
      split
      exacts [List.mem_cons_of_mem _ h.2, h.2]⟩
  | .sum .., _ | .echo _, _ | .ask _, _ | .stop, _ | .store .., _ => ⟨⟨_, rfl⟩, h⟩
theorem Past.step (h : Past B a x) (me b) : Past B a (x.step O H E Ends me b).2 := by
  refine step_keeps (fun _ _ _ _ h => h) (fun x me kind b rep y h e => ?_) h me b
  have en : ∀ {z : Member} {req r P}, z.batch = B ∧ a ∈ z.log → (pure (z.enter O E Ends me req r P) : Reply) = .ok (rep, y) → Past B a y := fun hz e => by
    obtain rfl : _ = y := congrArg Prod.snd (Except.ok.inj e)
    exact past_enter hz ..
  obtain ⟨r, p⟩ := h.1
  unfold Member.handle at e
  rw [p] at e
  split at e
  any_goals contradiction
  unfold Member.run at e
  simp only [bind, Except.bind, Option.elim] at e
  repeat' split at e
  all_goals first | (cases e; done) | exact answer_eq e ▸ h | (cases e; exact h) | (cases e; exact ⟨⟨_, rfl⟩, h.2⟩) | exact en (by exact h.2) e
end Gyre.Party.Many.Witness
