import GyreHelped.Links.Witness.Relay.Program
import GyreHelped.Links.Witness.Signs.RoundMoves
/-! # The steps of one process, with the streams, MACs, digests and coins of the table -/
noncomputable section
namespace GyreHelped.Links.Witness
open Classical Finset Function Common Common.Channels GyreHelped.Engine
open GyreHelped.Engine.Witness (zip_fst_snd)
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} {S : ℕ} {C : Choice p L κ S} {σ : Fin S} {r : Run p} {rid : Digest}
  {d : Dealing p} {B : Wires p L κ} {k : ℕ} {α β : Type} {x : Proc p L k}

/-! ## Loops and marks -/

/-- A loop, with an invariant `I` on states and, for each pass, a fact `Q` on its value that later passes keep. -/
theorem exec_loop {Z τ : Type} {V : Z → Type} {h : (x : Z) → τ → V x × τ} {n : ℕ} {f : Fin n → Prog Z V α} (I : ℕ → τ → Prop)
    (Q : Fin n → α → τ → Prop) (hf : ∀ (i : Fin n) s, I i s → I (i + 1) (exec h (f i) s).2 ∧ Q i (exec h (f i) s).1 (exec h (f i) s).2 ∧
      ∀ j < i, ∀ b, Q j b s → Q j b (exec h (f i) s).2) {s : τ} (hs : I 0 s) :
    I n (exec h (each n f) s).2 ∧ ∀ i, Q i ((exec h (each n f) s).1 i) (exec h (each n f) s).2 := by
  suffices ∀ (P : τ → Prop), (∀ (i : Fin n) s, I i s → I (i + 1) (exec h (f i) s).2 ∧ Q i (exec h (f i) s).1 (exec h (f i) s).2 ∧
      (∀ j < i, ∀ b, Q j b s → Q j b (exec h (f i) s).2) ∧ (P s → P (exec h (f i) s).2)) → P s →
      I n (exec h (each n f) s).2 ∧ (∀ i, Q i ((exec h (each n f) s).1 i) (exec h (each n f) s).2) ∧ P (exec h (each n f) s).2 from
    (this (fun _ => True) (fun i s hi => ⟨(hf i s hi).1, (hf i s hi).2.1, (hf i s hi).2.2, id⟩) trivial).imp_right (·.1)
  clear hf
  induction n generalizing I s with
  | zero => exact fun P _ hP => ⟨hs, fun i => i.elim0, hP⟩
  | succ n ih =>
    intro P hf hP
    obtain ⟨h1, h2, -, h4⟩ := hf 0 s hs
    obtain ⟨b1, b2, b3, b4⟩ := ih (f := fun i => f i.succ) (fun m => I (m + 1)) (fun i => Q i.succ) h1 (fun s' => Q 0 (exec h (f 0) s).1 s' ∧ P s')
      (fun i s hi => let ⟨a1, a2, a3, a4⟩ := hf i.succ s hi; ⟨a1, a2, fun j hj => a3 j.succ (Fin.succ_lt_succ_iff.2 hj),
        fun ⟨c1, c2⟩ => ⟨a3 0 (Fin.succ_pos i) _ c1, a4 c2⟩⟩) ⟨h2, h4 hP⟩
    simp only [each_succ, exec_bind, exec_pure]
    exact ⟨b1, Fin.cons b3 b2, b4⟩
section Never
variable {cap : ℕ} {H : Bytes → Out} {E : Rho → Mat} {sl : Key.Slots L} {φ : Mark p L κ} {u : Both p L κ}
theorem Never.split {c : Prg p L κ α} {f : α → Prg p L κ β} (h : Never C cap H E sl φ (c >>= f) u) : Never C cap H E sl φ c u ∧
    Never C cap H E sl φ (f (exec (step C cap H E sl) c u).1) (exec (step C cap H E sl) c u).2 := by
  induction c generalizing u with
  | ret a => exact ⟨trivial, h⟩
  | draw l k ih => exact ih _ h
  | ask mv k ih => exact ⟨⟨h.1, (ih _ h.2).1⟩, (ih _ h.2).2⟩
theorem Runs.after {c : Prg p L κ α} {f : α → Prg p L κ β} {s s' a} (h : Runs C B cap H E sl c s a s')
    (n : Never C cap H E sl φ (c >>= f) (s, B)) : Never C cap H E sl φ (f a) (s', B) := by
  have := n.split.2; unfold Runs at h; rwa [h] at this
theorem never_of_calls {o : Move p L κ → Bool} (ho : ∀ mv y, o mv = false → φ mv y = false) {c : Prg p L κ α} (h : c.Calls o 0) (u) :
    Never C cap H E sl φ c u := by
  induction c generalizing u with
  | ret a => trivial
  | draw l k ih => exact ih _ (h _) u
  | ask mv k ih =>
    have hx : o mv = false := by have := h.1; cases ho : o mv <;> simp_all
    exact ⟨ho mv _ hx, ih _ (by simpa [hx] using h.2 _) _⟩
end Never

/-! ## Streams -/

theorem read_streams (hm : C.Meets σ r) {a} (h : C.Tied σ r B a) {v : Option Digest}
    (hd : v = none ∧ d = .inr () ∨ v = some rid ∧ d.isLeft) (i out) :
    exec (op C) (streams (fun _ => True) r v i a out) B = (streamsOf (C.table σ r rid) r d (v = none) i a out, B) := by
  unfold streams
  split
  · next hk =>
    refine exec_eachOf fun b => ?_
    simp only [true_and, streamsOf]
    split
    · obtain ⟨rfl, rfl⟩ | ⟨rfl, e⟩ := hd
      swap; obtain ⟨d, rfl⟩ := Sum.isLeft_iff.1 e
      all_goals
        simp only [exec_map, run_use hm h]
        refine Prod.ext (funext fun x => ?_) rfl
        cases out <;> simp [stream, Table.streams, Choice.table, hk]
    · rfl
  · next hk =>
    refine Prod.ext (funext fun b => funext fun x => ?_) rfl
    show 0 = streamsOf _ r d (v = none) i a out b x
    rw [streamsOf]
    split
    · cases out <;> simp [Table.streams, hk]
    · rfl
theorem party_holder {a : Role p} {i} (h : holderOf a = some i) : party a = party (.inr i) := by
  cases a with
  | inr j => cases h; rfl
  | inl j =>
    simp only [holderOf] at h
    split at h <;> cases h
    next e => simp [party, keyDealer, e.1]
variable (C σ r rid d B x) in
/-- The process belongs to run `r`, its party is linked, and it reads the dealing `d` under the name `rid`, or key generation's. -/
structure Seated : Prop where
  meets : C.Meets σ r
  run : x.core.run = r
  tied : C.Tied σ r B x.core.party
  deal : x.rid = none ∧ d = .inr () ∨ x.rid = some rid ∧ d.isLeft
theorem Seated.prepare (h : Seated C σ r rid d B x) (dealing) :
    exec (op C) (prepare (fun _ => True) x dealing) B = (Proc.read (C.table σ r rid) d x dealing, B) := by
  obtain ⟨hm, rfl, ht, hd⟩ := h
  unfold Links.prepare Proc.read
  cases dealing
  · simp only [Bool.false_eq_true, if_false, exec_bind, read_streams hm ht hd, exec_pure]
  · simp only [if_true, exec_bind, read_streams hm ht hd, and_true]
    by_cases c : x.rid = none ∧ x.core.dealNamed = []
    · have u₁ (i) (e : holderOf x.core.party = some i) : exec (op C) (use x.core.run x.core.party x.core.party true (.key x.core.run)) B =
          ((C.table σ x.core.run rid).key x.core.run i, B) := (run_use hm ht ..).trans (Prod.ext (by
        show C.value σ _ x.core.party x.core.party _ = C.value σ _ (.inr i) (.inr i) _
        unfold Choice.value; rw [party_holder e]) rfl)
      have u₂ (a) (e : x.core.party = .inl a) : exec (op C) (use x.core.run x.core.party x.core.party true (.blind x.core.run)) B =
          ((C.table σ x.core.run rid).blind x.core.run a, B) := by rw [e] at ht ⊢; exact run_use hm ht ..
      simp only [if_pos c]
      cases e : holderOf x.core.party <;> rcases e' : x.core.party with a | a <;>
        simp only [e, e', Option.isSome, Sum.isLeft, if_true, Bool.false_eq_true, if_false, exec_bind, exec_pure] <;>
        simp only [← e', e] <;> (try rw [u₁ _ e]) <;> (try rw [u₂ _ e']) <;> simp only [e', Role.helper, Option.elim]
    · simp only [if_neg c, exec_pure]

/-! ## Steps -/

variable (C) in
/-- The process after one more input. -/
def Proc.took (node : Digest → Input k → Node p) (x : Proc p L k) (i : Input k) : Proc p L k :=
  { x with core := { x.core with view := x.core.view ++ [i] }, dg := if i matches .coin _ then x.dg else C.digest (node x.dg i) }
variable (C σ r) in
/-- The MACs of helper `j` to the other helpers. -/
def macsOf (j : Fin p.M) (z : Text p) (b : Role p) : Key := if b.isLeft ∧ b ≠ .inl j then C.mac σ r (.inl j) b z else 0

section Steps
variable {n : PId} {j : Fin p.M} {node : Digest → Input k → Node p} {echo : Text p} {sent : Proc p L k → Deal.Count → List (List Fq)}
  {lst : List (List Fq)} (h : Seated C σ r rid d B x) (hj : x.core.party = .inl j) (hh : x.core.halted = false)
theorem told_values (st nm own) : exec (op C) (signal (.values n st nm own)) B = (own, B) := rfl
theorem told_values' (st nm own) : exec (α := List (List Fq)) (op C) (signal (.values n st nm own)) B = (own, B) := rfl
theorem told_moved (st nm) : exec (op C) (signal (.moved n st nm)) B = ((), B) := rfl
theorem told_moved' (st nm) : exec (α := Unit) (op C) (signal (.moved n st nm)) B = ((), B) := rfl
theorem run_macs (h : C.Tied σ r B (.inl j)) (t : Text p) : exec (op C)
    (eachOf fun b : Role p => if b.isLeft ∧ b ≠ .inl j then tag r (.inl j) b t else pure 0) B = (macsOf C σ r j t, B) :=
  exec_eachOf fun _ => by unfold macsOf; split; exacts [run_tag h .., rfl]
include hh
theorem at_show {v f} : exec (op C) (stepProc (fun _ => True) n j node echo sent lst (.show v f : Plan k Fq α) .send x) B =
    ((([v.mapIdx fun i y => y.value - (x.held x.core.view (takesIn x.core.view - 1)).2 (coversUsed x.core.view + i)], 0), x), B) := by
  unfold stepProc; dsimp only; rw [if_neg (by simp [hh])]; rfl
theorem at_shown {v f o} (e : o.length = v.length) : exec (op C)
    (stepProc (fun _ => True) n j node echo sent lst (.show v f : Plan k Fq α) (.shown o) x) B =
    ((([], 0), Proc.took C node x (.shown (o.map lanesOf))), B) := by
  unfold stepProc; dsimp only; rw [if_neg (by simp [hh])]
  simp only [e, Bool.false_eq_true, if_false, if_true, exec_bind, exec_map, told_values, told_values', told_moved, told_moved', run_hash,
    exec_pure]
  rfl
theorem at_list {v f} : exec (op C) (stepProc (fun _ => True) n j node echo sent lst (.list v f : Plan k Fq α) .send x) B =
    ((([v.map (·.1)], 0), x), B) := by
  unfold stepProc; dsimp only; rw [if_neg (by simp [hh])]; rfl
theorem at_lists {v f Ls} (e : Opens j v Ls) : exec (op C)
    (stepProc (fun _ => True) n j node echo sent lst (.list v f : Plan k Fq α) (.lists Ls) x) B =
    ((([], 0), Proc.took C node x (.listed (polysOf p.M v.length Ls))), B) := by
  unfold stepProc; dsimp only; rw [if_neg (by simp [hh])]
  simp only [Bool.false_eq_true, if_false, exec_bind, told_values, told_values', told_moved, told_moved', List.headD_cons, zip_fst_snd, e,
    if_true, exec_map, run_hash, exec_pure]
  rfl
theorem at_toss {t f} : exec (op C) (stepProc (fun _ => True) n j node echo sent lst (.coin t f : Plan k Fq α) .toss x) B =
    ((([], 0), Proc.took C node x (.coin (C.plain (.coin x.dg t)))), B) := by
  unfold stepProc; dsimp only; rw [if_neg (by simp [hh])]; rfl
include h
theorem at_deal {a b f} : exec (op C) (stepProc (fun _ => True) n j node echo sent lst (.deal a b f : Plan k Fq α) .deal x) B =
    (((sent (Proc.read (C.table σ r rid) d x true) ⟨a, b⟩, 0), Proc.took C node { Proc.read (C.table σ r rid) d x true with
      core := { (Proc.read (C.table σ r rid) d x true).core with counts := x.core.counts ++ [⟨a, b⟩] } } .dealt), B) := by
  unfold stepProc; dsimp only; rw [if_neg (by simp [hh])]
  simp only [Bool.false_eq_true, if_false, exec_bind, h.prepare, told_values, told_values', told_moved, told_moved', run_hash, exec_pure]
  rfl
theorem at_take {f} (got) : exec (op C) (stepProc (fun _ => True) n j node echo sent lst (.take f : Plan k Fq α) (.take got) x) B =
    ((([], 0), Proc.took C node { Proc.read (C.table σ r rid) d x false with
      core := { (Proc.read (C.table σ r rid) d x false).core with got := x.core.got ++ [got] } } .taken), B) := by
  unfold stepProc; dsimp only; rw [if_neg (by simp [hh])]
  simp only [Bool.false_eq_true, if_false, exec_bind, exec_map, h.prepare, told_values, told_values', told_moved, told_moved', run_hash,
    exec_pure]
  rfl
include hj
theorem at_echo {f} : exec (op C) (stepProc (fun _ => True) n j node echo sent lst (.echo f : Plan k Fq α) .echo x) B =
    (((lst, macsOf C σ r j echo), { x with made := x.core.view.length :: x.made }), B) := by
  obtain ⟨hm, rfl, ht, -⟩ := h
  unfold stepProc; dsimp only; rw [if_neg (by simp [hh])]
  simp only [Bool.false_eq_true, if_false, exec_bind, told_values, told_values', told_moved, told_moved', run_macs (hj ▸ ht), exec_pure]
theorem at_pass {f τ} (e : x.core.view.length ∈ x.made) (hτ : ∀ b, b ≠ j → τ b = C.mac σ r (.inl b) (.inl j) echo) :
    exec (op C) (stepProc (fun _ => True) n j node echo sent lst (.echo f : Plan k Fq α) (.pass τ) x) B =
    ((([], 0), Proc.took C node x .echoed), B) := by
  obtain ⟨hm, rfl, ht, -⟩ := h
  unfold stepProc; dsimp only; rw [if_neg (by simp [hh])]
  simp only [e, Bool.false_eq_true, if_false, if_true, exec_bind, exec_map,
    run_tested (z := fun _ => echo) hm (hj ▸ ht) fun b hb => hτ b fun e => hb (e ▸ rfl), told_values, told_values', told_moved,
    told_moved', run_hash, exec_pure]
  rfl
theorem at_send {v f} (e : x.rid = none) : exec (op C)
    (stepProc (fun _ => True) n j node echo sent lst (.sealed v f : Plan k Fq α) .send x) B =
    ((([v.map (·.1)], macsOf C σ r j (.sealed r x.dg (v.map (·.1)))), { x with made := x.core.view.length :: x.made }), B) := by
  obtain ⟨hm, rfl, ht, -⟩ := h
  unfold stepProc; dsimp only; rw [if_neg (by simp [hh])]
  simp only [e, Bool.false_eq_true, if_false, if_true, exec_bind, told_values, told_values', told_moved, told_moved',
    run_macs (hj ▸ ht), exec_pure, List.headD_cons]
theorem at_sealed {v f Ls τ} (e₀ : x.rid = none) (e₁ : x.core.view.length ∈ x.made) (e : Opens j v Ls)
    (hτ : ∀ b, b ≠ j → τ b = C.mac σ r (.inl b) (.inl j) (.sealed r x.dg (Ls b))) : exec (op C)
    (stepProc (fun _ => True) n j node echo sent lst (.sealed v f : Plan k Fq α) (.sealed Ls τ) x) B =
    ((([], 0), Proc.took C node x (.sealed (polysOf p.M v.length Ls))), B) := by
  obtain ⟨hm, rfl, ht, -⟩ := h
  unfold stepProc; dsimp only; rw [if_neg (by simp [hh])]
  rw [if_pos ⟨e₀, e₁⟩]
  simp only [Bool.false_eq_true, if_false, exec_bind,
    run_tested (z := fun b => .sealed x.core.run x.dg (Ls b)) hm (hj ▸ ht) fun b hb => hτ b fun e => hb (e ▸ rfl), told_values,
    told_values', told_moved, told_moved', List.headD_cons, zip_fst_snd, e, if_true, exec_map, run_hash, exec_pure]
  rfl
end Steps
end GyreHelped.Links.Witness
