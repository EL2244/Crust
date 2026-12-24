import KeyMoves.Proof.EngineManyTied

/-! # The systems on ideal steps are the game on many working keys -/
noncomputable section
namespace KeyMoves.OnEngine
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Costs Sim coupled_seq)
open MoulinTables (KeyTest)
variable {T : Sorts} {D : Design T} {C : Picks T} {g : ℕ} {π : Plan D g} {Q : ℕ} {key : KeyOnly.Key} {H : Bytes → Out} (hk : KeyTest key.2)
  {U : Finset (Serving D g × ℕ)} {l : π.LeftLow Q key H} {r : π.RightLow}

theorem pos_run {α : Type} (p : Tab T α) {bl} (h : Tied U l bl r) : Coupled (fun a b => a.1 = b.1 ∧ Tied U a.2 bl b.2) 1 0
    (lawWith (π.lowL Q key H) (p.via π.midPos) l) (lawWith (π.lowR Q key H) (p.via fun z => π.ask (.inr (.inl z))) r) := by
  rw [lawWith_via, lawWith_via]
  refine Sim.run (Rel := fun l r => Tied U l bl r) (fun z l r h => ?_) p h
  rw [Plan.midPos, Plan.ask, lawWith_call, lawWith_call, Plan.lowL, Plan.lowR, keeps_right, keeps_right]
  refine Coupled.map ((coupled_cell π.law' .inl Sum.inl_injective h.pos z).mono (fun a b d => ?_) le_rfl le_rfl)
  exact ⟨d.1, d.2.1, h.below, h.book, h.vault, fun w y => (h.own w y).trans (d.2.2 (.inr ⟨w, y⟩) nofun).symm, h.twin, h.idle, h.total, h.tries, h.used⟩
theorem gather_via {Y Y' ι : Type} {A : Y → Type} {A' : Y' → Type} {V : ι → Type} (d : (i : ι) → V i) (x : (i : ι) → Prog Y A (V i))
    (k : (y : Y) → Prog Y' A' (A y)) (L : List ι) : (gather d x L).via k = gather d (fun i => (x i).via k) L := by
  induction L with
  | nil => rfl
  | cons i L ih => simp only [gather, via_bind, via_map, ih]
/-- The values of the known labels, as code on the table. -/
def reads (π : Plan D g) (z : State T × Named T) (w : Serving D g) (L : List (π.at' w).G.Use) : Tab T (π.at' w).G.Answers :=
  gather (Classical.arbitrary _) (fun u => (fun v : Val T => (π.split w (.engine u) v.2).1) <$> call (π.cell z w (.engine u))) L
theorem known_eq (z w L) : π.known z w L = (reads π z w L).via fun z => π.ask (.inr (.inl z)) := by
  rw [reads, gather_via]
  induction L with
  | nil => rfl
  | cons u L ih => simp only [Plan.known, gather, ih, via_map, via_call, bind_map_left]
theorem open_forms (s : π.Front) (w y) : ∃ a b b' L, (∀ k, b (some k) = b' (some k)) ∧
    π.opening key s.moves.1 w y = (π.sys w (.key a b) >>= fun _ => (reads π s.moves.1 w L).via π.midPos >>= fun k => π.sys w (.fix k.table)) ∧
    π.serve Q w y s = (π.down Q w (.key a b') s >>= fun r => π.known r.2.moves.1 w L >>= fun k => π.down Q w (.fix k.table) r.2 >>= fun r =>
      pure { r.2 with served := insert w r.2.served }) := by
  refine ⟨?a, ?b, ?c, univ.toList, ?e, ?f, ?h⟩
  case h =>
    simp only [Plan.serve]
    with_reducible rfl
  case f =>
    rw [reads, gather_via]
    simp only [via_map, via_call, Plan.opening]
    with_reducible rfl
  case e => exact fun _ => rfl
include hk
theorem opening_step {s : π.Front} (h : Tied U l s.below r) (w y) :
    Coupled (fun a b => b.1.moves = s.moves ∧ b.1.served = insert w s.served ∧ Tied U a.2 b.1.below b.2) 1 0
      (lawWith (π.lowL Q key H) (π.opening key s.moves.1 w y) l) (lawWith (π.lowR Q key H) (π.serve Q w y s) r) := by
  obtain ⟨a, b, b', L, e, e₁, e₂⟩ := open_forms (Q := Q) (key := key) s w y
  have swap : lawWith (π.lowL Q key H) (π.sys w (.key a b)) l = lawWith (π.lowL Q key H) (π.sys w (.key a b')) l := by
    rw [Plan.sys, Plan.sys, lawWith_call, lawWith_call, Plan.lowL_sys, Plan.lowL_sys,
      (π.at' w).down_key Q H hk a b b' e _ _ (by rw [Team.Twin, h.below, h.book]; exact h.twin w)]
  rw [e₁, e₂, lawWith_seq, lawWith_seq, swap]
  refine coupled_seq (sys_step hk h w (.key a b') nofun) ?_
  rintro ⟨_, l₁⟩ ⟨⟨_, s₁⟩, r₁⟩ ⟨-, e₁, e₂, h₁⟩
  dsimp only at e₁ e₂ h₁ ⊢
  rw [e₁, known_eq, lawWith_seq, lawWith_seq]
  refine coupled_seq (pos_run (reads π s.moves.1 w L) h₁) ?_
  rintro ⟨k, l₂⟩ ⟨_, r₂⟩ ⟨rfl, h₂⟩
  have := coupled_seq (f := PMF.pure) (g := fun b => lawWith (π.lowR Q key H) (pure { b.1.2 with served := insert w b.1.2.served } : π.Up π.Front) b.2)
    (Rel₂ := fun a b => b.1.moves = s.moves ∧ b.1.served = insert w s.served ∧ Tied U a.2 b.1.below b.2) (sys_step hk h₂ w (.fix k.table) nofun)
    fun a b e => Coupled.pure ⟨e.2.1.trans e₁, by rw [e.2.2.1, e₂], e.2.2.2⟩
  rw [PMF.bind_pure] at this
  rw [lawWith_seq]
  exact this
/-- The attempts in use after a call behind the gates. -/
def after (U : Finset (Serving D g × ℕ)) : (c : π.Call) → Plan.Call.Reply π c → Finset (Serving D g × ℕ)
  | .inr ⟨⟨w, y⟩, _⟩, a => usedAfter U w y a
  | _, _ => U
theorem front_step (c : π.Call) {s : π.Front} (h : Tied U l s.below r) (cap : ∀ w j a y, c = .inr ⟨⟨w, .commit j a⟩, y⟩ → (w, a) ∈ U ∨ #U < Q) :
    Coupled (fun a b => a.1.1 = b.1.1 ∧ a.1.2 = (b.1.2.moves, b.1.2.served) ∧ Tied (after U c a.1.1) a.2 b.1.2.below b.2) 1 0
      (lawWith (π.lowL Q key H) (π.frontAt C key H c (s.moves, s.served)) l) (lawWith (π.lowR Q key H) (π.front C Q c s) r) := by
  rcases c with (z | x) | ⟨⟨w, x⟩, y⟩
  · rw [Plan.frontAt, Plan.front, Plan.ask, lawWith_map, lawWith_call, Plan.lowR, keeps_left, crews_hash, PMF.pure_map, PMF.pure_map]
    exact Coupled.pure ⟨rfl, rfl, h⟩
  · simp only [Plan.frontAt, Plan.front, lawWith_seq]
    refine coupled_seq (pos_run _ h) ?_
    rintro ⟨o, l₁⟩ ⟨_, r₁⟩ ⟨rfl, h₁⟩
    dsimp only
    split
    · rename_i c
      rw [lawWith_map, bind_pure_comp, lawWith_map]
      refine Coupled.map ((sys_step hk (s := { s with moves := o.2 }) h₁ c.choose.1 (.read c.choose.2.1) nofun).mono (fun a b e => ?_) le_rfl le_rfl)
      exact ⟨by rw [e.1]; rfl, by rw [e.2.1, e.2.2.1], e.2.2.2⟩
    · exact Coupled.pure ⟨rfl, rfl, h₁⟩
  · have last {l r} {s' : π.Front} (h : Tied U l s'.below r) (e₁ : s'.moves = s.moves) (e₂ : s'.served = Plan.Call.next π s.served (.inr ⟨⟨w, x⟩, y⟩)) :
        Coupled (fun a b => a.1.1 = b.1.1 ∧ a.1.2 = (b.1.2.moves, b.1.2.served) ∧ Tied (usedAfter U w x a.1.1) a.2 b.1.2.below b.2) 1 0
          (lawWith (π.lowL Q key H) ((·, s.moves, Plan.Call.next π s.served (.inr ⟨⟨w, x⟩, y⟩)) <$> π.sys w x) l) (lawWith (π.lowR Q key H) (π.down Q w x s') r) := by
      rw [lawWith_map, ← PMF.map_id (lawWith _ (π.down Q w x s') r)]
      exact Coupled.map ((sys_step hk h w x fun j a e => cap w j a y (by rw [e])).mono
        (fun a b e => ⟨e.1, by rw [id, e.2.1, e.2.2.1, e₁, e₂], e.2.2.2⟩) le_rfl le_rfl)
    simp only [Plan.frontAt, Plan.front]
    split
    · exact last h rfl (by cases y; exacts [rfl, (Set.insert_eq_of_mem ‹_›).symm])
    cases y with
    | none => exact last h rfl rfl
    | some y =>
      simp only [Option.elim, lawWith_seq]
      exact coupled_seq (opening_step hk h w y) fun a b e => last e.2.2 e.1 e.2.1
/-- The states below the gates. -/
def Below (U : Finset (Serving D g × ℕ)) (a : (Plan.Moves T × Set (Serving D g)) × π.LeftLow Q key H) (b : π.Front × π.RightLow) : Prop :=
  a.1 = (b.1.moves, b.1.served) ∧ Tied U a.2 b.1.below b.2
def committing : π.Call → ℕ | .inr ⟨⟨_, .commit ..⟩, _⟩ => 1 | _ => 0
theorem calm_step (c : π.Call) (a b) (e : committing c = 0) (h : Below (Q := Q) (key := key) (H := H) U a b) :
    Coupled (fun x y => x.1 = y.1 ∧ Below U x.2 y.2) 1 0 (under (π.lowL Q key H) (π.frontAt C key H) c a) (under (π.lowR Q key H) (π.front C Q) c b) := by
  obtain ⟨_, l⟩ := a
  obtain ⟨f, r⟩ := b
  obtain ⟨rfl, h⟩ : _ = (f.moves, f.served) ∧ Tied U l f.below r := h
  refine Coupled.map ((front_step hk c h (by rintro w j a y rfl; cases e)).mono (fun x y d => ⟨d.1, d.2.1, ?_⟩) le_rfl le_rfl)
  have := d.2.2
  rcases c with _ | ⟨⟨w, m⟩, o⟩
  · exact this
  · cases m
    case commit => cases e
    all_goals exact this
theorem gates_step (x) (s : π.Gates) {a b} (h : Below (Q := Q) (key := key) (H := H) s.used a b) :
    Coupled (fun u v => u.1 = v.1 ∧ Below u.1.2.used u.2 v.2) 1 0 (lawWith (under (π.lowL Q key H) (π.frontAt C key H)) (π.gates Q 0 key.pub x s) a)
      (lawWith (under (π.lowR Q key H) (π.front C Q)) (π.gates Q 0 key.pub x s) b) := by
  have load : ∀ y, Act.loads y → committing (π := π) (.inl (.inr y)) = 0 := fun _ _ => rfl
  by_cases hx : ∀ w j a, x ≠ .inr ⟨w, .commit j a⟩
  · have same : Leaves (·.2.used = s.used) (π.gates Q 0 key.pub x s) := by
      rcases x with (z | y) | ⟨w, y⟩
      · exact Spend.leaves_map _ fun _ => rfl
      · cases y <;> first | exact Spend.leaves_map _ fun _ => rfl | exact leaves_ite rfl (Spend.leaves_map _ fun _ => rfl)
      · by_cases hy : Team.Kept y
        · cases y <;> first | exact hy.elim | rfl
        rw [gates_job Q _ _ w hy]
        split
        · exact Spend.leaves_map _ fun _ => rfl
        · exact leaves_ite (Spend.leaves_map _ fun _ => rfl) rfl
        · refine leaves_ite (Spend.leaves_seq _ fun o => leaves_elim rfl fun _ => Spend.leaves_map _ fun _ => ?_) rfl
          cases y <;> first | rfl | exact (hx _ _ _ rfl).elim
    refine (coupled_and (coupled_zero (calm_step hk) (Spend.costs (spent_gates Q load _ _ x s (fun _ _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ _ => rfl) ?_)) h)
      (lawWith_leaves same a)).mono (fun u v e => ⟨e.1.1, e.2 ▸ e.1.2⟩) le_rfl le_rfl
    rintro w y l rfl - -
    cases y <;> first | exact le_rfl | exact (hx _ _ _ rfl).elim
  obtain ⟨w, j, n, rfl⟩ : ∃ w j n, x = .inr ⟨w, .commit j n⟩ := by simpa using hx
  rw [gates_job Q _ _ w (y := .commit j n) id]
  simp only [Team.gate]
  split
  swap
  · exact Coupled.pure ⟨rfl, h⟩
  rename_i cap
  rw [lawWith_seq, lawWith_seq]
  refine coupled_seq (coupled_zero (calm_step hk) (Spend.costs (spent_load load s w j)) h) ?_
  rintro ⟨o, _, l⟩ ⟨_, f, r⟩ ⟨rfl, h⟩
  obtain ⟨rfl, h⟩ : _ = (f.moves, f.served) ∧ Tied s.used l f.below r := h
  cases o with
  | none => exact Coupled.pure ⟨rfl, rfl, h⟩
  | some y =>
    simp only [Option.elim, order, lawWith_map, lawWith_call, under, PMF.map_comp]
    refine Coupled.map ((front_step hk _ h ?_).mono (fun u v e => ⟨by simp only [comp_apply, e.1], e.2⟩) le_rfl le_rfl)
    rintro w' j' n' y' ⟨⟩
    exact cap.2 _ _ rfl
omit hk

theorem toMany : ToMany := fun T D C g π Q A H => by
  rw [many_eq]
  refine mean_mono _ fun key _ => ?_
  split
  swap
  · exact zero_le
  rename_i hk
  let B : Books π.crew := (update (fun _ => {}) none { key := some key.pub, keyed := True }, 0)
  have e : π.reduction C Q A = aside π.law' (π.ask (.inl (.inr ⟨none, .key⟩)) >>= fun pub : Option Public =>
      (·.1.1) <$> ((A (pub.getD (KeyOnly.Key.pub (Classical.arbitrary _)))).serve (π.gates Q 0 (pub.getD (KeyOnly.Key.pub (Classical.arbitrary _)))) {}).serve (π.front C Q) {}) := by
    unfold Plan.reduction; congr 1
  have first : π.lowR Q key H (.inl (.inr ⟨none, .key⟩)) (fun _ => none, (fun _ => {}, 0), fun _ => {}) = .pure (some key.pub, fun _ => none, B, fun _ => {}) := by
    simp only [Plan.lowR, keeps_left, crews_book, bookAt, MoulinTables.Book.step, if_false, serve_map, MoulinTables.vault, serve_call, MoulinTables.keeper,
      MoulinTables.Vault.answer, if_pos hk, fixed_map, fixed_sample]
    erw [PMF.pure_map, PMF.pure_map, PMF.pure_map, PMF.pure_map]
    simp only [update_eq_self]; congr!
  rw [e, aside, mean_lawWith_map, mean_lawWith_serve, ← Plan.lowR, Plan.ask, mean_lawWith_call_seq, first, mean_pure, mean_lawWith_map, mean_lawWith_serve,
    mean_lawWith_serve, many, Plan.outer, aside, mean_lawWith_map, mean_lawWith_serve, ← Plan.lowL, Plan.fronted, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_serve]
  have S : Sim (fun u v => u.1 = v.1 ∧ Below (Q := Q) (key := key) (H := H) u.1.used u.2 v.2)
      (under (under (π.lowL Q key H) (π.frontAt C key H)) (π.gates Q 0 key.pub)) (under (under (π.lowR Q key H) (π.front C Q)) (π.gates Q 0 key.pub)) := by
    rintro x ⟨s, a⟩ ⟨_, b⟩ ⟨rfl, h⟩
    exact Coupled.map ((gates_step hk x s h).mono (fun u v e => ⟨by rw [e.1], by rw [e.1], e.2⟩) le_rfl le_rfl)
  have ne (w : Serving D g) : B.1 (some w) = {} := by simp only [B, update_of_ne (Option.some_ne_none w)]
  have := S.run (A key.pub) (s := ({}, ((({}, {}), 0), ∅), fun _ => none, fun _ => none)) (t := ({}, {}, fun _ => none, B, fun _ => {}))
    ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, fun w => (ne w).symm, fun _ => rfl, fun _ _ => rfl, fun w => by rw [ne]; exact ⟨rfl, fun e => e.2⟩,
      by simp [B], le_rfl, fun w => by rw [ne], nofun⟩
  refine (this _ _ (fun _ => ind_le_one _) ?_).trans_eq ((add_zero _).trans (one_mul _))
  rintro ⟨a, s, f, l⟩ ⟨_, _, f', r⟩ ⟨rfl, rfl, -, h⟩
  refine ind_mono fun w => ⟨w.1, ⟨none, h.idle.1⟩, ?_⟩
  rintro (_ | v)
  · rw [h.idle.2]; nofun
  · have := w.2 v
    rw [← h.book v, Plan.got]
    dsimp only at this ⊢
    revert this
    cases l.2 v <;> exact id

end KeyMoves.OnEngine
