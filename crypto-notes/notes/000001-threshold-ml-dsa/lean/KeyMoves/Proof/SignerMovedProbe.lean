import KeyMoves.Proof.KeyMove
import KeyMoves.Statement.Signer

/-! # The real steps with no read of points and pieces do not show a key, also beside the test on working keys -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
variable {T : Sorts} {D : Design T} {C : Picks T} {e₁ e₂ e₃ : ℝ} {α : Type} {g : ℕ} {k k' : ℕ → T.V} {t : Pos T → Val T} {st : State T} {x : Act T}

/-- A name that fixes a working key. -/
def Working.code (D : Design T) (w : Working T) : T.Name := D.H (.su (D.H (.rid (.setup w.K w.kind w.L) w.su)) [((0, 0), w.kid)])
theorem Working.code_inj (hH : Injective D.H) {w w' : Working T} (e : w.code D = w'.code D) : w = w' := by
  cases w; cases w'
  simp only [code, hH.eq_iff, Word.su.injEq, Word.rid.injEq, Task.setup.injEq, List.cons.injEq, Prod.mk.injEq] at e
  obtain ⟨⟨⟨rfl, rfl, rfl⟩, rfl⟩, ⟨-, rfl⟩, -⟩ := e
  rfl
/-- The tests on a working key, by number: some line holds it, no test, or one line holds it. -/
def Working.Test (w : Working T) (D : Design T) (st : State T) (g : ℕ) : ℕ → Prop
  | 0 => ∃ j, w.Held D st g j
  | 1 => True
  | n + 2 => w.Held D st g (n + 1)
/-- The number of the test that opens a call. -/
def testOf {p : MoulinTables.Profile} : MoulinTables.Call p → ℕ
  | .key | .plus .. => 1
  | .hold j _ | .take j .. | .list j _ | .step j .. | .reclaim j .. | .close j _ | .spend j _ | .restart j => j.val + 2
  | _ => 0
theorem opens_iff {w : Working T} {p} (x : MoulinTables.Call p) : w.Opens D st g x ↔ w.Test D st g (testOf x) := by
  cases x <;> rfl
/-- The working key with this name passes test number `n`. -/
def Probed (D : Design T) (g n : ℕ) (name : T.Name) (st : State T) : Prop := ∃ w : Working T, name = w.code D ∧ w.Test D st g n
theorem held_shift (σ : Shift T) (w : Working T) (j : ℕ) : w.Held D (st.shift σ) g j ↔ w.Held D st g j := by
  simp only [Working.Held, State.shift_place, Local.shift_lookup, Option.isSome_map]; rfl
theorem test_shift (σ : Shift T) (w : Working T) (n : ℕ) : w.Test D (st.shift σ) g n ↔ w.Test D st g n := by
  rcases n with _ | _ | n <;> simp only [Working.Test, held_shift]
/-- The act `point` tests whether a working key is held, and `piece` is refused. -/
def probeStep (D : Design T) (C : Picks T) (g : ℕ) (k : ℕ → T.V) (x : Act T) (st : State T) : Step T := match x with
  | .point n name => if Probed D g n name st then pure ([], st) else failure
  | .piece .. => failure
  | x => step D C k x st
theorem probeStep_other (hx : x.reads = false) : probeStep D C g k x st = step D C k x st := by cases x <;> first | rfl | cases hx
theorem probeStep_reads (hx : x.reads = true) : probeStep D C g k x st = probeStep D C g k' x st ∧ x.bears = false ∧
    (∀ r, Can (probeStep D C g k x st) r → r.2 = st) ∧ ∀ r, Can (step D C k x st) r → r.2 = st := by
  cases x <;> cases hx
  all_goals
    refine ⟨rfl, rfl, ?_, ?_⟩ <;> simp only [probeStep, step] <;>
      repeat' first | exact ends_pure rfl | exact fun _ e => (can_failure _ e).elim | with_reducible refine ends_bind fun _ => ?_ | split
theorem plain_probeStep : Plain (probeStep D C g k x st) := by
  cases hx : x.reads
  · rw [probeStep_other hx]; exact plain_step ..
  · cases x <;> cases hx
    exacts [.ite _ (.pure _) .failure, .failure]
def probe (D : Design T) (C : Picks T) (g : ℕ) (k : ℕ → T.V) := host State.logs (probeStep D C g k)
theorem probe_hosts : Hosts (probe D C g k) := fun _ _ => noDraw_map _ plain_probeStep
theorem probe_other (hx : x.reads = false) : probe D C g k x st = real D C k x st := by simp only [probe, real, host, probeStep_other hx]
theorem stateAfter_probe (xs : List (Act T)) : stateAfter (probe D C g k) {} t xs = after D C k t xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [stateAfter, after, ih, probe, tabVal_host t _ plain_probeStep]
    generalize after D C k t xs = st
    cases hx : x.reads
    · rw [probeStep_other hx]; cases val t (step D C k x st) <;> rfl
    · obtain ⟨-, -, a, b⟩ := probeStep_reads (D := D) (C := C) (g := g) (k := k) (k' := k) (st := st) hx
      rcases e : val t (probeStep D C g k x st) with _ | r <;> rcases e' : val t (step D C k x st) with _ | r' <;> simp only [Option.map, Option.getD, Option.elim]
      exacts [(b _ (.of_val e')).symm, a _ (.of_val e), (a _ (.of_val e)).trans (b _ (.of_val e')).symm]
theorem probeStep_shift {σ : Shift T} {δ} (h : CompatMid D C σ k t δ st x) :
    val (t + δ) (probeStep D C g (k + σ.key) x (st.shift σ)) = (val t (probeStep D C g k x st)).map fun r => (r.1, r.2.shift σ) := by
  cases hx : x.reads
  swap
  · cases x <;> cases hx
    · rename_i n name
      have e : Probed D g n name (st.shift σ) ↔ Probed D g n name st := by simp only [Probed, test_shift]
      simp only [probeStep, e]; split <;> rfl
    · rfl
  rw [probeStep_other hx, probeStep_other hx]
  refine step_shift ?_
  cases x
  case point | piece => cases hx
  case stream p su U use =>
    intro acc s hs
    obtain ⟨r, e⟩ := Option.isSome_iff_exists.1 acc
    simp only [step, val_bind, Option.bind_eq_some_iff, val_guard] at e
    obtain ⟨⟨s', y⟩, a, _, b, -⟩ := e
    obtain ⟨c, d, -⟩ := seed_of a
    cases c.symm.trans hs
    exact h s hs d (by by_contra n; simp [n] at b) _
  all_goals exact h

/-- The keys in the code of the places are `c j` of the keys that were handed in. -/
def probeBy (D : Design T) (C : Picks T) (g : ℕ) (c : ℕ → T.V → T.V) := keyed fun k => probe D C g fun j => c j (k j)
theorem probeBy_hosts (c : ℕ → T.V → T.V) : Hosts (probeBy D C g c) := keyed_hosts fun _ => probe_hosts
theorem probe_enrol (t : Pos T → Val T) (k k₀ : ℕ → T.V) (x : Act T) (s : State T) (r) (e : tabVal t (probe D C g k x s) = some r) :
    (r.2.births, if r.1.isSome then x.handed k₀ else k₀) = enrol D (s.births, k₀) x := by
  cases hx : x.reads
  · rw [probe_other hx] at e; exact real_enrol t _ k₀ x s r e
  · obtain ⟨-, a, b, -⟩ := probeStep_reads (D := D) (C := C) (g := g) (k := k) (k' := k) (st := s) hx
    rw [probe, tabVal_host t _ plain_probeStep] at e
    cases e
    rw [(handed_of (D := D) a).1, (handed_of (k := k) a).2, ite_self]
    rcases e : val t (probeStep D C g k x s) with _ | r
    exacts [rfl, congrArg (·.births, k₀) (b _ (.of_val e))]
theorem probeBy_fixed (c : ℕ → T.V → T.V) (t : Pos T → Val T) {xs ys : List (Act T)} (h : ys <:+ xs) :
    (stateAfter (probeBy D C g c) ({}, 0) t ys).2 = (ledger D ys).2 ∧
    (stateAfter (probeBy D C g c) ({}, 0) t ys).1 = after D C (fun j => c j ((ledger D xs).2 j)) t ys ∧
    replies (probeBy D C g c) ({}, 0) t ys = replies (probe D C g fun j => c j ((ledger D xs).2 j)) {} t ys := by
  rw [← stateAfter_probe (g := g)]
  refine ⟨congrArg Prod.snd (keyed_ledger (fun _ => probe_hosts) State.births t rfl (fun _ => probe_enrol t _) ys),
    keyed_fixed (fun _ => probe_hosts) State.births t rfl (fun _ => probe_enrol t _) (fun k k' x ys s _ e => ?_) h⟩
  cases hx : x.reads
  · rw [probe_other hx, probe_other hx]
    have e' : x.bears = true ∨ Agree s.births (fun j => c j (k j)) fun j => c j (k' j) := e.imp_right fun e j hj => by simp only [e j hj]
    simp only [real, host, step_keys e']
  · simp only [probe, host, (probeStep_reads (k := fun j => c j (k' j)) (k' := fun j => c j (k j)) hx).1]

theorem probe_le (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) {A : Environment T α} (hA : NoDraw A) (v v' : ℕ → T.V → T.V) (W : α → Prop) :
    chance (play (probeBy D C g v) ({}, 0) A) (fun r => W r.1) ≤ chance (play (probeBy D C g v') ({}, 0) A) fun r => W r.1 := by
  have hH := hD.names
  have hosts := probeBy_hosts (D := D) (C := C) (g := g)
  obtain ⟨I, hI⟩ := exists_cover (serve_noDraw (hosts v) hA ({}, 0) [])
  obtain ⟨J, hJ⟩ := exists_cover (serve_noDraw (hosts v') hA ({}, 0) [])
  have hI := hI.mono (subset_union_left (s₂ := J))
  have hJ := hJ.mono (subset_union_right (s₁ := I))
  rw [chance_eager (hosts v) hA _ hI, chance_eager (hosts v') hA _ hJ]
  have sts (v) (t) {xs ys : List (Act T)} (h : ys <:+ xs) : (stateAfter (probeBy D C g v) ({}, 0) t ys).1 ::
      (history (probeBy D C g v) ({}, 0) t ys).map (·.2.1) = states D C (fun j => v j ((ledger D xs).2 j)) t ys := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      simp only [history, states, List.map_cons, ih ((List.suffix_cons _ _).trans h)]
      rw [(probeBy_fixed v t h).2.1]
  refine move_le hI hJ (keyMover hH C fun k => (fun j => v' j (k j)) - fun j => v j (k j))
    (fun z => (signOf (z.2.1.1 :: z.2.2.map (·.2.1)), z.2.1.2)) (fun z => (signOf (z.2.1.1 :: z.2.2.map (·.2.1)), z.2.1.2))
    (fun z => W z.1) (fun z => W z.1) ?_
  rintro t ⟨a, s₁, l⟩ e w
  obtain ⟨e₁, e₂⟩ := noting_state (hosts v) e
  generalize l.map (·.1) = xs at e₁ e₂
  subst e₁ e₂
  have now (v t') := probeBy_fixed (D := D) (C := C) (g := g) v t' (List.suffix_refl xs)
  generalize hk : (ledger D xs).2 = k at now
  obtain ⟨tr, htr⟩ := states_head D C (fun j => v j (k j)) t xs
  simp only [sts v t (List.suffix_refl xs), (now v t).1, hk, htr]
  generalize hσ : (signOf (after D C (fun j => v j (k j)) t xs :: tr)).plan D C ((fun j => v' j (k j)) - fun j => v j (k j)) = σ
  have key : (fun j => v j (k j)) + σ.key = fun j => v' j (k j) := hσ ▸ add_sub_cancel _ _
  have move (zs) (hz : zs <:+ xs) := host_shift (logs := State.logs) (g := (·.shift σ)) (s₀ := {}) (xs := zs) (f := probeStep D C g (fun j => v j (k j)))
    (f' := probeStep D C g ((fun j => v j (k j)) + σ.key)) (fun _ _ => plain_probeStep) (fun _ _ => plain_probeStep) (fun _ => rfl) rfl fun x ys hy => by
      obtain ⟨_, H⟩ := at_states (hy.trans hz) htr
      have := planned (κ := (fun j => v' j (k j)) - fun j => v j (k j)) hD hC H
      rw [Planned, hσ, ← stateAfter_probe (g := g) ys] at this
      exact probeStep_shift this
  rw [key] at move
  refine ⟨_, follow (hosts v) (hosts v') e ((now v' _).2.2.trans ((move xs List.suffix_rfl).2.trans (now v t).2.2.symm)), w, Prod.ext ?_ (now v' _).1⟩
  simp only [sts v' _ (List.suffix_refl xs), hk]
  refine (congrArg signOf ((states_shift (σ := σ) (k := fun j => v j (k j)) (t := t) fun ys hy => ?_).trans (by rw [htr]))).trans (signOf_shift ..)
  rw [← stateAfter_probe (g := g) ys, ← stateAfter_probe (g := g) ys]
  exact (move ys hy).1
/-- The result has one law under both keys. -/
theorem probe_eq (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) (A : Environment T α) (v v' : ℕ → T.V → T.V) :
    (play (probeBy D C g v) ({}, 0) A).map Prod.fst = (play (probeBy D C g v') ({}, 0) A).map Prod.fst := by
  have le (v v') (W : α → Prop) : chance (play (probeBy D C g v) ({}, 0) A) (fun r => W r.1) ≤ chance (play (probeBy D C g v') ({}, 0) A) fun r => W r.1 := by
    obtain ⟨A', hA, -, h⟩ := fix_draws (probeBy D C g v) (probeBy D C g v') ({}, 0) ({}, 0) (fun r => W r.1) (fun r => W r.1) A
    have := probe_le (g := g) hD hC hA v v' W
    linarith
  ext a
  have := (le v v' (· = a)).antisymm (le v' v (· = a))
  rw [chance_eq_mean, chance_eq_mean, ENNReal.toReal_eq_toReal_iff' (mean_ind_ne_top _ _) (mean_ind_ne_top _ _)] at this
  rw [← mean_ind_eq, ← mean_ind_eq, mean_map, mean_map, this]
/-- Key number `g` is `v` in the code of the places, whatever is handed in. -/
def probeAt (D : Design T) (C : Picks T) (g : ℕ) (v : T.V) := keyed fun k => probe D C g (update k g v)
theorem probeAt_eq (v : T.V) : probeAt D C g v = probeBy D C g fun j u => if j = g then v else u := by
  unfold probeAt probeBy; congr; funext k; congr; funext j; exact update_apply ..

end KeyMoves
