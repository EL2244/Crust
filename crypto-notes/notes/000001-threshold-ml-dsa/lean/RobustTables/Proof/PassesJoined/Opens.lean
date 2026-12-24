import RobustTables.Proof.PassesJoined.OrdersBase

/-! # Blame with joined accounts and the run on messages: the round after a pass -/
noncomputable section
namespace RobustTables.Passes.Onward
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows Net Dossier ending noted fails toll Adds Gathers Admitted)
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys Keys logged Told Holding)
open RobustTables.Knitting (Fns Under Links Hid Records Seats Note Log mid low more keysIn noting Clash summaryOf Asked lowered tower feignedActs falseOf Tracks Named)
open RobustTables.Blame (Count moveFee counting Safely Calm Sub Ideal Peeps peer peeping trim Placed apart)
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] [J.Reader] {C : Finset p.Party}
namespace Opened
open Ordering
open RobustTables.Blame (coupled_supp coupled_left)
set_option linter.unusedSectionVars false
variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {ε : ℝ} {key : Key} {g : Fns J C} {u : Sim J C} {v : Ideal X} {α : Type} {D : ℤ}
  {Z : J.Cheats C} {b : Keys J.Y} {N : J.Net Z.σ} {N' : X.Net (cheats U w Z (extras g) b).σ} {n : Name} {K : Finset Name} {j : p.Party}

/-! ## Moves that read the stage of one party -/
def Local (j : p.Party) (x : Bytes ⊕ X.Move) : Prop := (∃ y, x = .inr (.hold j y)) ∨ (∃ a, x = .inr (.commit j a)) ∨ ∃ a, x = .inr (.audit j a)
theorem Local.passed {x : Bytes ⊕ X.Move} (h : Local j x) : Passed x := by
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨⟨id, fun _ _ _ => nofun⟩, fun _ _ _ => nofun, fun _ _ _ => nofun⟩
theorem host_frame {x : Bytes ⊕ X.Move} (h : Local j x) (F : X.Front) (σ : p.Party → Name → Firm.Stage) (e : σ j = F.stage j) (W) :
    Firm.host C U.1 Q key x ({ F with stage := σ }, W) = (fun r => (r.1, { F with stage := σ }, r.2.2)) <$> Firm.host C U.1 Q key x (F, W) := by
  have a (y) : Front.Audits { F with stage := σ } j y = F.Audits j y := by simp only [Front.Audits, e]
  have m (y) : Front.MayHold { F with stage := σ } j y = F.MayHold j y := by cases y <;> simp only [Front.MayHold, a, e]
  obtain ⟨W, V⟩ := W
  rcases h with ⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨y, rfl⟩
  · simp only [Firm.host, Firm.move, m]
    split
    · rw [Functor.map_map]; rfl
    · rfl
  · simp only [Firm.host, Firm.move, m]
    split
    · rw [_root_.map_bind]
      refine congrArg _ (funext fun r => ?_)
      split <;> rfl
    · rfl
  · simp only [Firm.host, Firm.move, a]
    split
    · rw [Functor.map_map]; rfl
    · rfl
theorem law_frame {c : X.Player α} {P} (safe : Safely (Local j) P c) (F : X.Front) (σ : p.Party → Name → Firm.Stage) (e : σ j = F.stage j) (m : Count) (W) :
    lawWith (onMove U Q key g) c (m, { F with stage := σ }, W) = (lawWith (onMove U Q key g) c (m, F, W)).map fun r => (r.1, r.2.1, { F with stage := σ }, r.2.2.2) := by
  induction c generalizing m W with
  | ret a => exact (PMF.pure_map (fun r : α × Ideal X => (r.1, r.2.1, { F with stage := σ }, r.2.2.2)) (a, m, F, W)).symm
  | draw l k ih => simp only [lawWith, PMF.map_bind]; exact congrArg l.bind (funext fun x => ih x (safe x) m W)
  | ask x k ih =>
    have own := host_frame (C := C) (U := U) (Q := Q) (key := key) safe.1 F F.stage rfl W
    simp only [lawWith, PMF.map_bind, onMove]
    rw [host_frame safe.1 F σ e, show Firm.host C U.1 Q key x (F, W) = _ from own]
    simp only [fixed_map, PMF.bind_map, PMF.map_comp]
    exact congrArg _ (funext fun r => ih r.1 (safe.2 _) _ _)
theorem front_frame {c : X.Player α} {P} (safe : Safely (Local j) P c) (v : Ideal X) : ∀ r ∈ (lawWith (onMove U Q key g) c v).support, r.2.2.1 = v.2.1 := fun r hr => by
  rw [show lawWith (onMove U Q key g) c v = _ from law_frame safe v.2.1 v.2.1.stage rfl v.1 v.2.2] at hr
  obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  rfl

/-! ## One party -/
/-- The code of an honest party after its pass. -/
def rest (j : p.Party) (n : Name) (K : Finset Name) : X.Player (Option (Round.opens (X := X) n K).Answer) := do
  let c ← ((X.attempts n).filter (· ∉ K)).mapM fun a => do
    play (.hold j (.attempt a)); (fun y : Option (Option (Salt × Sent)) => (a, y.map (·.getD 0))) <$> play (.commit j a)
  let o ← ((X.leaves n j).filter (· ∈ K)).mapM fun a => (a, ·) <$> play (.audit j a)
  pure (do pure (← joined 0 c, ← joined (0, default) o))
theorem rest_local : Safely (Local j) (fun _ => True) (rest (X := X) j n K) :=
  (Safely.mapM fun _ _ => (Safely.call (.inl ⟨_, rfl⟩)).bind fun _ _ => (Safely.call (.inr (.inl ⟨_, rfl⟩))).map fun _ _ => trivial).bind fun _ _ =>
    (Safely.mapM fun _ _ => (Safely.call (.inr (.inr ⟨_, rfl⟩))).map fun _ _ => trivial).bind fun _ _ => trivial
variable (key) in
/-- The parties in `S` have passed in the simulated run alone. -/
structure Ahead (D : ℤ) (N : J.Net Z.σ) (N' : X.Net (cheats U w Z (extras g) b).σ) (n : Name) (K : Finset Name) (S : Finset p.Party) (u : Sim J C) (v : Ideal X) : Prop where
  mid : Mid key D N u N' (v.1, passing n K S v.2)
  ready : ∀ j ∈ S, v.2.1.stage j n = .ready
  chosen : v.2.1.chosen n = some K ∨ v.2.1.chosen n = none ∧ S = X.crew n \ C
theorem note_pass {F : X.Front} (r : F.stage j n = .ready) (sub : K ⊆ (X.attempts n).toFinset) (c : ∀ K' ∈ F.chosen n, K' = K) :
    F.note ∅ (.pass j n K) = { F.move j n .passed with chosen := update F.chosen n (some K) } := if_pos ⟨r, sub, c⟩
theorem pass_step (k : Kit J C U ε) {S} (hj : j ∈ S) (sub : K ⊆ (X.attempts n).toFinset) (h : Ahead key D N N' n K S u v) :
    Pair U w Q key g (Knit.does (.move (.inl (.pass j n K)))) (Firm.play (.pass j n K)) u v fun a u' _ v' =>
      a = some () ∧ Ahead key D N N' n K (S.erase j) u' v' ∧ Grows u u' ∧ v'.2.1.chosen n = some K := by
  have c : ∀ K' ∈ v.2.1.chosen n, K' = K := fun K' e => by
    rcases h.chosen with a | a
    · exact Option.some.inj (e.symm.trans a)
    · cases e.symm.trans a.1
  have law : lawWith (onMove U Q key g) (Firm.play (.pass j n K)) v =
      .pure ((), v.1 + (0, 0, 1), { v.2.1.move j n .passed with chosen := update v.2.1.chosen n (some K) }, v.2.2) := by
    rw [Firm.play, lawWith_call, ← note_pass (h.ready j hj) sub c]; exact PMF.pure_map _ _
  unfold Ordering.Pair
  rw [law, Knit.does, lawWith_call]
  refine (coupled_supp (coupled_left (R := fun _ _ => True) _ fun _ _ _ => trivial)).mono (fun r r' ⟨_, hr, hr'⟩ => ?_) le_rfl le_rfl
  rw [(PMF.mem_support_pure_iff ..).1 hr']
  obtain ⟨a, up⟩ := (k.moves p X J C U w Q ε key g k.fine k.ok u r.2 h.mid.inv).2.2.1 j n K r.1 hr
  obtain ⟨grows, bad | inv⟩ := k.keeps p X J C U w Q ε key g k.fine k.ok (.inr (.move (.inl (.pass j n K)))) u r.1 r.2 trivial h.mid.inv trivial hr
  · exact .inl bad
  have cnt : r.2.count = u.count + (0, 0, 1) := (k.recorded p X J C U w Q ε key g k.fine k.ok (.inr (.move (.inl (.pass j n K)))) u r.1 r.2 hr).1
  have same : passing n K (S.erase j) ({ v.2.1.move j n .passed with chosen := update v.2.1.chosen n (some K) }, v.2.2) = passing n K S v.2 := by
    simp only [passing, Front.move, update_idem, Prod.mk.injEq, and_true]
    congr 1
    funext l m
    by_cases e : l = j <;> by_cases e' : m = n <;> simp [e, e', hj]
  have st : r.2.state = u.state := by simp only [Sim.state, up]
  have fr : r.2.front = u.front := by simp only [Sim.front, up]
  have most : (1 : ℤ) ≤ J.Y.most := by exact_mod_cast k.ok.ledger.room.2.2.1
  obtain ⟨n₀, n₁, n₂, n₃⟩ := h.mid.near
  refine .inr ⟨a, ⟨⟨inv, ⟨by rw [st, same]; exact n₀, ?_, ?_, ?_⟩, ?_, h.mid.fixed, fr ▸ h.mid.front, fr ▸ h.mid.named, h.mid.off,
    fun c hc => begun_later h.mid.inv inv grows (h.mid.begun c hc)⟩, fun l hl => ?_, .inl (update_self ..)⟩, grows, update_self ..⟩
  · rw [cnt]; simpa using n₁
  · rw [cnt]; simp only [Prod.fst_add, Prod.snd_add] at n₂ ⊢; omega
  · rw [cnt]; simp only [Prod.snd_add] at n₃ ⊢; push_cast; nlinarith
  · rw [h.mid.held, st]; simp only [heldOf, Sim.oath, Sim.log, Sim.book, Sim.board, Sim.track, Sim.seats, up]
  · simp only [Front.move, update_of_ne (ne_of_mem_erase hl)]; exact h.ready l (mem_of_mem_erase hl)
theorem rest_step (k : Kit J C U ε) {S} (hj : j ∉ S) (h : Ahead key D N N' n K S u v) (c : v.2.1.chosen n = some K) :
    Pair U w Q key g (passed (rest j n K)) (rest j n K) u v fun a u' a' v' => a = some a' ∧ Ahead key D N N' n K S u' v' ∧ Grows u u' := by
  have one := h.mid.outer (Q := Q) k (rest_local (j := j) (n := n) (K := K) |>.mono (fun _ => Local.passed) fun _ => id)
  have form (W) : passing n K S (v.2.1, W) = ({ v.2.1 with stage := fun l m => if l ∈ S ∧ m = n then .passed else v.2.1.stage l m }, W) := by
    simp only [passing, ← c, update_eq_self]
  unfold Ordering.Pair at one ⊢
  rw [show passing n K S v.2 = _ from form v.2.2, law_frame rest_local _ _ (funext fun m => if_neg fun e => hj e.1), ← PMF.map_id (lawWith (onDeed U w Q key g) (passed (rest j n K)) u)] at one
  refine (coupled_supp one.of_map).mono (fun r r' ⟨e, _, hr'⟩ => e.imp_right fun e => ?_) le_rfl le_rfl
  have fr : r'.2.2.1 = v.2.1 := front_frame rest_local v r' hr'
  refine ⟨e.1, ⟨?_, fr ▸ h.ready, fr ▸ h.chosen⟩, e.2.2⟩
  rw [show r'.2.2 = (v.2.1, r'.2.2.2) from Prod.ext fr rfl, form]
  exact e.2.1
theorem party (k : Kit J C U ε) {S} (hj : j ∈ S) (sub : K ⊆ (X.attempts n).toFinset) (h : Ahead key D N N' n K S u v) :
    Pair U w Q key g (Option.join <$> passed ((Round.opens n K).honest j)) ((Round.opens n K).honest j) u v fun a u' a' v' =>
      a = a' ∧ Ahead key D N N' n K (S.erase j) u' v' ∧ Grows u u' := by
  refine Pair.left ?_
  have e : passed (J := J) (C := C) ((Round.opens n K).honest j) = Knit.does (.move (.inl (.pass j n K))) >>= fun r : Option Unit => r.elim (pure none) fun _ => passed (rest j n K) := rfl
  have e' : (Round.opens (X := X) n K).honest j = Firm.play (.pass j n K) >>= fun _ => rest j n K := rfl
  rw [e, e']
  refine (pass_step k hj sub h).bind k ?_
  rintro _ u₁ _ v₁ ⟨rfl, h₁, l₁, c⟩
  exact (rest_step k (notMem_erase j S) h₁ c).mono fun _ _ _ _ e => ⟨by rw [e.1]; rfl, e.2.1, grows_trans l₁ e.2.2⟩
/-- All parties in turn. -/
theorem parties (k : Kit J C U ε) (sub : K ⊆ (X.attempts n).toFinset) {m : ℕ} (e : Fin m → p.Party) (inj : Injective e) {S} (hS : ∀ i, e i ∈ X.crew n \ C ↔ e i ∈ S)
    (h : Ahead key D N N' n K S u v) :
    Pair U w Q key g (each m fun i => if e i ∈ X.crew n \ C then Option.join <$> passed ((Round.opens n K).honest (e i)) else pure none)
      (each m fun i => if e i ∈ X.crew n \ C then (Round.opens n K).honest (e i) else pure none) u v fun a u' a' v' =>
      a = a' ∧ Grows u u' ∧ ∃ S', (∀ l ∈ S', l ∈ S ∧ ∀ i, l ≠ e i) ∧ Ahead key D N N' n K S' u' v' := by
  induction m generalizing S u v with
  | zero => exact .pure ⟨rfl, grows_refl _, S, fun _ a => ⟨a, fun i => i.elim0⟩, h⟩
  | succ m ih =>
    rw [each_succ, each_succ]
    refine Pair.bind k (R := fun a u' a' v' => a = a' ∧ Ahead key D N N' n K (S.erase (e 0)) u' v' ∧ Grows u u') ?_ ?_
    · split
      next c => exact party k ((hS 0).1 c) sub h
      next c => exact .pure ⟨rfl, by rwa [erase_eq_of_notMem (mt (hS 0).2 c)], grows_refl _⟩
    rintro a u₁ _ v₁ ⟨rfl, h₁, l₁⟩
    refine (ih (fun i => e i.succ) (inj.comp (Fin.succ_injective _)) (fun i => (hS i.succ).trans ?_) h₁).bind k ?_
    · exact ⟨fun c => mem_erase.2 ⟨fun x => Fin.succ_ne_zero i (inj x), c⟩, mem_of_mem_erase⟩
    rintro x u₂ _ v₂ ⟨rfl, l₂, S', a₁, a₂⟩
    exact .pure ⟨rfl, grows_trans l₁ l₂, S', fun l hl => ⟨mem_of_mem_erase (a₁ l hl).1, Fin.cases (ne_of_mem_erase (a₁ l hl).1) (a₁ l hl).2⟩, a₂⟩
theorem Ahead.done (k : Kit J C U ε) (h : Ahead key D N N' n K ∅ u v) : Mid key D N u N' v := by
  have c : v.2.1.chosen n = some K := h.chosen.resolve_right fun a => by
    have a₁ := k.fine.ok.crews n
    have a₂ := card_le_card (sdiff_eq_empty_iff_subset.1 a.2.symm)
    have a₃ := (card_le_card k.fine.sub).trans k.fine.card.le
    have a₄ := k.fine.ok.holders.2.1
    omega
  have := h.mid
  simp only [passing, notMem_empty, false_and, if_false, ← c, update_eq_self] at this
  exact this
end Opened
open Ordering Opened

theorem opens_of (outer : Outer) (inside : Inside) (tells : Tells) (owns : Owns) (keeps : Keeps) (recorded : Recorded) (moves : OnMoves) (small : OnSmall) (turns : OnTurn) : Opens := by
  intro p X J _ _ _ C U w Q ε key g fine ok Z b n K
  have k : Kit J C U ε := ⟨fine, ok, outer, inside, tells, owns, keeps, recorded, moves, small, turns⟩
  refine alike k (fun _ _ h => h.1.own) fun N u N' v h => ?_
  obtain ⟨t, ready, chosen, sub⟩ := h
  have e : Knit.network Z (.inr (.round (X.crew n) (.opens n K))) N = (do
      let a ← each p.N fun j => if j ∈ X.crew n \ C then Option.join <$> passed ((Round.opens n K).honest j) else pure none
      let y ← Knit.tell Z (.word (.round (X.crew n) (.opens n K) a)) N
      pure (fun j => if j ∈ X.crew n ∩ C then y.1 j else a j, y.2)) := by
    simp only [Knit.network, gather, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]; rfl
  rw [e]
  refine (parties k sub id injective_id (fun _ => .rfl) ⟨Mid.of_tied t, ready, .inr ⟨chosen, rfl⟩⟩).bind k ?_
  rintro a u₁ _ v₁ ⟨rfl, l₁, S, none', h₁⟩
  obtain rfl : S = ∅ := eq_empty_of_forall_notMem fun l hl => (none' l hl).2 l rfl
  have m₁ := h₁.done k
  refine (m₁.clerk k (x := .round (X.crew n) (.opens n K) a) (f := fun y => (fun j => if j ∈ X.crew n ∩ C then y.1 j else a j, y.2)) rfl
    (k.fits (.word (.round (X.crew n) (.opens n K) a)) N u₁.state _)).bind k ?_
  rintro ⟨c, M⟩ u₂ ⟨c', M'⟩ v₂ ⟨⟨o, T, rfl⟩, rfl, e₂, e₃, i, nr, l, f, -⟩
  refine .pure ⟨funext fun j => ?_, fun own => Mid.tied t (M' := M') ⟨i, nr, e₂, e₃.trans m₁.fixed, f ▸ m₁.front, f ▸ m₁.named, m₁.off,
    fun c hc => begun_later m₁.inv i l (m₁.begun c hc)⟩ (grows_trans l₁ l) own ?_⟩
  · dsimp only
    by_cases c : j ∈ C
    · rw [if_pos c]
    · rw [if_neg c, if_neg fun x => c (mem_inter.1 x).2]
  · have := (grows_trans l₁ l).count.2.2
    omega

end RobustTables.Passes.Onward
