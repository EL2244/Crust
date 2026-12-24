import Glaze.Game.Proof.Lifted.Prepare
import Glaze.Game.Proof.Untested.Relay
import Glaze.Game.Proof.Untested.ForgeCalls
import Glaze.Game.Proof.Untested.ForgeKey
import Glaze.Game.Witness.ForgedWhole
/-! # The controls over the argument: the network in the game is a run with no log and no caps -/
noncomputable section
namespace Glaze.Game.Untested.Proof.Lift
open Common hiding Vec
open Common.KeyOnly hiding fixed_bind fixed_map
open Common.Threshold Common.Threshold.Witness Common.Subgaussian Function Classical JointTest Glaze.Game.Run OnePool
open Finset hiding image pi
open scoped ENNReal
variable {Γ : Setting} {α β : Type} {κ : Duties} {P : Probe Γ} {G : Table₄ Γ} {k : Public} {d : Deal Γ.ρ} {K : Party Γ.ρ → Party Γ.ρ → B32} {id : B32} {Qa Qs Qr : ℕ}

/-! ## The moves on one pool -/
def pool₂ : In₂ Γ → B32
  | .pool1 id .. | .pool2 id _ | .pool3 id _ | .pool4 id _ | .pool5 id _ | .pool6 id _ | .pool7 id _ | .commit id _ | .reveal id .. | .score id ..
  | .prove id .. | .answer id .. => id
def OneBlock₂ : In₂ Γ → Prop | .pool1 _ _ B => B = 1 | .answer _ b _ => b = 0 | _ => True
variable (P id) in
def Names₃ : Move (κ.scheme₃ Γ) → Prop
  | .oracle _ => True
  | .step i run x => i = P.i ∧ run = 0 ∧ ∃ y os, x = .inr (y, os) ∧ pool₂ y = id ∧ OneBlock₂ y
  | .corrupt _ => False
  | .ideal c x => c = none ∧ ∃ S B l e, x.1 = .make id S B l e
/-- The first steps of pools. -/
def opens : Move (κ.scheme₃ Γ) → Bool | .step _ _ (.inr (.pool1 .., _)) => true | _ => false

/-! ## A move on one pool leaves the other pools and the key -/
theorem leaves_both {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {T : α → Prop} {I : σ → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (keep : ∀ x s, I s → Leaves (fun r => I r.2) (h x s)) {p : Prog Q R α} (hp : Leaves T p) {s} (hs : I s) : Leaves (fun r => T r.1 ∧ I r.2) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact ⟨hp, hs⟩
  | draw l f ih => exact fun b => ih b (hp b) hs
  | ask x f ih => exact leaves_bind _ _ (leaves_mono _ (keep x s hs) fun r hr => ih r.1 (hp _) hr)
def Framed (id : B32) (s s' : State Γ) : Prop :=
  s'.1 = s.1 ∧ s'.2.1.approved = s.2.1.approved ∧ s'.2.2.key = s.2.2.key ∧ s'.2.2.pair = s.2.2.pair ∧ s'.2.1.pools id = s.2.1.pools id
theorem inner_framed (i run sent) (x : In Γ) (ne : id ≠ Relay.inPool x) (s : State₂ Γ) : Leaves (Framed id s.1 ·.2.1) (κ.inner i run sent (.inr x) s) :=
  leaves_map _ _ (Witness.leaves_served (P := fun r : (Said Γ × List (Note (types Γ))) × State Γ => Framed id s.1 r.2) (leaves_map _ _ (leaves_mono _
    (leaves_both (I := fun v => v.key = s.1.2.2.key ∧ v.pair = s.1.2.2.pair) (fun o v e => leaves_mono _ (Relay.dutiesOp_leaves s.1.1 i o v)
      fun _ h => ⟨h.1.trans e.1, h.2.trans e.2⟩) (Relay.duties_leaves _ i run x _ ne) ⟨rfl, rfl⟩) fun _ h => ⟨rfl, h.1.1, h.2.1, h.2.2, h.1.2⟩)) _ _)
theorem step_framed (i run) (x : In₂ Γ) (ne : id ≠ pool₂ x) (s : State₂ Γ) : Leaves (Framed id s.1 ·.2.1) (κ.step₂ i run (.inr x) s) := by
  have pool (id' : B32) (x : In₂ Γ) : Leaves (·.2.1 = s.1) ((s.2 id').elim (pure (Said₂.inner .refused, s)) fun p => do
      let tr ← take 64 <$> call (R := Two (Hashes₂ Γ) Ask₂.Ans) (.inl (.inl s.1.1.pk.encode))
      (·.elim (Said₂.inner .refused, s) fun r => (r.1, s.1, update s.2 id' (some r.2))) <$> p.next tr s.1.2.2.pair i x) := by
    cases s.2 id'
    · rfl
    · exact fun _ => leaves_map _ _ (leaves_all _ fun r => by cases r <;> rfl)
  cases x <;> simp only [Duties.step₂, outer, via_map, via_call, via_bind]
  case pool7 =>
    exact leaves_bind _ _ (leaves_mono _ (Witness.leaves_via (Witness.leaves_via (pool ..) _) _) fun r e => leaves_map _ _ (e ▸ inner_framed _ _ _ _ ne _))
  all_goals first
    | exact leaves_map _ _ (inner_framed _ _ _ _ ne _)
    | exact Witness.leaves_via (Witness.leaves_via (leaves_mono _ (pool ..) fun _ e => e ▸ ⟨rfl, rfl, rfl, rfl, rfl⟩) _) _
theorem desk_free (bad i y) (z : Ideal Γ) (h : z.coins id = none) : ∀ r ∈ (desk₃ G bad i y z).support, r.2.coins id = none := by
  intro r hr
  rcases y with y | ⟨y, hy⟩
  · rw [desk_ora] at hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact h
  replace hr : r ∈ (ideal₂ bad (some i) y z).support := PMF.bind_pure (ideal₂ bad (some i) y z) ▸ hr
  cases y <;> try cases hy
  · simp only [ideal₂, reduceCtorEq, false_and, if_false] at hr
    cases (PMF.mem_support_pure_iff ..).1 hr; exact h
  · rename_i id' S B
    cases c : z.coins id' with
    | none => simp only [ideal₂, c] at hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact h
    | some p =>
      simp only [ideal₂, c] at hr
      split_ifs at hr
      · obtain ⟨u, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
        cases (PMF.mem_support_pure_iff ..).1 hr
        exact (update_of_ne (fun e => by rw [e, c] at h; cases h) ..).trans h
      · cases (PMF.mem_support_pure_iff ..).1 hr; exact h
variable (P k d K) in
/-- The message is approved, and the names of the list are new. -/
def Ready₃ (l : List B32) (w : Site₃ Γ) : Prop :=
  Approved (job P 0) k d K P.i w.1.1.1 ∧ ∀ id ∈ l, w.1.1.1.2.1.pools id = none ∧ w.2.coins id = none
theorem solo_ready₃ {l : List B32} (new : id ∉ l) (x) (w) (h : Names₃ P id x) (hw : Ready₃ P k d K l w) :
    ∀ r ∈ (solo₃ κ P G x w).support, Ready₃ P k d K l r.2 := by
  intro r hr
  have ne {id'} (m : id' ∈ l) : id' ≠ id := fun e => new (e ▸ m)
  cases x with
  | oracle y => cases (PMF.mem_support_pure_iff ..).1 hr; exact hw
  | corrupt j => exact h.elim
  | ideal c x =>
    obtain ⟨x, hx⟩ := x
    obtain ⟨rfl, S, B, last, e, rfl⟩ := h
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    cases (PMF.mem_support_pure_iff ..).1 hy
    refine ⟨hw.1, fun id' m => ⟨(hw.2 id' m).1, ?_⟩⟩
    dsimp only
    split_ifs
    exacts [(update_of_ne (ne m) ..).trans (hw.2 id' m).2, (hw.2 id' m).2]
  | step i run x =>
    obtain ⟨-, -, x, os, rfl, rfl, -⟩ := h
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    have fr (id') (ne : id' ≠ pool₂ x) : Framed id' w.1.1.1 y.1.2.1.1 := by
      refine lawWith_leaves (P := (Framed id' w.1.1.1 ·.2.1.1)) ?_ _ y hy
      dsimp only
      split_ifs
      exacts [⟨rfl, rfl, rfl, rfl, rfl⟩, leaves_map _ _ (Witness.leaves_served (step_framed _ _ x ne _) _ _)]
    obtain ⟨a, b, c, p, -⟩ := fr _ (exists_ne (pool₂ x)).choose_spec
    exact ⟨⟨a.trans hw.1.pub, (congrFun b 0).trans hw.1.approved, c.trans hw.1.key, p.trans hw.1.pair⟩, fun id' m =>
      ⟨(fr id' (ne m)).2.2.2.2.trans (hw.2 id' m).1, lawWith_inv (Inv := (·.coins id' = none)) (desk_free _ _) _ (hw.2 id' m).2 y hy⟩⟩
theorem pools_cpl₃ {run : B32 → Prog (Move (κ.scheme₃ Γ)) Move.Reply (Option α)} {f : B32 → Run.Code₄ Γ (Option α)} (only : ∀ id, Only (Names₃ P id) (run id))
    (gives : ∀ id w, Fresh₃ P k d K id w → Cpl (fun r o => r.1 = o) (lawWith (solo₃ κ P G) (run id) w) (fixed G (f id))) {l : List B32} (nodup : l.Nodup)
    {w} (hw : Ready₃ P k d K l w) : Cpl (fun r o => r.1 = o) (lawWith (solo₃ κ P G) (l.filterMapM run) w) (fixed G (l.filterMapM f)) := by
  induction l generalizing w with
  | nil => exact Coupled.pure rfl
  | cons a l ih =>
    obtain ⟨new, nodup⟩ := List.nodup_cons.1 nodup
    rw [List.filterMapM_cons, List.filterMapM_cons, lawWith_seq, fixed_bind]
    refine ((gives a w ⟨⟨hw.1.pub, hw.1.approved, hw.1.key, hw.1.pair⟩, hw.2 a List.mem_cons_self⟩).left
      (Relay.inv_only (solo_ready₃ new) (only a) ⟨hw.1, fun id m => hw.2 id (List.mem_cons_of_mem _ m)⟩)).bind ?_
    rintro ⟨o, w⟩ _ ⟨rfl, hw⟩
    cases o with
    | none => exact ih nodup hw
    | some b =>
      dsimp only
      rw [lawWith_seq, fixed_bind]
      exact (ih nodup hw).bind fun r o e => Coupled.pure (by rw [e])

/-! ## The game -/
/-- One program under two hosts, with a budget for the calls that `o` marks. -/
theorem cpl_budget {Q σ τ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {Rel : ℕ → σ → τ → Prop} {ok : Q → Prop}
    {o : Q → Bool} (step : ∀ x s t m, ok x → (o x).toNat ≤ m → Rel m s t → Cpl (fun r r' => r.1 = r'.1 ∧ Rel (m - (o x).toNat) r.2 r'.2) (h x s) (h' x t))
    (p : Prog Q R α) (hp : Only ok p) {m} (hc : p.Calls o m) {s t} (hs : Rel m s t) :
    Cpl (fun r r' => r.1 = r'.1 ∧ ∃ m, Rel m r.2 r'.2) (lawWith h p s) (lawWith h' p t) := by
  induction p generalizing s t m with
  | ret a => exact Coupled.pure ⟨rfl, m, hs⟩
  | draw l k ih => exact Cpl.draw l fun b hb => ih b (hp b hb) (hc b) hs
  | ask x k ih =>
    refine (step x s t m hp.1 hc.1 hs).bind fun r r' e => ?_
    have := ih r.1 (hp.2 r.1) (hc.2 r.1) e.2
    rwa [e.1] at this ⊢
def opened₃ : Event (κ.scheme₃ Γ) → Bool | .step i run x .. => opens (κ := κ) (.step i run x) | _ => false
variable (P) in
/-- Each step in the log is the approval, or an input for a listed pool of one block. -/
def Logged₃ (w : Log (κ.scheme₃ Γ)) : Prop := ∀ i run x o n, .step i run x o n ∈ w.events →
  (∃ r, x = .inl (.sign r) ∧ r.msg = P.M) ∨ ∃ y os, x = .inr (y, os) ∧ pool₂ y ∈ P.ids ∧ OneBlock₂ y
variable (P Qr) in
structure Tied₃ (pub : Public × Pair) (m : ℕ) (c : Config (κ.scheme₃ Γ)) (w : Site₃ Γ) : Prop where
  state : w.1 = c.state P.i
  shared : w.2 = c.shared
  corrupt : c.log.Corrupt = (· ∈ P.C)
  pub : c.log.pub = pub
  logged : Logged₃ P c.log
  room : c.log.events.countP opened₃ + m ≤ Qr
theorem allowed₃ (fits : P.Fits Qa Qs) {w : Log (κ.scheme₃ Γ)} (h : Logged₃ P w) (i) {y : In₂ Γ} (os) (m : pool₂ y ∈ P.ids) (one : OneBlock₂ y)
    (room : w.events.countP opened₃ + (opens (κ := κ) (.step i 0 (.inr (y, os)))).toNat ≤ Qr) : (κ.model₃ Γ Qa Qs Qr).allows w i 0 (.inr (y, os)) := by
  obtain ⟨-, -, -, -, nodup, qa, qs⟩ := fits
  cases y <;> try trivial
  · obtain rfl : _ = 1 := one
    refine ⟨le_trans (sum_le_sum_of_subset (t := P.ids.toFinset.image (·, 1))
      (insert_subset (mem_image_of_mem _ (List.mem_toFinset.2 m)) fun p hp => ?_)) ?_, lt_of_le_of_lt ?_ room⟩
    · obtain ⟨e, he, hp⟩ := List.mem_filterMap.1 (List.mem_toFinset.1 hp)
      obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.1 he
      obtain ⟨e', he', rfl⟩ := List.mem_map.1 he₁
      rcases e' with ⟨j, run, x, o, n⟩ | j
      · obtain ⟨_, rfl, -⟩ | ⟨y, _, rfl, m, one⟩ := h _ _ _ _ _ he'
        · cases hp
        cases y <;> cases hp
        obtain rfl : _ = 1 := one
        exact mem_image_of_mem _ (List.mem_toFinset.2 m)
      · cases hp
    · rw [sum_image fun _ _ _ _ e => (Prod.ext_iff.1 e).1]
      simpa [List.toFinset_card_of_nodup nodup] using qa
    · rw [List.length_filterMap_eq_countP, plainLog, List.countP_map, List.countP_map]
      refine List.countP_mono_left ?_
      rintro (⟨j, run, _ | ⟨y, _⟩, o, n⟩ | j) - e
      · cases e
      · cases y <;> first | rfl | cases e
      · cases e
  · obtain rfl : _ = 0 := one
    refine le_trans (card_le_card (t := P.ids.toFinset.image (·, 0))
      (insert_subset (mem_image_of_mem _ (List.mem_toFinset.2 m)) fun p hp => ?_)) (card_image_le.trans ((List.toFinset_card_le _).trans qs))
    obtain ⟨e, he, hp⟩ := List.mem_filterMap.1 (List.mem_toFinset.1 hp)
    obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.1 he
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he₁
    rcases e' with ⟨j, run, x, ⟨o, _⟩, n⟩ | j
    · obtain ⟨_, rfl, -⟩ | ⟨y, _, rfl, m, one⟩ := h _ _ _ _ _ he'
      · cases hp
      dsimp only at hp
      split at hp <;> cases hp
      rename_i e; cases e
      obtain rfl : _ = 0 := one
      exact mem_image_of_mem _ (List.mem_toFinset.2 m)
    · cases hp
variable {pub : Public × Pair}
theorem step_cpl₃ {x c w m} (h : Tied₃ P Qr pub m c w) (ok : (κ.model₃ Γ Qa Qs Qr).allows c.log P.i 0 x ∧ (x.isLeft → ∀ t, ¬ c.log.Started P.i 0 t))
    (hx : (∃ r, x = .inl (.sign r) ∧ r.msg = P.M) ∨ ∃ y os, x = .inr (y, os) ∧ pool₂ y ∈ P.ids ∧ OneBlock₂ y) (hm : (opens (κ := κ) (.step P.i 0 x)).toNat ≤ m) :
    Cpl (fun r r' => r.1 = r'.1 ∧ Tied₃ P Qr pub (m - (opens (κ := κ) (.step P.i 0 x)).toNat) r.2 r'.2)
      (Run.game G (κ.model₃ Γ Qa Qs Qr) (.step P.i 0 x) c) (solo₃ κ P G (.step P.i 0 x) w) := by
  rw [game_step G _ c ⟨by rw [h.corrupt]; exact notMem_erase _ _, ok⟩, h.corrupt, ← h.state, ← h.shared, solo₃, turn]
  erw [PMF.pure_bind]
  rw [show desk (𝒮 := κ.scheme₃ Γ) G (· ∈ P.C) P.i = desk₃ G (· ∈ P.C) P.i from funext fun y => by cases y <;> rfl]
  refine Coupled.map ((Cpl.self _).imp ?_)
  rintro r _ ⟨rfl, -⟩
  refine ⟨rfl, by simp, rfl, ?_, h.pub, fun j run y o n m => ?_, ?_⟩
  · rw [← h.corrupt]; funext j; simp [Log.Corrupt, Log.add]
  · rcases List.mem_cons.1 m with m | m
    · cases m; exact hx
    · exact h.logged _ _ _ _ _ m
  · have := h.room
    simp only [Log.add, List.countP_cons, opened₃]
    change _ + (if opens (κ := κ) (.step P.i 0 x) = true then 1 else 0) + _ ≤ _
    generalize opens (κ := κ) (.step P.i 0 x) = b at hm ⊢
    cases b <;> simp at hm ⊢ <;> omega
theorem move_cpl₃ (fits : P.Fits Qa Qs) (x c w m) (hx : ∃ id ∈ P.ids, Names₃ P id x) (hm : (opens x).toNat ≤ m) (h : Tied₃ P Qr pub m c w) :
    Cpl (fun r r' => r.1 = r'.1 ∧ Tied₃ P Qr pub (m - (opens x).toNat) r.2 r'.2) (Run.game G (κ.model₃ Γ Qa Qs Qr) x c) (solo₃ κ P G x w) := by
  obtain ⟨_, mem, e⟩ := hx
  cases x with
  | oracle y =>
    simp only [Run.game, Model.answer, fixed_map, call, fixed, PMF.pure_map, solo₃]
    exact Coupled.pure ⟨rfl, h⟩
  | corrupt j => exact e.elim
  | ideal l y =>
    rw [Run.game, Model.answer, if_pos (by rw [e.1]; nofun), fixed_map, solo₃, h.shared, h.corrupt]
    rw [show fixed G ((κ.scheme₃ Γ).ideal (· ∈ P.C) l y c.shared) = _ from PMF.bind_pure _]
    refine Coupled.map ((Cpl.self _).imp ?_)
    rintro r _ ⟨rfl, -⟩
    exact ⟨rfl, h.state, rfl, h.corrupt, h.pub, h.logged, h.room⟩
  | step i run y =>
    obtain ⟨rfl, rfl, y, os, rfl, rfl, one⟩ := e
    exact step_cpl₃ h ⟨allowed₃ fits h.logged _ os mem one ((Nat.add_le_add_left hm _).trans h.room), nofun⟩ (.inr ⟨y, os, rfl, mem, one⟩) hm
/-- A valid signature on another message wins. -/
theorem wins₃ (fits : P.Fits Qa Qs) (row : Γ.ρ ∈ rows) {u m c w M' σ} (ne : M' ≠ P.M) (h : Tied₃ P Qr (k, u) m c w) (valid : accAt G.two.low.H k.pk M' σ) :
    fixed G ((κ.model₃ Γ Qa Qs Qr).unapproved 0 ⟨holding k, M', σ⟩ c) True = 1 := by
  have v := (reads_fixed G).accepts (H := G.two.low.H) (hash := (world₃ Γ).hash) (fun _ => rfl) k.pk M' σ
  rw [show fixed G ((κ.model₃ Γ Qa Qs Qr).unapproved 0 ⟨holding k, M', σ⟩ c) = .pure _ from (reads_fixed G).bind ((reads_fixed G).bind v rfl) rfl, PMF.pure_apply, if_pos]
  refine (eq_true ⟨⟨valid, .inl (by rw [h.pub]), fun _ r => ?_⟩, fun _ _ ⟨q, e, l, _, i, _, run, _, _, m⟩ => ?_⟩).symm
  · cases r with
    | first =>
      have : #P.C = Γ.ρ.T - 1 := by rw [Probe.C, card_erase_of_mem fits.2.2.1, fits.1]
      have t := (rows_sizes _ row).1
      have e : ({l ∈ (holding k).com.parties | ¬ (κ.model₃ Γ Qa Qs Qr).Honest c.log (holding k) l} : Finset _) = P.C := by
        ext l
        simp [Model.Honest, Log.Party, holding, h.corrupt, Duties.model₃, Model.static]
      unfold Model.Fit
      rw [e]
      exact ⟨show #P.C < Γ.ρ.T by omega, this.le⟩
    | next _ a =>
      obtain ⟨_, _, _, _, _, _, _, _, m⟩ := a
      obtain ⟨_, e, -⟩ | ⟨_, _, e, -⟩ := h.logged _ _ _ _ _ m <;> cases e
  · obtain ⟨_, ⟨⟩, a⟩ | ⟨_, _, ⟨⟩, -⟩ := h.logged _ _ _ _ _ m
    exact ne (e.2.symm.trans a)
theorem only_pools' {Q : Type} {R : Q → Type} {run : B32 → Prog Q R (Option α)} {ok : Q → Prop} {l : List B32}
    (h : ∀ id ∈ l, Only ok (run id)) : Only ok (l.filterMapM run) := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    have := ih fun id m => h id (List.mem_cons_of_mem _ m)
    rw [List.filterMapM_cons]
    exact only_bind (h a List.mem_cons_self) fun | none => this | some _ => only_bind this fun _ => trivial
abbrev Pool₃ (κ : Duties) (Γ : Setting) := Public × Pair → Captured (κ.scheme₃ Γ) → Bytes → Bytes → B32 → Probe.Net₃ κ Γ Heard
abbrev Draw₄ (Γ : Setting) := Public → Deal Γ.ρ → Bytes → Bytes → B32 → Run.Code₄ Γ (Option Heard)
variable (P) in
/-- The run with no parties: the estimate is the first part of a key that signs. -/
def winCode (f : Draw₄ Γ) : Run.Code₄ Γ Prop := do
  let a ← sample (Common.unif (Rho × Mat)); let d ← sample (given (deal Γ.ρ) Γ.Δ.pass); let k : Public := (a, image a.2 d.secret)
  let hash (y : Bytes) : Run.Code₄ Γ Out := call (R := Hashes₃ Γ) (.inl y)
  let tr := take 64 (← hash k.pk.encode); let mu ← digest hash k.pk P.M
  (fun l => leastSquares l = d.secret.1 ∧ Forge.Signs d.secret) <$> P.ids.filterMapM (f k d tr mu)
theorem fixed_winCode (f : Draw₄ Γ) : fixed G (winCode P f) = (Common.unif (Rho × Mat)).bind fun a => (given (deal Γ.ρ) Γ.Δ.pass).bind fun d =>
    (fixed G (P.ids.filterMapM (f (a, image a.2 d.secret) d (trOf G.two (a, image a.2 d.secret)) (muAt G.two.low.H (Public.pk (a, image a.2 d.secret)) P.M)))).map
      fun l => leastSquares l = d.secret.1 ∧ Forge.Signs d.secret := by
  refine congrArg _ (funext fun a => congrArg _ (funext fun d => ?_))
  refine (fixed_bind G (call _) _).trans ((PMF.pure_bind _ _).trans ?_)
  refine (fixed_bind G (digest ..) _).trans ?_
  erw [(reads_fixed G).digest (H := G.two.low.H) (fun _ => rfl), PMF.pure_bind, fixed_map]
  rfl
theorem played₃ (row : Γ.ρ ∈ rows) (fits : P.Fits Qa Qs) (cap : P.ids.length ≤ Qr) {M'} (ne : M' ≠ P.M) {pool : Pool₃ κ Γ} {f : Draw₄ Γ}
    (only : ∀ pub st tr mu id, Only (Names₃ P id) (pool pub st tr mu id).run) (once : ∀ pub st tr mu id, (pool pub st tr mu id).run.Calls opens 1)
    (gives : ∀ k d K st id w, (∀ l ∈ P.C, st l = some ((dealt k d K l, fun _ => none), 0, fun _ => none)) → Fresh₃ P k d K id w → Cpl (fun r o => r.1 = o)
      (run₃ κ P G (pool (k, d.estimate ∅) st (trOf G.two k) (muAt G.two.low.H k.pk P.M) id) w) (fixed G (f k d (trOf G.two k) (muAt G.two.low.H k.pk P.M) id))) :
    fixed G (winCode P f) True ≤ fixed G ((κ.model₃ Γ Qa Qs Qr).game P.C ((κ.model₃ Γ Qa Qs Qr).unapproved 0) (P.forger₃ κ pool M')) True := by
  rw [Model.game, fixed_bind, Model.play, fixed_bind, fixed_winCode, ← mean_ind_true, ← mean_ind_true]
  change _ ≤ mean (PMF.bind (PMF.bind (PMF.bind _ fun a => PMF.bind _ fun d => PMF.bind _ fun K => PMF.pure _) _) _) _
  simp only [PMF.bind_bind, PMF.pure_bind, mean_bind]
  refine mean_mono _ fun a _ => mean_mono _ fun d _ => le_mean _ fun K _ => ?_
  have valid (s : Forge.Signs d.secret) := Forge.accepted G.two.low.H a s M'
  generalize (a, image a.2 d.secret) = k at valid ⊢
  rw [mean_map, Run.fixed_serve]
  refine (Witness.event_ge (Rel := fun r l => r.1 = ⟨holding k, M', Forge.sigAt G.two.low.H (Public.pk k) M' (leastSquares l)⟩ ∧
    ∃ m w, Tied₃ P Qr (k, d.estimate ∅) m r.2 w) (E := fun r => fixed G ((κ.model₃ Γ Qa Qs Qr).unapproved 0 r.1 r.2) True = 1) ?_ ?_).trans
    (mean_mono _ fun r _ => ?_)
  rotate_left
  · rintro r l ⟨e, m, w, tie⟩ ⟨right, s⟩
    rw [e, right]
    exact wins₃ fits row ne tie (valid s)
  · rw [mean_ind_true]
    by_cases e : fixed G ((κ.model₃ Γ Qa Qs Qr).unapproved 0 r.1 r.2) True = 1
    exacts [(ind_le_one _).trans e.ge, (ind_neg e).trans_le zero_le]
  change Cpl _ (lawWith (Run.game G _) _ _) _
  let st (i) : State₂ Γ × Kept := ((dealt k d K i, fun _ => none), 0, fun _ => none)
  have start : Tied₃ (κ := κ) P Qr (k, d.estimate ∅) (1 * P.ids.length) ⟨⟨(k, d.estimate ∅), P.C.toList.map .corrupt⟩, st, {}⟩ (st P.i, {}) :=
    ⟨rfl, rfl, funext fun i => by simp [Log.Corrupt], rfl, fun i run x o n m => by simp at m, by simpa [List.countP_map, Function.comp_def, opened₃] using cap⟩
  rw [Probe.forger₃]
  dsimp only
  rw [lawWith_call_seq]
  have first := step_cpl₃ (G := G) (Qa := Qa) (Qs := Qs) (x := .inl (.sign ⟨holding k, P.S, P.M, ()⟩)) start
    ⟨trivial, fun _ t ⟨o, n, m⟩ => by simp at m⟩ (.inl ⟨_, rfl, rfl⟩) zero_le
  have sign : ∀ r ∈ (solo₃ κ P G (.step P.i 0 (.inl (.sign ⟨holding k, P.S, P.M, ()⟩))) (st P.i, {})).support, Ready₃ P k d K P.ids r.2 := by
    intro r hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    simp only [Empty₃, Duties.step₂, outer, Duties.inner, Sum.map_inl, via_map, via_call, Duties.control, control, _root_.id, st, dealt, if_true] at hy
    cases (PMF.mem_support_pure_iff ..).1 hy
    exact ⟨⟨rfl, by simp [job], rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩
  refine Cpl.skip (Rel := fun r _ => ∃ w, Tied₃ P Qr (k, d.estimate ∅) (1 * P.ids.length) r.2 w ∧ Ready₃ P k d K P.ids w)
    (((first.right sign).trans (Cpl.of_left (Rel := fun _ _ => True) (q := .pure ()) fun _ _ _ => trivial)).imp
      fun _ _ ⟨_, e, _⟩ => ⟨_, by exact e.1.2, e.2⟩) ?_
  rintro ⟨_, c⟩ ⟨w, tie, ready⟩
  have hash (c) (x : Bytes) : lawWith (Run.game G (κ.model₃ Γ Qa Qs Qr)) (call (Move.oracle (.inl x))) c = .pure (G.two.low.H x, c) := by
    simp only [lawWith_call, Run.game, Model.answer, fixed_map, call, fixed, lawWith, PMF.pure_map, PMF.pure_bind]; rfl
  rw [lawWith_seq]
  erw [hash, PMF.pure_bind, lawWith_seq, (reads_still (Run.game G (κ.model₃ Γ Qa Qs Qr)) c).digest (hash c), PMF.pure_bind, lawWith_seq]
  have all (cap : Captured (κ.scheme₃ Γ)) (held : ∀ l ∈ P.C, cap l = some (st l)) := (cpl_budget (move_cpl₃ (G := G) fits) _ (only_pools' fun id m =>
    Relay.only_mono (fun x e => ⟨id, m, e⟩) (only _ cap _ _ id)) (Count.list (once _ cap _ _) P.ids) tie).trans
    (pools_cpl₃ (only (k, d.estimate ∅) cap _ _) (fun id w => gives k d K cap id w held) fits.2.2.2.2.1 ready)
  refine (all _ fun l hl => by simp only [hl, if_true]; rfl).bind_left ?_
  rintro r l ⟨r', ⟨e, m, tie⟩, rfl⟩
  erw [lawWith_seq, Forge.reads_sign (reads_still _ r.2) (hash r.2), PMF.pure_bind]
  exact Coupled.pure ⟨by rw [e], m, _, tie⟩

end Glaze.Game.Untested.Proof.Lift
