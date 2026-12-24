import Ml87.Glaze.Centred.Game.Proof.Honest.PoolSteps
-- A copy of `Glaze.Centred.Game.Proof.Honest.PoolDesk` at the constants of ML-DSA-87.
/-! # The honest run with the pool: the blocks -/
noncomputable section
namespace Glaze.Game.Run
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly Common.Subgaussian Function Classical JointTest
open Finset hiding image pi
variable {Γ : Setting} {α : Type}

/-- The pools of all parties, and the resources. -/
abbrev Wide (Γ : Setting) := (Party Γ.ρ → Rounds Γ) × Ideal Γ
section Wide
variable {Q X Z : Type} {R : Q → Type}
/-- A host on the part of party `i` and the shared part. -/
def wide (A : (y : Q) → X × Z → PMF (R y × X × Z)) (i : Party Γ.ρ) (y : Q) (w : (Party Γ.ρ → X) × Z) : PMF (R y × (Party Γ.ρ → X) × Z) :=
  (A y (w.1 i, w.2)).map fun r => (r.1, update w.1 i r.2.1, r.2.2)
variable {A : (y : Q) → X × Z → PMF (R y × X × Z)} {i : Party Γ.ρ} {w : (Party Γ.ρ → X) × Z}
theorem lawWith_wide (p : Prog Q R α) : lawWith (wide A i) p w = (lawWith A p (w.1 i, w.2)).map fun r => (r.1, update w.1 i r.2.1, r.2.2) := by
  induction p generalizing w with
  | ret a => simp only [lawWith, PMF.pure_map, update_eq_self]
  | draw l k ih => simp only [lawWith, PMF.map_bind, ih]
  | ask x k ih => simp only [lawWith, wide, PMF.map_bind, PMF.bind_map, Function.comp_def, ih, update_self, update_idem]
theorem step_wide {A : Host Γ (X × Z)} (x s) :
    step (wide A i) i x s w = (step A i x s (w.1 i, w.2)).map fun r => (r.1, r.2.1, update w.1 i r.2.2.1, r.2.2.2) := by
  rw [← step_eq, ← step_eq, lawWith_wide, PMF.map_comp, PMF.map_comp]; rfl
theorem wide_pure {y a z} (h : A y (w.1 i, w.2) = .pure (a, w.1 i, z)) : wide A i y w = .pure (a, w.1, z) := by
  rw [wide, h, PMF.pure_map, update_eq_self]
end Wide

variable {g : Table₂ Γ} {bad : Party Γ.ρ → Prop} {δ : Party Γ.ρ → Score} {step : Steps Γ} {zero : Prop} (hs : Trusts step zero) {J : Job Γ}
def split (W : Whole (pooled step)) : Both Γ (Wide Γ) := (fun i => (W.1 i).1, fun i => (W.1 i).2, W.2)
include hs in
/-- A round of steps over the check. -/
theorem round_wide {x x'} {W : Whole (pooled step)} {pair : Party Γ.ρ → Party Γ.ρ → B32}
    {sent : Party Γ.ρ → Party Γ.ρ → Option Four} {F : Party Γ.ρ → Said Γ → Said₂ Γ} (hx : ∀ id o, x ≠ .inr (.pool7 id o))
    (e : ∀ i, step₂ i 0 x (W.1 i) = (fun r => (F i r.1, r.2)) <$> inner i 0 (sent i) x' (W.1 i)) (hp : ∀ i ∈ J.S, (W.1 i).1.2.2.pair = pair i) :
    Cpl (fun r r' => (∀ i, r.1 i = (r'.1 i).map (F i)) ∧ r'.2 = split r.2) (direct g bad (adds δ step) J.S (.round x) W)
      (sweep (fun i => wide (mid (low g bad δ i) i (pair i) (sent i)) i) J.S x' (split W)) := by
  rw [direct_round]
  refine (cpl_each₃ _ _ (fun k u w => w = split u ∧ ∀ j : Party Γ.ρ, k ≤ j → u.1 j = W.1 j) (fun i y y' => y = y'.map (F i)) ?_
    ⟨rfl, fun _ _ => rfl⟩).imp fun r r' e => ⟨e.1, e.2.1⟩
  rintro i u _ ⟨rfl, old⟩
  unfold stepBy stepAt
  split_ifs with hi
  · rw [move_inner hs (F := fun r => F i r.1) hx (old i le_rfl ▸ e i), step_wide, old i le_rfl, hp i hi, PMF.map_comp, PMF.map_comp]
    simp only [split, old i le_rfl]
    refine Coupled.map ((Coupled.refl _).mono ?_ le_rfl le_rfl)
    rintro r _ rfl
    refine ⟨rfl, Prod.ext (funext fun j => ?_) (Prod.ext (funext fun j => ?_) rfl), fun j hj => ?_⟩
    · exact (apply_update (fun _ (s : State₂ Γ) => s.1) u.1 i (r.2.1, r.2.2.1) j).symm
    · exact (apply_update (fun _ (s : State₂ Γ) => s.2) u.1 i (r.2.1, r.2.2.1) j).symm
    · exact (update_of_ne (fun e => by subst e; omega) ..).trans (old j (by omega))
  · exact Coupled.pure ⟨rfl, rfl, fun j hj => old j (by omega)⟩

variable (g J) (P : Plan Γ) (p : Party Γ.ρ → Round Γ)
/-- The pools of the members after the last step agree with the plan and with each other. -/
structure Ready : Prop where
  set : ∀ i ∈ J.S, (p i).set = J.S
  order : ∀ i ∈ J.S, (p i).order = J.B
  twist : ∀ i ∈ J.S, ∀ n < J.B.size, P.ω n i = g.G (.tossOut (p i).seed i n)
  share : ∀ i ∈ J.S, ∀ n < J.B.size, P.u n i = ((p i).coins n).1
  same : ∀ i ∈ J.S, ∀ j ∈ J.S, (p i).seed = (p j).seed ∧ (p i).lam = (p j).lam ∧ ((p i).lines j).1 = (p j).own.1
  links : ∀ i ∈ J.S, ∀ n < J.B.size, (p i).links n = ∑ j ∈ J.S, ((p j).coins n).link (p j).lam
/-- The root of member `i` binds its entries and shares. -/
def Bound (i : Party Γ.ρ) (root : Dig) (coins : ℕ → Coin) (z : Ideal Γ) : Prop := ∃ e, z.bound (J.id, i, root) = some (some (some i, e)) ∧
  ∀ n < J.B.size, e n = some ((P.e i n).1, (coins n).1, (coins n).2.1)
def claimed (x : Claimed Γ) : Root Γ × Shown := ((J.id, x.2.1, (p x.2.1).own.1), (⟨x.1, x.2.2.1, x.2.2.2.1,
  g.G (.tossOut (p x.2.1).seed x.2.1 x.1), (p x.2.1).lam, x.2.2.2.2, ((p x.2.1).coins x.1).link (p x.2.1).lam, (p x.2.1).order.row⟩ : FullClaim Γ).shown)
/-- What a member says in a step of a block. -/
def wrap (s : State₂ Γ) : In Γ → Said Γ → Said₂ Γ
  | .prove id b k _, y => if y = .refused then .inner .refused else .proved y ((s.2 id).elim 0 fun p => (p.coins (p.order.number b k)).link p.lam)
  | _, y => .inner y
variable {g J P p}
theorem boarded_round {σ : Type} (h : (x : Act (pooled step)) → σ → PMF (x.Ans × σ)) (x m s) : under h boarded (.round (.inr x)) (m, s) =
    (h (.round (.inr (x.outer m))) s).map fun r => (fun i => (r.1 i).map (·.plain), fun i => (r.1 i).bind (·.reply), r.2) := by
  simp only [under, boarded, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem wrap_plain (s : State₂ Γ) (x y) : (wrap s x y).plain = y := by
  cases x <;> simp only [wrap] <;> (try split_ifs with h) <;> first | rfl | exact h.symm
theorem step_early {x : In Γ} (hx : Early x) (m) : (∀ id o, Sum.inr (x.outer m) ≠ Sum.inr (α := Command (types Γ)) (.pool7 id o)) ∧
    ∀ i s, step₂ i 0 (.inr (x.outer m)) s = (fun r => (wrap s x r.1, r.2)) <$> inner i 0 (fun _ => none) (.inr x) s :=
  ⟨fun _ _ e => by cases x <;> cases e; exact hx, fun _ _ => by
    cases x <;> first | exact hx.elim | (simp only [step₂, outer, In.outer, via_map, via_call]; rfl)⟩
/-- Answer takes the true shares of the link. -/
theorem Ready.received (ok : Ready g J P p) {i j b ct c os} {n : Fin J.B.K} {m : Replies Γ} {s : State₂ Γ} (hb : b < J.B.blocks) (hi : i ∈ J.S) (hj : j ∈ J.S.erase i)
    (held : s.2 J.id = some (p i)) (at_ : At J P i b (.proved ct n c os) s.1)
    (said : ∀ j ∈ J.S.erase i, m j = some ((ct, n.1, os j), ((p j).coins (J.B.number b n)).link (p j).lam)) :
    received i s J.id b m j = some (((p j).coins (J.B.number b n)).link (p j).lam) := by
  obtain ⟨-, f, pool, stage, -⟩ := at_
  simp only [Game.received, held, pool, stage, Option.bind_eq_bind, Option.bind_some, ok.set i hi, ok.order i hi]
  rw [if_pos ⟨fun l hl => ⟨_, said l hl, rfl⟩, by
    rw [sum_congr rfl fun l hl => by rw [said l hl], ok.links i hi _ (number_lt hb n), ← add_sum_erase _ _ hi]; rfl⟩, said j hj]
  rfl
/-- The members and the board, as a host for the acts of blocks. -/
def board (ok : Ready g J P p) : Desk g.low J P (under (direct g bad (adds δ step) J.S) boarded) (Wide Γ) where
  A i := wide (mid (low g bad δ i) i (fun l => P.K (min i l) (max i l)) fun _ => none) i
  I w := ∀ i ∈ J.S, w.1 i J.id = some (p i) ∧ Bound J P i (p i).own.1 (p i).coins w.2
  Proved w x := w.2.proved (claimed g J p x) ≠ none
  View s w := w = split s.2
  Heard s x y := ∀ b k os, x = .prove J.id b k os → ∀ i ∈ J.S, ∀ ct k' c o, y i = some (.proved ct k' c o) →
    s.1 i = some ((ct, k', o), ((p i).coins (J.B.number b k)).link (p i).lam)
  serves i hi w hw := ⟨fun y => wide_pure (mid_hash _ y), fun n hn => ⟨_, wide_pure (mid_twist (hw i hi).1 n), (ok.twist i hi n hn).symm⟩,
    fun n hn => ok.share i hi n hn ▸ wide_pure (mid_share (hw i hi).1 n)⟩
  prove i hi w hw n hn ct c o r := by
    obtain ⟨held, e, bound, leaf⟩ := hw i hi
    intro pass
    refine ⟨(w.1, if pass then { w.2 with proved := update w.2.proved (claimed g J p (n, i, ct, c, o)) (some r) } else w.2),
      wide_pure ?_, fun j hj => ?_, fun x h => ?_, fun h => by simp [h]⟩
    · have : (∃ e', w.2.bound (J.id, i, (p i).own.1) = some (some (some i, e')) ∧ ((∃ x ∈ e' n, x.Proves ⟨n, ct, c,
          g.G (.tossOut (p i).seed i n), (p i).lam, o, ((p i).coins n).link (p i).lam, (p i).order.row⟩ r) ∨ some i = none ∧ ¬ bad i)) = pass := by
        simp [bound, leaf n hn, Leaf.Proves, Coin.link, pass, ok.twist i hi n hn, ok.share i hi n hn, ok.order i hi]
      rw [mid_prove held]
      simp only [low, ideal₂, this]
      exact PMF.pure_map ..
    · split_ifs <;> exact hw j hj
    · dsimp only
      split_ifs
      · simp only [update_apply]; split_ifs; exacts [nofun, h]
      · exact h
  oracle y s := by rcases y with y | y <;> simp only [under, boarded, lawWith_map, lawWith_call, direct, PMF.pure_map] <;> rfl
  round x hx := by
    rintro ⟨m, W⟩ _ rfl hw held
    rw [boarded_round]
    refine Cpl.map_left ((round_wide hs (pair := fun i l => P.K (min i l) (max i l)) (F := fun i => wrap (W.1 i) x) (step_early hx m).1
      (fun i => (step_early hx m).2 i _) fun i hi => (held ⟨i, hi⟩).pair).imp fun r r' e => ?_)
    have plain : (fun i => (r.1 i).map (·.plain)) = r'.1 := funext fun i => by
      simp only [e.1, Option.map_map, Function.comp_def, wrap_plain, Option.map_id']
    refine ⟨plain, e.2, ?_⟩
    rintro b k os rfl i hi ct k' c o h
    have held : (W.1 i).2 J.id = some (p i) := (hw i hi).1
    simp only [e.1, (congrFun plain i).symm.trans h, Option.map_some, wrap, held, reduceCtorEq, if_false, Option.elim_some, ok.order i hi]
    rfl
  answer b hb n ct c os y := by
    rintro ⟨m, W⟩ _ rfl hw heard at_
    refine ⟨fun i => wide (mid (low g bad δ i) i (fun l => P.K (min i l) (max i l)) (received i (W.1 i) J.id b m)) i,
      fun i hi => ⟨fun y => wide_pure (mid_hash _ y), fun j hj pr => wide_pure ?_⟩, ?_⟩
    swap
    · rw [boarded_round]
      refine Cpl.map_left ((round_wide hs (x' := .inr (.answer J.id b)) (F := fun _ => .inner) (fun _ _ e => by cases e)
        (fun i => by simp only [step₂, outer, In.outer, via_map, via_call]) fun i hi => (at_ i hi).2.1.pair).imp
        fun r r' e => ⟨funext fun i => ?_, e.2⟩)
      simp only [e.1, Option.map_map]; exact Option.map_id_apply
    obtain ⟨seed, lam, line⟩ := ok.same i hi j (mem_of_mem_erase hj)
    rw [mid_check (hw i hi).1 (h := ok.received hb hi hj (hw i hi).1 (at_ i hi).2 fun j hj =>
      heard b n os rfl j (mem_of_mem_erase hj) _ _ _ _ (at_ j (mem_of_mem_erase hj)).1), seed, lam, line, (ok.order i hi).trans (ok.order j (mem_of_mem_erase hj)).symm]
    exact (PMF.pure_map ..).trans (congrArg (fun v => PMF.pure (v, _)) (decide_eq_true pr))

end Glaze.Game.Run
