import Seed.Proof.LazyPhaseKem
import Seed.Statement.KeysOpen
/-! # The phase's simulator on secrets that are read from cells -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase.Core
variable {F : Type} [Field F] {A : Kinds} {K G Col I V Dg Tl Root : Type} {k f : ℕ}
  {c : Core F A K G Col I V Dg Tl Root k f}
/-- The same draws and state over another core. -/
def Draws.to (z : c.Draws) (c' : Core F A K G Col I V Dg Tl Root k f) : c'.Draws :=
  ⟨z.values, z.blind, z.stream, z.weigh, z.flip, z.fresh⟩
def Shift.to (δ : c.Shift) (c' : Core F A K G Col I V Dg Tl Root k f) : c'.Shift :=
  ⟨δ.m, δ.poly, δ.digits, δ.own, δ.moved, δ.tail⟩
def State.to (σ : c.State) (c' : Core F A K G Col I V Dg Tl Root k f) : c'.State :=
  ⟨σ.corrupt, σ.wiped, σ.exposed, σ.mem, σ.log, σ.board, σ.final, σ.late, σ.fixed, σ.secret, σ.shift.to c'⟩
end Seed.Phase.Core
namespace Seed.Lz.ER.Sim
open Classical Common Function Finset Seed.Phase Seed.Phase.Real Seed.Lz.Ph
variable {D F : Type} [Field F] {K G Col I V Dg Tl Root Bs Sd Cn EK DK Ct : Type} {k f : ℕ} [Fintype Bs] [Fintype EK]
  [Fintype Ct] [Fintype F] [Fintype V] [Fintype Col] [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype I]
  [Fintype Tl] [Nonempty Bs] [Fintype Sd] [Nonempty Sd] [Fintype Cn] [Nonempty Cn] {cells : Cells D}
  (w : Game F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f) (kem : Kem Sd Cn EK DK Ct K)

/-- Each secret costs one read. -/
structure Held (cells : Cells D) (x : D → Secrets F Bs Sd Cn EK f) : Prop where
  seed : ∀ n i, Knows cells 1 fun d => (x d).1 n i
  key : ∀ a, Knows cells 1 fun d => (x d).2.1 a
  coins : ∀ a, Knows cells 1 fun d => (x d).2.2 a
abbrev G₀ := fixedGame kem (Classical.arbitrary (Secrets F Bs Sd Cn EK f)) w
variable (σ : w.State) (j : F) (y : Inbox F w.τ)
def fil : Inbox F w.τ := Game.filtered (w := w) σ y
def hear : Step → F → Option (Got F w.τ) := (view (G₀ w kem).plan (σ.mem j) (fil w σ y)).1
variable (x : Secrets F Bs Sd Cn EK f)
theorem plan_eq : (fixedGame kem x w).plan = withK (G₀ w kem).plan (addressed kem x) := rfl
theorem fil_eq : Game.filtered (w := fixedGame kem x w) (σ.to _) y = fil w σ y := rfl
theorem hear_eq : Game.heard (w := fixedGame kem x w) (σ.to _) j y = hear w kem σ j y := rfl
theorem fail_iff : Game.Fail (w := fixedGame kem x w) (σ.to _) j y ↔
    let m := σ.mem j; let J := joinsIn (G₀ w kem).plan m (hear w kem σ j y); let n : Phase.Name F f := (m.batch, m.out)
    m.last = some .join ∧ (∀ i ∈ active (G₀ w kem).plan m, J i ≠ none) ∧
      J j = some (kem.keygen (x.2.1 (n, j, x.1 n j))).1 ∧ ∃ i ∉ σ.exposed,
        J i = some (kem.keygen (x.2.1 (n, i, x.1 n i))).1 ∧ ¬ (j = i ∨
          let c := kem.encaps (kem.keygen (x.2.1 (n, i, x.1 n i))).1 (x.2.2 ((n, J), j, x.1 n j, i))
          kem.decaps (kem.keygen (x.2.1 (n, i, x.1 n i))).2 c.1 = c.2) := by
  unfold Game.Fail
  rw [hear_eq]
  rfl
theorem jam_iff : Game.Jammed (w := fixedGame kem x w) (σ.to _) j y ↔
    let m := σ.mem j; let sd := seedsIn (G₀ w kem).plan m (hear w kem σ j y)
    let r := runOf (G₀ w kem).plan (catchUp (G₀ w kem).plan m (fil w σ y))
    m.last = some .reveal ∧ ∃ i i', ∃ s ∈ sd i, ∃ s' ∈ sd i', r.2 i = some (kem.keygen (x.2.1 (r.1, i, s))).1 ∧
      r.2 i' = some (kem.keygen (x.2.1 (r.1, i', s'))).1 ∧ ¬ (i = i' ∨
        let c := kem.encaps (kem.keygen (x.2.1 (r.1, i', s'))).1 (x.2.2 (r, i, s, i'))
        kem.decaps (kem.keygen (x.2.1 (r.1, i', s'))).2 c.1 = c.2) := by
  unfold Game.Jammed
  dsimp only
  rw [hear_eq, fil_eq, show ((σ.to (fixedGame kem x w).toCore).mem j) = σ.mem j from rfl]
  conv_lhs => rw [plan_eq, catchUp_k, seedsIn_k]
  generalize catchUp (G₀ w kem).plan (σ.mem j) _ = n
  rfl
/-- What the tables read for the shifted run: its seeds, shared keys and weights. -/
abbrev Fix (F Bs K G : Type) := (F → Bs) × (F → F → Option K) × (Bool → F → G)
def shifted (δ : w.Shift) : w.τ.Run := runOf (G₀ w kem).plan δ.m
def fixOf (z : w.Draws) (δ : w.Shift) : Fix F Bs K G :=
  let r := shifted w kem δ
  (x.1 r.1, fun i j => (r.2 j).map fun ek => (kem.encaps ek (x.2.2 (r, i, x.1 r.1 i, j))).2,
    fun κ i => z.weigh r κ i (((δ.m.held i).map (·.1)).getD fun _ => none))
def tabsBy (a : Fix F Bs K G) (z : w.Draws) (δ : w.Shift) : Tables F w.τ :=
  let q := (G₀ w kem).plan; let r₀ := shifted w kem δ
  let blindOf κ i x := w.base.check (active q δ.m) κ (a.2.2 κ i) (δ.poly κ i x)
  { kemSeed := fun n i s => (n, i, s), coins := fun r i s j => (r, i, s, j), weigh := z.weigh
    values := fun r i s => z.values r i s + if r = r₀ ∧ s = a.1 i then δ.poly false i 0 else 0
    blind := fun r i s => z.blind r i s - if r = r₀ ∧ s = a.1 i then blindOf false i 0 else 0
    stream := fun r κ i j c => z.stream r κ i j c +
      if r = r₀ ∧ j ∈ active q δ.m ∧ a.2.1 i j = some c then (δ.poly κ i j, - blindOf κ i j) else 0 }
theorem tables_eq (z : w.Draws) (δ : w.Shift) : Core.tables (w := (fixedGame kem x w).toCore) (z.to _) (δ.to _) =
    tabsBy w kem (fixOf w kem x z δ) z δ := by
  unfold Core.tables tabsBy
  dsimp only
  congr 1
  · funext r i s
    exact congrArg (z.values r i s + ·) (if_congr (and_congr_right fun e => by rw [e]; rfl) rfl rfl)
  · funext r i s
    exact congrArg (z.blind r i s - ·) (if_congr (and_congr_right fun e => by rw [e]; rfl) rfl rfl)
  · funext r κ i j c
    exact congrArg (z.stream r κ i j c + ·) (if_congr (and_congr_right fun e => by rw [e]; rfl) rfl rfl)
theorem target_eq (x' : Secrets F Bs Sd Cn EK f) {z z' : w.Draws} (h : z.flip = z'.flip ∧ z.fresh = z'.fresh) :
    Game.target (w := fixedGame kem x w) (z.to _) = Game.target (w := fixedGame kem x' w) (z'.to _) := by
  unfold Game.target
  simp only [Core.Draws.to, h.1, h.2]
  rfl

variable {w} {x : D → Secrets F Bs Sd Cn EK f} (hx : Held cells x) {z : D → w.Draws} (hz : Entries cells z)
include hx
theorem k_fail : Knows cells (3 * wide F) fun d => Game.Fail (w := fixedGame kem (x d) w) (σ.to _) j y := by
  simp only [fail_iff]
  generalize joinsIn (G₀ w kem).plan (σ.mem j) (hear w kem σ j y) = J
  generalize ((σ.mem j).batch, (σ.mem j).out) = n
  refine (((allF (c := 1) fun i => hx.seed n i).bind (f := fun s d i => (s i, (x d).2.1 (n, i, s i),
    (x d).2.2 ((n, J), j, s j, i))) fun s => allF (c := 2) fun i => ((hx.key (n, i, s i)).pair
      (hx.coins ((n, J), j, s j, i))).map (s i, ·)).of_fixes fun d d' e => ?_).mono (by omega)
  have e' := fun i => congrFun e i
  simp only [Prod.mk.injEq] at e'
  simp only [fun i => (e' i).2.1, fun i => (e' i).2.2]
theorem k_jam : Knows cells (2 * (wide F * wide F))
    fun d => Game.Jammed (w := fixedGame kem (x d) w) (σ.to _) j y := by
  simp only [jam_iff]
  generalize seedsIn (G₀ w kem).plan (σ.mem j) (hear w kem σ j y) = sd
  generalize runOf (G₀ w kem).plan (catchUp (G₀ w kem).plan (σ.mem j) (fil w σ y)) = r
  let s₀ (i : F) : Bs := (sd i).getD (Classical.arbitrary _)
  have : wide F ≤ wide F * wide F := Nat.le_mul_self _
  refine (((allF (c := 1) fun i => hx.key (r.1, i, s₀ i)).pair (allFF (c := 1) fun i => allF fun i' =>
    hx.coins (r, i, s₀ i, i'))).of_fixes fun d d' e => ?_).mono (by omega)
  have e1 : ∀ i, ∀ s ∈ sd i, (x d).2.1 (r.1, i, s) = (x d').2.1 (r.1, i, s) := fun i s h => by
    have := congrFun (congrArg Prod.fst e) i
    simpa only [s₀, Option.mem_def.1 h, Option.getD_some] using this
  have e2 : ∀ i i', ∀ s ∈ sd i, (x d).2.2 (r, i, s, i') = (x d').2.2 (r, i, s, i') := fun i i' s h => by
    have := congrFun (congrFun (congrArg Prod.snd e) i) i'
    simpa only [s₀, Option.mem_def.1 h, Option.getD_some] using this
  refine propext (and_congr_right fun _ => exists₂_congr fun i i' => exists_congr fun s => and_congr_right fun h =>
    exists_congr fun s' => and_congr_right fun h' => ?_)
  rw [e1 i s h, e1 i' s' h', e2 i i' s h]
include hz
theorem k_fix (δ : w.Shift) : Knows cells (4 * (wide F * wide F)) fun d => fixOf w kem (x d) (z d) δ := by
  have : wide F ≤ wide F * wide F := Nat.le_mul_self _
  unfold fixOf
  generalize shifted w kem δ = r
  refine Knows.mono (a := 1 * wide F + 1 * (wide F * wide F) + 2 * (1 * wide F)) ?_ (by omega)
  exact (((allF (c := 1) fun i => hx.seed r.1 i).bind (f := fun s d => (s, fun i j => (r.2 j).map fun ek =>
    (kem.encaps ek ((x d).2.2 (r, i, s i, j))).2)) fun s => (allFF (c := 1) fun i => allF fun j =>
      (hx.coins (r, i, s i, j)).map fun m => (r.2 j).map fun ek => (kem.encaps ek m).2).map (s, ·)).pair
    (allB fun κ => allF (c := 1) fun i => hz.weigh r κ i _)).map fun a => (a.1.1, a.1.2, a.2)
theorem fed (a : Fix F Bs K G) (δ : w.Shift) :
    Fed (τ := w.τ) cells (fun d => addressed kem (x d)) fun d => tabsBy w kem a (z d) δ where
  pair n i s := ((hx.key (n, i, s)).map fun u => ((kem.keygen u).1, (n, i, s))).mono one_le_two
  encaps e r i s j := ((hx.coins (r, i, s, j)).map (kem.encaps e)).mono one_le_two
  decaps a t := ((hx.key a).map fun u => kem.decaps (kem.keygen u).2 t).mono one_le_two
  values r i s := ((hz.values r i s).map (· + _)).mono one_le_two
  blind r i s := ((hz.blind r i s).map (· - _)).mono one_le_two
  stream r κ i j c := ((hz.stream r κ i j c).map (· + _)).mono one_le_two
  weigh r κ i y := (hz.weigh r κ i y).mono one_le_two
theorem k_out : Knows (β := Phase.Out F w.τ) cells (110 * (wide F * wide F))
    fun d => Game.out (w := fixedGame kem (x d) w) ((z d).to _) (σ.to _) j y := by
  have := one_le (F := F)
  have : wide F ≤ wide F * wide F := Nat.le_mul_self _
  let n : Phase.Name F f := ((σ.mem j).batch, (σ.mem j).out)
  let tl := if j ∈ w.holds then some (σ.shift.tail.getD w.tail j) else none
  have e : ∀ d, (Game.out (w := fixedGame kem (x d) w) ((z d).to _) (σ.to _) j y : Phase.Out F w.τ) =
      if j ∈ w.base.committee \ w.first ∧ j ∉ σ.corrupt ∧ (j ∉ σ.wiped ∨ (σ.mem j).last = some .gatherKeys) ∧
        ¬ Game.Fail (w := fixedGame kem (x d) w) (σ.to _) j y then
      Phase.round (withK (G₀ w kem).plan (addressed kem (x d))) (tabsBy w kem (fixOf w kem (x d) (z d) σ.shift) (z d)
        σ.shift) ⟨j, fun _ => (x d).1 n j, tl⟩ (σ.mem j) (fil w σ y) else none := fun d =>
    ite_congr rfl (fun _ => (round_seed ..).trans (by rw [← tables_eq]; rfl)) fun _ => rfl
  simp only [e]
  refine Knows.mono (((k_fail kem σ j y hx).pair ((hx.seed n j).pair (k_fix kem hx hz σ.shift))).bind
    (f := fun a d => if j ∈ w.base.committee \ w.first ∧ j ∉ σ.corrupt ∧
      (j ∉ σ.wiped ∨ (σ.mem j).last = some .gatherKeys) ∧ ¬ a.1 then Phase.round
        (withK (G₀ w kem).plan (addressed kem (x d))) (tabsBy w kem a.2.2 (z d) σ.shift) ⟨j, fun _ => a.2.1, tl⟩
        (σ.mem j) (fil w σ y) else none) fun a =>
    knows_ite _ (k_round (fed kem hx hz a.2.2 σ.shift) _ _ _ _) (knows_const _)) (by omega)
/-- The post and the next state of a round on the state σ. -/
theorem k_record : Knows (β := Option (Option (Post F w.τ)) × w.State) cells (112 * (wide F * wide F)) fun d =>
    ((Game.out (w := fixedGame kem (x d) w) ((z d).to _) (σ.to _) j y).map (·.2),
      (Game.record (w := fixedGame kem (x d) w) ((z d).to _) (σ.to _) j y).to w.toCore) := by
  refine (((k_out kem σ j y hx hz).pair (k_jam kem σ j y hx)).of_fixes fun d d' e => ?_).mono (by omega)
  rw [Prod.mk.injEq] at e
  unfold Game.record
  rw [e.1, e.2, hear_eq, hear_eq, fil_eq, fil_eq]
  generalize (Game.out (w := fixedGame kem (x d') w) ((z d').to _) (σ.to _) j y : Phase.Out F w.τ) = o
  rcases o with _ | ⟨m, u⟩ <;> rfl
theorem k_before (ht : ∀ d d', (z d).flip = (z d').flip ∧ (z d).fresh = (z d').fresh) :
    Knows cells (110 * (wide F * wide F))
      fun d => (Game.before (w := fixedGame kem (x d) w) ((z d).to _) (σ.to _) false j y).to w.toCore := by
  refine (k_out kem σ j y hx hz).of_fixes fun d d' e => ?_
  unfold Game.before
  rw [e]
  generalize (Game.out (w := fixedGame kem (x d') w) ((z d').to _) (σ.to _) j y : Phase.Out F w.τ) = o
  rcases o with _ | ⟨m, u⟩
  · rfl
  simp only [Game.goOn, Game.move, target_eq w kem (x d) (x d') (ht d d'), apply_ite (Core.State.to · w.toCore)]
  rfl
/-- A call of H on a stream, and on the coins of a seed. -/
theorem k_stream (r b i j c) : Knows (β := Option (Point F w.τ)) cells 6
    fun d => Game.reply (w := fixedGame kem (x d) w) ((z d).to _) (σ.to _) false (.hashStream r b i j c) := by
  refine (((hx.seed r.1 i).bind (f := fun s d => (s, (x d).2.2 (r, i, s, j))) fun s => (hx.coins _).map (s, ·)).pair
    (((hx.seed r.1 j).bind (f := fun s d => (s, (x d).2.1 (r.1, j, s))) fun s => (hx.key _).map (s, ·)).pair
      ((hz.stream r b i j c).pair (hz.weigh (shifted w kem σ.shift) b i
        (((σ.shift.m.held i).map (·.1)).getD fun _ => none))))).of_fixes fun d d' e => ?_
  simp only [Prod.mk.injEq] at e
  obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5, e6⟩ := e
  simp only [Game.reply, Game.Open, Game.Read, Core.tables, Core.shared, Core.keyOf, Core.pair, withKem, addressed,
    Core.Draws.to, e2, e4, e5]
  simp only [e1, e3]
  erw [e6]
  rfl
theorem k_coins (r i s) : Knows (β := Option ((I → F) × (Fin k → F))) cells 4
    fun d => Game.reply (w := fixedGame kem (x d) w) ((z d).to _) (σ.to _) false (.coins r i s) := by
  refine ((hx.seed r.1 i).pair ((hz.values r i s).pair ((hz.blind r i s).pair (hz.weigh (shifted w kem σ.shift) false i
    (((σ.shift.m.held i).map (·.1)).getD fun _ => none))))).of_fixes fun d d' e => ?_
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3, e4⟩ := e
  simp only [Game.reply, Game.Read, Core.tables, withKem, Core.Draws.to, e1, e2, e3]
  erw [e4]
  rfl
omit hx hz
theorem step_other (x x' : Secrets F Bs Sd Cn EK f) (z z' : w.Draws) :
    (Game.step (w := fixedGame kem x w) (z.to _) (σ.to _) false (.corrupt j)).to w.toCore =
      (Game.step (w := fixedGame kem x' w) (z'.to _) (σ.to _) false (.corrupt j)).to w.toCore ∧
    ∀ t, (Game.step (w := fixedGame kem x w) (z.to _) (σ.to _) false (.fix t)).to w.toCore =
      (Game.step (w := fixedGame kem x' w) (z'.to _) (σ.to _) false (.fix t)).to w.toCore := by
  refine ⟨?_, fun t => ?_⟩ <;> simp only [Game.step, apply_ite (Core.State.to · w.toCore)]
  · refine ite_congr rfl (fun _ => rfl) fun _ => ite_congr rfl (fun _ => ?_) fun _ => rfl
    unfold Game.clean
    rw [show (σ.to (fixedGame kem x w).toCore).shift.tail = σ.shift.tail from rfl,
      show (σ.to (fixedGame kem x' w).toCore).shift.tail = σ.shift.tail from rfl]
    cases σ.shift.tail <;> rfl
  · rfl
end Seed.Lz.ER.Sim
