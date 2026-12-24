import Ml87.Glaze.Game.Proof.Untested.PoolSteps
import Ml87.Glaze.Common.Tools.GaussTail
-- A copy of `Glaze.Game.Proof.Untested.PoolPrepare` at the constants of ML-DSA-87.
/-! # One pool: from Join to Commit -/
noncomputable section
namespace Glaze.Game.Untested.Proof.OnePool
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly Common.Subgaussian Function Classical JointTest Glaze.Game.Run
open Finset hiding image pi
variable {Γ : Setting} {α β : Type} {κ : Duties} {P : Probe Γ} {g : Table Γ} {k : Public} {d : Deal Γ.ρ} {K : Party Γ.ρ → Party Γ.ρ → B32} {id : B32}

/-- The entry of a cheater. -/
def blank : Entry := ⟨0, 0, 0, 0⟩
/-- The cheaters have entered zeros, and the pool follows the plan. -/
structure Planned (P : Probe Γ) (k : Public) (d : Deal Γ.ρ) (K : Party Γ.ρ → Party Γ.ρ → B32) (Q : Plan Γ) : Prop where
  (k : Q.k = k) (d : Q.d = d) (K : Q.K = K) (zero : ∀ l ∈ P.C, ∀ n, (Q.e l n).1 = blank)
/-- Each statement on record meets the relation. -/
def Recorded (Q : Plan Γ) (p : Pool Γ) : Prop := ∀ x : Claimed Γ, p.proved x ≠ none →
  ∃ r, (Q.e x.2.1 x.1).1.Proves Γ.ρ (Q.ω x.1 x.2.1) x.2.2.2.1 r (x.2.2.2.2 - Q.u x.1 x.2.1)
def Tied (P : Probe Γ) (Q : Plan Γ) (id : B32) (z : Pools Γ) : Prop := ∃ p, z id = some p ∧ Follows (job P id) Q p ∧ Recorded Q p
theorem Tied.ideal {Q : Plan Γ} {z} (t : Tied P Q id z) : (Run.ideal g (· ∈ P.C) (job P id) Q).I z := let ⟨p, e, f, _⟩ := t; ⟨p, e, f⟩
theorem each_cast {m m' : ℕ} (h : m = m') (p : PMF α) : each m' (fun _ => p) = (each m fun _ => p).map (· ∘ Fin.cast h.symm) := by
  subst h; exact (PMF.map_id _).symm
theorem bind_coord {m : ℕ} (p : Fin m → PMF α) (i : Fin m) (f : α → PMF β) : (each m p).bind (fun x => f (x i)) = (p i).bind f :=
  ext_mean fun F => by rw [mean_bind, mean_bind]; exact Gauss.mean_each_coord p i fun a => mean (f a) F
theorem bind_tossed (i : Party Γ.ρ) (f : Twist Γ.R → PMF β) : (tossed Γ.ρ Γ.R).bind (fun ω => f (ω i)) = Γ.R.twist.bind f := by
  rw [tossed, indep, PMF.bind_map]
  exact bind_coord (fun _ => Γ.R.twist) (Fintype.equivFin _ i) f
theorem mem_C {l : Party Γ.ρ} : l ∈ P.C ↔ l ≠ P.i ∧ l ∈ P.S := mem_erase
section Check
variable {z : Pools Γ} {p : Pool Γ} {l : Party Γ.ρ} (hp : z id = some p)
include hp
theorem check_join {S B} (h : p.set = S ∧ p.blocks = B ∧ l ∈ S ∧ l ∉ p.joined) :
    fixed g (check (some l) (.join id S B) z) = .pure (true, update z id (some { p with joined := insert l p.joined })) := by
  rw [fixed_check, poolFor_some (x := .join id S B) hp]
  simp only [Option.elim_some, served, Pool.serve, if_pos h, Pg.pure_eq, fixed_ret, PMF.pure_map, Ask.pool]
theorem check_enter {E} (h : l ∈ p.joined ∧ p.entries l = none) :
    fixed g (check (some l) (.enter id E) z) = .pure ((), update z id (some { p with entries := update p.entries l (some E) })) := by
  rw [fixed_check, poolFor_some (x := .enter id E) hp]
  simp only [Option.elim_some, served, Pool.serve, if_pos h, Pg.pure_eq, fixed_ret, PMF.pure_map, Ask.pool]
theorem check_tag : fixed g (check (some l) (.tag id) z) = .pure (p.tag, z) := by
  rw [fixed_check, poolFor_some (x := .tag id) hp]
  simp only [Option.elim_some, served, Pool.serve, Pg.pure_eq, fixed_ret, PMF.pure_map, Ask.pool]
  rw [← hp, update_eq_self]
theorem check_toss (h : p.tag = none ∧ ∀ l ∈ p.set, p.entries l ≠ none) : fixed g (check none (.toss id) z) =
    (Common.unif Dig).map fun t => ((), update z id (some { p with tag := some t })) := by
  rw [fixed_check, poolFor_some (x := .toss id) hp]
  simp only [Option.elim_some, served, Pool.serve, if_pos h, fixed_map, PMF.map_comp]
  exact congrArg _ (PMF.bind_pure _)
end Check
theorem trust_enter (l E z) : trust κ (calls P g l) (.inr (.enter id E)) z = fixed g (check (some l) (.enter id E) z) := rfl
theorem bind_coin {S : Finset (Party Γ.ρ)} (same : Γ.row #S = Γ.ρ) (some : S.Nonempty) (f : Score → PMF β) :
    (Γ.ρ.coin.bind fun E => f E.1) = (sharing S).bind fun u => f (∑ l ∈ S, u l) := by
  have e := sharing_eq some
  rw [same] at e
  exact (PMF.bind_map _ (fun E : ℤ × Bool => (E.1 : Score)) f).symm.trans (e ▸ PMF.bind_map ..)
/-- The pool while the cheaters join, up to the party with the number `m`. -/
def Joining (P : Probe Γ) (E : ℕ → Option Entry) (m : ℕ) (p : Pool Γ) : Prop :=
  p.set = P.S ∧ p.blocks = 1 ∧ p.tag = none ∧ p.twists = (fun _ => none) ∧ p.shares = (fun _ => none) ∧ p.proved = (fun _ => none) ∧
    P.i ∈ p.joined ∧ p.entries P.i = some E ∧
    ∀ l ∈ P.C, if l.val < m then l ∈ p.joined ∧ p.entries l = some fun _ => some blank else l ∉ p.joined ∧ p.entries l = none
theorem run_joins {E s z p} (hp : z id = some p) (h : Joining P E 0 p) : ∃ v z', run κ P g
    (forMembers P.C () fun l => do let _ ← Probe.desk κ l (.join id P.S 1); Probe.desk κ l (.enter id fun _ => some ⟨0, 0, 0, 0⟩)) (s, z) =
      .pure (some v, s, z') ∧ ∃ p', z' id = some p' ∧ Joining P E Γ.ρ.N p' := by
  have key := run_each (κ := κ) (P := P) (g := g) (fun l => if l ∈ P.C then (do
      let _ ← Probe.desk κ l (.join id P.S 1); Probe.desk κ l (.enter id fun _ => some ⟨0, 0, 0, 0⟩)) else pure ())
    (fun m w => w.1 = s ∧ ∃ p, w.2 id = some p ∧ Joining P E m p) (w := (s, z)) ?_ ⟨rfl, p, hp, h⟩
  · obtain ⟨v, ⟨_, z'⟩, e, rfl, r⟩ := key
    exact ⟨v, z', e, r⟩
  clear hp h
  rintro l ⟨s', z⟩ ⟨es, p, hp, a, b, c, t, u, pv, j, en, all⟩
  obtain rfl : s = s' := es.symm
  split_ifs with hl
  · have own := all l hl
    rw [if_neg (lt_irrefl _)] at own
    refine ⟨(), (s, update z id (some { p with joined := insert l p.joined, entries := update p.entries l (some fun _ => some blank) })), ?_,
      rfl, _, update_self .., a, b, c, t, u, pv, mem_insert_of_mem j, (update_of_ne (mem_C.1 hl).1.symm ..).trans en, fun l' hl' => ?_⟩
    · rw [run_det (desk_det (check_join hp ⟨a, b, (mem_C.1 hl).2, own.1⟩)),
        desk_det (check_enter (p := { p with joined := insert l p.joined }) (update_self id _ _) ⟨mem_insert_self .., own.2⟩), update_idem]
      rfl
    · by_cases e : l' = l
      · subst e; simp
      · have := all l' hl'
        have lt : l'.val < l.val + 1 ↔ l'.val < l.val := by have := Fin.val_ne_of_ne e; omega
        simpa only [lt, mem_insert, e, false_or, update_of_ne e] using this
  · refine ⟨(), _, rfl, rfl, p, hp, a, b, c, t, u, pv, j, en, fun l' hl' => ?_⟩
    have lt : l'.val < l.val + 1 ↔ l'.val < l.val := by have := Fin.val_ne_of_ne (show l' ≠ l from fun e => hl (e ▸ hl')); omega
    simpa only [lt] using all l' hl'

variable {rest : Dig × Block Γ (Pad 11) → Probe.Net κ Γ β} {G : Run.Listed → Twist Γ.R → Score → Drawn → PMF (Option β)}
/-- After Commit, the rest of the program reads entry, twist, coin and nonce of one attempt. -/
def Reads₁ (P : Probe Γ) (g : Table Γ) (k : Public) (d : Deal Γ.ρ) (K : Party Γ.ρ → Party Γ.ρ → B32) (id : B32) (rest : Dig × Block Γ (Pad 11) → Probe.Net κ Γ β)
    (G : Run.Listed → Twist Γ.R → Score → Drawn → PMF (Option β)) : Prop := ∀ Q, Planned P k d K Q → ∀ sd y w,
  At (job P id) Q P.i 0 (.committed (g.G (.padCommit id P.i 0 sd))) w.1 → Drew (job P id) 0 sd y w.1 → Tied P Q id w.2 →
  (run κ P g (rest (g.G (.padCommit id P.i 0 sd), fun n => cells (image k.1.2 (y n).2) + g.G (.cellPad id P.i 0 sd n))) w).map (·.1) =
    G (Q.e P.i (number 0 P.n)) (Q.ω (number 0 P.n) P.i) (∑ l ∈ P.S, Q.u (number 0 P.n) l) (y P.n)
theorem commit_law (same : Γ.row #P.S = Γ.ρ) (mem : P.i ∈ P.S) (h : Reads₁ P g k d K id rest G) {Q} (pl : Planned P k d K Q) {w : Site Γ}
    (hs : At (job P id) Q P.i 0 .fresh w.1) (tied : Tied P Q id w.2) :
    (run κ P g (P.step (.commit id 0) (fun | .commit cm padded => some (cm, padded) | _ => none) >>= rest) w).map (·.1) =
      (committed Γ.ρ k.1.2 (Γ.Δ.rest d P.S P.i) (Q.e P.i (number 0 P.n)) (Q.ω (number 0 P.n) P.i)).bind
        (G (Q.e P.i (number 0 P.n)) (Q.ω (number 0 P.n) P.i) (∑ l ∈ P.S, Q.u (number 0 P.n) l)) := by
  have c := step_commit (serves_trust (κ := κ) ((Run.ideal g (· ∈ P.C) (job P id) Q).serves P.i mem _ tied.ideal)) (b := 0) one_pos hs
  rw [nonces, show Γ.row #(job P id).S = Γ.ρ from same] at c
  rw [← pl.k, ← pl.d, ← bind_coord (fun n => committed Γ.ρ Q.k.1.2 (Γ.Δ.rest Q.d P.S P.i) (Q.e P.i (number 0 n)) (Q.ω (number 0 n) P.i)) P.n,
    run_seq, run_step, PMF.bind_map, PMF.map_bind]
  refine Cpl.eq (c.bind ?_)
  rintro ⟨_, s, _⟩ y ⟨sd, rfl, a, dr, rfl⟩
  refine Coupled.of_eq ?_
  rw [pl.k]
  exact h Q pl sd y (s, w.2) a dr tied
theorem prepare_law (size : #P.S = Γ.ρ.T') (same : Γ.row #P.S = Γ.ρ) (ls : Γ.Δ.listed P.S) (mem : P.i ∈ P.S) (few : 1 * Γ.ρ.K < 2 ^ 16)
    (h : Reads₁ P g k d K id rest G) {w : Site Γ} (fresh : Fresh P k d K id w) :
    (run κ P g (P.prepare κ id >>= rest) w).map (·.1) = (each Γ.ρ.K fun _ => listed (Γ.Δ.shape #P.S (Γ.Δ.rest d P.S P.i))).bind fun e =>
      Γ.R.twist.bind fun t => Γ.ρ.coin.bind fun E => (committed Γ.ρ k.1.2 (Γ.Δ.rest d P.S P.i) (e P.n) t).bind fun y =>
        if ∀ m, (e m).1.Fits then G (e P.n) t E.1 y else .pure none := by
  obtain ⟨s, z⟩ := w
  obtain ⟨ap, new, free⟩ := fresh
  change Approved (job P id) k d K P.i s at ap
  change s.2.1.pools id = none at new
  have lt : number 0 P.n < 1 * Γ.ρ.K := number_lt (J := job P id) one_pos P.n
  have pf : poolFor z (.join id P.S 1) = some { set := P.S, blocks := 1 } := by
    rw [poolFor, if_pos ⟨size.trans (congrArg Row.T' same).symm, few⟩, show z id = none from free]; rfl
  rw [each_cast (one_mul Γ.ρ.K), PMF.bind_map, Probe.prepare]
  simp only [bind_assoc]
  rw [run_seq, run_step, show kstep κ (calls P g P.i) P.i (.join id P.S 1) s z = step (trust κ (calls P g P.i)) P.i (.inr (.join id P.S 1)) s z from rfl,
    step_join new mem ls, show trust κ (calls P g P.i) (.inr (.join id P.S 1)) z = _ from asks_pool pf]
  simp only [served, Pool.serve, mem, notMem_empty, not_false_eq_true, and_self, if_true, Pg.pure_eq, fixed_ret, PMF.pure_map, PMF.pure_bind,
    ap.key, rest_heldBy, Ask.pool, PMF.map_bind, PMF.bind_bind]
  refine congrArg _ (funext fun e => ?_)
  have fits : (∀ m, ((e ∘ Fin.cast (one_mul Γ.ρ.K).symm) m).1.Fits) ↔ ∀ m, (e m).1.Fits :=
    ⟨fun f m => f (Fin.cast (one_mul _) m), fun f m => f _⟩
  simp only [Function.comp_apply (f := fun e : Fin Γ.ρ.K → Run.Listed => _), fits]
  split_ifs with fit
  swap
  · simp only [PMF.pure_map, PMF.pure_bind, Option.elim_none, PMF.bind_const]
  have en : (e ∘ Fin.cast (one_mul Γ.ρ.K).symm) P.n = e ⟨_, lt⟩ := congrArg e (Fin.ext (by simp [number]))
  rw [en, trust_enter, check_enter (update_self ..) ⟨mem_insert_self .., rfl⟩]
  simp only [PMF.pure_map, PMF.pure_bind, update_idem, Option.elim_some]
  obtain ⟨_, z₁, e₁, p, hp, a, b, c, tw, sh, pv, j, own, all⟩ := run_joins (κ := κ) (g := g) (P := P) (E := fun n => (numbered e n).map (·.1))
    (p := { set := P.S, blocks := 1, joined := insert P.i ∅, entries := update (fun _ => none) P.i (some fun n => (numbered e n).map (·.1)) })
    (update_self id _ z) ⟨rfl, rfl, rfl, rfl, rfl, rfl, mem_insert_self .., by simp, fun l hl => by
      have := (mem_C.1 hl).1
      simp [this]⟩
  replace all (l) (hl : l ∈ P.C) : l ∈ p.joined ∧ p.entries l = some fun _ => some blank := by simpa using all l hl
  have each {X : Party Γ.ρ → Prop} (hi : X P.i) (hC : ∀ l ∈ P.C, X l) : ∀ l ∈ P.S, X l := fun l hl => by
    by_cases e : l = P.i
    exacts [e ▸ hi, hC l (mem_C.2 ⟨e, hl⟩)]
  rw [run_det e₁, run_seq, run_desk,
    check_toss hp ⟨c, a ▸ each (by simp [own]) fun l hl => by simp [(all l hl).2]⟩, PMF.map_comp, PMF.bind_map, PMF.map_bind]
  refine (congrArg (PMF.bind _) (funext fun t => ?_)).trans (PMF.bind_const ..)
  have tag : calls P g P.i (.inr (.tag id)) (update z₁ id (some { p with tag := some t })) =
      .pure (some t, update z₁ id (some { p with tag := some t })) := check_tag (update_self ..)
  change PMF.map _ (run κ P g _ (_, update z₁ id (some { p with tag := some t }))) = _
  dsimp only
  rw [step_then (kstep_ready (p := { set := P.S, blocks := 1 }) ?e rfl tag)]
  case e => simp
  dsimp only [Option.elim_some]
  rw [run_early (id := id) (S := P.S) _ withTwist (fun p c x _ => twist_early g (1 * Γ.ρ.K) p c x) _ _ (by simp [a]),
    ← bind_tossed P.i, ← bind_coord (fun _ : Fin (1 * Γ.ρ.K) => tossed Γ.ρ Γ.R) ⟨_, lt⟩]
  refine congrArg _ (funext fun ω => ?_)
  rw [run_early (id := id) (S := P.S) _ withShares (fun p c x e => e ▸ shares_early g (1 * Γ.ρ.K) p c x) _ _ (by simp [a, withTwist]),
    bind_coin same ⟨_, mem⟩ fun E => (committed Γ.ρ k.1.2 (Γ.Δ.rest d P.S P.i) (e ⟨_, lt⟩) (ω ⟨_, lt⟩ P.i)).bind
      fun y => G (e ⟨_, lt⟩) (ω ⟨_, lt⟩ P.i) E y,
    ← bind_coord (fun _ : Fin (1 * Γ.ρ.K) => sharing P.S) ⟨_, lt⟩]
  refine congrArg _ (funext fun u => ?_)
  let Q : Plan Γ := ⟨k, d, K, t, fun l n => if l = P.i then (numbered e n).getD (blank, 0) else (blank, 0),
    fun n => (numbered ω n).getD (ω ⟨_, lt⟩), fun n => (numbered u n).getD 0⟩
  simp only [update_self, update_idem, Option.map_some]
  refine (commit_law same mem h (Q := Q) ⟨rfl, rfl, rfl, fun l hl n => by simp [Q, (mem_C.1 hl).1]⟩
    ⟨⟨ap.pub, ap.approved, rfl, ap.pair, fun n lt => ?_⟩, _, update_self .., rfl, fun _ _ => rfl⟩
    ⟨withShares u (withTwist ω { p with tag := some t }), update_self ..,
      ⟨a, b, each j fun l hl => (all l hl).1, rfl, fun l hl n lt => ?_, fun n lt => ?_, fun n lt => ?_⟩, fun x h => (h (congrFun pv x)).elim⟩).trans ?_
  · replace lt : n < Γ.ρ.K := by simpa [job] using lt
    simp [Q, job, numbered, lt]
  · replace lt : n < Γ.ρ.K := by simpa [job] using lt
    refine each (X := fun l => (p.entries l).bind (· n) = some (Q.e l n).1) ?_ (fun l hl => ?_) l hl
    · simp [Q, own, numbered, lt]
    · simp [Q, (all l hl).2, (mem_C.1 hl).1]
  · replace lt : n < Γ.ρ.K := by simpa [job] using lt
    simp [withShares, withTwist, filled, tw, Q, numbered, lt]
  · replace lt : n < Γ.ρ.K := by simpa [job] using lt
    simp [withShares, withTwist, filled, sh, Q, numbered, lt]
  · simp only [Q, numbered, dif_pos lt, if_true, Option.getD_some]

end Glaze.Game.Untested.Proof.OnePool
