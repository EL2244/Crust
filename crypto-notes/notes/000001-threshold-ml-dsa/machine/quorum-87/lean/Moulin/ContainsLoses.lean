import Moulin.Contains
import Moulin.Loses
/-! Controls: the machine fixedKey loses the games with a clock and with quantum queries with chance 1 and the flag down, and its twin, whose key
generation reports nothing, does not lose to the same play. No theorem on security uses them. -/
namespace Threshold.Moulin.Contains
open Skel Skel.Q Skel.Dist Lang Orc Classical Control LazyTools
open E2E (Y advMLWE succSTM)
variable {W : Num → Com}

/-- The tests at the end, with a set flag counted as a loss of the adversary. -/
noncomputable def down {σ : Type} (m : Machine XQ σ) (W : Num → Com) (r : Forgery × World σ) : Orc Bool :=
  if r.2.flag then .ret false else won m W r.2 Fips.verify r.1
noncomputable def downT {σ : Type} (m : Machine XQ σ) (W : Num → Com) (C : Clock) (r : Forgery × World σ × Time) : Orc Bool :=
  if r.2.1.flag then .ret false else wonT m W C Fips.verify r.1 r.2
/-- forger, on the coins z. -/
def forgerOn (W : Num → Com) (p : Id) (M z : Octets) : Adv XQ :=
  keysOf p.1 (.ask (.start p .keygen 0 0 0 [] z) fun _ =>
    (asXof (zeroHead M.nat)).map fun ct => (oct zeroKey, M, oct (ct ++ zeroTail))) (List.range (W p.1).N)
theorem forger_zeroed (p : Id) (M : Octets) : (forger W p M).mapQ zeroed = forgerOn W p M (.replicate 8 0) := by
  have x : ∀ {α : Type} (T : Orc α) (f : α → Forgery), ((asXof T).map f).mapQ zeroed = (asXof T).map f := fun T f => by
    induction T with
    | ret a => rfl
    | coin d k ih => exact congrArg (Prog.coin d) (funext ih)
    | ask q k ih =>
      simp only [asXof, Prog.map, Prog.bind, Prog.mapQ, zeroed] at ih ⊢
      refine congrArg (Prog.ask _) (funext fun a => ?_)
      cases a
      · exact ih _
      · exact congrArg (Prog.coin (Dist.zero : Dist Empty)) (funext fun b => b.elim)
  have k : ∀ d (k : Adv XQ) l, (keysOf d k l).mapQ zeroed = keysOf d (k.mapQ zeroed) l := fun d k l => by
    induction l with
    | nil => rfl
    | cons j l ih => simp only [keysOf, Prog.mapQ, zeroed, ih]
  simp only [forger, forgerOn, k, Prog.mapQ, x, zeroed, List.nil_append]
attribute [local irreducible] oct zeroTail Fips.verify in
theorem dated_under (hW : ∀ d, (W d).Fit) {p : Id} (hp : Honest W p) (M z : Octets) (hM : M.nat ≠ []) (O : Oracle) :
    (under O (((forgerOn W p M z).via (step fixedKey W) (start _)).bind fun r =>
      if r.2.flag then .ret false else won fixedKey W r.2 Fips.verify r.1)).E ind = 1 := by
  refine keys_on _ _ ⟨rfl, rfl, rfl⟩ fun w f k => ?_
  obtain ⟨ek, e1⟩ := Option.isSome_iff_exists.1 (k p.2 (.inl (List.mem_range.2 hp.1)))
  obtain ⟨r, e2⟩ := mapM_some (f := fun i => w.ek (p.1, i)) fun i m => k i (.inl m)
  obtain ⟨ct, g⟩ : ∃ ct, Gives O (zeroHead M.nat) ct := ⟨_, (hash_gives O ..).bind ((hash_gives O ..).bind (hash_gives O ..))⟩
  obtain ⟨v, gv, nv⟩ := verify_zero O _ _ hM g
  have bc : IsBytes (ct ++ zeroTail) := fun x m => (List.mem_append.1 m).elim
    (by rw [g.unique ((hash_gives O ..).bind ((hash_gives O ..).bind (hash_gives O ..)))]; exact stream_lt _ _ _ _ x)
    fun m => of_decide_eq_true (List.all_eq_true.1 (by decide +kernel : zeroTail.all (· < 256) = true) x m)
  have bk : IsBytes zeroKey := fun x m => by rw [List.eq_of_mem_replicate m]; decide
  have e1 : w.ek p = some ek := e1
  rw [Prog.via]
  simp only [step, World.input, World.comDescr, e1, e2, Option.map_some, if_pos hp, World.run, fixedKey, if_true]
  rw [Prog.map, Prog.bind, Prog.bind, via_mapped, Prog.map, bind_assoc', gives_under ((via_xof g).bind (y := true) ?_), ind_true]
  have o : orderly ([.commit (5 :: zeroKey, []), .reply [] []] : Events) := by simp [orderly]
  simp only [Prog.bind, f.1, f.2.1, f.2.2, o, not_true, decide_false, List.any, Ev.isFault, Bool.or_false, Bool.false_eq_true, if_false]
  refine wins hW rfl (by simp) (by simp) ?_ ⟨_, List.mem_singleton_self _, rfl, ?_⟩ (by dsimp only; rw [oct_nat bk, oct_nat bc]; exact gv) nv
  · rw [if_neg (by simp)]; nofun
  · rw [oct_nat bk]; exact List.take_of_length_le (l := 5 :: zeroKey) (by rw [List.length_cons, zeroKey, List.length_replicate])
/-- **A known key loses the game with a clock**, at each clock with a lifetime. -/
theorem fixedKey_clock (hW : ∀ d, (W d).Fit) {p : Id} (hp : Honest W p) (M : Octets) (hM : M.nat ≠ []) (C : Clock) (l : 0 < C.life) :
    1 ≤ (((((forger W p M).mapQ .base).via (stepT fixedKey W C) (start _, {})).bind (downT fixedKey W C)).run (lazy (MM.univ Y)) []).Pr (·.1) := by
  have a : ((((forgerOn W p M (.replicate 8 0)).via (step fixedKey W) (start _)).bind (down fixedKey W)).run (lazy (MM.univ Y)) []).Pr (·.1) = 1 :=
    (lazy_eq_of_under E2E.PF.univ_ne _ (.ret true) [] ind ind fun O _ => by rw [under_ret, ind_true]; exact dated_under hW hp M _ hM O).trans
      (by simp only [Prog.run, E_pure, ind_true])
  have b := fun o : Step (Table XQ Y) XQ Y => flat_le (W := W) C (get := id) (put := fun _ x => x) (sd := step fixedKey W) (fun _ => fixedKey)
    (fun _ _ _ => rfl) o (fin := down fixedKey W) (fin' := downT fixedKey W C)
    (fun a w t u => by unfold down downT; dsimp only; split; exact Rat.le_refl; exact won_le _ C _ o a w t u)
    ((forger W p M).mapQ .base) (start _) {} 0 [] (budget_up (budget_none _)) l (Nat.le_refl _)
  rw [show ({} : Time).now = 0 from rfl, flat_base C (up := .base) (get := id) (cmd := id) fun _ => rfl] at b
  rw [← a, ← forger_zeroed]
  exact b _
/-- **It loses the games with quantum queries**, on each register. -/
theorem fixedKey_quantum (hW : ∀ d, (W d).Fit) {p : Id} (hp : Honest W p) (M : Octets) (hM : M.nat ≠ []) (R : Reg XQ Y) (C : Clock) (l : 0 < C.life) :
    (((((QP.ofProg (forger W p M) : QAdv R).den asXof).via (step fixedKey W) (start _)).bind (down fixedKey W)).run (lazy (MM.univ Y)) []).Pr (·.1) = 1 ∧
    1 ≤ (((((QP.ofProg ((forger W p M).mapQ .base) : QP R _ _ _).den fun U => (asXof U).mapQ .base).via (stepT fixedKey W C) (start _, {})).bind
      (downT fixedKey W C)).run (lazy (MM.univ Y)) []).Pr (·.1) := by
  have a := quantum_contains R (up := id) (st := step fixedKey W) (fun _ _ => rfl) (start _) (down fixedKey W) (forger W p M)
  simp only [mapQ_id] at a
  exact ⟨a.trans (fixedKey_loses hW hp M hM), by
    rw [quantum_contains R (up := .base) (st := stepT fixedKey W C) fun _ _ => rfl]; exact fixedKey_clock hW hp M hM C l⟩

/-- A machine that runs the program, but for key generation, which replies nothing. -/
noncomputable def noKey : Machine XQ Store := { codeMachine JCode.entry with
  exec e s x := if e = .keygen then .ret [.reply [] []] else (codeMachine JCode.entry).exec e s x }
def later {Q : Type} : Cmd Q → Nat | .call .. => 1 | _ => 0
def Unborn (w : World Store) : Prop := ∀ P ∈ w.procs, P.task.e = .keygen → P.store.1.head? ≠ some 5
theorem unborn_step {w : World Store} (h : Unborn w) {c : Cmd XQ} (n : later c ≤ 0) : Rets (fun r => Unborn r.2) (step noKey W w c) := by
  cases c <;> simp only [step]
  case xof => exact fun _ => h
  case make => split; exact fun _ _ => rets_map _ fun _ => h; exact h
  case claim => simp only [Rets]; split <;> exact h
  case call => cases n
  case copy j kg =>
    exact fun P m => (List.mem_append.1 m).elim (h P) fun m => h P (List.mem_of_getElem? (Option.mem_toList.1 (List.mem_filter.1 m).1))
  case start p e d a b inp z =>
    split
    · split
      · by_cases k : e = .keygen
        · subst k
          refine fun P m => (List.mem_append.1 m).elim (h P) fun m _ => ?_
          rw [List.mem_singleton.1 m]
          show (List.replicate a 0).head? ≠ some 5
          cases a <;> simp [List.replicate]
        · exact rets_map _ fun _ P m => (List.mem_append.1 m).elim (h P) fun m e => by rw [List.mem_singleton.1 m] at e; exact absurd e k
      · exact h
    · exact h
  all_goals (split; exact rets_map _ fun _ => h; exact h)
theorem kept_via {S T F : Type} {I : S → Prop} {st : S → T → Orc (Ans × S)} {f : T → Nat} (h : ∀ s c, I s → f c ≤ 0 → Rets (fun r => I r.2) (st s c))
    (A : Prog T Ans F) : ∀ s, I s → A.Budget f 0 → Rets (fun r => I r.2) (A.via st s) := by
  induction A with
  | ret a => exact fun _ i _ => i
  | coin d k ih => exact fun s i b y z => ih y s i (b y z)
  | ask c k ih => exact fun s i b => (h s c i b.1).bind fun r j => ih _ _ j ((b.2 _).mono (Nat.sub_le ..))
theorem none_won {S ρ : Type} {I : S → Prop} {T : Orc S} (h : Rets I T) {fin : S → Orc Bool} (f : ∀ s, I s → fin s = .ret false) (o : Step ρ XQ Y) (u : ρ) :
    ((T.bind fin).run o u).Pr (·.1) ≤ 0 := by
  unfold Pr
  rw [Prog.E_run_bind, ← E_zero (T.run o u)]
  exact h.E_mono o u fun r i => by rw [f _ i]; simp [Prog.run]
theorem unborn_not {w : World Store} (h : Unborn w) (pk : Bytes) : ¬ w.Born noKey pk := fun ⟨P, m, e, k⟩ => h P m e (by
  have k : P.store.1.take _ = 5 :: pk := k
  cases z : P.store.1 with
  | nil => simp [z] at k
  | cons a l => rw [z, List.take_succ_cons] at k; rw [(List.cons.inj k).1]; rfl)
theorem forger_early (p : Id) (M : Octets) : (forger W p M).Budget later 0 := by
  have := (budget_keys (c := later) (d := p.1) (a := 0) (b := 0) (n := 0) (k := .ask (.start p .keygen 0 0 0 [] []) fun _ =>
    (asXof (zeroHead M.nat)).map fun ct => (oct zeroKey, M, oct (ct ++ zeroTail))) (fun _ => rfl) (fun _ _ => rfl) (List.range (W p.1).N)).2
    ⟨Nat.le_refl _, fun _ => budget_xof (fun _ => rfl) (free_budget _)⟩
  simpa only [Nat.add_zero, Nat.zero_mul, forger] using this
theorem noKey_early (A : Adv XQ) (b : A.Budget later 0) (C : Clock) (o : Step (Table XQ Y) XQ Y) :
    (((A.via (step noKey W) (start _)).bind (down noKey W)).run o []).Pr (·.1) ≤ 0 ∧
    ((((A.mapQ .base).via (stepT noKey W C) (start _, {})).bind (downT noKey W C)).run o []).Pr (·.1) ≤ 0 := by
  have z : Unborn (start Store) := fun _ m => absurd m List.not_mem_nil
  refine ⟨none_won (I := fun r : Forgery × World Store => Unborn r.2) (kept_via (I := Unborn) (st := step noKey W) (f := later)
      (fun _ _ i n => unborn_step i n) A _ z b) (fin := down noKey W) (fun r i => ?_) o [],
    none_won (I := fun r : Forgery × World Store × Time => Unborn r.2.1) (kept_via (I := fun s : World Store × Time => Unborn s.1) (f := paid later)
      (st := stepT noKey W C) (fun s c i n => ?_) (A.mapQ .base) (start _, {}) z (budget_up b)) (fin := downT noKey W C) (fun r i => ?_) o []⟩
  · unfold down won; split; rfl; rw [if_neg fun z => unborn_not i _ z.2.1]
  · cases c with
    | tick d => exact i
    | base c => cases c <;> first | exact (unborn_step i (by exact n)).map fun _ => id | cases n
  · unfold downT wonT; split; rfl; rw [if_neg fun z => unborn_not i _ z.2.1]
/-- **The twin does not lose to this play**, with or without a clock. -/
theorem noKey_stands (p : Id) (M : Octets) (C : Clock) :
    ((((forger W p M).via (step noKey W) (start _)).bind (down noKey W)).run (lazy (MM.univ Y)) []).Pr (·.1) ≤ 0 ∧
    (((((forger W p M).mapQ .base).via (stepT noKey W C) (start _, {})).bind (downT noKey W C)).run (lazy (MM.univ Y)) []).Pr (·.1) ≤ 0 :=
  noKey_early _ (forger_early p M) C _
/-- Nor in the games with quantum queries. -/
theorem noKey_quantum (p : Id) (M : Octets) (R : Reg XQ Y) (C : Clock) :
    (((((QP.ofProg (forger W p M) : QAdv R).den asXof).via (step noKey W) (start _)).bind (down noKey W)).run (lazy (MM.univ Y)) []).Pr (·.1) ≤ 0 ∧
    (((((QP.ofProg ((forger W p M).mapQ .base) : QP R _ _ _).den fun U => (asXof U).mapQ .base).via (stepT noKey W C) (start _, {})).bind
      (downT noKey W C)).run (lazy (MM.univ Y)) []).Pr (·.1) ≤ 0 := by
  have a := quantum_contains R (up := id) (st := step noKey W) (fun _ _ => rfl) (start _) (down noKey W) (forger W p M)
  simp only [mapQ_id] at a
  exact ⟨a ▸ (noKey_stands p M C).1, by
    rw [quantum_contains R (up := .base) (st := stepT noKey W C) fun _ _ => rfl]; exact (noKey_stands p M C).2⟩
/-- **The play is within the premises of the statements**: three queries, 2N + 1 moves, N set-ups and one start. -/
theorem forger_moves (hW : ∀ d, (W d).Fit) (p : Id) (M : Octets) :
    Moves id (forger W p M) 3 (2 * (W p.1).N + 1) (W p.1).N 1 1 ∧ 2 * (W p.1).N + 1 ≤ 2 ^ 59 :=
  have b := (forger_budget (W := W) p M).1
  ⟨⟨b.1, b.2.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2⟩, by have := (hW p.1).2.2.2.1; omega⟩
/-- **Secure bounds each play with these budgets.** -/
theorem secure_case {code red} (h : Secure code red) (A : Adv XQ)
    (q n k r g : Nat) (γ : Rat) (hW : ∀ d, (W d).Fit) (hγ : Spread γ) (hq : q ≤ 2 ^ 252) (hn : n ≤ 2 ^ 59) (b : Moves id A q n k r g) :
    let all := q + 2 ^ 33 * (n + 1)
    let B := red W A n k r g
    succ (codeMachine code) W Fips.verify A ≤
      21 / 20 * (g * (34 / 25 * (advMLWE B.dist + succSTM B.solve) + 1 / 2 ^ 259 + seeds all n) + advKem k r B.kem + delta γ all n (k * r)) :=
  (h W A q n k r g γ hW hγ hq hn b.xof b.call b.make b.run b.gen).1
end Threshold.Moulin.Contains

/-- info: 'Threshold.Moulin.Contains.fixedKey_clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.fixedKey_clock
/-- info: 'Threshold.Moulin.Contains.fixedKey_quantum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.fixedKey_quantum
/-- info: 'Threshold.Moulin.Contains.noKey_stands' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.noKey_stands
/-- info: 'Threshold.Moulin.Contains.forger_moves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.forger_moves
/-- info: 'Threshold.Moulin.Contains.secure_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.secure_case
/-- info: 'Threshold.Moulin.Contains.noKey_quantum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.noKey_quantum
