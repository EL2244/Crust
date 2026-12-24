import Shamir.EndToEnd.AdaptiveCall
import Shamir.EndToEnd.AdaptiveGuesses
import Shamir.EndToEnd.Keys
import Shamir.EndToEnd.HybridCount
import Rep3.EndToEnd.Adaptive
/-! The theorems of Spec/AdaptiveGame.lean. -/
namespace Faest.Shamir.E2E.Adaptive
open Prog hiding pure bind
open List (finRange)
open Rep3.E2E.Keys (Mean)
open Rep3.E2E.Adaptive (Twins mean_mix expect_closed)
variable {α σ : Type} {S S' : Sig} (D : Scenario) (g : List D.G.Party)

theorem stat_eq (owner : Option (Owner D.G)) (κ : KeyFn D.G) (p : Prog (Api D.G) α) (mem nets) (f : α × Memory D.G → Rat) :
    (((p.simulate ((D.corrupting g).parties owner) mem).lift (S := Needs D.G) ((D.corrupting g).fixKeys κ)).simulate
      (realBoxes (D.corrupting g)) nets).expect (fun r => f r.1) = (p.simulate (stat D g owner κ) (mem, nets)).expect fun r => f (r.1, r.2.1) := by
  rw [simulate_lift, simulate_simulate, expect_bind]
  refine congrArg (fun h => (p.simulate h (mem, nets)).expect fun r => f (r.1, r.2.1)) (funext fun q => funext fun t => ?_)
  refine congrArg (Prog.bind · _) ((parties_closed D κ g owner (fun _ _ => rfl) ..).trans ?_)
  exact congrArg (closed D κ g owner · t.1 t.2 q) (funext fun m => funext fun s => simulate_ask (S := Boxes D.G) (staticBox D g) m s)

theorem net_empty (job) : net D g job {} = {} := congrArg (Net.mk · _) (funext fun _ => ite_self _)

theorem right_guess (strong) (A : Attacker D.G) :
    (D.drawOwner (S := Sig.empty)).expect (fun owner =>
      (((A (owner.map (·.pk))).simulate (oracles D (realBox D) owner) {}).simulate (drawKeys D.G _) []).expect fun r =>
        ind (r.1.2.corrupt = g ∧ wins D owner strong r.1.1 r.1.2 = true)) ≤ (D.corrupting g).advantage strong (guessing D g A) := by
  simp only [Scenario.advantage, Scenario.experiment, prob_eq, bind_eq, pure_eq, simulate_bind, simulate_pure, expect_bind, expect_pure]
  rw [Keys.drawOwner_simulate (D.corrupting g), expect_bind]
  refine expect_mono _ fun owner => ?_
  have start : (dealt D g owner).map (·.1) = owner.map (·.pk) := by cases owner <;> rfl
  generalize hX : A (owner.map (·.pk)) = X
  have m := mean_drawKeys (S := Sig.empty) (σ := Unit) (α := (Bits × List Bits) × Game D.G) (fun q => nomatch q)
    (fun r _ => ind (r.2.corrupt = g ∧ wins D owner strong r.1 r.2 = true)) (X.simulate (oracles D (realBox D) owner) {}) [] ()
  simp only [expect_closed] at m
  have m₂ := Keys.mean_keys (α := (Bits × List Bits) × Memory D.G) (D.corrupting g) (realBoxes (D.corrupting g))
    (fun r _ => ind ((D.corrupting g).wins owner strong r.1 r.2 = true))
    ((guessing D g A (dealt D g owner)).simulate ((D.corrupting g).parties owner) {}) [] fun _ => {}
  refine mean_mix (Φ := fun κ₂ κ₁ => ((X.simulate (copy D g (dealt D g owner)) {}).simulate (low D g owner κ₁ κ₂) ({}, fun _ => {})).expect
    fun r => ind ((D.corrupting g).wins owner strong r.1.1 r.2.1 = true)) (fun name => ∀ i ∈ name.2, i ∉ g) m m₂ (fun κ₂ => ?_) fun κ₂ κ₁ => ?_
  · have m₁ := mean_drawKeys (α := (Bits × List Bits) × Game D.G) (stat D g owner κ₂)
      (fun r t => ind ((D.corrupting g).wins owner strong r.1 t.1 = true)) (X.simulate (copy D g (dealt D g owner)) {}) [] ({}, fun _ => {})
    simp only [simulate_lift] at m₁
    refine (congrArg (Mean _) ((stat_eq D g owner κ₂ _ _ _ fun r => ind ((D.corrupting g).wins owner strong r.1 r.2 = true)).trans ?_)).mpr m₁
    simp only [guessing, start, hX, simulate_bind, simulate_pure, expect_bind, expect_pure]
  · have e : (({}, fun _ => {}) : Whole D.G) = st D g (fun _ => {}) [] (kept D g {}) := by simp only [st, view, net_empty]; rfl
    simp only [lift_simulate, e]
    exact Rel.run (a := {}) (w := {}) owner ⟨nofun, rfl, fun _ => ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩, rfl, fun _ _ => rfl,
      fun job _ _ => by simp only [view, net_empty]; rfl, List.nodup_nil, fun _ => id⟩
      ⟨fun name i e m => (ite_eq_right fun k => of_decide_eq_true (p := ∀ i ∈ name.2, i ∉ g) k i m e).symm, fun name k => (ite_eq_left (decide_eq_true k)).symm⟩ strong X

theorem grow {n} (c : List (Fin n)) (i) : ((finRange n).filter fun j => j = i ∨ j ∈ c).length ≤ c.length + 1 :=
  Rep3.E2E.Fixed.length_le (m := i :: c) ((List.nodup_finRange n).filter _) fun a h => by simpa using (List.mem_filter.1 h).2

theorem always_guess (ht : 0 < D.G.t) (box : Box D.G S) (owner) (X : Prog (Requests D.G) α) :
    All (·.2.corrupt ∈ guesses D.G.n D.G.t) (X.simulate (oracles D box owner) {}) := by
  refine all_simulate (I := fun a : Game D.G => a.corrupt ∈ guesses D.G.n D.G.t) (fun q a e => ?_) X (mem_guesses.2 ⟨List.nil_sublist _, ht⟩)
  cases q with
  | call q => exact all_bind.2 (all_of_forall (fun _ => e) _)
  | corrupt j =>
    simp only [oracles]; split
    · exact e
    · exact mem_guesses.2 ⟨List.filter_sublist, Nat.lt_of_le_of_lt (grow a.corrupt j) (by omega)⟩
  | key n =>
    simp only [oracles]; split
    · exact fun _ => e
    · exact e

theorem advantage_le (ht : 0 < D.G.t) (strong A) :
    advantage D strong A ≤ overGuesses D.G fun c => (D.corrupting c).advantage strong (guessing D c A) := by
  refine Rat.le_trans ?_ (overGuesses_mono fun g _ => right_guess D g strong A)
  simp only [advantage, overGuesses_eq, prob_eq, bind_eq, pure_eq, expect_bind, expect_pure, ← expect_lsum]
  exact expect_mono _ fun _ => expect_mono_on ((always_guess D ht _ _ _).simulate _ _) fun r h => ind_guesses h _

/-! ## A static adversary is an adaptive one -/

theorem static_call (owner : Option (Owner D.G)) (κ : KeyFn D.G) (q : Call D.G) (mem : Memory D.G) (runs) (hv : ∀ v ∈ mem.votes, v.party ∉ g) :
    Twins (fun x y => x = (y.1, y.2.memory, fun job => net D g job (y.2.runs job)) ∧ y.2.corrupt = g ∧ ∀ v ∈ y.2.memory.votes, v.party ∉ g)
      (stat D g owner κ q (mem, fun job => net D g job (runs job))) (fixedGame D owner κ (.call q) ⟨g, mem, runs⟩) := by
  have box (m) : Twins (fun x y => x = (y.1, fun job => net D g job (y.2 job)))
      (staticBox D g m fun job => net D g job (runs job)) (boxA D κ g m runs) := by
    rw [staticBox_eq D g m _ (runs m.job) rfl]
    simp only [boxA, serve, realBox, bind_eq, pure_eq, lift_bind, lift_pure, step_lift, bind_assoc', pure_bind']
    exact (twins_self _).bind fun a b e => .pure (by rw [e, update_map (net D g)])
  rw [fixedGame, real_call]
  refine Twins.bind (R := fun x y => x = (y.1, fun job => net D g job (y.2 job)) ∧ ∀ v ∈ y.1.2.votes, v.party ∉ g) ?_
    fun x y e => .pure ⟨by rw [e.1], rfl, e.2⟩
  cases q with
  | send | deliver => simp only [closed]; exact (box _).bind fun x y e => .pure ⟨by rw [e], hv⟩
  | round2 | sign => exact .pure ⟨rfl, hv⟩
  | join job i d =>
    simp only [closed]
    cases offer D κ g owner mem i job
    · exact .pure ⟨rfl, hv⟩
    cases allowed D mem.started i job
    · exact .pure ⟨rfl, hv⟩
    simp only [Option.elim_some]
    exact (box _).bind fun x y e => .pure ⟨by rw [e], hv⟩
  | round1 ses i Q msg key =>
    refine .pure ⟨rfl, ?_⟩
    dsimp only
    cases e : answer1 D κ g owner mem ses i Q msg key
    · exact hv
    refine List.forall_mem_cons.2 ⟨fun c => ?_, hv⟩
    simp [answer1, readyAt_eq, show held D g owner mem i = none from ite_eq_left c] at e

theorem static_run (owner : Option (Owner D.G)) (κ : KeyFn D.G) (strong) (X : Prog (Api D.G) (Bits × List Bits)) (mem : Memory D.G) (runs)
    (hv : ∀ v ∈ mem.votes, v.party ∉ g) :
    (X.simulate (stat D g owner κ) (mem, fun job => net D g job (runs job))).expect (fun r => ind ((D.corrupting g).wins owner strong r.1 r.2.1 = true)) ≤
    ((X.lift (S := Api D.G) fun q => ask (S := Requests D.G) (.call q)).simulate (fixedGame D owner κ) ⟨g, mem, runs⟩).expect
      fun r => ind (wins D owner strong r.1 r.2 = true) := by
  induction X generalizing mem runs with
  | pure out =>
    refine ind_mono fun h => ?_
    simp only [wins]
    rw [List.filter_eq_self.2 fun v m => decide_eq_true (hv v m)]; exact h
  | unif n k ih => simp only [lift_unif, simulate_unif, expect_unif]; exact avg_mono fun i => ih i _ _ hv
  | query q k ih =>
    show (Prog.bind _ _).expect _ ≤ ((fixedGame D owner κ (.call q) ⟨g, mem, runs⟩).bind _).expect _
    rw [expect_bind, expect_bind]
    refine (static_call D g owner κ q mem runs hv).le ?_
    rintro _ ⟨r, c, m, R⟩ ⟨rfl, e, h⟩
    obtain rfl : c = g := e
    exact ih r m R h

theorem filter_sublist {β} [DecidableEq β] {s l : List β} (h : s.Sublist l) (nd : l.Nodup) : l.filter (· ∈ s) = s := by
  induction h with
  | slnil => rfl
  | @cons s l a h ih =>
    rw [List.nodup_cons] at nd
    rw [List.filter_cons_of_neg (by simpa using fun k => nd.1 (h.subset k)), ih nd.2]
  | @cons_cons s l a h ih =>
    rw [List.nodup_cons] at nd
    rw [List.filter_cons_of_pos (by simp)]
    refine congrArg _ ((List.filter_congr fun x hx => ?_).trans (ih nd.2))
    simp [show x ≠ a from fun e => nd.1 (e ▸ hx)]

theorem corrupt_all (owner : Option (Owner D.G)) (κ : KeyFn D.G) (rest done : List D.G.Party) (h : done.length + rest.length < D.G.t) :
    (mapList (β := Option (Exposed D.G)) (fun i => ask (S := Requests D.G) (.corrupt i)) rest).simulate (fixedGame D owner κ)
        { corrupt := (finRange D.G.n).filter (· ∈ done) } =
      .pure (rest.map fun i => some ⟨owner.map (·.share i), fun _ => none, fun _ _ => []⟩,
        { corrupt := (finRange D.G.n).filter (· ∈ rest.reverse ++ done) }) := by
  induction rest generalizing done with
  | nil => rfl
  | cons i rest ih =>
    have le : ((finRange D.G.n).filter (· ∈ done)).length ≤ done.length :=
      Rep3.E2E.Fixed.length_le ((List.nodup_finRange _).filter _) fun a h => by simpa using (List.mem_filter.1 h).2
    have e : ((finRange D.G.n).filter fun j => j = i ∨ j ∈ (finRange D.G.n).filter (· ∈ done)) = (finRange D.G.n).filter (· ∈ i :: done) :=
      List.filter_congr fun x _ => by simp
    rw [List.length_cons] at h
    rw [mapList, simulate_bind, simulate_ask, fixedGame]
    simp only [oracles]
    rw [ite_eq_right (by omega), e]
    simp only [pure_eq, lift_pure, pure_bind', simulate_bind]
    rw [ih (i :: done) (by rw [List.length_cons]; omega)]
    simp only [pure_bind', simulate_pure, List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]

theorem staticIsAdaptive : StaticIsAdaptive := fun D g hg A strong => by
  obtain ⟨sub, few⟩ := mem_guesses.1 hg
  simp only [Scenario.advantage, Scenario.experiment, advantage, prob_eq, bind_eq, pure_eq, simulate_bind, simulate_pure, expect_bind, expect_pure]
  rw [Keys.drawOwner_simulate (D.corrupting g), expect_bind]
  refine expect_mono _ fun owner => ?_
  have m := mean_drawKeys (S := Sig.empty) (σ := Unit) (α := (Bits × List Bits) × Game D.G) (fun q => nomatch q)
    (fun r _ => ind (wins D owner strong r.1 r.2 = true)) ((atOnce g A (owner.map (·.pk))).simulate (oracles D (realBox D) owner) {}) [] ()
  simp only [expect_closed] at m
  have m₂ := Keys.mean_keys (α := (Bits × List Bits) × Memory D.G) (D.corrupting g) (realBoxes (D.corrupting g))
    (fun r _ => ind ((D.corrupting g).wins owner strong r.1 r.2 = true))
    ((A (dealt D g owner)).simulate ((D.corrupting g).parties owner) {}) [] fun _ => {}
  refine m₂.le m fun κ => Rat.le_trans (Std.le_of_eq (stat_eq D g owner κ _ _ _ fun r => ind ((D.corrupting g).wins owner strong r.1 r.2 = true))) ?_
  have r := static_run D g owner κ strong (A (dealt D g owner)) {} (fun _ => {}) nofun
  simp only [net_empty] at r
  rw [lift_simulate]
  clear m m₂
  have c := corrupt_all D owner κ g [] (by simpa using few)
  have e1 : (finRange D.G.n).filter (· ∈ ([] : List D.G.Party)) = [] := by simp
  have e2 : (finRange D.G.n).filter (· ∈ g.reverse ++ []) = g :=
    (List.filter_congr fun x _ => by simp).trans (filter_sublist sub (List.nodup_finRange _))
  rw [e1, e2] at c
  have d : (owner.map (·.pk)).map (·, fun i => ((g.map fun i => (some ⟨owner.map (·.share i), fun _ => none, fun _ _ => []⟩ :
      Option (Exposed D.G))).getD (g.idxOf i) none).bind (·.share)) = dealt D g owner := by
    cases owner with
    | none => rfl
    | some o =>
      refine congrArg (fun x => some (o.pk, x)) (funext fun i => ?_)
      by_cases k : i ∈ g
      · simp [k, List.idxOf_lt_length_iff.2 k]
      · simp [k, List.idxOf_eq_length k]
  refine Rat.le_trans r (Std.le_of_eq ?_)
  show _ = ((atOnce g A (owner.map (·.pk))).simulate (fixedGame D owner κ) {}).expect _
  rw [atOnce, bind_eq, simulate_bind, c, pure_bind', d]

/-! ## The budgets -/

structure Online {G : Group} (c : Call G → Bool) : Prop where
  join : ∀ a b d, c (.join a b d) = false
  send : ∀ a b d e, c (.send a b d e) = false
  deliver : ∀ a b d, c (.deliver a b d) = false
  key : ∀ a b d e k k', c (.round1 a b d e k) = c (.round1 a b d e k')

theorem online_request {G} : Online (G := G) Call.isRequest := by constructor <;> intros <;> rfl
theorem online_sign {G} : Online (G := G) Call.isSign := by constructor <;> intros <;> rfl

def outward {G : Group} (c : Call G → Bool) : (Keyed G (Api G)).Q → Bool := Sum.elim c fun _ => false

theorem drawKeys_count {G} (c : Call G → Bool) (q s) : AtMost (S := Api G) c (drawKeys G (Api G) q s) (if outward c q then 1 else 0) := by
  cases q with
  | inl q => exact (atMost_ask (S := Api G) (p := c) q).map (·, s)
  | inr n =>
    simp only [drawKeys, Group.lazily]; split
    · trivial
    · exact (atMost_bits _ _).map _

theorem copy_count {c : Call D.G → Bool} (h : Online c) (start q s) : AtMost (outward c) (copy D g start q s) (if Request.is c q then 1 else 0) := by
  have one (q) : AtMost (outward c) (static q) (if c q then 1 else 0) := atMost_ask (S := Keyed D.G (Api D.G)) (p := outward c) (.inl q)
  have zero {q} (e : c q = false) : AtMost (outward c) (static q) 0 := by simpa [e] using one q
  have lk (job) : AtMost (outward c) (look D g job) 0 := by
    simp only [look]; split
    · exact zero (h.deliver ..)
    · exact zero (h.send ..)
  have stp (k m R) : AtMost (outward c) (step D k m R) 0 := by
    unfold step; split
    · exact (Hybrid.drawStrings_quiet _ _).map _
    all_goals trivial
  have rel (k m R) : AtMost (outward c) (relay D g k m R) 0 := by
    simp only [relay]; split <;> split
    · exact stp ..
    · exact (zero (h.join ..)).map _
    · exact (zero (h.send ..)).map _
    · trivial
    · unfold Option.elim; split
      · exact (zero (h.send ..)).map _
      · trivial
    · exact (lk _).bind (m := 0) fun _ => (zero (h.deliver ..)).map _
  have own (o q n) : AtMost (outward c) (oracles D (relayBox D g) o q s) n := by
    cases q with
    | call q =>
      refine (AtMost.map (Thr.Count.sim1 (S := Needs D.G) (p := fun _ => false) (fun q _ => ?_) (atMost_false _ _) _) _)
      cases q with
      | box m => exact AtMost.map ((rel ..).bind (m := 0) fun _ => (lk _).map _) _
      | key => exact fun _ => trivial
    | corrupt => simp only [oracles]; split <;> trivial
    | key =>
      simp only [oracles]; split
      · exact fun _ => trivial
      · trivial
  cases q with
  | corrupt | key => simp only [copy]; exact own ..
  | call q =>
    cases q with
    | join | send | deliver => simp only [copy]; exact own ..
    | sign => exact (one _).map _
    | round2 =>
      simp only [copy]; split
      · exact own ..
      · exact (one _).map _
    | round1 a b d e k =>
      simp only [copy]; split
      · exact own ..
      · refine (AtMost.bind (atMost_mapList (n := 0) fun j _ => atMost_ask (S := Keyed D.G (Api D.G)) (p := outward c) (.inr (pairName D a b j))) fun _ => ((one _).map _).mono
          (Nat.le_of_eq (by rw [h.key a b d e _ k]))).mono (Nat.le_of_eq ?_)
        rw [Nat.mul_zero, Nat.zero_add]; rfl

theorem guessing_bounded {A : Attacker D.G} {qr qs} (h : A.Bounded qr qs) : (guessing D g A).Bounded qr qs := fun start =>
  have go {c n} (o : Online c) (h : (A (start.map (·.1))).AtMost (Request.is c) n) : (guessing D g A start).AtMost c n :=
    AtMost.map (Thr.Count.sim1 (drawKeys_count c) (Thr.Count.sim1 (S := Requests D.G) (copy_count D g o start) h _) _) _
  ⟨go online_request (h _).1, go online_sign (h _).2⟩

theorem guessingWorks : Guessing := fun D A ht => ⟨fun strong => advantage_le D ht strong A, fun c _ _ => guessing_bounded D c⟩

theorem realised_corrupting {M ε} (h : D.Realised M ε) : (D.corrupting g).Realised M ε := fun job pk p => by
  cases job <;> exact h _ pk p

theorem standard_corrupting (h : D.Standard) (hg : g ∈ guesses D.G.n D.G.t) : (D.corrupting g).Standard :=
  ⟨h.1, h.2.1, h.2.2.1, (mem_guesses.1 hg).2, h.2.2.2.2⟩

theorem pos (h : D.Standard) : 0 < D.G.t := Nat.zero_lt_of_lt h.2.2.2.1

theorem adaptiveComposes_of (composes : Composes) : AdaptiveComposes := fun D M hD hR A qr qs hA strong η hη =>
  Rat.le_trans (advantage_le D (pos D hD) strong A) (overGuesses_mono fun c hc =>
    composes (D.corrupting c) M (standard_corrupting D c hD hc) (realised_corrupting D c hR) _ qr qs (guessing_bounded D c hA) strong η hη)

end Faest.Shamir.E2E.Adaptive
