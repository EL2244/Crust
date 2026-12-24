import Steps.OutStmt
import Steps.Join
import MoulinBinary.OutAll
/-! The proofs of MoulinBinary/OutJoin and OutAll, for calls that follow the relation. -/
namespace Threshold.Moulin.Out.Free
open Skel hiding upd
open Skel.Dist Classical Lang Orc Processor Processor.Free On Moulin.Free
open E2E (upd)
variable {ι ι' ε α τ : Type} {D : ι' → Binary ε} {phaseEntry : ε → Lang.Proc} {B : ι → Binary Entry} {code : Entry → Lang.Proc}
  {tr : ι → Entry → Processor.Place → List Nat → Tr} {W : Num → Com} {O : Oracle} {R : Coordinator} {w : World Store} {X : Nat → Picks ι Entry}
  {U : Callee ι Entry} {V : Callee ι' ε}

theorem like_of (hV : Plays D phaseEntry V) {bare F} {x : ι' × Caller ε} (h : InPlace (D x.1) phaseEntry bare F) (hH : x.2.Ok (D x.1) phaseEntry) {e : ε} (he : ¬ bare e)
    (z : Store) {a b c d : Bytes} (hs : ∀ v ∈ [z.1, z.2, a, b, c, d], Upto (2 ^ 32) v) :
    Like O ((V x e [z.1, z.2, a, b, c, d]).map (settle z)) (trace O (opened (phaseEntry e)) [z.1, z.2, a, b, c, d]) := by
  have k := holds_call h hH O e hs fun c => absurd c he
  generalize trace O (opened (phaseEntry e)) [z.1, z.2, a, b, c, d] = t at *
  by_cases hn : Ev.fault ∈ t
  · exact .inl (.inl (List.any_eq_true.2 ⟨_, hn, rfl⟩))
  obtain ⟨u, g, -, k⟩ := k hn
  obtain rfl := g.unique (call_events_gives _ _ _ O _ _)
  exact .inr ⟨_, (hV x e _ O _ (Call.ends_result fun m => hn (fault_marks.1 (k ▸ fault_marks.2 (fault_settle z _ m))))).map _, same_end k⟩
theorem fine_of {y : Picks ι' ε} (hV : Plays D phaseEntry V) (h : ∀ i, ∃ F, InPlace (D i) phaseEntry (fun _ => False) F) (hH : y.Ok D phaseEntry) {e : ε} (t : Tidy fun _ => phaseEntry e) :
    Mimic O (runs phaseEntry V y) (phaseEntry e) := by
  refine ⟨t, fun z a b c d hs => ?_⟩
  have ex : ∃ e', phaseEntry e' = phaseEntry e := ⟨e, rfl⟩
  obtain ⟨_, h⟩ := h (y (choose ex) [z.1, z.2, a, b, c, d]).1
  have k := like_of (O := O) hV h (hH _ _) (e := choose ex) id z hs
  obtain ⟨e1, e2, e3⟩ := same_end (marks_opened O (phaseEntry e) z.1 z.2 a b c d)
  rw [choose_spec ex, Like, e1, e2, e3] at k
  rw [runs, dif_pos ex]
  exact k
variable (hU : Plays B code U) (hB : ∀ i, InPlace (B i) code (· = .make) (tr i)) (hT : Tidy code)
include hU hB hT
theorem first_le (hW : ∀ d, (W d).Fit) (a : α) {F F' : α × World Store → Orc Bool}
    (h1 : ∀ r, On.Short r.2 ∧ Curt r.2 → (Orc.under O (F r)).E ind ≤ (Orc.under O (F' r)).E ind)
    (h2 : ∀ w, w.flag = true → 1 ≤ (Orc.under O (F' (a, w))).E ind)
    (A : Prog (CmdOn ι) Ans α) : ∀ w, A.Budget (off B code) 0 → On.Short w ∧ Curt w →
    (Orc.under O ((A.via (fun w c => step (machineBy code U c.2) W w c.1) w).bind F)).E ind ≤
      (Orc.under O (((@wrap _ tr _ ⟨a⟩ A).via (step (prog code) W) w).bind F')).E ind := by
  induction A with
  | ret o => exact fun w _ hw => h1 (o, w) hw
  | coin d k ih =>
    intro w hA hw
    simp only [wrap, Prog.via, Prog.bind, under_coin]
    exact E_mono_supp fun b hb => ih b w (hA b hb) hw
  | ask c k ih =>
    intro w hA hw
    simp only [wrap, Prog.via]
    rw [bind_bind, bind_bind, under_bind, under_bind]
    refine Rat.le_trans (Always.E_mono ((step_asked _ (Nat.le_zero.1 hA.1) hw.2).mono fun r z => le_of_eq' (@if_pos _ (propDecidable _) z _ _ 0).symm))
      (step_le' hU hB hT hW (Nat.le_zero.1 hA.1) hw.1 ⟨fun r => ?_, fun a a' w' s _ e => ?_, fun a w' e f => ?_⟩)
    · split
      · exact le_one _
      · exact zero_le_one'
    · split
      · next z =>
        simp only [e, Option.elim]
        exact ih a' w' ((hA.2 a').mono (Nat.sub_le ..)) ⟨s, z⟩
      · exact E_nonneg _ fun _ => ind_nonneg _
    · simp only [e, Option.elim]
      exact h2 w' f
theorem bounded_asked (hV : Plays D phaseEntry V) (hD : ∀ i, ∃ F, InPlace (D i) phaseEntry (fun _ => False) F) (hN : ∀ e, Tidy fun _ => phaseEntry e) (a : α) {red} {strings : α → List Octets}
    {lost : (Nat → Machine XQ Store) → Runner → (Num → Com) → α → World Store → Player τ → Orc Bool}
    {lost' : (Num → Com) → α → World Store → Player τ → Orc Bool} (h : Out.Bounded (fun e => opened (code e)) red lost')
    (h1 : ∀ O W a w (X : Nat → Picks ι Entry) x P, (∀ d, (W d).Fit) → On.Short w ∧ Curt w → (∀ j, (X j).Ok B code) →
      (∀ e, Mimic O x (phaseEntry e)) → (∀ v ∈ strings a, Upto (2 ^ 31) v.nat) → P.Budget Move.long 0 →
      (Orc.under O (lost (fun j => roams code U (X j)) x W a w P)).E ind ≤ (Orc.under O (lost' W a w (halt P))).E ind)
    (h2 : ∀ O W a w, (∀ d, (W d).Fit) → w.flag = true → 1 ≤ (Orc.under O (lost' W a w (.ret []))).E ind) :
    Bounded B code D phaseEntry U V (reduceOn tr a red) strings lost := by
  intro W A X P q n k r g γ hW hγ hq hn b0 b1 b2 b3 b4 b5 hP
  have s := h W (@wrap _ tr _ ⟨a⟩ A) (fun a w => if w.flag then .ret [] else halt (P a w)) q n k r g γ hW hγ hq hn (@budget_wrap _ _ _ ⟨a⟩ _ _ _ b1)
    (@budget_wrap _ _ _ ⟨a⟩ _ _ _ b2) (@budget_wrap _ _ _ ⟨a⟩ _ _ _ b3) (@budget_wrap _ _ _ ⟨a⟩ _ _ _ b4) (@budget_wrap _ _ _ ⟨a⟩ _ _ _ b5) fun a w => by
      split
      · exact ⟨trivial, trivial⟩
      · exact ⟨budget_halt (hP a w).1, budget_halt (hP a w).2.1⟩
  refine ⟨Rat.le_trans ?_ s.1, s.2⟩
  refine lazy_le_of_under E2E.PF.univ_ne _ _ [] ind ind fun O _ => first_le hU hB hT hW a (fun x hw => ?_) (fun w f => ?_) A _ b0
    ⟨⟨nofun, fun _ => .nil, nofun, nofun⟩, nofun⟩
  · dsimp only
    split
    · next f => exact Rat.le_trans (E_le_const _ zero_le_one' fun b _ => ind_le_one b) (h2 O W _ _ hW f)
    rw [under_map]
    by_cases z : (∀ j, ((X x.1 x.2).1 j).Ok B code) ∧ (X x.1 x.2).2.Ok D phaseEntry ∧ ∀ v ∈ strings x.1, v.length ≤ 2 ^ 31
    · simp only [decide_eq_true z, Bool.and_true]
      exact h1 O W _ _ _ _ _ hW hw z.1 (fun e => fine_of hV hD z.2.1 (hN e)) (fun v m => Upto.nat (z.2.2 v m)) (hP ..).2.2
    · simp only [decide_eq_false z, Bool.and_false]
      exact E_le_const _ (E_nonneg _ fun _ => ind_nonneg _) fun _ _ => E_nonneg _ fun _ => ind_nonneg _
  · dsimp only
    rw [if_pos f]
    exact h2 O W _ _ hW f
theorem bounded_on (hV : Plays D phaseEntry V) (hD : ∀ i, ∃ F, InPlace (D i) phaseEntry (fun _ => False) F) (hN : ∀ e, Tidy fun _ => phaseEntry e) (a : α) {red} {strings : α → List Octets}
    {lost : (Nat → Machine XQ Store) → Runner → (Num → Com) → α → World Store → Player τ → Orc Bool}
    {lost' : (Num → Com) → α → World Store → Player τ → Orc Bool} (h : Out.Bounded (fun e => opened (code e)) red lost')
    (h1 : ∀ O W a w (X : Nat → Picks ι Entry) x P, (∀ d, (W d).Fit) → On.Short w → (∀ j, (X j).Ok B code) → (∀ e, Mimic O x (phaseEntry e)) →
      (∀ v ∈ strings a, Upto (2 ^ 31) v.nat) → P.Budget Move.long 0 →
      (Orc.under O (lost (fun j => roams code U (X j)) x W a w P)).E ind ≤ (Orc.under O (lost' W a w (halt P))).E ind)
    (h2 : ∀ O W a w, (∀ d, (W d).Fit) → w.flag = true → 1 ≤ (Orc.under O (lost' W a w (.ret []))).E ind) :
    Bounded B code D phaseEntry U V (reduceOn tr a red) strings lost :=
  bounded_asked hU hB hT hV hD hN a h (fun O W a w X x P hW hw => h1 O W a w X x P hW hw.1) h2
/-- One call on the machine, if the program does not fault. -/
theorem exec_apes {x : Picks ι Entry} (hH : x.Ok B code) {e : Entry} (he : e ≠ .make) {z : Store} {a b c : Bytes}
    (hz : Upto (2 ^ 31) z.1 ∧ Upto (2 ^ 31) z.2) (ha : Upto (2 ^ 31) a) (hb : Upto (2 ^ 31) b) (hc : Upto (2 ^ 31) c) :
    let t := trace O (opened (code e)) [z.1, z.2, a, b, c, []]
    wrong t ∨ (∃ u, Gives O ((roams code U x).exec e z ⟨a, b, c, []⟩) u ∧ heard u = heard t ∧ stored u = stored t ∧ wrong u = wrong t) ∧
      Upto (2 ^ 31) (heard t) ∧ Upto (2 ^ 31) ((stored t).getD z).1 ∧ Upto (2 ^ 31) ((stored t).getD z).2 := by
  obtain ⟨m1, m2⟩ := hT.marks (O := O) (e := e) ⟨by decide, Nat.le_refl _, by decide⟩ hz.1 hz.2 ha hb hc .nil
  exact (like_of hU (hB _) (hH e [z.1, z.2, a, b, c, []]) he z (six_upto (by decide) hz ha hb hc .nil)).imp_right
    fun k => ⟨k, heard_upto fun o m => (m2 o m).1, kept_upto hz m1⟩
theorem serve_apes (hX : ∀ j, (X j).Ok B code) (c : Docket) (hM : Upto (2 ^ 31) c.M.nat) :
    Apes O (fun x : PartySlots => ∀ k z, x k = some z → Upto (2 ^ 31) z.1 ∧ Upto (2 ^ 31) z.2) (c.serve fun j => roams code U (X j))
      (c.serve fun _ => prog code) := fun x k a => by
  unfold Docket.serve
  cases e : x k with
  | none => exact ⟨_, rfl, fun j _ => .inr ⟨rfl, j, .nil⟩⟩
  | some z =>
    dsimp only
    generalize he : (if a.head? = some 8 then Entry.phase else if a.head? ≠ some 7 then .free
      else if (c.who k).2 ∈ asked a.tail then .begin else .assist) = en
    refine ⟨_, (events_gives O _ _).map _, fun j u => ?_⟩
    refine (exec_apes (O := O) hU hB hT (hX k) (e := en) (by rw [← he]; (repeat' split) <;> nofun) (j k z e) u
      (b := if a.head? = some 7 then c.M.nat else []) (by split; exact hM; exact .nil) .nil).imp (fun f => decide_eq_true (.inl f))
      fun ⟨⟨v, g, e1, e2, e3⟩, u1, u2⟩ => ⟨?_, fun i y f => ?_, u1⟩
    · have := g.map fun l => (heard l, upd x k (some ((stored l).getD z)),
        decide (wrong l ∨ a.head? ≠ some 7 ∧ a.take 2 ∉ [[8, E2E.phNo c.I], [11, E2E.phNo c.I]]))
      rwa [e1, e2, e3] at this
    · dsimp only [upd] at f
      split at f
      · cases f; exact u2
      · exact j i y f
theorem answer_apes (hX : ∀ j, (X j).Ok B code) (hw : On.Short w) (p : Id) (a : Bytes) : ∃ r, Gives O (answerOn (fun _ => prog code) W w p a) r ∧
    (Upto (2 ^ 31) a → r.2.2 = true ∨ Gives O (answerOn (fun j => roams code U (X j)) W w p a) r ∧ Upto (2 ^ 31) r.1) := by
  unfold answerOn
  cases e : w.input W p .batch 0 a with
  | none => exact ⟨_, rfl, fun _ => .inr ⟨rfl, .nil⟩⟩
  | some x =>
    refine ⟨_, (events_gives O _ _).map _, fun u => ?_⟩
    refine (exec_apes (O := O) hU hB hT (hX p.2) (e := .hear) nofun (z := ([], [])) ⟨.nil, .nil⟩ u ((hw.file e).1.mono (by decide)) (hw.file e).2).imp
      decide_eq_true fun ⟨⟨v, g, e1, _, e3⟩, u1, _⟩ => ⟨?_, u1⟩
    have := g.map fun l => (heard l, (), decide (wrong l))
    rwa [e1, e3] at this
theorem coordinator_on {J : Coordinator} {ask : Lang.Proc} (hV : Plays D phaseEntry V) (hD : ∀ i, ∃ F, InPlace (D i) phaseEntry (fun _ => False) F)
    (hN : ∀ e, Tidy fun _ => phaseEntry e) (hE : ∀ p ∈ [R.open, R.take, R.next, R.call, ask, J.open, J.take, J.next, J.call], ∃ e, phaseEntry e = p)
    {red red' red''} (g1 : Finishes (fun e => opened (code e)) R red) (g2 : Finds (fun e => opened (code e)) R ask red')
    (g3 : Copied (fun e => opened (code e)) R ask red red') (g4 : Judges (fun e => opened (code e)) J red'') :
    ViaCoordinator B code D phaseEntry U V R ask J (reduceOn tr noDocket red) (reduceOn tr (noDocket, []) red') (reduceOn tr ⟨0, 0, [], [], [], []⟩ red'') := by
  have fine : ∀ {O x}, (∀ e, Mimic O x (phaseEntry e)) → (Mimic O x R.open ∧ Mimic O x R.take ∧ Mimic O x R.next ∧ Mimic O x R.call) ∧ Mimic O x ask ∧
      Mimic O x J.open ∧ Mimic O x J.take ∧ Mimic O x J.next ∧ Mimic O x J.call := fun {O x} h => by
    have k : ∀ p ∈ [R.open, R.take, R.next, R.call, ask, J.open, J.take, J.next, J.call], Mimic O x p := fun p m => (hE p m).elim fun e q => q ▸ h e
    simp only [List.forall_mem_cons] at k
    obtain ⟨a, b, c, d, e, f, g, i, j, -⟩ := k
    exact ⟨⟨a, b, c, d⟩, e, f, g, i, j⟩
  have ap : ∀ {O} {X : Nat → Picks ι Entry} {c : Docket}, (∀ j, (X j).Ok B code) → (∀ v ∈ c.strings, Upto (2 ^ 31) v.nat) →
      Apes O (fun y : PartySlots => True ∧ ∀ k, Slim (y k)) (c.serve fun j => roams code U (X j)) (c.serve fun _ => prog code) := fun hX hs y k a =>
    let ⟨r, u, v⟩ := serve_apes hU hB hT hX _ (hs _ (.tail _ (.head _))) y k a
    ⟨r, u, fun j l => (v j.2 l).imp_right fun e => ⟨e.1, ⟨trivial, e.2.1⟩, e.2.2⟩⟩
  refine ⟨bounded_on hU hB hT hV hD hN _ g1 (fun O W c w X x P _ hw hX hx hs hP => ?_) fun O W c w _ f => ?_,
    bounded_on hU hB hT hV hD hN _ g2 (fun O W c w X x P _ hw hX hx hs hP => ?_) fun O W c w _ f => ?_,
    bounded_on hU hB hT hV hD hN _ g3.1 (fun O W c w X x P _ hw hX hx hs hP => ?_) fun O W c w _ f => ?_,
    bounded_on hU hB hT hV hD hN _ g3.2 (fun O W c w X x P _ hw hX hx hs hP => ?_) fun O W c w _ f => ?_,
    bounded_on hU hB hT hV hD hN _ g4 (fun O W c w X x P hW hw hX hx hs hP => ?_) fun O W c w hW f => ?_⟩
  · exact plain_le (fine hx).1 hw hs (ap hX hs) (fun _ _ => Rat.le_refl) (fun _ => amiss_flag c) hP
  · exact plain_one (fun _ => amiss_flag c) f
  · exact plain_le (fine hx).1 hw hs (ap hX hs) (fun _ => lacking_le (fine hx).2.1 c) (fun _ => lacking_one c) hP
  · exact plain_one (fun _ => lacking_one c) f
  · exact linked_le (fine hx).1 hw hs (ap hX hs) (fun _ _ => Rat.le_refl) (fun _ => amiss_flag c) hP
  · exact linked_one (fun _ => amiss_flag c) f
  · exact linked_le (fine hx).1 hw hs (ap hX hs) (fun _ => lacking_le (fine hx).2.1 c) (fun _ => lacking_one c) hP
  · exact linked_one (fun _ => lacking_one c) f
  all_goals
    have n : (W c.d).N ≤ 256 := Nat.le_trans (hW c.d).2.2.2.1 (by decide)
    simp only [misjudged_eq, leadJ]
  · simp only [List.forall_mem_cons] at hs
    refine whole_le (J := fun _ => True) (sit_apes (fine hx).2.2.2 n fun _ k a => ?_) (fun r _ => ((rest_equal c r.2).map _).le)
      (fun _ => rest_one c) hP (fun y q k a e => ?_) (fine hx).2.2.1 ⟨trivial, ⟨.zeros (by decide), .nil⟩, fun _ _ q => absurd q List.not_mem_nil⟩
      hs.2.1 hs.1 .nil .nil
    · obtain ⟨y, u, v⟩ := answer_apes (O := O) (W := W) hU hB hT hX hw k a
      exact ⟨_, u, fun _ => v⟩
    · subst e
      unfold Plaint.lead at q
      split at q
      · cases q
      · simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_replicate, reduceCtorEq, and_false, false_or, List.not_mem_nil,
          or_false, Move.hand.injEq] at q
        simpa only [q.2, Octets.nat, List.length_map] using hs.2.2.1.1
  · refine whole_one (J := fun _ => False) (sit_apes (m := fun _ => prog code) (fine fun e => fine_text (hN e)).2.2.2 n fun _ k a => ?_)
      (fun _ => rest_one c) _ _ f ..
    obtain ⟨y, -, u⟩ := hear_equal (O := O) (code := code) (W := W) (w := w) k a
    exact ⟨_, u, nofun⟩
end Threshold.Moulin.Out.Free
