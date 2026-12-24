import MoulinBinary.OutStage
import Coordinator.JLaid
/-! The statements on the coordinator on machine code, from those on the program. -/
namespace Threshold.Moulin.Out
open Skel hiding upd
open Skel.Dist Classical Lang Orc Processor On
open E2E (upd)
variable {ι ι' ε α τ : Type} {D : ι' → Binary ε} {phaseEntry : ε → Lang.Proc} {B : ι → Binary Entry} {code : Entry → Lang.Proc}
  {tr : ι → Entry → Processor.Place → List Nat → Tr} {W : Num → Com} {O : Oracle} {w : World Store} {X : Nat → Picks ι Entry}
  {Rep : (Num → Com) → E2E.Setup → Spec.Ops → Option Spec.SP → Store → Prop}

/-- The reduction for machine code: that for the program, on the wrapped adversary, which ends with a after a fault. -/
noncomputable def reduceOn (tr : ι → Entry → Processor.Place → List Nat → Tr) (a : α)
    (red : (Num → Com) → Prog (Cmd XQ) Ans α → (n k r g : Nat) → KemAdv) (W : Num → Com) (A : Prog (CmdOn ι) Ans α) := red W (@wrap _ tr _ ⟨a⟩ A)
theorem one_le {T : Orc Bool} (h : NoCoin T) (k : Always O (· = true) T) : 1 ≤ (Orc.under O T).E ind := by
  induction T with
  | ret a => rw [under_ret, show a = true from k, ind_true]
  | ask x f ih => rw [under_ask]; exact ih _ (h _) k
  | coin d f ih => exact h.elim
theorem laid_opened (h : Laid code Rep) : Laid (fun e => opened (code e)) Rep :=
  ⟨h.lay, h.mute, h.dead, fun W U O o t e he inp msg Q z a b c d f => by rw [marks_opened]; exact h.stays W U O o t e he inp msg Q z a b c d f⟩
theorem same_end {u t : Events} (k : noLeak u = noLeak t) : heard u = heard t ∧ stored u = stored t ∧ wrong u = wrong t := by
  have f : ∀ l : Events, l.any (·.isFault) = (noLeak l).any (·.isFault) := fun l => by
    rw [noLeak, List.any_filter]; congr 1; funext v; cases v <;> rfl
  exact ⟨by rw [heard, heard, ← replies_noLeak, k, replies_noLeak], by rw [← stored_noLeak, k, stored_noLeak],
    by rw [wrong, wrong, f, k, ← f, ← orderly_iff, k, orderly_iff]⟩
theorem like_of {C : Binary ε} {bare F} {H : Caller ε} (h : InPlace C phaseEntry bare F) (hH : H.Ok C phaseEntry) {e : ε} (he : ¬ bare e) (z : Store) {a b c d : Bytes}
    (hs : ∀ v ∈ [z.1, z.2, a, b, c, d], Upto (2 ^ 32) v) :
    Like O ((H.events C phaseEntry e [z.1, z.2, a, b, c, d]).map (settle z)) (trace O (opened (phaseEntry e)) [z.1, z.2, a, b, c, d]) := by
  have k := holds_call h hH O e hs fun c => absurd c he
  generalize trace O (opened (phaseEntry e)) [z.1, z.2, a, b, c, d] = t at *
  by_cases hn : Ev.fault ∈ t
  · exact .inl (.inl (List.any_eq_true.2 ⟨_, hn, rfl⟩))
  obtain ⟨u, g, -, k⟩ := k hn
  exact .inr ⟨_, g.map _, same_end k⟩
theorem fine_of {y : Picks ι' ε} (h : ∀ i, ∃ F, InPlace (D i) phaseEntry (fun _ => False) F) (hH : y.Ok D phaseEntry) {e : ε} (t : Tidy fun _ => phaseEntry e) :
    Mimic O (runner D phaseEntry y) (phaseEntry e) := by
  refine ⟨t, fun z a b c d hs => ?_⟩
  have ex : ∃ e', phaseEntry e' = phaseEntry e := ⟨e, rfl⟩
  obtain ⟨_, h⟩ := h (y (choose ex) [z.1, z.2, a, b, c, d]).1
  have k := like_of (O := O) h (hH _ _) (e := choose ex) id z hs
  obtain ⟨e1, e2, e3⟩ := same_end (marks_opened O (phaseEntry e) z.1 z.2 a b c d)
  rw [choose_spec ex, Like, e1, e2, e3] at k
  rw [runner, dif_pos ex]
  exact k
theorem fine_text {p : Lang.Proc} (t : Tidy fun _ => p) : Mimic O Lang.Proc.events p :=
  ⟨t, fun _ _ _ _ _ _ => .inr ⟨_, events_gives .., rfl, rfl, rfl⟩⟩
/-- The calls so far had short inputs. -/
def Curt (w : World Store) : Prop := ∀ P ∈ w.procs, ∀ c ∈ P.calls, Upto (2 ^ 31) c.inp
theorem step_asked (m : Machine XQ Store) {c : CmdOn ι} (hc : off B code c = 0) (h : Curt w) : Always O (fun r => Curt r.2) (step m W w c.1) := by
  obtain ⟨q, i, H⟩ := c
  cases q <;> simp only [step, World.run]
  case xof => exact h
  case claim => show Curt _; split <;> exact h
  case copy => exact fun P k => (List.mem_append.1 k).elim (h P) fun k => h P (List.mem_of_getElem? (Option.mem_toList.1 (List.mem_filter.1 k).1))
  case make =>
    split
    · exact fun _ => Always.map (Always.triv.mono fun _ _ => h)
    · exact h
  case hear =>
    split
    · exact Always.map (Always.triv.mono fun _ _ => h)
    · exact h
  case start =>
    repeat' split
    · exact Always.map (Always.triv.mono fun _ _ P k => (List.mem_append.1 k).elim (h P) fun k => List.mem_singleton.1 k ▸ nofun)
    all_goals exact h
  case call =>
    split
    case h_2 => exact h
    next P e =>
    split
    case isFalse => exact h
    refine Always.map (Always.triv.mono fun _ _ Q k => (List.mem_or_eq_of_mem_set k).elim (h Q) fun k c z => ?_)
    have p := h P (List.mem_of_getElem? e) c
    rw [k] at z
    split at z
    · exact (List.mem_append.1 z).elim p fun z => List.mem_singleton.1 z ▸ (fit_of hc).2 _ List.mem_cons_self
    · exact p z
theorem Always.E_mono {T : Orc α} {g g' : α → Rat} (h : Always O (fun a => g a ≤ g' a) T) : (Orc.under O T).E g ≤ (Orc.under O T).E g' := by
  induction T with
  | ret a => rw [under_ret, under_ret]; exact h
  | ask x f ih => rw [under_ask, under_ask]; exact ih _ h
  | coin d f ih => rw [under_coin, under_coin]; exact Skel.Dist.E_mono _ fun b => ih b (h b)
variable (hB : ∀ i, InPlace (B i) code (· = .make) (tr i)) (hT : Tidy code)
include hB hT
theorem first_le (hW : ∀ d, (W d).Fit) (a : α) {F F' : α × World Store → Orc Bool}
    (h1 : ∀ r, Short r.2 ∧ Curt r.2 → (Orc.under O (F r)).E ind ≤ (Orc.under O (F' r)).E ind)
    (h2 : ∀ w, w.flag = true → 1 ≤ (Orc.under O (F' (a, w))).E ind)
    (A : Prog (CmdOn ι) Ans α) : ∀ w, A.Budget (off B code) 0 → Short w ∧ Curt w →
    (Orc.under O ((A.via (fun w c => step (machine B code c.2) W w c.1) w).bind F)).E ind ≤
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
      (step_le hB hT hW (Nat.le_zero.1 hA.1) hw.1 ⟨fun r => ?_, fun a a' w' s _ e => ?_, fun a w' e f => ?_⟩)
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
theorem bounded_asked (hD : ∀ i, ∃ F, InPlace (D i) phaseEntry (fun _ => False) F) (hN : ∀ e, Tidy fun _ => phaseEntry e) (a : α) {red} {strings : α → List Octets}
    {lost : (Nat → Machine XQ Store) → Runner → (Num → Com) → α → World Store → Player τ → Orc Bool}
    {lost' : (Num → Com) → α → World Store → Player τ → Orc Bool} (h : Bounded (fun e => opened (code e)) red lost')
    (h1 : ∀ O W a w (X : Nat → Picks ι Entry) x P, (∀ d, (W d).Fit) → Short w ∧ Curt w → (∀ j, (X j).Ok B code) →
      (∀ e, Mimic O x (phaseEntry e)) → (∀ v ∈ strings a, Upto (2 ^ 31) v.nat) → P.Budget Move.long 0 →
      (Orc.under O (lost (fun j => roving B code (X j)) x W a w P)).E ind ≤ (Orc.under O (lost' W a w (halt P))).E ind)
    (h2 : ∀ O W a w, (∀ d, (W d).Fit) → w.flag = true → 1 ≤ (Orc.under O (lost' W a w (.ret []))).E ind) :
    BoundedOn B code D phaseEntry (reduceOn tr a red) strings lost := by
  intro W A X P q n k r g γ hW hγ hq hn b0 b1 b2 b3 b4 b5 hP
  have s := h W (@wrap _ tr _ ⟨a⟩ A) (fun a w => if w.flag then .ret [] else halt (P a w)) q n k r g γ hW hγ hq hn (@budget_wrap _ _ _ ⟨a⟩ _ _ _ b1)
    (@budget_wrap _ _ _ ⟨a⟩ _ _ _ b2) (@budget_wrap _ _ _ ⟨a⟩ _ _ _ b3) (@budget_wrap _ _ _ ⟨a⟩ _ _ _ b4) (@budget_wrap _ _ _ ⟨a⟩ _ _ _ b5) fun a w => by
      split
      · exact ⟨trivial, trivial⟩
      · exact ⟨budget_halt (hP a w).1, budget_halt (hP a w).2.1⟩
  refine ⟨Rat.le_trans ?_ s.1, s.2⟩
  refine lazy_le_of_under E2E.PF.univ_ne _ _ [] ind ind fun O _ => first_le hB hT hW a (fun x hw => ?_) (fun w f => ?_) A _ b0
    ⟨⟨nofun, fun _ => .nil, nofun, nofun⟩, nofun⟩
  · dsimp only
    split
    · next f => exact Rat.le_trans (E_le_const _ zero_le_one' fun b _ => ind_le_one b) (h2 O W _ _ hW f)
    rw [under_map]
    by_cases z : (∀ j, ((X x.1 x.2).1 j).Ok B code) ∧ (X x.1 x.2).2.Ok D phaseEntry ∧ ∀ v ∈ strings x.1, v.length ≤ 2 ^ 31
    · simp only [decide_eq_true z, Bool.and_true]
      exact h1 O W _ _ _ _ _ hW hw z.1 (fun e => fine_of hD z.2.1 (hN e)) (fun v m => Upto.nat (z.2.2 v m)) (hP ..).2.2
    · simp only [decide_eq_false z, Bool.and_false]
      exact E_le_const _ (E_nonneg _ fun _ => ind_nonneg _) fun _ _ => E_nonneg _ fun _ => ind_nonneg _
  · dsimp only
    rw [if_pos f]
    exact h2 O W _ _ hW f
theorem bounded_on (hD : ∀ i, ∃ F, InPlace (D i) phaseEntry (fun _ => False) F) (hN : ∀ e, Tidy fun _ => phaseEntry e) (a : α) {red} {strings : α → List Octets}
    {lost : (Nat → Machine XQ Store) → Runner → (Num → Com) → α → World Store → Player τ → Orc Bool}
    {lost' : (Num → Com) → α → World Store → Player τ → Orc Bool} (h : Bounded (fun e => opened (code e)) red lost')
    (h1 : ∀ O W a w (X : Nat → Picks ι Entry) x P, (∀ d, (W d).Fit) → Short w → (∀ j, (X j).Ok B code) → (∀ e, Mimic O x (phaseEntry e)) →
      (∀ v ∈ strings a, Upto (2 ^ 31) v.nat) → P.Budget Move.long 0 →
      (Orc.under O (lost (fun j => roving B code (X j)) x W a w P)).E ind ≤ (Orc.under O (lost' W a w (halt P))).E ind)
    (h2 : ∀ O W a w, (∀ d, (W d).Fit) → w.flag = true → 1 ≤ (Orc.under O (lost' W a w (.ret []))).E ind) :
    BoundedOn B code D phaseEntry (reduceOn tr a red) strings lost :=
  bounded_asked hB hT hD hN a h (fun O W a w X x P hW hw => h1 O W a w X x P hW hw.1) h2
/-- One call on the machine, if the program does not fault. -/
theorem exec_apes {x : Picks ι Entry} (hH : x.Ok B code) {e : Entry} (he : e ≠ .make) {z : Store} {a b c : Bytes}
    (hz : Upto (2 ^ 31) z.1 ∧ Upto (2 ^ 31) z.2) (ha : Upto (2 ^ 31) a) (hb : Upto (2 ^ 31) b) (hc : Upto (2 ^ 31) c) :
    let t := trace O (opened (code e)) [z.1, z.2, a, b, c, []]
    wrong t ∨ (∃ u, Gives O ((roving B code x).exec e z ⟨a, b, c, []⟩) u ∧ heard u = heard t ∧ stored u = stored t ∧ wrong u = wrong t) ∧
      Upto (2 ^ 31) (heard t) ∧ Upto (2 ^ 31) ((stored t).getD z).1 ∧ Upto (2 ^ 31) ((stored t).getD z).2 := by
  obtain ⟨m1, m2⟩ := hT.marks (O := O) (e := e) ⟨by decide, Nat.le_refl _, by decide⟩ hz.1 hz.2 ha hb hc .nil
  exact (like_of (hB _) (hH e [z.1, z.2, a, b, c, []]) he z (six_upto (by decide) hz ha hb hc .nil)).imp_right
    fun k => ⟨k, heard_upto fun o m => (m2 o m).1, kept_upto hz m1⟩
theorem serve_apes (hX : ∀ j, (X j).Ok B code) (c : Docket) (hM : Upto (2 ^ 31) c.M.nat) :
    Apes O (fun x : PartySlots => ∀ k z, x k = some z → Upto (2 ^ 31) z.1 ∧ Upto (2 ^ 31) z.2) (c.serve fun j => roving B code (X j))
      (c.serve fun _ => prog code) := fun x k a => by
  unfold Docket.serve
  cases e : x k with
  | none => exact ⟨_, rfl, fun j _ => .inr ⟨rfl, j, .nil⟩⟩
  | some z =>
    dsimp only
    generalize he : (if a.head? = some 8 then Entry.phase else if a.head? ≠ some 7 then .free
      else if (c.who k).2 ∈ asked a.tail then .begin else .assist) = en
    refine ⟨_, (events_gives O _ _).map _, fun j u => ?_⟩
    refine (exec_apes (O := O) hB hT (hX k) (e := en) (by rw [← he]; repeat' split
                                                          all_goals nofun) (j k z e) u
      (b := if a.head? = some 7 then c.M.nat else []) (by split; exact hM; exact .nil) .nil).imp (fun f => decide_eq_true (.inl f))
      fun ⟨⟨v, g, e1, e2, e3⟩, u1, u2⟩ => ⟨?_, fun i y f => ?_, u1⟩
    · have := g.map fun l => (heard l, upd x k (some ((stored l).getD z)),
        decide (wrong l ∨ a.head? ≠ some 7 ∧ a.take 2 ∉ [[8, E2E.phNo c.I], [11, E2E.phNo c.I]]))
      rwa [e1, e2, e3] at this
    · dsimp only [upd] at f
      split at f
      · cases f; exact u2
      · exact j i y f
theorem answer_apes (hX : ∀ j, (X j).Ok B code) (hw : Short w) (p : Id) (a : Bytes) : ∃ r, Gives O (answerOn (fun _ => prog code) W w p a) r ∧
    (Upto (2 ^ 31) a → r.2.2 = true ∨ Gives O (answerOn (fun j => roving B code (X j)) W w p a) r ∧ Upto (2 ^ 31) r.1) := by
  unfold answerOn
  cases e : w.input W p .batch 0 a with
  | none => exact ⟨_, rfl, fun _ => .inr ⟨rfl, .nil⟩⟩
  | some x =>
    refine ⟨_, (events_gives O _ _).map _, fun u => ?_⟩
    refine (exec_apes (O := O) hB hT (hX p.2) (e := .hear) nofun (z := ([], [])) ⟨.nil, .nil⟩ u ((hw.file e).1.mono (by decide)) (hw.file e).2).imp
      decide_eq_true fun ⟨⟨v, g, e1, _, e3⟩, u1, _⟩ => ⟨?_, u1⟩
    have := g.map fun l => (heard l, (), decide (wrong l))
    rwa [e1, e3] at this
end Threshold.Moulin.Out
