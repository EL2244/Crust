import MoulinBinary.JoinGood
import Oracle.Under
/-! One step on the machine against one step on the program, under an oracle function. -/
namespace Threshold.Moulin.On
open Skel hiding upd
open Skel.Dist Classical Lang Orc Processor
open E2E (Y upd bytesOf)

variable {ι : Type} {B : ι → Binary Entry} {code : Entry → Lang.Proc} {tr : ι → Entry → Processor.Place → List Nat → Tr}
  {W : Num → Com} {O : Oracle} {c : CmdOn ι} {w : World Store} {g g' : Ans × World Store → Rat}
abbrev prog (code : Entry → Lang.Proc) : Machine XQ Store := codeMachine fun e => opened (code e)
theorem see_eq (x : ι × Caller Entry) : see (machine B code x) = see (prog code) := funext fun e => by cases e <;> rfl
theorem orderly_iff (t : Events) : orderly (noLeak t) ↔ orderly t := by
  unfold orderly
  rw [filterMap_noLeak _ (fun v h => by cases v <;> first | rfl | cases h) t]
theorem any_see (m : Machine XQ Store) (t : Events) : (t.map (see m)).any (·.isFault) = t.any (·.isFault) := by
  rw [List.any_map]; congr 1; funext v; cases v <;> rfl
theorem fit_of {i : ι} {H : Caller Entry} {l : List Octets} (h : unfit (B i) code H l = 0) :
    H.Ok (B i) code ∧ ∀ x ∈ l, Upto (2 ^ 31) x.nat := by
  unfold unfit at h
  split at h
  · next k => exact ⟨k.1, fun x hx => Upto.nat (of_decide_eq_true (List.all_eq_true.1 k.2 x hx))⟩
  · cases h

theorem answer_seen {e : Entry} (he : called c.1 = some e) (l : List (Ev Bytes)) : answer tr c (.seen l) =
    if l.any (·.isFault) then none else
      some (.seen ((lengths (fun n => tr c.2.1 e (c.2.2.place e n) n) 6 []).feed l).1) := by unfold answer; rw [he]
theorem answer_nil : answer tr c (.seen []) = some (.seen []) := by
  cases he : called c.1 with
  | none => unfold answer; rw [he]
  | some e => rw [answer_seen he]; rfl

/-- The same replies and the same last commit. -/
def Kin : Ans → Ans → Prop
  | .seen l, .seen l' => replies l = replies l' ∧ stored l = stored l'
  | .y _, .y _ => True
  | _, _ => False
theorem same_marks {u t : Events} (k : noLeak u = noLeak t) (hn : Ev.fault ∉ t) : stored u = stored t ∧ replies u = replies t ∧
    u.any (·.isFault) = t.any (·.isFault) ∧ orderly u = orderly t :=
  ⟨by rw [← stored_noLeak, k, stored_noLeak], by rw [← replies_noLeak, k, replies_noLeak],
    by rw [any_fault hn, any_fault (t := u) (fault_noLeak fun m => hn (List.mem_filter.1 (show _ ∈ noLeak t from k ▸ m)).1)],
    propext (by rw [← orderly_iff, k, orderly_iff])⟩
theorem stored_view (t : Events) : stored (t.map (see (prog code))) = (stored t).map (·.1) := by
  unfold stored
  rw [← List.getLast?_map, List.filterMap_map, List.map_filterMap]
  congr 2; funext v; cases v <;> rfl

variable (tr c g g') in
/-- g: the value after the step on the machine; g': on the program. -/
structure Owes : Prop where
  le : ∀ r, g r ≤ 1
  go : ∀ a a' w, Short w → Kin a a' → answer tr c a = some a' → g (a', w) ≤ g' (a, w)
  stop : ∀ a w, answer tr c a = none → w.flag = true → 1 ≤ g' (a, w)

theorem exec_le (hB : ∀ i, InPlace (B i) code (· = .make) (tr i)) (hH : c.2.2.Ok (B c.2.1) code) (h : Owes tr c g g') {e : Entry}
    (he : called c.1 = some e) (s : Store) (y : In) (hs : ∀ v ∈ [s.1, s.2, y.inp, y.msg, y.priv, y.coins], Upto (2 ^ 32) v)
    (hb : e = .make → s.1 = [] ∧ s.2 = []) (fin : Events → World Store)
    (h1 : ∀ u t, noLeak u = noLeak t → Ev.fault ∉ t → fin u = fin t)
    (h2 : ∀ t, t = trace O (opened (code e)) [s.1, s.2, y.inp, y.msg, y.priv, y.coins] →
      Short (fin t) ∧ (t.any (·.isFault) = true → (fin t).flag = true)) :
    (under O (((machine B code c.2).exec e s y).map fun l => (Ans.seen (l.map (see (machine B code c.2))), fin l))).E g ≤
      (under O (((prog code).exec e s y).map fun l => (Ans.seen (l.map (see (prog code))), fin l))).E g' := by
  have g2 : Gives O ((prog code).exec e s y) (trace O (opened (code e)) [s.1, s.2, y.inp, y.msg, y.priv, y.coins]) := events_gives ..
  have hc := holds_call (hB c.2.1) hH O e hs hb
  have h2 := h2 _ rfl
  generalize trace O _ _ = t at g2 hc h2
  rw [gives_under (g2.map _)]
  by_cases bad : t.any (·.isFault) = true
  · refine Rat.le_trans (E_le_const _ zero_le_one' fun r _ => h.le r) (h.stop _ _ ?_ (h2.2 bad))
    rw [answer_seen he, any_see, if_pos bad]
  · have hn : Ev.fault ∉ t := fun m => bad (List.any_eq_true.2 ⟨_, m, rfl⟩)
    obtain ⟨l, g1, k1, k2⟩ := hc hn
    have g3 : Gives O ((machine B code c.2).exec e s y) (settle s l) := g1.map _
    rw [gives_under (g3.map _), h1 _ _ k2 hn, see_eq]
    refine h.go _ _ _ h2.1 ⟨by rw [replies_see, replies_see, (same_marks k2 hn).2.1], by rw [stored_view, stored_view, (same_marks k2 hn).1]⟩ ?_
    rw [answer_seen he, any_see, if_neg bad,
      feed_map _ (fun _ => rfl) (fun x h l => by cases x <;> first | exact absurd rfl (h _) | exact nofun) _ t, k1]

theorem run_le (hB : ∀ i, InPlace (B i) code (· = .make) (tr i)) (hT : Tidy code) (hH : c.2.2.Ok (B c.2.1) code) (h : Owes tr c g g')
    (hw : Short w) (P : Proc Store) (k : Call) (he : called c.1 = some k.e) (hm : k.e ≠ .make) (priv : Bytes) (put : Store → Bool → List (Proc Store))
    (hs : Upto (2 ^ 31) P.store.1 ∧ Upto (2 ^ 31) P.store.2 ∧ Upto (2 ^ 31) k.inp ∧ Upto (2 ^ 32) k.msg ∧ Upto (2 ^ 32) priv ∧
      Upto (2 ^ 31) k.coins)
    (hp : ∀ (s : Store) a, Upto (2 ^ 31) s.1 ∧ Upto (2 ^ 31) s.2 → ∀ x ∈ put s a, Upto (2 ^ 31) x.store.1 ∧ Upto (2 ^ 31) x.store.2) :
    (under O (w.run (machine B code c.2) P k priv put)).E g ≤ (under O (w.run (prog code) P k priv put)).E g' := by
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hs
  unfold World.run
  refine exec_le hB hH h he P.store ⟨k.inp, k.msg, priv, k.coins⟩ (fun v hv => ?_) (fun z => absurd z hm) _ (fun u t e hn => ?_) fun t e => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> first | assumption | exact Upto.mono ‹_› (by omega)
  · obtain ⟨a, b, d, f⟩ := same_marks e hn
    beta_goal
    rw [a, b, d, f]
  · obtain ⟨m1, m2⟩ := hT.marks (O := O) (e := k.e) (by omega) s1 s2 s3 s4 s5 s6
    rw [← show t = trace O (opened (code k.e)) [P.store.1, P.store.2, k.inp, k.msg, priv, k.coins] from e] at m1 m2
    refine ⟨⟨hw.ek, hw.secret, fun x hx => ?_, hp _ _ ?_⟩, fun bad => ?_⟩
    · rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hx
        have := m2 o (List.mem_filter.1 ho).1
        exact ⟨⟨List.length_take_le .., fun v hv => this.1.2 v (List.mem_of_mem_take hv)⟩, this.2⟩
      · exact hw.files x hx
    · cases z : stored t with
      | none => exact ⟨s1, s2⟩
      | some s => exact m1 s (stored_mem z)
    · show (w.flag || t.any (·.isFault) || decide (¬orderly t)) = true
      rw [bad, Bool.or_true, Bool.true_or]

theorem step_le (hB : ∀ i, InPlace (B i) code (· = .make) (tr i)) (hT : Tidy code)
    (hW : ∀ d, (W d).Fit) (hc : off B code c = 0) (hw : Short w) (h : Owes tr c g g') :
    (under O (step (machine B code c.2) W w c.1)).E g ≤ (under O (step (prog code) W w c.1)).E g' := by
  have pass : ∀ w', Short w' → (under O (.ret (Ans.seen [], w'))).E g ≤ (under O (.ret (Ans.seen [], w'))).E g' := fun w' k => by
    rw [under_ret, under_ret]
    exact h.go _ _ _ k ⟨rfl, rfl⟩ answer_nil
  obtain ⟨q, i, H⟩ := c
  cases q with
  | xof p => simp only [step, under_ask, under_ret]; exact h.go _ _ _ hw trivial rfl
  | claim p ek =>
    refine pass _ ?_
    split
    · next k =>
      refine { hw with ek := fun p' b e => ?_ }
      dsimp only [upd] at e
      split at e
      · cases e; exact Upto.nat (by omega)
      · exact hw.ek _ _ e
    · exact hw
  | copy j kg =>
    refine pass _ { hw with procs := fun P hP => (List.mem_append.1 hP).elim (hw.procs P) fun m => hw.procs P ?_ }
    exact List.mem_of_getElem? (Option.mem_toList.1 (List.mem_filter.1 m).1)
  | make p =>
    simp only [step]
    by_cases k : Honest W p ∧ w.ek p = none
    · rw [if_pos k, if_pos k, under_coin, under_coin]
      refine E_mono_supp fun ys hys => ?_
      have co : Octs 128 (ys.flatMap bytesOf) := by
        refine ⟨?_, fun x hx => ?_⟩
        · match ys, iid_length _ _ hys with
          | [_, _], _ => simp [bytesOf]
        · obtain ⟨y, -, hx⟩ := List.mem_flatMap.1 hx
          obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
          exact (y j).isLt
      have cu : Upto (2 ^ 20) (ys.flatMap bytesOf) := ⟨by rw [co.1]; omega, co.2⟩
      refine exec_le hB (fit_of hc).1 h (e := .make) rfl ([], []) ⟨[], [], [], ys.flatMap bytesOf⟩ (fun v hv => ?_) (fun _ => ⟨rfl, rfl⟩) _
        (fun u t e hn => ?_) fun t e => ?_
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact Upto.nil | exact cu.mono (by omega)
      · obtain ⟨-, b, d, f⟩ := same_marks e hn
        beta_goal
        rw [b, d, f]
      · have m := (hT.marks (O := O) (e := .make) (k := 2 ^ 20) (k' := 2 ^ 20) (by omega) .nil .nil .nil .nil .nil cu).2
        rw [← show t = trace O (opened (code .make)) [[], [], [], [], [], ys.flatMap bytesOf] from e] at m
        have hd : Upto (2 ^ 20) ((replies t).headD ([], [])).1 ∧ Upto (2 ^ 20) ((replies t).headD ([], [])).2 := by
          cases z : replies t with
          | nil => exact ⟨.nil, .nil⟩
          | cons x _ => exact m x (z ▸ List.mem_cons_self)
        refine ⟨{ hw with ek := fun p' b e => ?_, secret := fun p' => ?_ }, fun bad => ?_⟩
        · dsimp only [upd] at e
          split at e
          · cases e; exact hd.1
          · exact hw.ek _ _ e
        · dsimp only [upd]
          split
          · exact hd.2
          · exact hw.secret _
        · show (w.flag || t.any (·.isFault) || decide (¬orderly t)) = true
          rw [bad, Bool.or_true, Bool.true_or]
    · rw [if_neg k, if_neg k]; exact pass _ hw
  | start p e other a b inp coins =>
    obtain ⟨u, hb⟩ := Nat.add_eq_zero_iff.1 hc
    obtain ⟨u, ha⟩ := Nat.add_eq_zero_iff.1 u
    obtain ⟨hH, hl⟩ := fit_of u
    simp only [step]
    cases h1 : w.ek p with
    | none => exact pass _ hw
    | some ek =>
      cases h2 : w.input W p e other inp.nat with
      | none => exact pass _ hw
      | some x =>
        dsimp only
        by_cases k : Honest W p
        · rw [if_pos k, if_pos k]
          obtain ⟨i1, i2, i3⟩ := hw.input hW k h2
          exact run_le hB hT hH h hw _ _ rfl i1 _ _ ⟨Upto.zeros (by omega), Upto.zeros (by omega), hl _ (by simp),
            ((hw.ek _ _ h1).append i2).mono (by omega), ((hw.secret p).append i3).mono (by omega), hl _ (by simp)⟩
            fun s _ hs P hP => (List.mem_append.1 hP).elim (hw.procs P) fun m => List.mem_singleton.1 m ▸ hs
        · rw [if_neg k, if_neg k]; exact pass _ hw
  | call j e inp msg =>
    obtain ⟨hH, hl⟩ := fit_of hc
    simp only [step]
    cases h1 : w.procs[j]? with
    | none => exact pass _ hw
    | some P =>
      dsimp only
      by_cases k : e ∈ [Entry.first, .step, .begin, .phase, .close, .handed, .free, .assist]
      · rw [if_pos k, if_pos k]
        have hP := hw.procs P (List.mem_of_getElem? h1)
        exact run_le hB hT hH h hw _ _ rfl (fun z => by cases (show e = .make from z); simp at k) _ _
          ⟨hP.1, hP.2, hl _ (by simp), (hl _ (by simp)).mono (by omega), .nil, .nil⟩
          fun s _ hs x hx => (List.mem_or_eq_of_mem_set hx).elim (hw.procs x) fun z => by rw [z]; split <;> exact hs
      · rw [if_neg k, if_neg k]; exact pass _ hw
  | hear p inp =>
    obtain ⟨hH, hl⟩ := fit_of hc
    simp only [step]
    cases h2 : w.input W p .batch 0 inp.nat with
    | none => exact pass _ hw
    | some x =>
      obtain ⟨i1, i2⟩ := hw.file h2
      have i3 : Upto (2 ^ 31) inp.nat := hl _ (by simp)
      refine exec_le hB hH h (e := .hear) rfl ([], []) ⟨inp.nat, x.1, x.2, []⟩ (fun v hv => ?_) nofun _ (fun u t e hn => ?_)
        fun t e => ⟨⟨hw.ek, hw.secret, hw.files, hw.procs⟩, fun bad => ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Upto.nil
        · exact Upto.nil
        · exact i3.mono (by omega)
        · exact i1.mono (by omega)
        · exact i2.mono (by omega)
        · exact Upto.nil
      · obtain ⟨-, -, d, f⟩ := same_marks e hn
        beta_goal
        rw [d, f]
      · show (w.flag || t.any (·.isFault) || decide (¬orderly t)) = true
        rw [bad, Bool.or_true, Bool.true_or]

end Threshold.Moulin.On
