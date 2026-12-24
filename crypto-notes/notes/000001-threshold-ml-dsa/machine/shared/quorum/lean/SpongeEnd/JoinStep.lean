import MoulinBinary.JoinStep
/-! One step of the game, on some machine and on the program: the cases. -/
namespace Threshold.Moulin.Perm
open Skel hiding upd
open Classical Lang Orc On
open E2E (Y upd bytesOf)

/-- Not 0 for a query, a string of more than 2^31 bytes, or a part of a store of 2^31 or more. -/
def long : Cmd XQ → Nat
  | .xof _ => 1
  | .start _ _ _ a b inp coins => if inp.length ≤ 2 ^ 31 ∧ coins.length ≤ 2 ^ 31 ∧ a < 2 ^ 31 ∧ b < 2 ^ 31 then 0 else 1
  | .call _ _ inp msg => if inp.length ≤ 2 ^ 31 ∧ msg.length ≤ 2 ^ 31 then 0 else 1
  | .hear _ inp => if inp.length ≤ 2 ^ 31 then 0 else 1
  | _ => 0
theorem ite_zero {c : Prop} {d : Decidable c} (h : @ite _ c d 0 1 = 0) : c := byContradiction fun n => by rw [if_neg n] at h; cases h
abbrev Move := Orc (Ans × World Store)
variable (code : Entry → Lang.Proc) (x : Entry → Store → In → Orc Events) (O : Oracle) (q : Cmd XQ)
/-- The machine that runs x. -/
abbrev other : Machine XQ Store := { prog code with exec := x }
/-- R holds for steps without a call, for coins, and for calls on short strings. -/
structure Cases (R : Move → Move → Prop) : Prop where
  ret : ∀ w, Short w → R (.ret (.seen [], w)) (.ret (.seen [], w))
  coin : ∀ (d : Dist (List Y)) f f', (∀ b, d.Supp b → R (f b) (f' b)) → R (.coin d f) (.coin d f')
  exec : ∀ e (s : Store) (y : In) (fin : Events → World Store), On.called q = some e →
    Upto (2 ^ 31) s.1 ∧ Upto (2 ^ 31) s.2 ∧ Upto (2 ^ 31) y.inp ∧ Upto (2 ^ 32) y.msg ∧ Upto (2 ^ 32) y.priv ∧ Upto (2 ^ 31) y.coins →
    (e = .make → s.1 = [] ∧ s.2 = []) → (∀ u t, noLeak u = noLeak t → Ev.fault ∉ t → fin u = fin t) →
    (∀ t, t = trace O (opened (code e)) [s.1, s.2, y.inp, y.msg, y.priv, y.coins] →
      Short (fin t) ∧ (t.any (·.isFault) = true → (fin t).flag = true)) →
    R ((x e s y).map fun l => (.seen (l.map (see (prog code))), fin l))
      (((prog code).exec e s y).map fun l => (.seen (l.map (see (prog code))), fin l))
variable {code x O q} {R : Move → Move → Prop} {W : Num → Com} {w : World Store} (h : Cases code x O q R) (hT : Tidy code) (hw : Short w)
theorem see_other : see (other code x) = see (prog code) := funext fun e => by cases e <;> rfl
include h hT hw
theorem run_cases (P : Proc Store) (k : Call) (he : On.called q = some k.e) (hm : k.e ≠ .make) (priv : Bytes) (put : Store → Bool → List (Proc Store))
    (hs : Upto (2 ^ 31) P.store.1 ∧ Upto (2 ^ 31) P.store.2 ∧ Upto (2 ^ 31) k.inp ∧ Upto (2 ^ 32) k.msg ∧ Upto (2 ^ 32) priv ∧
      Upto (2 ^ 31) k.coins)
    (hp : ∀ (s : Store) a, Upto (2 ^ 31) s.1 ∧ Upto (2 ^ 31) s.2 → ∀ x ∈ put s a, Upto (2 ^ 31) x.store.1 ∧ Upto (2 ^ 31) x.store.2) :
    R (w.run (other code x) P k priv put) (w.run (prog code) P k priv put) := by
  unfold World.run
  rw [see_other]
  refine h.exec _ P.store ⟨k.inp, k.msg, priv, k.coins⟩ _ he hs (fun z => absurd z hm) (fun u t e hn => ?_) fun t e => ?_
  · obtain ⟨a, b, d, f⟩ := same_marks e hn
    beta_goal
    rw [a, b, d, f]
  · obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hs
    obtain ⟨m1, m2⟩ := hT.marks (O := O) (e := k.e) (by omega) s1 s2 s3 s4 s5 s6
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

theorem step_cases (hW : ∀ d, (W d).Fit) (hc : long q = 0) : R (step (other code x) W w q) (step (prog code) W w q) := by
  cases q with
  | xof p => cases hc
  | claim p ek =>
    refine h.ret _ ?_
    split
    · next k =>
      refine { hw with ek := fun p' b e => ?_ }
      dsimp only [upd] at e
      split at e
      · cases e; exact Upto.nat (by omega)
      · exact hw.ek _ _ e
    · exact hw
  | copy j kg =>
    refine h.ret _ { hw with procs := fun P hP => (List.mem_append.1 hP).elim (hw.procs P) fun m => hw.procs P ?_ }
    exact List.mem_of_getElem? (Option.mem_toList.1 (List.mem_filter.1 m).1)
  | make p =>
    simp only [step]
    by_cases k : Honest W p ∧ w.ek p = none
    · rw [if_pos k, if_pos k, see_other]
      refine h.coin _ _ _ fun ys hys => ?_
      have co : Octs 128 (ys.flatMap bytesOf) := by
        refine ⟨?_, fun x hx => ?_⟩
        · match ys, iid_length _ _ hys with
          | [_, _], _ => simp [bytesOf]
        · obtain ⟨y, -, hx⟩ := List.mem_flatMap.1 hx
          obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
          exact (y j).isLt
      have cu : Upto (2 ^ 20) (ys.flatMap bytesOf) := ⟨by rw [co.1]; omega, co.2⟩
      refine h.exec .make ([], []) ⟨[], [], [], ys.flatMap bytesOf⟩ _ rfl ⟨.nil, .nil, .nil, .nil, .nil, cu.mono (by omega)⟩ (fun _ => ⟨rfl, rfl⟩)
        (fun u t e hn => ?_) fun t e => ?_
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
    · rw [if_neg k, if_neg k]; exact h.ret _ hw
  | start p e other a b inp coins =>
    obtain ⟨l1, l2, l3, l4⟩ := ite_zero hc
    simp only [step]
    cases h1 : w.ek p with
    | none => exact h.ret _ hw
    | some ek =>
      cases h2 : w.input W p e other inp.nat with
      | none => exact h.ret _ hw
      | some y =>
        dsimp only
        by_cases k : Honest W p
        · rw [if_pos k, if_pos k]
          obtain ⟨i1, i2, i3⟩ := hw.input hW k h2
          exact run_cases h hT hw _ _ rfl i1 _ _ ⟨Upto.zeros (by omega), Upto.zeros (by omega), .nat l1,
            ((hw.ek _ _ h1).append i2).mono (by omega), ((hw.secret p).append i3).mono (by omega), .nat l2⟩
            fun s _ hs P hP => (List.mem_append.1 hP).elim (hw.procs P) fun m => List.mem_singleton.1 m ▸ hs
        · rw [if_neg k, if_neg k]; exact h.ret _ hw
  | call j e inp msg =>
    obtain ⟨l1, l2⟩ := ite_zero hc
    simp only [step]
    cases h1 : w.procs[j]? with
    | none => exact h.ret _ hw
    | some P =>
      dsimp only
      by_cases k : e ∈ [Entry.first, .step, .begin, .phase, .close, .handed, .free, .assist]
      · rw [if_pos k, if_pos k]
        have hP := hw.procs P (List.mem_of_getElem? h1)
        exact run_cases h hT hw _ _ rfl (fun z => by cases (show e = .make from z); simp at k) _ _
          ⟨hP.1, hP.2, .nat l1, (Upto.nat l2).mono (by omega), .nil, .nil⟩
          fun s _ hs x hx => (List.mem_or_eq_of_mem_set hx).elim (hw.procs x) fun z => by rw [z]; split <;> exact hs
      · rw [if_neg k, if_neg k]; exact h.ret _ hw
  | hear p inp =>
    simp only [step]
    cases h2 : w.input W p .batch 0 inp.nat with
    | none => exact h.ret _ hw
    | some y =>
      obtain ⟨i1, i2⟩ := hw.file h2
      rw [see_other]
      refine h.exec .hear ([], []) ⟨inp.nat, y.1, y.2, []⟩ _ rfl ⟨.nil, .nil, .nat (ite_zero hc), i1.mono (by omega), i2.mono (by omega), .nil⟩
        nofun (fun u t e hn => ?_) fun t e => ⟨⟨hw.ek, hw.secret, hw.files, hw.procs⟩, fun bad => ?_⟩
      · obtain ⟨-, -, d, f⟩ := same_marks e hn
        beta_goal
        rw [d, f]
      · show (w.flag || t.any (·.isFault) || decide (¬orderly t)) = true
        rw [bad, Bool.or_true, Bool.true_or]
end Threshold.Moulin.Perm
