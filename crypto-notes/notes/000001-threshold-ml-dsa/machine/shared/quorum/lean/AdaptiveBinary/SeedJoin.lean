import AdaptiveBinary.Join
import AdaptiveBinary.SeedStmt
/-! Security of machine code when a corruption reveals the coins of make, from that of the program. -/
namespace Threshold.Moulin.On
open Skel hiding upd
open Skel.Dist Classical Lang Orc Processor
open E2E (Y upd bytesOf)

theorem see_fix {Q σ : Type} (m : Machine Q σ) (x : Bytes) : see (m.fix x) = see m := funext fun e => by cases e <;> rfl
theorem run_fix {Q σ : Type} (m : Machine Q σ) (x : Bytes) (w : World σ) (P) {k : Call} (h : k.e ≠ .make) (priv put) :
    w.run (m.fix x) P k priv put = w.run m P k priv put := by
  unfold World.run; rw [see_fix]; simp only [Machine.fix, if_neg h]
theorem fix_off {Q σ : Type} (m : Machine Q σ) (x : Bytes) (W) (w : World σ) {q : Cmd Q} (h : ∀ p, q ≠ .make p) : step (m.fix x) W w q = step m W w q := by
  cases q with
  | make p => exact absurd rfl (h p)
  | start p e other a b inp coins =>
    simp only [step]
    split
    · next y _ z =>
      rw [run_fix m x w _ (k := ⟨e, other, _, _, _⟩) fun c => by cases (show e = .make from c); cases z]; rfl
    · rfl
  | call j e inp msg =>
    simp only [step]
    split
    · split
      · next k => exact run_fix m x w _ (fun z => by cases (show e = .make from z); simp at k) _ _
      · rfl
    · rfl
  | hear p inp => simp only [step, see_fix]; rfl
  | _ => rfl
theorem coins_upto {ys : List Y} (h : (iid (Dist.unif (MM.univ Y)) 2).Supp ys) : Upto (2 ^ 20) (ys.flatMap bytesOf) := by
  refine ⟨?_, fun x hx => ?_⟩
  · match ys, iid_length _ _ h with
    | [_, _], _ => simp [bytesOf]
  · obtain ⟨y, -, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    exact (y j).isLt

variable {C X τ F : Type} {an : C × X → Ans → Option Ans}
theorem shown_le [Inhabited F] {O : Oracle} {bad} {st : Bytes → _} {st' : Bytes → _} (h : ∀ x, Upto (2 ^ 20) x → Steps (τ := τ) O bad an (st x) (st' x))
    (cmd : C → Option (Cmd XQ)) (fin : F → State Store τ → Orc Bool) (hf : ∀ o s, s.2.1.flag = true → fin o s = .ret true) (A : AdvA (C × X) F) :
    ∀ (s : State Store τ) tb, A.Budget (·.cost bad 0) 0 → (∀ d, (s.1 d).Fit) → Short s.2.1 →
    (under O ((A.via (shown (fun c => cmd c.1) fun x => adaptive (fun c => cmd c.1) (st x)) (s, tb)).bind fun r => fin r.1 r.2.1)).E ind ≤
      (under O (((wrapL an (A.bind fun o => .ret (id o))).via (shown cmd fun x => adaptive cmd (st' x)) (s, tb)).bind fun r => fin r.1 r.2.1)).E ind := by
  induction A with
  | ret o => exact fun _ _ _ _ _ => Rat.le_refl
  | coin d k ih =>
    intro s tb hA hW hw
    simp only [wrapL, Prog.via, Prog.bind, under_coin]
    exact E_mono_supp fun b hb => ih b s tb (hA b hb) hW hw
  | ask c k ih =>
    intro s tb hA hW hw
    have go := fun a s tb => ih a s tb ((hA.2 a).mono (Nat.sub_le ..))
    simp only [wrapL, Prog.via, Prog.bind]
    rw [bind_assoc', bind_assoc', under_bind, under_bind]
    cases c with
    | corrupt p =>
      simp only [bare, shown, adaptive, under_map, under_ret, answerL, Option.elim]
      split
      · next e => exact go _ _ _ (fit_corruptible hW e) (short_shed hw p)
      · exact go _ _ _ hW hw
    | base c =>
      simp only [bare, shown, adaptive, under_coin]
      refine E_mono_supp fun ys hys => ?_
      have u := h _ (coins_upto hys)
      rw [under_map, under_map]
      split
      · rw [under_map, under_map]
        refine u.le _ _ _ _ _ hW (Nat.le_zero.1 hA.1) hw (fun r => E_le_const _ zero_le_one' fun b _ => ind_le_one b)
          (fun a a' w t z e => ?_) fun a w t e f => ?_
        · simp only [answerL, e, Option.map_some, Option.elim]
          exact go _ _ _ hW z
        · simp only [answerL, e, Option.map_none, Option.elim, Prog.via, Prog.bind]
          rw [hf _ (s.1, w, t) f, under_ret, ind_true]
      · simp only [under_ret, answerL, u.nil, Option.map_some, Option.elim]
        exact go _ _ _ hW hw
theorem boundsS_le {x x' D z ν γ} (h : x ≤ x') (b : BoundsS x' D z ν γ) : BoundsS x D z ν γ := ⟨Rat.le_trans h b.1, b.2⟩

variable {ι : Type} {B : ι → Binary Entry} {code : Entry → Lang.Proc} {tr : ι → Entry → Processor.Place → List Nat → Tr}
  (hB : ∀ i, InPlace (B i) code (· = .make) (tr i)) (hT : Tidy code)
include hB hT
theorem fix_le {W : Num → Com} {O : Oracle} {c : CmdOn ι} {w : World Store} {g g' x} (cu : Upto (2 ^ 20) x) (hW : ∀ d, (W d).Fit) (hc : off B code c = 0) (hw : Short w) (h : Owes tr c g g') :
    (under O (step ((machine B code c.2).fix x) W w c.1)).E g ≤ (under O (step ((prog code).fix x) W w c.1)).E g' := by
  by_cases n : ∀ p, c.1 ≠ .make p
  · rw [fix_off _ _ _ _ n, fix_off _ _ _ _ n]; exact step_le hB hT hW hc hw h
  obtain ⟨q, i, H⟩ := c
  obtain ⟨p, n⟩ := Classical.not_forall.1 n
  cases (Classical.not_not.1 n : q = .make p)
  simp only [step, see_fix]
  by_cases k : Honest W p ∧ w.ek p = none
  · rw [if_pos k, if_pos k, under_coin, under_coin]
    refine E_mono _ fun _ => ?_
    refine exec_le hB (fit_of hc).1 h (e := .make) rfl ([], []) ⟨[], [], [], x⟩ (fun v hv => ?_) (fun _ => ⟨rfl, rfl⟩) _
      (fun u t e hn => ?_) fun t e => ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact Upto.nil | exact cu.mono (by omega)
    · obtain ⟨-, b, d, f⟩ := same_marks e hn
      beta_goal
      rw [b, d, f]
    · have m := (hT.marks (O := O) (e := .make) (k := 2 ^ 20) (k' := 2 ^ 20) (by omega) .nil .nil .nil .nil .nil cu).2
      rw [← show t = trace O (opened (code .make)) [[], [], [], [], [], x] from e] at m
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
  · rw [if_neg k, if_neg k, under_ret, under_ret]; exact h.go _ _ _ hw ⟨rfl, rfl⟩ answer_nil
theorem fixes0 (O : Oracle) (x) (cu : Upto (2 ^ 20) x) :
    Steps O (off B code) (answer tr) (fun W s c => step0 ((machine B code c.2).fix x) W s c.1) (step0 ((prog code).fix x)) where
  nil _ := answer_nil
  le W s c g g' hW hc hw h1 h2 h3 := by
    simp only [step0, under_map]
    exact fix_le hB hT cu hW hc hw ⟨fun _ => h1 _, fun a a' w z _ e => h2 a a' w _ z e, fun a w e f => h3 a w _ e f⟩
theorem fixesT (O : Oracle) (K : Clock) (x) (cu : Upto (2 ^ 20) x) :
    Steps O (offT B code) (answerT tr) (fun W s c => stepT ((machine B code c.2).fix x) W K s c.1) (stepT ((prog code).fix x) · K) where
  nil := (stepsT hB hT O K).nil
  le W s c g g' hW hc hw h1 h2 h3 := by
    have on := inner_on (B := B) (code := code) (tr := tr) (C := K) (w := s.1) (t := s.2) (c := c)
    simp only [stepT_eq, ticking]
    cases e : inner K s.1 s.2 c.1 with
    | none => simp only [under_ret]; exact h2 _ _ _ _ hw (on.1 e)
    | some q =>
      dsimp only
      rw [under_map, under_map]
      exact fix_le (c := (q, c.2)) hB hT cu hW ((on.2 q e).1.trans hc) hw
        ⟨fun _ => h1 _, fun a a' w z _ v => h2 a a' w _ z ((on.2 q e).2 ▸ v), fun a w v f => h3 a w _ ((on.2 q e).2 ▸ v) f⟩
theorem secureS_on {red} (h : SecureS (fun e => opened (code e)) red) : SecureOnS B code (liftA (answer tr) id red) := fun W A z ν γ a b =>
  boundsS_le (lazy_le_of_under E2E.PF.univ_ne _ _ [] ind ind fun O _ => shown_le (fixes0 hB hT O) some
    (fun o s => won (codeMachine code) s.1 s.2.1 Fips.verify o) (fun o s f => by simp only [won, f, if_true]) A _ _ b (fun d => (a.1 d).1) short_start)
    (h W _ z ν γ (within_wrap id a))
theorem secureTS_on {red} (h : SecureTS (fun e => opened (code e)) red) :
    SecureOnTS B code fun W K => liftA (answerT tr) id (red · K) W := fun W K A z ν γ c a b =>
  boundsS_le (lazy_le_of_under E2E.PF.univ_ne _ _ [] ind ind fun O _ => shown_le (fixesT hB hT O K) Timed.cmd
    (fun o s => wonT (codeMachine code) s.1 K Fips.verify o s.2) (fun o s f => by simp only [wonT, f, if_true]) A _ _ b (fun d => (a.1 d).1) short_start)
    (h W K _ z ν γ c (within_wrap id a))
end Threshold.Moulin.On
