import Model.PA.StepStart
import Model.PA.StepKey
import Model.PA.StepBatch
import Model.PA.StepOnline
import Model.PA.Finish
namespace E2E.PA
open Lean.Grind MM Fields Classical Skel

variable {U : Setup} {E : Env} {cap : Caps} {s s' : World} {h : VH}

theorem inv_init : Inv U E {} [] cap :=
  ⟨⟨rfl, List.nodup_nil, fun _ x => (nomatch x), fun _ _ x => (nomatch x), fun _ x => (nomatch x), fun _ x => (nomatch x),
    fun _ _ _ _ _ _ x => (nomatch x), fun _ x => (nomatch x), fun _ _ x => (nomatch x)⟩,
   ⟨rfl, fun _ => Iff.rfl, rfl, Nat.zero_le _, Nat.zero_le _⟩⟩

theorem Inv.side (I : Inv U E s h cap) (e1 : s'.procs = s.procs) (e2 : s'.runs = s.runs) (e3 : s'.tags = s.tags)
    (e4 : s'.disk = s.disk) (e5 : s'.kgs = s.kgs) (e6 : s'.bats = s.bats) (e7 : s'.blocks = s.blocks)
    (l1 : ∀ x ∈ s.log, x ∈ s'.log) (l2 : ∀ x ∈ s'.log, x ∈ s.log ∨ ∃ p a, x = .approved p a) : Inv U E s' h cap :=
  ⟨I.1.step ⟨Ext.refl h, e2 ▸ List.prefix_refl _, l1, fun _ _ x => e4 ▸ x, fun _ P x => ⟨P, e1 ▸ x, PLe.refl P⟩,
      fun _ Q _ _ a b => .inl ⟨Q, e1 ▸ a, b, rfl⟩⟩
    (e2 ▸ I.1.pars) (e2 ▸ I.1.nodup) (fun _ x => .inl (e2 ▸ x)) (fun _ _ x => .inl (e1 ▸ x)) (fun _ x => .inl (e3 ▸ x))
    (fun _ x => .inl x) (fun _ _ _ _ _ x => .inl x) (fun x y => (l2 x y).imp id fun ⟨_, _, e⟩ => e ▸ trivial)
    (fun _ _ x => .inl (e4 ▸ x)), I.2.same e5 e6 e7⟩

theorem Inv.call (I : Inv U E s h cap) {q a} (hs : SaneStep h q a) (hq : ∀ R, q ≠ .new R) (hp : ∀ n, ¬ IsPass q a n)
    (hf : ∀ n i w, q ≠ .form n i w) (hc : CallFact U E s ((q, a) :: h) (q, a)) : Inv U E s ((q, a) :: h) cap :=
  ⟨I.1.step (Grow.hist (ext_cons hs)) ((pars_other hq).trans I.1.pars) I.1.nodup (fun _ x => .inl x) (fun _ _ x => .inl x)
    (fun _ x => .inl x) (fun _ y => (List.mem_cons.1 y).elim (fun e => .inr (e ▸ hc)) .inl)
    (fun n i w _ _ y => (List.mem_cons.1 y).elim (fun e => absurd (congrArg Prod.fst e).symm (hf n i w)) .inl)
    (fun _ x => .inl x) (fun _ _ x => .inl x), I.2.other I.1.bounded hp rfl rfl rfl⟩

theorem safe_ctrl (named : Bool) (I : Inv U E s h cap) (q : Cmd) : Safe E cap (ctrl U cap E named s q) h (Keeps U E cap) := by
  have lt : ∀ {t n : Nat} {ns} {P : Proc}, s.procs[t]? = some P → P.run = some (n, ns) → n < s.runs.length :=
    fun a b => (List.getElem?_eq_some_iff.1 ((I.1.procs _ _ a).run _ _ b).1).1
  have lp : h.pars.length = s.runs.length := by rw [I.1.pars, List.length_map]
  cases q with
  | hash x => exact Safe.map ((I.liftV _).mono fun _ _ y => y.1)
  | okRun p a => exact I.side rfl rfl rfl rfl rfl rfl rfl (fun _ x => x) fun _ x => .inl x
  | approve p a =>
    simp only [ctrl]; split
    · exact I
    · exact I.side rfl rfl rfl rfl rfl rfl rfl (fun _ x => List.mem_cons_of_mem _ x)
        fun _ x => (List.mem_cons.1 x).elim (fun e => .inr ⟨_, _, e⟩) .inl
  | withdraw p a => exact I.side rfl rfl rfl rfl rfl rfl rfl (fun _ x => x) fun _ x => .inl x
  | holds r b => exact I.side rfl rfl rfl rfl rfl rfl rfl (fun _ x => x) fun _ x => .inl x
  | peek hd name ns i link known => exact safe_preview I _ i link known
  | task p hd name =>
    simp only [ctrl]; split
    · exact I
    rename_i hx
    obtain ⟨h1, h2, h3⟩ := Classical.not_not.1 hx
    split
    · exact inv_task (ok := s.okRun) I h1 h2 h3
    · split
      · exact inv_task I h1 h2 h3
      · exact I
  | drop t =>
    simp only [ctrl]; split
    · exact I.dead ‹_›
    · exact I
  | first t ns intact known =>
    simp only [ctrl]; split
    · split
      · exact I
      · rename_i P hP hx
        exact safe_first I hP (by cases e : P.run <;> simp_all) _ _ _
    · exact I
  | fin t =>
    simp only [ctrl]; split
    · split
      · rename_i P hP _ _ _ n ns _ hr _
        refine ⟨⟨I.general.1, I.general.2.1, I.general.2.2, lp ▸ lt hP hr⟩, fun a ha => ?_⟩
        cases a with
        | out o =>
          have := I.call ha (fun _ => nofun) (fun _ ⟨_, _, _, _, _, e, _⟩ => nomatch e) (fun _ _ _ => nofun) trivial
          cases o with
          | pass => exact ha.elim
          | _ => exact this
        | _ => exact safe_fail
      · exact I
    · exact I
  | reply t x =>
    simp only [ctrl]; split
    · split
      · rename_i P hP _ _ _ n ns _ hr hc
        refine ⟨⟨I.general.1, I.general.2.1, I.general.2.2, lp ▸ lt hP hr⟩, fun a ha => ?_⟩
        cases a with
        | out o =>
          cases o with
          | pass => exact safe_passed I hP hr hc ha
          | _ => exact I.call ha (fun _ => nofun) (fun _ ⟨_, _, _, _, _, _, e⟩ => nomatch e) (fun _ _ _ => nofun) (lt hP hr)
        | _ => exact safe_fail
      · rename_i P hP _ _ _ n ns cs _ hr hc
        split
        · exact safe_keygenPost I hP hr hc ‹_› x
        · exact safe_batchPost I hP hr hc ‹_› x
        · exact safe_lastEcho I hP x
      · exact I
    · exact I
  | request t J M =>
    simp only [ctrl]; split
    · split
      · exact safe_begin I ‹_› ‹_› ‹_› ‹_› J M
      · exact I
    · exact I
  | phase t u x =>
    simp only [ctrl]; split
    · split
      · split
        · exact I
        · exact safe_online I ‹_› ‹_› ‹_› ‹_› ‹_› x
      · exact I
    · exact I
  | free t u j x => exact safe_keyed I t u j x

end E2E.PA

namespace E2E
open PA
theorem hopA2 : StmtA2 := fun U cap named E _ hS =>
  have H := fun {α : Type} (A : Adv α) => Safe.via (E := E) (cap := cap) (I := fun s h => Inv U E s h cap)
    (fun _ _ q I => safe_ctrl named I q) (A E) {} [] inv_init
  ⟨fun A => Safe.pr_le hS ((H A).bind fun r _ I => safe_forged I r.1),
   fun A => Safe.pr_le hS ((H A).bind fun r _ I => safe_guessed I r.1)⟩
end E2E
