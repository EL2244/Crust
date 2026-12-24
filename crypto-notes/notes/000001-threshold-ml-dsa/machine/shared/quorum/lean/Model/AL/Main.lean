import Model.AL.PCtrl
import Model.AL.PCorruption
import Model.AL.PFinish
import Model.AL.A1
import Model.AL.Bud
/-! Hop A with adaptive corruption. -/
namespace E2E.AL
open Lean.Grind MM Fields Classical Skel E2E.AD E2E.PA
variable {G : End} {U : Setup} {E : Env} {nC : Nat} {cap : Caps} {s : World} {h : VH}

/-- What holds between the commands. -/
structure InvA (E : Env) (nC : Nat) (cap : Caps) (z : Setup × World) (g : VHA) : Prop where
  inv : P.Inv z.1 E z.2 (flat g) cap
  sz : sizesOf g = z.2.runs.map fun r => sizeOf' z.1 r.hd
  sets : Sets z.1 nC
/-- At most one run is new, and it has the sizes N. -/
def Runs (U : Setup) (s : World) (N : Nat × Nat) (r : Ans × World) : Prop :=
  r.2.runs = s.runs ∨ ∃ x, r.2.runs = s.runs ++ [x] ∧ sizeOf' U x.hd = N

theorem Sets.addOn (hS : Sets U nC) (D i) : Sets (U.addOn D i) nC := fun d =>
  Nat.le_trans (UB.B_more _ (Nat.sub_le_sub_left (List.Nodup.length_le_of_subset (((List.nodup_finRange 128).filter _).filter _) fun _ m =>
    List.mem_filter.2 ⟨(List.mem_filter.1 m).1, Bool.or_eq_true_iff.2 (.inl (List.mem_filter.1 m).2)⟩) _)) (hS d)
theorem start_par (hS : Sets U nC) (hd : Head) : Start nC (sizeOf' U hd) (U.par hd) := by
  have n : (((U.com hd.desc).parties.filter (U.com hd.desc).cor).map oldId).Nodup :=
    List.Pairwise.map _ (fun _ _ k e => k (Fin.ext (congrArg Fin.val e :))) (((List.nodup_finRange 128).filter _).filter _)
  have l := n.length_le_of_subset (l₂ := (U.par hd).cOld) fun j m => by
    obtain ⟨i, a, rfl⟩ := List.mem_map.1 m
    obtain ⟨a, b⟩ := List.mem_filter.1 a
    exact List.mem_filter.2 ⟨List.mem_filter.2 ⟨List.mem_finRange _, decide_eq_true i.2⟩, by
      rw [par_C_old, Cmt.bad, b, (List.mem_filter.1 a).2]; rfl⟩
  rw [List.length_map] at l
  refine ⟨fun j m => ?_, Nat.le_trans (UB.B_more _ (Nat.sub_le_sub_left l _)) (hS hd.desc)⟩
  obtain ⟨a, b⟩ := List.mem_filter.1 m
  obtain ⟨i, rfl⟩ := exists_old (j := j) (by simpa using (List.mem_filter.1 a).2)
  rw [par_C_old, Cmt.bad, Bool.and_eq_true] at b
  exact of_decide_eq_true b.1
theorem xs_out {N q} {k : RunOut → Ans × World} {Q} (a : ¬ q.final ∧ Extra nC cap h N q) (b : ∀ o, Q (k o)) :
    XS nC cap N Q (askOut q fun o => .ret (k o)) h :=
  And.intro a fun y => by cases y <;> first | exact b _ | exact fun b _ => b.elim
theorem xs_ctrl (named : Bool) (I : P.Inv U E s h cap) (hS : Sets U nC) (x : Cmd) :
    XS nC cap (sizes U s x) (Runs U s (sizes U s x)) (ctrl1 U cap E named s x) h := by
  by_cases c : Opens' x
  case neg =>
    have := walk U cap E named s x (off h) 0 0 c (fun _ => Nat.le_refl _) fun Q n ns a r => by
      have k : ∀ {t : Nat}, s.procs[t]? = some Q → (U.par Q.hd).C Q.i = false → Cheap (off h) 0 0 n Q.i := fun e f => by
        have y : Here h n Q.i := ⟨_, I.1.par ((I.1.procs _ Q e).run n ns r).1, f⟩
        constructor <;> intros <;> simp [off, y]
      cases x <;> first | exact a.elim | exact k a.1 ((I.1.procs _ Q a.1).st.place.2.1 a.2) | exact k a.1 ((I.1.procs _ Q a.1).st.cor.trans a.2)
    simp only [Nat.zero_mul, Nat.mul_zero, Nat.add_zero] at this
    have w : ∀ {T : CP} {n}, PG.BI (off h) (fun r => r.2.runs = s.runs) T n → PG.BI (off h) (Runs U s (sizes U s x)) T n := fun {T} => by
      induction T with
      | ret => exact .inl
      | ask q k ih => exact fun y => ⟨y.1, fun a => ih a (y.2 a)⟩
      | coin d k ih => exact fun y b hb => ih b (y b hb)
    exact xs_off (fun _ _ => id) (w this)
  have lt : ¬ cap.run ≤ s.runs.length → h.pars.length < cap.run := fun y => by rw [I.1.len]; omega
  cases x with
  | first t ns intact known =>
    rw [ctrl1, if_neg (show ¬ Barred U s _ from id)]
    simp only [ctrl]; split
    · rename_i Q e
      rw [show sizes U s (.first t ns intact known) = sizeOf' U Q.hd by simp [sizes, e]]
      split
      · exact .inl rfl
      unfold firstReply; dsimp only; split
      · exact .inl rfl
      split
      · exact xs_out ⟨id, trivial⟩ fun _ => .inl rfl
      split
      · exact fun b _ => b.elim
      · exact ⟨⟨id, lt ‹_›, start_par hS _⟩, fun _ => xs_out ⟨id, trivial⟩ fun _ => .inr ⟨_, rfl, rfl⟩⟩
    · exact .inl rfl
  | peek hd name ns i link known =>
    rw [ctrl1, if_neg (show ¬ Barred U s _ from id)]
    simp only [ctrl, preview]; split
    · exact .inl rfl
    split
    · exact xs_out ⟨id, trivial⟩ fun _ => .inl rfl
    split
    · exact fun b _ => b.elim
    · exact ⟨⟨id, lt ‹_›, start_par hS _⟩, fun _ => xs_out ⟨id, trivial⟩ fun _ => .inr ⟨_, rfl, rfl⟩⟩
  | _ => exact c.elim

theorem safe_ctrlA (named : Bool) (z : Setup × World) (g : VHA) (q : CmdA) (I : InvA E nC cap z g) :
    SafeA G E nC cap (ctrlA cap E named z q) g fun r g' => InvA E nC cap r.2 g' := by
  cases q with
  | c x =>
    have a : Safe E cap (ctrl1 z.1 cap E named z.2 x) (flat g) (P.Keeps z.1 E cap) := by
      unfold ctrl1; split
      · exact I.inv
      · exact P.safe_ctrl named I.inv x
    refine (safe_lift a (xs_ctrl named I.inv I.sets x)).bind fun r g' ⟨b, c, k, e⟩ => ⟨b, ?_, I.sets⟩
    have l := (sizes_len g').trans b.1.len
    rw [e, I.sz, List.length_append, List.length_map, List.length_replicate] at l
    show _ = r.2.runs.map _
    rcases c with c | ⟨y, c, d⟩ <;> rw [c] at l ⊢
    · rw [e, I.sz, show k = 0 by omega]; exact List.append_nil _
    · rw [e, I.sz, show k = 1 by simpa using l, List.map_append, ← d]; rfl
  | corrupt D i =>
    refine And.intro (show LegalCorruption _ _ _ _ _ from I.sz ▸ P.legal_corruption I.inv) fun a ha => ?_
    cases a with
    | a => exact ha.elim
    | opened l d => exact ⟨I.inv.corruption, (sizes_corruption ..).trans I.sz, I.sets.addOn D i⟩
/-- Hop A for each end that makes legal calls and accepts inside the event W only. -/
theorem hopA_of {α : Type} (hS : Sets U nC) (named : Bool) (A : AdvA α) (fin : FinA α) (W : VHA → Prop) {S : Sys VQA VAA}
    (sane : SaneA G E nC cap S)
    (H : ∀ o z g, InvA E nC cap z g → SafeA G E nC cap (liftA (0, 0) (fin o z.1 z.2)) g fun x g' => x = true → W g') :
    ((progA U cap named A fin E).out S).Pr id ≤ valA G E nC cap S W (progA U cap named A fin E) :=
  SafeA.pr_le sane ((SafeA.via (safe_ctrlA named) (A E) (U, {}) [] ⟨P.inv_init, rfl, hS⟩).bind fun r g I => H r.1 r.2 g I)
theorem hopAA : StmtA := fun G _ nC cap named E A hS =>
  hopA_of hS named A _ _ (hopA1A G E nC cap) fun o _ _ I => P.safe_forgedN I.inv o _

end E2E.AL
