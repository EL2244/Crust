import Model.AM.BDeal
import Model.AM.BLinks
set_option linter.unusedSectionVars false
namespace E2E.AD.FB
open Lean.Grind MM Fields Classical
open E2E.PE (Inv mem_hon Plain)
open MM.Packed MM.Packed.Lay
attribute [local irreducible] Par.task corrs pshare Par.piece Par.share
variable {R : Par} {ω ω' ω0 : Om} {t : RunSt}

theorem ends (h : R.Ok) (hi : Inv R ω0 t) (th : Deep R t) (ω' : Om) {S H : List Id} (hS : S ⊆ R.places) (hH : H ⊆ R.hon R.places)
    (hp : R.pk → H ⊆ R.S) :
    Ends R.C S H (fun j => (R.viewAt ω t j).s.p) (fun j => (R.viewAt ω' t j).s.p) ∧
    Ends R.C S H (fun j => (R.viewAt ω t j).s.q) fun j => (R.viewAt ω' t j).s.q := by
  refine ⟨⟨fun d hd c j hj ne l n => ?_, fun d _ c j hj l n => mix_cor c (mem_hon.1 (hH hj)).2 _ _ _ _ _⟩,
    ⟨fun d hd c j hj ne l n => ?_, fun d _ c j hj l n => mix_cor c (mem_hon.1 (hH hj)).2 _ _ _ _ _⟩⟩
  all_goals
    obtain ⟨Jd, Jj, a1, a2, a3, a4⟩ := links h hi th (hH hj) (fun p => hp p hj) (mem_hon.2 ⟨hS hd, c⟩) ne
    simp only [PE.viewAt_eq a1, PE.viewAt_eq a2]
    exact ⟨mix_link ne c (mem_hon.1 (hH hj)).2 a3 a4 _ _ _ _ _, mix_link ne c (mem_hon.1 (hH hj)).2 a3 a4 _ _ _ _ _⟩

theorem send_nil_plain [Plain R] (v : View) {d : Id} (hd : d ∈ R.D) : R.send v .nil d [] = R.dealMsg v d := by
  rw [PE.send_plain]
  split
  · unfold Par.sendR; simp [D_subS R hd]
  · unfold Par.sendKB; simp
theorem send_nil_pk (p : R.pk) (v : View) (d : Id) : (R.send v .nil d []).give = R.pDeal v d := by
  rw [PP.send_eq p]; unfold Par.sendP; simp
theorem corrs_len {F : Type} [Field F] (pt : Id → F) (G : List Id) (dg wd cnt : Nat) (st st' : Id → Id → Nat → F) (i : Id) :
    (corrs pt G dg wd cnt st i).length = (corrs pt G dg wd cnt st' i).length := by
  unfold corrs; exact flat_len _ _ _ _

section
variable (h : R.Ok) (hi : Inv R ω0 t) (th : Deep R t)
  (same : ∀ j J, t.join j = some J → R.send (view R.C ω' j J) .nil j [] = R.send (view R.C ω j J) .nil j [])
include h hi th same
theorem same_at {d : Id} (hd : d ∈ R.places) (c : R.C d = false) :
    R.send (R.viewAt ω t d) .nil d [] = R.send (R.viewAt ω' t d) .nil d [] := by
  obtain ⟨⟨J, e⟩, _⟩ := th d (mem_hon.2 ⟨hd, c⟩)
  rw [PE.viewAt_eq e, PE.viewAt_eq e, same d J e]
theorem plain_cons [Plain R] (kept : Bool) {H : List Id} (hH : ∀ j ∈ H, j ∈ R.recv kept ∧ R.C j = false) (hs : H ⊆ R.hon R.places) :
    (∀ n, n < R.cntP kept → Cons ptP (R.deg kept) H (fun j => PE.shAtP R ω' t j (PE.valOf kept n)) →
      Cons ptP (R.deg kept) H fun j => PE.shAtP R ω t j (PE.valOf kept n)) ∧
    ∀ n, n < R.cntQ kept → Cons ptQ (R.deg kept) H (fun j => PE.shAtQ R ω' t j (PE.valOf kept n)) →
      Cons ptQ (R.deg kept) H fun j => PE.shAtQ R ω t j (PE.valOf kept n) := by
  have DP : R.D ⊆ R.places := fun _ x => S_places R (D_subS R x)
  have E := ends (ω := ω) h hi th ω' DP hs fun p => absurd p (PE.npk R)
  have m : ∀ d ∈ R.D, R.C d = false → R.dealMsg (R.viewAt ω t d) d = R.dealMsg (R.viewAt ω' t d) d := fun d hd c => by
    rw [← send_nil_plain _ hd, ← send_nil_plain _ hd]; exact same_at h hi th same (DP hd) c
  refine ⟨fun n hn c => cons_add c ?_, fun n hn c => cons_add c ?_⟩
  · cases kept
    · exact share_diff h (lt_P_q (Nat.le_refl 256)).1 false hH E.1
        (fun d hd c j => congrArg (fun x : Msg => (x.plain j).p) (m d hd c)) hn fun j i => (((t.tr j).headD .nil).prv.plain i).p
    · exact share_diff h (lt_P_q (Nat.le_refl 256)).1 true hH E.1
        (fun d hd c j => congrArg (fun x : Msg => (x.kept j).p) (m d hd c)) hn fun j i => (((t.tr j).headD .nil).prv.kept i).p
  · cases kept
    · exact share_diff h (lt_P_q (Nat.le_refl 256)).2 false hH E.2
        (fun d hd c j => congrArg (fun x : Msg => (x.plain j).q) (m d hd c)) hn fun j i => (((t.tr j).headD .nil).prv.plain i).q
    · exact share_diff h (lt_P_q (Nat.le_refl 256)).2 true hH E.2
        (fun d hd c j => congrArg (fun x : Msg => (x.kept j).q) (m d hd c)) hn fun j i => (((t.tr j).headD .nil).prv.kept i).q
theorem packed_cons (p : R.pk) :
    (∀ n, n < nW R.task + 12 → Cons ptP R.f (R.hon R.S) (fun j => PP.atW R ω' t j n) → Cons ptP R.f (R.hon R.S) fun j => PP.atW R ω t j n) ∧
    ∀ n, n < R.task.n2 → Cons ptQ R.f (R.hon R.S) (fun j => PP.atQ R ω' t j n) → Cons ptQ R.f (R.hon R.S) fun j => PP.atQ R ω t j n := by
  have E := ends (ω := ω) h hi th ω' (S := R.places) (H := R.hon R.S) (fun _ x => x) (hon_mono (S_places R)) fun _ _ x => (mem_hon.1 x).1
  have m : ∀ d ∈ R.places, R.C d = false → R.pDeal (R.viewAt ω t d) d = R.pDeal (R.viewAt ω' t d) d := fun d hd c => by
    rw [← send_nil_pk p, ← send_nil_pk p, same_at h hi th same hd c]
  have hH : ∀ j ∈ R.hon R.S, j ∈ R.places ∧ j ∈ R.S ∧ R.C j = false := fun j hj =>
    ⟨S_places R (mem_hon.1 hj).1, (mem_hon.1 hj).1, (mem_hon.1 hj).2⟩
  refine ⟨fun n hn c => ?_, fun n hn c => cons_add c ?_⟩
  · cases e : Layout.srcWN R.task n with
    | none => exact c.congr fun j _ => by simp only [PP.atW, Par.onW, e]
    | some x =>
      have hx : x < R.task.n1 := by
        have := Layout.baseW_eq (T := R.task)
        unfold Layout.srcWN at e
        split at e
        · cases e; omega
        · split at e <;> cases e; omega
      refine cons_add c ?_
      simp only [PP.atW, Par.onW, e]
      refine pshare_diff (PP.pl_nodup h p) ((PP.sepP h p).party.subset (PE.S_nodup h) (S_places R)) (PP.openW h p) R.task.wd_pos hH
        E.1 (.point true) (fun d hd c => ?_) hx fun j => ((t.tr j).headD .nil).prv.gW.p
      have q := congrArg Vec.p (m d hd c)
      unfold Par.pDeal at q
      simp only at q
      have q1 := (List.append_inj q (by simp only [List.length_append]; rw [corrs_len, corrs_len ptP R.S])).1
      exact (List.append_inj q1 (corrs_len _ _ _ _ _ _ _ _)).2
  · exact pshare_diff (PP.pl_nodup h p) ((PP.distQ h p).subset (PE.S_nodup h) (S_places R)) (PP.openW h p) R.task.wd_pos hH
      E.2 (.point true) (fun d hd c => congrArg Vec.q (m d hd c)) hn fun j => ((t.tr j).headD .nil).prv.gW.q
end

theorem vis_deep (h : R.Ok) (hi : Inv R ω0 t) (th : Deep R t)
    (same : ∀ j J, t.join j = some J → R.send (view R.C ω' j J) .nil j [] = R.send (view R.C ω j J) .nil j [])
    (c : ConsAll R ω' t) : ConsAll R ω t := by
  unfold ConsAll at c ⊢
  by_cases k : R.kind = .reshare
  · rw [if_pos k] at c ⊢
    have : Plain R := .of_rs k
    have x := plain_cons h hi th same true (H := R.hon R.N)
      (fun j hj => ⟨by unfold Par.recv; simp only [k, if_true]; exact (mem_hon.1 hj).1, (mem_hon.1 hj).2⟩) (hon_mono (N_places R))
    have e : R.deg true = R.f' := if_pos ⟨k, rfl⟩
    have e1 : R.cntP true = 3984 := by unfold Par.cntP; simp [k]
    have e2 : R.cntQ true = 1824 := by unfold Par.cntQ; simp [k]
    rw [e, e1, e2] at x
    exact ⟨fun n hn => x.1 n (by omega) (c.1 n hn), fun n hn => x.2 n (by omega) (c.2 n hn)⟩
  · rw [if_neg k] at c ⊢
    by_cases p : R.pk
    · rw [if_pos p] at c ⊢
      have x := packed_cons h hi th same p
      exact ⟨fun n hn => x.1 n hn (c.1 n hn), fun n hn => x.2 n (by unfold Index.Task.n2; omega) (c.2 n hn)⟩
    · rw [if_neg p] at c ⊢
      have : Plain R := .of_ok h p
      have e : ∀ b, R.deg b = R.f := fun b => if_neg fun x => k x.1
      have x := plain_cons h hi th same false (H := R.hon R.D)
        (fun j hj => ⟨by unfold Par.recv; simp only [k, if_false, Bool.false_eq_true]; exact (mem_hon.1 hj).1, (mem_hon.1 hj).2⟩)
        (hon_mono fun _ x => S_places R (D_subS R x))
      have y := plain_cons h hi th same true (H := R.hon R.S)
        (fun j hj => ⟨by unfold Par.recv; simp only [k, if_false, if_true]; exact (mem_hon.1 hj).1, (mem_hon.1 hj).2⟩)
        (hon_mono (S_places R))
      have e1 : R.cntP false = R.c1 := by unfold Par.cntP; simp [k]
      have e2 : R.cntQ false = 32 := by unfold Par.cntQ; simp [k]
      have e3 : R.cntP true = R.nP + 12 := by unfold Par.cntP; simp [k]
      have e4 : R.cntQ true = R.nq + 32 := by unfold Par.cntQ; simp [k]
      rw [e, e1, e2] at x; rw [e, e3, e4] at y
      refine ⟨fun v hv => ?_, fun v hv => ?_⟩
      · cases v with
        | inl n => exact x.1 n hv (c.1 (.inl n) hv)
        | inr n => exact y.1 n hv (c.1 (.inr n) hv)
      · cases v with
        | inl n => exact x.2 n hv (c.2 (.inl n) hv)
        | inr n => exact y.2 n hv (c.2 (.inr n) hv)

end E2E.AD.FB
