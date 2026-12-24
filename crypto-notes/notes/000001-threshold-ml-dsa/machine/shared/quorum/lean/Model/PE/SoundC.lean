import Model.PE.SoundB
set_option linter.unusedSectionVars false
namespace E2E.PE.Snd
open Lean.Grind MM MM.Pg Fields Classical

section
variable {R : Par} (h : R.Ok) [Plain R] (hk : R.kind ≠ .reshare)
def layS (R : Par) : Layout FP EP {v // InP R v} :=
  ⟨XP, 972, R.M2, zetaL, nat, fun e k => ⟨R.layout.el e k, by simp only [Par.layout, InP, Par.c1]; omega⟩, keySeg⟩
theorem ren_layS : renLay Subtype.val (layS R) = R.layout := rfl
def coinS (R : Par) (k : Nat) : {v // InQ R v} := ⟨.inl (k % 32), by simp only [InQ]; omega⟩
def SendInv (R : Par) (m : Nat) (ω ω' : Om) : Prop := ∀ i ∈ R.S, ∀ J tr, tr.length < m →
  R.sendKB (view R.C ω' i J) i tr = R.sendKB (view R.C ω i J) i tr
include h hk
theorem cnt_le (b : Bool) : ndeal (R.cntP b) R.wd ≤ 2 ^ 22 ∧ ndeal (R.cntQ b) R.wd ≤ 2 ^ 22 := by
  have z := sz h hk; have := z.work; have := z.nP; have := z.nq
  refine ⟨ndeal_le h ?_, ndeal_le h ?_⟩ <;> cases b <;> simp only [Par.cntP, Par.cntQ, hk, if_false, if_true, Bool.false_eq_true] <;> omega
theorem shiftP {δ : {v // InP R v} → FP → FP} (hδ : (dealtP h hk).Adm δ) (ω : Om) (i : Id) (J : Join) :
    let v := view R.C ω i J; let v' := view R.C ((dealtP h hk).shift δ ω) i J
    R.dealMsg v' i = R.dealMsg v i ∧ (∀ x, v'.s.p (.inr x) = v.s.p (.inr x)) ∧ v'.s.q = v.s.q ∧ v'.blk = v.blk ∧
    ∀ tr x, i ∈ R.recv (keptOf x) → R.shP v' i tr x = R.shP v i tr x + extD δ x (ptP i) := by
  have a := adm_ext hk hδ
  have s := view_tr (d := ⟨dealD R (extD δ), zeroA Fq⟩) (dealD_quiet h a) (zeroA_quiet _) ω i J
  have e := sh_zero s.2.1
  refine ⟨?_, fun x => ?_, e, s.2.2, fun tr x hi => ?_⟩
  · unfold Par.dealMsg
    simp only [show (dealtP h hk).shift δ ω = tr ⟨dealD R (extD δ), zeroA Fq⟩ ω from rfl, e,
      piece_sh h hpP a (sh_deal s.1) _ (cnt_le h hk _).1]
  · funext a b n
    rw [show (dealtP h hk).shift δ ω = tr ⟨dealD R (extD δ), zeroA Fq⟩ ω from rfl, s.1 _ trivial]
    simp only [dealD_pad]; split <;> grind
  · have := fun b del hi n => share_all h hpP a (fun v hv x => by
      have : ¬ InP R v := fun c => by have := inP_lt h hk v c; omega
      simp only [extD, this, dif_neg, not_false_eq_true]) (sh_deal s.1) b del hi n
    cases x <;> exact this _ _ hi _
theorem shiftQ {δ : {v // InQ R v} → Fq → Fq} (hδ : (dealtQ h hk).Adm δ) (ω : Om) (i : Id) (J : Join) :
    let v := view R.C ω i J; let v' := view R.C ((dealtQ h hk).shift δ ω) i J
    R.dealMsg v' i = R.dealMsg v i ∧ (∀ x, v'.s.q (.inr x) = v.s.q (.inr x)) ∧ v'.s.p = v.s.p ∧ v'.blk = v.blk ∧
    ∀ tr x, i ∈ R.recv (keptOf x) → R.shQ v' i tr x = R.shQ v i tr x + extD δ x (ptQ i) := by
  have a := adm_ext hk hδ
  have s := view_tr (d := ⟨zeroA FP, dealD R (extD δ)⟩) (zeroA_quiet _) (dealD_quiet h a) ω i J
  have e := sh_zero s.1
  refine ⟨?_, fun x => ?_, e, s.2.2, fun tr x hi => ?_⟩
  · unfold Par.dealMsg
    simp only [show (dealtQ h hk).shift δ ω = tr ⟨zeroA FP, dealD R (extD δ)⟩ ω from rfl, e,
      piece_sh h hpQ a (sh_deal s.2.1) _ (cnt_le h hk _).2]
  · funext a b n
    rw [show (dealtQ h hk).shift δ ω = tr ⟨zeroA FP, dealD R (extD δ)⟩ ω from rfl, s.2.1 _ trivial]
    simp only [dealD_pad]; split <;> grind
  · have := fun b del hi n => share_all h hpQ a (fun v hv x => by
      have : ¬ InQ R v := fun c => by have := inQ_lt h hk v c; omega
      simp only [extD, this, dif_neg, not_false_eq_true]) (sh_deal s.2.1) b del hi n
    cases x <;> exact this _ _ hi _
theorem recv_of {i : Id} (hi : i ∈ R.D) (b : Bool) : i ∈ R.recv b := by
  have := D_sub h hi; cases b <;> simp [Par.recv, hk, hi, this]
theorem sendInv_P {c : Nat} (hc : c ≤ 2) {δ : {v // InP R v} → FP → FP} (hδ : (dealtP h hk).Adm δ)
    (hs : ∀ n, ¬ (layS R).IsCoord c n → ∀ x, δ n x = 0) (ω : Om) : SendInv R (R.k + 2 * c) ω ((dealtP h hk).shift δ ω) := by
  intro i hi J tr hm
  obtain ⟨a1, a2, a3, a4, a5⟩ := shiftP h hk hδ ω i J
  have z : ∀ x, ¬ R.layout.IsCoord c x → ∀ y, extD δ x y = 0 := fun x hx y => by
    unfold extD; split
    · exact hs _ (fun ⟨k, h1, h2⟩ => hx ⟨k, h1, congrArg Subtype.val h2⟩) y
    · rfl
  have eq : R.shQ (view R.C ((dealtP h hk).shift δ ω) i J) i tr = R.shQ (view R.C ω i J) i tr := by
    funext x; cases x <;> simp only [Par.shQ, a3]
  refine send_congr h hk c hc hm a1 a2 (fun x => by rw [a3]) a4 (fun n => ?_) (fun n => by rw [eq]) (fun hd x hx => ?_)
    fun _ _ n => by rw [eq]
  · rw [a5 tr _ (by simp [keptOf, Par.recv, hk, hi]), z _ fun ⟨_, _, e⟩ => by cases e]; grind
  · rw [a5 tr _ (recv_of h hk hd _), z _ hx]; grind
theorem sendInv_Q {δ : {v // InQ R v} → Fq → Fq} (hδ : (dealtQ h hk).Adm δ)
    (hs : ∀ n, ¬ (∃ k, k < XQ.dim ∧ coinS R k = n) → ∀ x, δ n x = 0) (ω : Om) : SendInv R R.k ω ((dealtQ h hk).shift δ ω) := by
  intro i hi J tr hm
  obtain ⟨a1, a2, a3, a4, a5⟩ := shiftQ h hk hδ ω i J
  have eq : R.shP (view R.C ((dealtQ h hk).shift δ ω) i J) i tr = R.shP (view R.C ω i J) i tr := by
    funext x; cases x <;> simp only [Par.shP, a3]
  refine send_congr h hk 0 (by omega) hm a1 (fun x => by rw [a3]) a2 a4 (fun n => by rw [eq]) (fun n => ?_)
    (fun _ x _ => by rw [eq]) fun _ c => absurd c (by omega)
  rw [a5 tr _ (by simp [keptOf, Par.recv, hk, hi])]
  have : extD δ (.inr n) (ptQ i) = 0 := by
    unfold extD; split
    · exact hs _ (fun ⟨k, _, e⟩ => by cases congrArg Subtype.val e) _
    · rfl
  rw [this]; grind
omit h hk in
theorem SendInv.mono {m m' : Nat} {ω ω' : Om} (x : SendInv R m ω ω') (hm : m' ≤ m) : SendInv R m' ω ω' :=
  fun i hi J tr y => x i hi J tr (by omega)

def JoinS (R : Par) (t : RunSt) : Prop := ∀ i J, t.join i = some J → i ∈ R.S
def Stop (R : Par) (m : Nat) (ω : Om) (t : RunSt) (x : RunIn) : Prop :=
  (∃ v, (R.step ω t x).1 = .disclose v) ∨ ∃ j, m ≤ ((R.step ω t x).2.tr j).length
omit h hk in
theorem emit_facts (ω : Om) (s : RunSt) (J : Join) (i : Id) (tr : List Reply) :
    (R.emit ω s J i tr).2.tr = upd s.tr i tr ∧ (R.emit ω s J i tr).2.join = s.join ∧ ∀ v, (R.emit ω s J i tr).1 ≠ .disclose v := by
  unfold Par.emit; dsimp only; split <;> exact ⟨rfl, rfl, fun _ e => by cases e⟩
omit h in
theorem emit_eq {m : Nat} {ω ω' : Om} (x : SendInv R m ω ω') (hm : m ≤ R.k + 7) (s : RunSt) (J : Join) {i : Id} (hi : i ∈ R.S)
    {tr : List Reply} (ht : tr.length < m) : R.emit ω' s J i tr = R.emit ω s J i tr := by
  have : ¬ (tr.length = R.stop i ∧ R.keeps i) := fun y => by have := y.1; simp only [stop_plain R, hk, if_false] at this; omega
  unfold Par.emit; simp only [send_plain R, this, if_false, hk, x i hi J tr ht]
theorem joinS_step (ω : Om) {t : RunSt} (x : RunIn) (y : JoinS R t) : JoinS R (R.step ω t x).2 := by
  intro j J'
  cases x with
  | join i J =>
    simp only [Par.step]; split
    · rename_i c
      rw [(emit_facts ω _ J i []).2.1]; unfold upd; dsimp only; split
      · rename_i e; intro _; have := c.1; rw [Par.places, N_plain R h hk, List.append_nil] at this; exact e ▸ this
      · exact y j J'
    · exact y j J'
  | reply i r =>
    simp only [Par.step]; repeat' split
    all_goals first | exact y j J' | (rw [(emit_facts ω _ _ _ _).2.1]; exact y j J')
  | fin i => simp only [Par.step]; repeat' split
             all_goals exact y j J'
  | peek i J => simp only [Par.step]; split <;> exact y j J'
theorem step_inv {m : Nat} {ω ω' : Om} (x : SendInv R m ω ω') (hm : m ≤ R.k + 7) {t : RunSt} (y : JoinS R t)
    (hl : ∀ j, (t.tr j).length < m) (q : RunIn) :
    (R.step ω' t q).2.tr = (R.step ω t q).2.tr ∧ (R.step ω' t q).2.join = (R.step ω t q).2.join ∧
    ((∃ v, (R.step ω' t q).1 = .disclose v) ↔ ∃ v, (R.step ω t q).1 = .disclose v) ∧
    (¬ Stop R m ω t q → R.step ω' t q = R.step ω t q) := by
  have all : R.step ω' t q = R.step ω t q → _ := fun e =>
    (⟨by rw [e], by rw [e], by rw [e], fun _ => e⟩ : (R.step ω' t q).2.tr = (R.step ω t q).2.tr ∧
      (R.step ω' t q).2.join = (R.step ω t q).2.join ∧
      ((∃ v, (R.step ω' t q).1 = .disclose v) ↔ ∃ v, (R.step ω t q).1 = .disclose v) ∧
      (¬ Stop R m ω t q → R.step ω' t q = R.step ω t q))
  cases q with
  | peek i J =>
    refine all ?_
    simp only [Par.step]; split
    · rename_i c
      have := c.1; rw [Par.places, N_plain R h hk, List.append_nil] at this
      simp only [send_plain R, hk, if_false, x i this J [] (by have := hl i; simp; omega)]
    · rfl
  | join i J =>
    refine all ?_
    simp only [Par.step]; split
    · rename_i c
      have := c.1; rw [Par.places, N_plain R h hk, List.append_nil] at this
      exact emit_eq hk x hm _ J this (by have := hl i; simp; omega)
    · rfl
  | reply i r =>
    cases e : t.join i with
    | none => exact all (by simp only [Par.step, e])
    | some J =>
      have own : R.Own ω' J i (t.tr i) r ↔ R.Own ω J i (t.tr i) r := by
        unfold Par.Own; simp only [send_plain R, hk, if_false, x i (y i J e) J _ (hl i)]
      by_cases c : (t.tr i ++ [r]).length < m
      · exact all (by simp only [Par.step, e, own, emit_eq hk x hm _ J (y i J e) c])
      · have a := emit_facts (R := R) ω t J i (t.tr i ++ [r]); have a' := emit_facts (R := R) ω' t J i (t.tr i ++ [r])
        have b : m ≤ ((R.emit ω t J i (t.tr i ++ [r])).2.tr i).length := by rw [a.1]; simp only [upd, if_true]; omega
        unfold Stop; simp only [Par.step, e, own]
        generalize R.emit ω t J i (t.tr i ++ [r]) = u at a b ⊢
        generalize R.emit ω' t J i (t.tr i ++ [r]) = u' at a' ⊢
        repeat' split
        all_goals first
          | exact ⟨rfl, rfl, Iff.rfl, fun _ => rfl⟩
          | exact ⟨by rw [a.1, a'.1], by rw [a.2.1, a'.2.1], ⟨fun ⟨v, z⟩ => absurd z (a'.2.2 v), fun ⟨v, z⟩ => absurd z (a.2.2 v)⟩,
              fun z => absurd (.inr ⟨i, b⟩) z⟩
  | fin i =>
    unfold Stop; simp only [Par.step]
    repeat' split
    all_goals first
      | exact ⟨rfl, rfl, Iff.rfl, fun _ => rfl⟩
      | exact ⟨rfl, rfl, ⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩⟩, fun z => absurd (.inl ⟨_, rfl⟩) z⟩
end

section
variable (R : Par) (m : Nat) (adv : Skel.Hist RunIn RunOut → RunIn)
noncomputable def fz (ω : Om) : Nat → Skel.Hist RunIn RunOut
  | 0 => []
  | n + 1 => if Stop R m ω ((mach R).st ω (fz ω n)) (adv (fz ω n)) then fz ω n else (mach R).next adv ω (fz ω n)
noncomputable def aft (N : Nat) (ω : Om) : RunSt := (mach R).st ω ((mach R).next adv ω (fz R m adv ω N))
variable {R m}
theorem fz_len (hm : 0 < m) (ω : Om) (n : Nat) (j : Id) : (((mach R).st ω (fz R m adv ω n)).tr j).length < m := by
  induction n with
  | zero => exact hm
  | succ n ih =>
    unfold fz; split
    · exact ih
    · rename_i c; exact Nat.lt_of_not_le fun z => c (.inr ⟨j, z⟩)
theorem joinS_st (h : R.Ok) [Plain R] (hk : R.kind ≠ .reshare) (ω : Om) (l : Skel.Hist RunIn RunOut) : JoinS R ((mach R).st ω l) := by
  induction l with
  | nil => intro i J e; cases e
  | cons x l ih => exact joinS_step h hk ω x.1 ih
theorem fz_inv (h : R.Ok) [Plain R] (hk : R.kind ≠ .reshare) {ω ω' : Om} (x : SendInv R m ω ω') (h0 : 0 < m) (hm : m ≤ R.k + 7) (n : Nat) :
    fz R m adv ω' n = fz R m adv ω n ∧ (mach R).st ω' (fz R m adv ω n) = (mach R).st ω (fz R m adv ω n) := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have s := step_inv h hk x hm (joinS_st h hk ω (fz R m adv ω n)) (fz_len adv h0 ω n) (adv (fz R m adv ω n))
    have e : Stop R m ω' ((mach R).st ω (fz R m adv ω n)) (adv (fz R m adv ω n)) ↔
        Stop R m ω ((mach R).st ω (fz R m adv ω n)) (adv (fz R m adv ω n)) := by unfold Stop; rw [s.1, s.2.2.1]
    unfold fz; rw [ih.1, ih.2]
    by_cases c : Stop R m ω ((mach R).st ω (fz R m adv ω n)) (adv (fz R m adv ω n))
    · rw [if_pos c, if_pos (e.2 c)]; exact ⟨rfl, ih.2⟩
    · rw [if_neg c, if_neg (mt e.1 c)]
      have := s.2.2.2 c
      constructor
      · unfold Mach.next; rw [ih.2]; exact congrArg (fun r : RunOut × RunSt => (_, r.1) :: _) this
      · show (R.step ω' ((mach R).st ω' _) _).2 = _
        rw [ih.2]; exact congrArg Prod.snd this
theorem aft_inv (h : R.Ok) [Plain R] (hk : R.kind ≠ .reshare) {ω ω' : Om} (x : SendInv R m ω ω') (h0 : 0 < m) (hm : m ≤ R.k + 7) (N : Nat) :
    (aft R m adv N ω').tr = (aft R m adv N ω).tr ∧ (aft R m adv N ω').join = (aft R m adv N ω).join := by
  have a := fz_inv adv h hk x h0 hm N
  have s := step_inv h hk x hm (joinS_st h hk ω (fz R m adv ω N)) (fz_len adv h0 ω N) (adv (fz R m adv ω N))
  have e : aft R m adv N ω' = (R.step ω' ((mach R).st ω (fz R m adv ω N)) (adv (fz R m adv ω N))).2 := by
    show (R.step ω' ((mach R).st ω' _) _).2 = _
    rw [a.1, a.2]
  rw [e]; exact ⟨s.1, s.2.1⟩
theorem fz_exec (ω : Om) (n : Nat) :
    let S := fun τ => Stop R m ω ((mach R).st ω ((mach R).exec adv ω τ)) (adv ((mach R).exec adv ω τ))
    (fz R m adv ω n = (mach R).exec adv ω n ∧ ∀ τ, τ < n → ¬ S τ) ∨
    ∃ τ, fz R m adv ω n = (mach R).exec adv ω τ ∧ S τ ∧ ∀ τ', τ' < τ → ¬ S τ' := by
  intro S
  induction n with
  | zero => exact .inl ⟨rfl, fun _ c => absurd c (by omega)⟩
  | succ n ih =>
    unfold fz
    rcases ih with ⟨a, b⟩ | ⟨τ, a, b, c⟩
    · rw [a]; by_cases c : S n
      · rw [if_pos c]; exact .inr ⟨n, rfl, c, b⟩
      · rw [if_neg c]
        exact .inl ⟨rfl, fun τ z => if e : τ = n then e ▸ c else b τ (by omega)⟩
    · rw [a, if_pos b]; exact .inr ⟨τ, rfl, b, c⟩
theorem exec_suffix (ω : Om) {τ t : Nat} (z : τ ≤ t) : ∃ l, (mach R).exec adv ω t = l ++ (mach R).exec adv ω τ := by
  induction t with
  | zero => exact ⟨[], by rw [show τ = 0 by omega]; rfl⟩
  | succ t ih =>
    by_cases e : τ = t + 1
    · exact ⟨[], by rw [e]; rfl⟩
    · obtain ⟨l, e⟩ := ih (by omega)
      exact ⟨_ :: l, by show _ :: _ = _; rw [e]; rfl⟩
end

end E2E.PE.Snd
