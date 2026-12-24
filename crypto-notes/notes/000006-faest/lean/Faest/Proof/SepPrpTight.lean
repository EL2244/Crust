import Faest.Proof.SepPrp
/-! The bound for the PRP game is reached. -/
namespace Faest.Sep.Perm
open Prog hiding pure bind
open Ctx Ideal
variable {C : Ctx} {a : Nat}

theorem lift_map {T T' : Sig} {β γ : Type} {g : (q : T.Q) → Prog T' (T.R q)} {f : β → Prog T γ} {h : β → γ}
    (e : ∀ x, (f x).lift g = .pure (h x)) (l : List β) : (mapList f l).lift g = .pure (l.map h) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [mapList, lift_bind, e, ih, pure_bind', lift_pure, List.map_cons]

theorem find_trap (E : C.Ciph) (s : Trap C a) :
    BitVec.ofNat _ (((allBits _).map fun s' => brkE a E s ⟨s', 0, 0, 0, 0⟩).findIdx (·.isSome)) = s := by
  have : ((allBits _).map fun s' => brkE a E s ⟨s', 0, 0, 0, 0⟩).findIdx (·.isSome) = s.toNat := by
    rw [List.findIdx_eq (by simpa [allBits] using s.isLt)]
    refine ⟨by simp [allBits, brkE, brk], fun j hj => ?_⟩
    rw [List.getElem_map]
    rw [brkE_ne fun e => ?_]
    · simp
    · have := congrArg BitVec.toNat e
      simp [allBits, Nat.mod_eq_of_lt (Nat.lt_trans hj s.isLt)] at this
      omega
  rw [this]; simp

def brkAsk (q : BrkQ C.P a) : Prog (Full C a PrpSig) (Option (Option C.Key)) :=
  ask (S := Full C a PrpSig) (.inl (.inr q))

def tester (C : Ctx) (a : Nat) : C.RAdv (C.BrkSig a) PrpSig Bool :=
  (mapList (fun s => brkAsk ⟨s, 0, 0, 0, 0⟩) (allBits _)).bind fun rs =>
    ((Calls.leafB C 0 0 0).lift (S := Calls.Blk _) fun q =>
      ask (S := Full C a PrpSig) (.inl (.inl (ivAdd 0 q.2.1 q.2.2)))).bind fun o =>
    (brkAsk ⟨.ofNat _ (rs.findIdx (·.isSome)), 0, 0, 0, o.2⟩).bind fun z => .pure z.join.isSome

theorem tester_uses : (tester C a).Uses (2 ^ (C.P.lam - a) + 1) := by
  have h := atMost_mapList (p := (Sum.elim Sum.isRight fun _ => true : (Full C a PrpSig).Q → Bool))
    (f := fun s => brkAsk (C := C) ⟨s, 0, 0, 0, 0⟩) (l := allBits _) (n := 1) fun _ _ => atMost_ask (S := Full C a PrpSig) _
  rw [show (allBits (C.P.lam - a)).length * 1 = 2 ^ (C.P.lam - a) by simp [allBits]] at h
  refine h.bind fun rs => AtMost.bind (n := 0) (m := 1) (atMost_lift_zero (fun _ => atMost_ask (S := Full C a PrpSig) _) _)
    fun o => AtMost.map (atMost_ask (S := Full C a PrpSig) _) _

def com (C : Ctx) (c : Block → Block) : C.Com := ((C.withE ⟨fun _ => c, fun _ => c⟩).leafCommit 0 0 0 0).2

theorem ev_tester (E : C.Ciph) (s : Trap C a) (c : Block → Block) :
    ev (world (S := PrpSig) E (brkE a E s) c) (tester C a) (fun b => ind (b = true)) =
      ind (∃ r, C.weak a r = true ∧ ((C.withE E).leafCommit 0 0 0 r).2 = com C c) := by
  have h := Calls.ev_leafB (S := Sig.empty) C ⟨fun _ => c, fun _ => c⟩ 0 0 0 0
  unfold Calls.ev at h
  unfold ev tester
  rw [lift_bind, lift_map (h := fun s' => brkE a E s ⟨s', 0, 0, 0, 0⟩) fun _ => rfl, pure_bind', lift_bind, lift_lift]
  refine (congrArg (fun p => (Prog.bind p _).expect _) h).trans ?_
  rw [pure_bind', find_trap]
  show ind ((brkE a E s ⟨s, 0, 0, 0, com C c⟩).join.isSome = true) = _
  have al : (C.withE E).aligned 0 = true := by simp [aligned]
  simp only [brkE, brk, ite_true, al, Option.join_some, List.find?_isSome, Bool.and_true, Bool.and_eq_true, beq_iff_eq]
  exact ind_congr ⟨fun ⟨r, _, h⟩ => ⟨r, h⟩, fun ⟨r, h⟩ => ⟨r, mem_blocks r, h⟩⟩

theorem _root_.Faest.Sep.brkTight_of (hW : ∀ C, Good C → Window C) : BrkTight := forBrk_of fun _ C a hg _ ha => by
  have hw := hW _ hg
  refine ⟨tester C a, tester_uses, ?_⟩
  rw [prpReal_eq, prpIdeal_eq']
  simp only [ev_tester, avg_const]
  have h1 : 1 / 2 ^ a ≤ icm fun E : C.Ciph => avg fun k =>
      ind (∃ r, C.weak a r = true ∧ ((C.withE E).leafCommit 0 0 0 r).2 = com C (E.enc k)) :=
    le_expect_on (all_of_forall (fun E => avg_weak (Nat.le_of_lt ha) ▸ avg_mono fun k => ind_mono fun h => ⟨k, h, by
      simp only [com, leafCommit, prg]; split <;> rfl⟩) _)
      fun _ h => h
  have h2 : (icm fun E : C.Ciph => icm fun F : Cipher 0 128 =>
      ind (∃ r, C.weak a r = true ∧ ((C.withE E).leafCommit 0 0 0 r).2 = com C (F.enc 0))) ≤ 2 / 2 ^ (C.P.lam + a) := by
    unfold icm
    rw [expect_comm]
    refine expect_le _ fun F => ?_
    generalize com C (F.enc 0) = y
    refine Rat.le_trans (expect_mono _ (g := fun E => lsum Enum.elems fun r =>
      ind (C.weak a r = true) * ind (((C.withE E).leafCommit 0 0 0 r).2 = y)) fun E => ?_) ?_
    · simp only [← ind_and]
      exact Rat.le_trans (ind_mono fun ⟨r, h⟩ => ⟨r, Enum.complete r, h⟩) (ind_exists_le _ _)
    rw [expect_lsum]
    refine Rat.le_trans (lsum_mono (g := fun r => ind (C.weak a r = true) * (2 / 2 ^ (2 * C.P.lam))) fun r _ => ?_) ?_
    · rw [expect_mul_left]
      have := (hw [] r 0 0 0 y WF.nil fun _ h => nomatch h).2 (Nat.zero_le _)
      rw [cexp_nil] at this
      exact Rat.mul_le_mul_of_nonneg_left this (ind_nonneg _)
    · have h := avg_weak (Nat.le_of_lt ha)
      rw [avg, card_bitVec, Rat.natCast_pow, show ((2 : Nat) : Rat) = 2 from rfl] at h
      rw [lsum_mul_right, Nat.two_mul, Swap.pow_add', Swap.pow_add']
      have p : (2 : Rat) ^ a ≠ 0 := Rat.ne_of_gt (Rat.pow_pos (by decide))
      have p' : (2 : Rat) ^ C.P.lam ≠ 0 := Rat.ne_of_gt (Rat.pow_pos (by decide))
      generalize (2 : Rat) ^ a = x at *
      generalize (2 : Rat) ^ C.P.lam = z at *
      generalize lsum _ _ = w at *
      exact Prp.le_of_eq' (by grind)
  grind

end Faest.Sep.Perm
