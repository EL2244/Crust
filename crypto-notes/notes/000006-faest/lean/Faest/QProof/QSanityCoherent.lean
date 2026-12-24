import Faest.QMainSuf
import Faest.QProof.CoherentDefs
/-! The forger that asks only through the register keeps its query counts and its advantage. -/
namespace Faest
open Prog Ctx QProg
variable {m : Nat} {S : Sig} {α σ : Type}

def basisState (a : BitVec m) : QState (2 ^ m) := fun w => if w = a.toFin then 1 else 0

theorem readBits_atMost {p p'} {k : Nat → QProg S m (2 ^ m) α} {n} (h : ∀ v, (k v).AtMost p p' n) (j v) :
    (readBits k j v).AtMost p p' n := by
  induction j generalizing v with
  | zero => exact h v
  | succ j ih => exact fun _ => ih _

theorem coherent_atMost (p : WQ → Bool) (p' : Query → Bool) (pc : WQ → Bool)
    (h1 : ∀ x, pc (.sign x) = p (.sign x)) (h2 : ∀ x, pc (.ro x) = p' x)
    (A : Prog (WS m) α) (acc n) (h : A.AtMost pc n) : (coherent A acc).AtMost p p' n := by
  induction A generalizing acc n with
  | pure a => trivial
  | unif j k ih => exact fun i => ih i _ _ (h i)
  | query x k ih =>
    cases x with
    | sign msg =>
      simp only [coherent, QProg.AtMost]; simp only [Prog.AtMost, h1] at h
      split
      · rename_i e; rw [ite_eq_left e] at h; exact ⟨h.1, fun r => ih r _ _ (h.2 r)⟩
      · rename_i e; rw [ite_eq_right e] at h; exact fun r => ih r _ _ (h r)
    | ro x =>
      simp only [coherent, QProg.AtMost]; simp only [Prog.AtMost, h2] at h
      by_cases e : p' x = true
      · rw [ite_eq_left e] at h
        rw [ite_eq_left (List.any_eq_true.2 ⟨⟨0, Nat.two_pow_pos _⟩, List.mem_finRange _, e⟩)]
        exact ⟨h.1, readBits_atMost (fun _ => ih _ _ _ (h.2 _)) _ _⟩
      · rw [ite_eq_right e] at h
        rw [ite_eq_right (by simp [e])]
        exact readBits_atMost (fun _ => ih _ _ _ (h _)) _ _

theorem qnorm_basisState (a : BitVec m) : qnorm (basisState a) = 1 := by
  simp only [qnorm, Prog.sumFin_eq, basisState]
  have : ∀ w ∈ List.finRange (2 ^ m), (if w = a.toFin then (1 : Rat) else 0) * (if w = a.toFin then 1 else 0) =
      ind (w = a.toFin) := fun w _ => by
    by_cases e : w = a.toFin
    · simp [e, ind_true]
    · rw [ind_false e]; simp [e]
  rw [lsum_congr this, lsum_ind_eq_of_nodup (List.nodup_finRange _), ind_true (List.mem_finRange _)]

theorem runK_zeroState {d} (H : Fn m) (p : QProg (RO m) m d α) (f : α → Rat) :
    p.runK H (fun _ => 0) (fun a χ => f a * qnorm χ) = 0 := by
  have := runK_smul H p (K := fun a χ => f a * qnorm χ) 0 (fun a ψ => by
    simp [qnorm, Prog.sumFin_eq, lsum_zero]) (fun _ => 0)
  simpa using this

theorem readBits_run (H : Fn m) (h : Prog.Handler S (RO m) σ) (ov s) (k : Nat → QProg S m (2 ^ m) α)
    (f : α × σ → Rat) (a : BitVec m) (j : Nat) :
    ((readBits k j (a.toNat >>> j)).simulate h ov s).runK H (basisState a) (fun r χ => f r * qnorm χ) =
      ((k a.toNat).simulate h ov s).runK H (basisState a) (fun r χ => f r * qnorm χ) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [readBits, runK_sim_measure, ← ih]
    have same : cut (fun w : Fin (2 ^ m) => w.val.testBit j) (a.toNat.testBit j) (basisState a) = basisState a := by
      funext w; unfold cut basisState; by_cases e : w = a.toFin
      · subst e; simp
      · simp [e]
    have none : cut (fun w : Fin (2 ^ m) => w.val.testBit j) (!a.toNat.testBit j) (basisState a) = fun _ => 0 := by
      funext w; unfold cut basisState; by_cases e : w = a.toFin
      · subst e; simp
      · simp [e]
    have step : a.toNat >>> j = 2 * (a.toNat >>> (j + 1)) + (a.toNat.testBit j).toNat := by
      rw [Nat.shiftRight_succ, Nat.testBit, Nat.one_and_eq_mod_two]
      rcases Nat.mod_two_eq_zero_or_one (a.toNat >>> j) with e | e <;> simp [e] <;> omega
    rw [step]
    cases e : a.toNat.testBit j
    · rw [e] at same none; rw [Bool.not_false] at none; rw [same, none, runK_zeroState, Rat.zero_add]
    · rw [e] at same none; rw [Bool.not_true] at none; rw [same, none, runK_zeroState, Rat.add_zero]

theorem coherent_run (H : Fn m) (h : Prog.Handler (WS m) (RO m) σ)
    (hro : ∀ x s, h (.ro x) s = (ask (S := RO m) x).bind fun a => .pure (a, s))
    (A : Prog (WS m) α) (f : α × σ → Rat) (acc s) :
    ((coherent A acc).simulate h (fun _ _ => none) s).runK H (basisState acc) (fun r χ => f r * qnorm χ) =
      (A.simulate h s).ev H f := by
  induction A generalizing acc s with
  | pure a => simp [coherent, QProg.simulate, Prog.simulate, qnorm_basisState]
  | unif j k ih => exact avg_congr fun i => ih i _ _
  | query x k ih =>
    cases x with
    | sign msg => simp only [coherent, runK_sim_query, Prog.simulate, Prog.ev_bind, ih]
    | ro x =>
      simp only [coherent, runK_sim_qquery, Prog.simulate, hro]
      have e : (fun w => basisState acc (xorPut (ovr (fun _ => none) H x) w)) = basisState (acc ^^^ H x) := by
        funext w; unfold basisState
        have : xorPut (ovr (fun _ => none) H x) w = acc.toFin ↔ w = (acc ^^^ H x).toFin :=
          ⟨fun e => by rw [← xorPut_inv (H x) w]; exact congrArg (xorPut (H x)) e,
           fun e => by subst e; exact xorPut_inv (H x) acc.toFin⟩
        simp only [this]
      have z : 0 = (acc ^^^ H x).toNat >>> m := (Nat.shiftRight_eq_zero _ _ (BitVec.isLt _)).symm
      rw [e]
      conv => lhs; rw [z]
      rw [readBits_run]
      simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, ih]
      have : acc ^^^ H x ^^^ acc = H x := by rw [BitVec.xor_comm acc, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
      rw [this]; rfl

theorem qinit_basisState : qinit (2 ^ m) = basisState (0 : BitVec m) := by
  funext w; unfold qinit basisState
  have : w.val = 0 ↔ w = (0 : BitVec m).toFin := ⟨fun e => Fin.ext e, fun e => by subst e; rfl⟩
  simp only [this]

theorem coherent_game (C : Ctx) (A : C.WForger) (h : C.Key → PK C.P → Prog.Handler C.WSig C.O σ)
    (hro : ∀ k pk x s, h k pk (.ro x) s = (ask (S := C.O) x).bind fun a => .pure (a, s)) (s : σ)
    (g : PK C.P → (Bits × Bits) × σ → Prog C.O Bool) :
    probQROM ((QProg.ofProg C.keyGen).bind fun (k, pk) =>
      ((coherent (m := C.P.M) (A pk) 0).simulate (h k pk) (fun _ _ => none) s).bind fun r => .ofProg (g pk r)) =
    probQROM (d := 1) ((QProg.ofProg C.keyGen).bind fun (k, pk) =>
      ((QProg.ofProg (A pk)).simulate (h k pk) (fun _ _ => none) s).bind fun r => .ofProg (g pk r)) := by
  rw [probQROM_keyGen, probQROM_keyGen]
  refine congrArg _ (funext fun (k, pk) => ?_)
  obtain ⟨L, _, _, a, b⟩ := exists_list
    (((coherent (m := C.P.M) (A pk) 0).simulate (h k pk) (fun _ _ => none) s).bind fun r => .ofProg (g pk r))
    (((QProg.ofProg (A pk) : QProg _ _ 1 _).simulate (h k pk) (fun _ _ => none) s).bind fun r => .ofProg (g pk r)) 0
  show probQROM _ = probQROM _
  rw [probQROM_eq a, probQROM_eq b]
  refine congrArg _ (funext fun H => ?_)
  simp only [run_bind, run_ofProg, simulate_ofProg, runK_ofProg, ext_qnorm_init, Rat.mul_one]
  rw [qinit_basisState, coherent_run H _ (hro k pk)]

attribute [local irreducible] Params.M in
theorem qCoherent : QCoherent := fun C A => by
  have e := qExtends C A (fun _ => 0) 0
  have s := (qSufExtends C).2.2 A
  have b (pk) (p p' pc) (h1 h2) (n) := coherent_atMost (m := C.P.M) p p' pc h1 h2 (A pk) 0 n
  refine ⟨C.coherentForger A, fun pk t => b pk (WQ.isRO t) (fun _ => false) (fun _ => false) (fun _ => rfl) (fun _ => rfl) 0 (pFalse _ _),
    fun q qs h pk => ⟨fun t => b pk (WQ.isRO t) (·.tag = t) (WQ.isRO t) (fun _ => rfl) (fun _ => rfl) _ ((h pk).1 t),
      b pk WQ.isSign (fun _ => false) WQ.isSign (fun _ => rfl) (fun _ => rfl) _ (h pk).2⟩, ?_, ?_, ?_, ?_⟩
  · exact (coherent_game C A (C.qOracles (bits _)) (fun _ _ _ _ => rfl) [] fun pk r =>
      (C.verifyBits pk r.1.1 r.1.2).bind fun ok => .pure (ok && !r.2.contains r.1.1)).trans e.1
  · exact (coherent_game C A (C.qOracles (.pure 0)) (fun _ _ _ _ => rfl) [] fun pk r =>
      (C.verifyBits pk r.1.1 r.1.2).bind fun ok => .pure (ok && !r.2.contains r.1.1)).trans e.2.1
  · exact (coherent_game C A (C.qSufOracles (bits _)) (fun _ _ _ _ => rfl) [] fun pk r =>
      (C.verifyBits pk r.1.1 r.1.2).bind fun ok => .pure (ok && !r.2.contains (r.1.1, some r.1.2))).trans s.1
  · exact (coherent_game C A (C.qSufOracles (.pure 0)) (fun _ _ _ _ => rfl) [] fun pk r =>
      (C.verifyBits pk r.1.1 r.1.2).bind fun ok => .pure (ok && !r.2.contains (r.1.1, some r.1.2))).trans s.2

theorem embed_atMost {C : Ctx} {d} {P : WQ → Bool} {P' : Query → Bool} {c : Bool} (h1 : ∀ x, P (.ro x) = true → c = true)
    (h2 : ∀ x, P' x = true → c = true) {p : QProg C.O C.P.M d α} {n} (h : p.AtMost (fun _ => c) (fun _ => c) n) :
    (p.lift fun x => ask (S := C.WSig) (.ro x)).AtMost P P' n := by
  induction p generalizing n with
  | pure a => trivial
  | unif j k ih => exact fun i => ih i (h i)
  | query x k ih =>
    rw [QProg.atMost_query] at h
    refine QProg.atMost_query.2 ⟨fun e => h.1 (h1 x e), fun r => (ih r (h.2 r)).mono ?_⟩
    have := h1 x
    cases c <;> cases e : P (.ro x) <;> simp_all
  | gate U hU k ih => exact ih h
  | measure b k ih => exact fun r => ih r (h r)
  | qquery x put hk k ih =>
    rw [QProg.atMost_qquery] at h
    have t : touches P' x = true → touches (fun _ => c) x = true := fun e =>
      let ⟨w, hw, e⟩ := List.any_eq_true.1 e; List.any_eq_true.2 ⟨w, hw, h2 _ e⟩
    refine QProg.atMost_qquery.2 ⟨fun e => h.1 (t e), (ih h.2).mono ?_⟩
    cases e : touches P' x <;> cases e' : touches (fun _ => c) x <;> simp_all

theorem embed_simulate {C : Ctx} {d} (h : Prog.Handler C.WSig C.O σ)
    (hro : ∀ x s, h (.ro x) s = (ask (S := C.O) x).bind fun a => .pure (a, s)) (s : σ) (p : QProg C.O C.P.M d α)
    {β} (f : α × σ → QProg C.O C.P.M d β) :
    ((p.lift fun x => ask (S := C.WSig) (.ro x)).simulate h (fun _ _ => none) s).bind f = p.bind fun a => f (a, s) := by
  induction p with
  | pure a => rfl
  | unif j k ih => exact congrArg _ (funext ih)
  | query x k ih =>
    show ((QProg.ofProg (h (.ro x) s)).bind _).bind f = _
    rw [hro]; exact congrArg _ (funext ih)
  | gate U hU k ih => exact congrArg _ ih
  | measure b k ih => exact congrArg _ (funext ih)
  | qquery x put hk k ih => exact congrArg _ ih

theorem bind_and_true {S : Sig} (p : Prog S Bool) : (p.bind fun ok => .pure (ok && true)) = p := by
  induction p with
  | pure a => cases a <;> rfl
  | unif j k ih => exact congrArg _ (funext ih)
  | query x k ih => exact congrArg _ (funext ih)

theorem qEmbeds : QEmbeds := fun C d n p => by
  refine ⟨fun h pk => ⟨fun t => embed_atMost (fun _ _ => rfl) (fun _ _ => rfl) (h pk),
    embed_atMost (c := false) (fun _ e => e) (fun _ e => e) (QProg.atMost_false _ _)⟩, ?_, ?_⟩ <;>
  refine congrArg (fun f => probQROM ((QProg.ofProg C.keyGen).bind f)) (funext fun (k, pk) => ?_) <;>
  refine (embed_simulate _ (fun _ _ => rfl) [] (p pk) _).trans (congrArg _ (funext fun r => ?_)) <;>
  exact congrArg _ (bind_and_true _)

end Faest
