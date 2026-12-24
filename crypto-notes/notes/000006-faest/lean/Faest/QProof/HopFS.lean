import Faest.QProof.HopFSLeaf
import Faest.QProof.QCount
import Faest.QProof.Es
import Faest.QProof.Run
import Faest.Proof.SufInv
import Faest.Proof.EufAux
/-! Soundness in the QROM for a public key without a valid key. -/
namespace Faest
open Prog Ctx

theorem fs_runK_split {m d : Nat} {α β : Type} {H : Fn m} (p : QProg (RO m) m d α)
    {f g h : α → QProg (RO m) m d β} {K : β → QState d → Rat}
    (hk : ∀ a ψ, (f a).runK H ψ K ≤ (g a).runK H ψ K + (h a).runK H ψ K) (ψ) :
    (p.bind f).runK H ψ K ≤ (p.bind g).runK H ψ K + (p.bind h).runK H ψ K := by
  induction p generalizing ψ with
  | pure a => exact hk a ψ
  | unif n k ih =>
    simp only [QProg.bind, QProg.runK]
    rw [← avg_add]; exact avg_mono fun i => ih i ψ
  | query q k ih => exact ih _ ψ
  | gate U _ k ih => exact ih _
  | measure b k ih =>
    have a := ih true (cut b true ψ)
    have b := ih false (cut b false ψ)
    simp only [QProg.bind, QProg.runK]; grind
  | qquery x put _ k ih => exact ih _

theorem fs_prob_split {m d : Nat} {α : Type} (p : QProg (RO m) m d α) {f g h : α → QProg (RO m) m d Bool}
    (hk : ∀ H a ψ, (f a).run H ψ b2r ≤ (g a).run H ψ b2r + (h a).run H ψ b2r) :
    probQROM (p.bind f) ≤ probQROM (p.bind g) + probQROM (p.bind h) := by
  obtain ⟨n1, w1⟩ := exists_within (p.bind f)
  obtain ⟨n2, w2⟩ := exists_within (p.bind g)
  obtain ⟨n3, w3⟩ := exists_within (p.bind h)
  obtain ⟨L, _, hL⟩ := exists_covers (n1 + n2 + n3)
  rw [probQROM_eq (w1 L fun q hq => hL q (by omega)), probQROM_eq (w2 L fun q hq => hL q (by omega)),
    probQROM_eq (w3 L fun q hq => hL q (by omega))]
  unfold E0
  rw [← Es_add]
  exact Es_mono fun H => fs_runK_split p (hk H) _

theorem fs_qnorm_nn {d} (ψ : QState d) : 0 ≤ qnorm ψ := by
  unfold qnorm; rw [sumFin_eq]
  refine lsum_nonneg fun w _ => ?_
  rcases Rat.le_total (a := 0) (b := ψ w) with h | h
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg (a := - ψ w) (b := - ψ w) (by grind) (by grind); grind

namespace Ctx
variable {C : Ctx}

def ambP (C : Ctx) (σ : Signature C.P) (iv : BitVec 128) (uh : BitVec (3 * C.P.lam)) : Prop :=
  ∃ i j, i < C.P.tau ∧ j < C.P.N i ∧ j ≠ C.idx (σ.ch3.setWidth _) i ∧ ∃ r' : C.Key,
    let r := (C.openedKeys iv (σ.ch3.setWidth _) σ.nodes.toList).getD (C.P.pos i j) 0
    (C.leafCommit uh iv i r').2 = (C.leafCommit uh iv i r).2 ∧
      (C.leafCommit uh iv i r').1 ≠ (C.leafCommit uh iv i r).1

def ambTail (C : Ctx) (pk : PK C.P) (msg : Bits) (σ : Signature C.P)
    (fin : BitVec 128 → BitVec (3 * C.P.lam) → Bool) : Prog C.O Bool :=
  (C.hash .H20 (C.z0 pk msg) (2 * C.P.lam)).bind fun mu => (C.hash .H4 (C.zH4 σ.ivpre mu) 128).bind fun iv =>
    (C.uhash iv).bind fun uh => .pure (fin iv uh)

/-- `finEuf`, then a test on the opened leaves. -/
def fsFin (C : Ctx) (pk : PK C.P) (f : Bool → Prop → Bool) (r : Bits × Bits) (v : C.View) : Prog C.O Bool :=
  (C.finEuf pk r v).bind fun ok => C.ambTail pk r.1 (Signature.read C.P r.2) fun iv uh =>
    f ok (C.ambP (Signature.read C.P r.2) iv uh)

open Classical in
noncomputable def fsNo (ok : Bool) (a : Prop) : Bool := ok && !decide a
open Classical in
noncomputable def fsYes (ok : Bool) (a : Prop) : Bool := ok && decide a

theorem finAmb_eq (pk) : C.finAmb C.finEuf pk = C.fsFin pk fsYes := rfl

theorem ev_ambTail (H : Fn C.P.M) (pk msg σ) : ∃ iv uh, ∀ fin g,
    (C.ambTail pk msg σ fin).ev H g = g (fin iv uh) := by
  unfold ambTail uhash
  by_cases h : C.P.em = true
  · simp only [h, ite_true]; exact ⟨_, _, fun _ _ => rfl⟩
  · simp only [h]; exact ⟨_, _, fun _ _ => rfl⟩

theorem fs_ev_qrun (H : Fn C.P.M) (ov st) {α} (p : Prog C.O α) (f) :
    Prog.ev H (C.qrun (Prog.ask (S := C.O)) ov st p) f = Prog.ev (ovr (ov st) H) p f :=
  Prog.ev_lift (fun q f => by unfold ovr; cases ov st q <;> rfl) p f

theorem fs_split {d} (B : QProg C.WSig C.P.M d (Bits × Bits)) (pk) : probQROM (C.G6 pk B (C.finEuf pk)) ≤
    probQROM (C.G6 pk B (C.fsFin pk fsNo)) + probQROM (C.G6 pk B (C.finAmb C.finEuf pk)) := by
  rw [finAmb_eq]
  refine fs_prob_split _ fun H r ψ => ?_
  obtain ⟨a, st⟩ := r
  simp only [run_ofProg, fs_ev_qrun, fsFin, ev_bind]
  obtain ⟨iv, uh, e⟩ := ev_ambTail (ovr (C.override (fun _ => false) st) H) pk a.1 (Signature.read C.P a.2)
  simp only [e]
  rw [← Rat.add_mul, ← ev_add]
  refine Rat.mul_le_mul_of_nonneg_right (ev_mono _ _ fun ok => ?_) (fs_qnorm_nn ψ)
  cases ok <;> by_cases a : C.ambP (Signature.read C.P a.2) iv uh <;> simp [a, b2r, fsNo, fsYes] <;> grind

theorem noCoin_chals (pk msg σ) : NoCoin (C.chals pk msg σ) :=
  (noCoin_hash _ _ _).bind fun _ => (noCoin_hash _ _ _).bind fun _ => (noCoin_uhash _).bind fun _ =>
    (noCoin_reconstruct' ..).bind fun _ => (noCoin_hash _ _ _).bind fun _ => (noCoin_hash _ _ _).bind fun _ => trivial

theorem noCoin_verifyBits (pk msg s) : NoCoin (C.verifyBits pk msg s) := by
  unfold verifyBits; split
  · trivial
  · exact noCoin_verify' _ _ _

theorem noCoin_fsFin (pk f r v) : NoCoin (C.fsFin pk f r v) :=
  NoCoin.bind (p := C.finEuf pk r v)
    ((noCoin_verifyBits pk r.1 r.2).bind fun _ =>
      (noCoin_chals pk r.1 (Signature.read C.P r.2)).bind fun _ => trivial) fun _ =>
    (noCoin_hash _ _ _).bind fun _ => (noCoin_hash _ _ _).bind fun _ => (noCoin_uhash _).bind fun _ => trivial

theorem fs_allLog (hC : C.OK) (top) {d} (B : QProg C.WSig C.P.M d (Bits × Bits)) (pk) (H : Fn C.P.M) :
    (C.G6 pk B (C.fsFin pk fsNo)).AllLog H [] fun b c => b = true → C.FS top pk H c := by
  unfold G6 qSimGame qSimRun
  rw [QProg.allLog_bind]
  refine (allLog_simulate (I := ProgInv) (fun q s => qSim_inv _ _ _ _ q s) _ (fun _ h => (List.not_mem_nil h).elim)
    (fun _ h => (List.not_mem_nil h).elim)).mono ?_
  rintro ⟨⟨msg, s⟩, st⟩ c ⟨hp, hc⟩
  refine (allLog_prog st.prog (fun q a e => by simp only [override_false, e])
    (fun q e => by simp only [override_false, e]) (noCoin_fsFin pk fsNo (msg, s) st.view) hc).mono
    fun b c3 ⟨h3, _, e3⟩ hb => ?_
  subst hb
  unfold fsFin finEuf ambTail fsNo QSt.view at e3
  simp only [bind_eq, pure_eq, evalIn_bind_eq_some, evalIn_pure, Option.some.injEq] at e3
  obtain ⟨_, ⟨ok, x1, ⟨mu, ch1, ch2⟩, x2, rfl⟩, mu', a0, iv', a4, uh', au, e⟩ := e3
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.all_eq_true, bne_iff_ne,
    List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at e
  obtain ⟨⟨rfl, fr⟩, na⟩ := e
  have hv : evalIn (st.prog ++ c3) (C.verify pk msg (Signature.read C.P s)) = some true := by
    unfold verifyBits Signature.parse at x1
    split at x1
    · simp at x1
    · rename_i σ e
      split at e
      · cases e; exact x1
      · cases e
  refine fs_leaf hC top pk hp h3 hv x2 (fun r hr => ⟨(fr r hr).1.1, (fr r hr).1.2, (fr r hr).2⟩) ?_
  rintro ⟨mu0, iv0, uh0, b0, b4, bu, am⟩
  rw [a0] at b0; cases b0
  rw [a4] at b4; cases b4
  rw [au] at bu; cases bu
  exact na am

def fsTags : List Tag := [.H1, .H21, .H22, .H23]

theorem fsT_iff (q : Query) : fsT q = true ↔ q.tag ∈ fsTags := by simp [fsT, fsTags, or_assoc]

theorem fs_recP (hC : C.OK) {top} (hcs : C.CSOK top) {pk} (hpk : ∀ k, C.validKey pk k = false) (n : Nat) :
    RecP fsTags (C.FS top pk) n (C.fsDelta n) where
  off _ _ c h := (FS.congr (fun q hq => h q fun e => hq ((fsT_iff q).2 e)) c).1
  mono _ _ _ h := FS.mono fun e he t => h e he ((fsT_iff _).1 t)
  nil _ := FS.nil
  step _ _ _ _ hk hT hn hx h0 := FS.step hC hcs hpk hk (fun e he => (fsT_iff _).2 (hT e he)) hn
    (lookup_eq_none_iff'.2 fun _ hm => hx (List.mem_map.2 ⟨_, hm, rfl⟩)) h0

def fsN (C : Ctx) (q : Tag → Nat) (qs : Nat) : Tag → Nat
  | .H1 => q .H1 + (C.P.tau + 1) * (qs + 2)
  | .H21 => q .H21 + 2
  | .H22 => q .H22 + 2
  | .H23 => q .H23 + 1
  | _ => 0

theorem fsDelta_nn (n : Nat) (t) : 0 ≤ C.fsDelta n t := by
  have n0 : (0 : Rat) ≤ n := Rat.natCast_nonneg
  have p := step_two_pow_pos
  have v := epsV_nn (C := C)
  have z := epsZK_nn (C := C)
  have a := fun k => step_div_nn (a := 2 * n) (by grind) (p k)
  cases t <;> simp only [fsDelta]
  case H1 => exact step_div_nn (by grind) (p _)
  case H21 =>
    have := Rat.mul_nonneg v (Rat.le_of_lt (p (3 * C.P.nD)))
    have := a (8 * C.P.lam + 64)
    unfold epsV at *; simp only [Rat.div_def] at *; grind
  case H22 => have := a (3 * C.P.lam + 64); unfold epsZK at z; grind
  case H23 => exact step_div_nn (by decide) (p _)
  all_goals exact Rat.le_refl

end Ctx

variable {C : Ctx} {q : Tag → Nat} {qs d : Nat} {rt : Rat → Rat} {pk : PK C.P}

theorem hop_fs (hC : C.OK) {B : QProg C.WSig C.P.M d (Bits × Bits)} (hB : C.QBnd B q qs) (hrt : IsRoot rt)
    (hpk : ∀ k, C.validKey pk k = false) :
    probQROM (C.G6 pk B (C.finEuf pk)) ≤ C.qEpsFS rt q qs + probQROM (C.G6 pk B (C.finAmb C.finEuf pk)) := by
  obtain ⟨top, hcs⟩ := hC.cs
  let n := C.fsN q qs .H1 + C.fsN q qs .H21 + C.fsN q qs .H22 + C.fsN q qs .H23
  have key := record (tags := fsTags) (by decide) (fs_recP hC hcs hpk n)
    (r := fun t => rt (5 * C.fsDelta n t)) (r0 := rt (n / 2 ^ C.P.M))
    (fun t _ => hrt _ (by have := fsDelta_nn (C := C) n t; grind))
    (hrt _ (step_div_nn Rat.natCast_nonneg (step_two_pow_pos _))) (C.G6 pk B (C.fsFin pk fsNo)) (C.fsN q qs)
    (fun t ht => by
      have := atMost_qSimGame hB (C.override fun _ => false) pk t (fin := C.fsFin pk fsNo)
        (nf := C.costVerify t + C.costChals t + costReopen t) fun r v =>
        (atMost_finEuf pk r v).bind fun _ => AtMost.mono ((atMost_hash ..).bind fun _ =>
          (atMost_hash ..).bind fun _ => (atMost_uhash _).map _) (by unfold costReopen; omega)
      refine this.mono ?_
      simp only [fsTags, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl <;>
        simp [fsN, qCostRun, costReopen, costVerify, costChals, qCostBody, costBody, costRec, tg,
          Nat.mul_add, Nat.add_mul] <;> omega)
    (by simp only [fsTags, List.map, List.sum_cons, List.sum_nil, n]; omega)
    (fs_allLog hC top B pk)
  have e : (lsum fsTags (fun t => (C.fsN q qs t : Rat) * rt (5 * C.fsDelta n t)) + rt (n / 2 ^ C.P.M)) ^ 2
      = C.qEpsFS rt q qs := by
    simp only [fsTags, lsum, fsN, fsDelta, qEpsFS, n]
    congr 2
    grind
  have := fs_split B pk
  rw [e] at key
  grind

end Faest
