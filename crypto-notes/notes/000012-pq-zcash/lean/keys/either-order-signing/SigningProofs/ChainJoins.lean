import SigningProofs.RuleMutants
import Mathlib.Data.List.OfFn
/-! On terms: the kd chain, the encoding e1, and three ways to join link and rows: JoinW (shared wires in one slot), JoinK (the body keeps kd), Join0 (nothing kept). Each join gives S on common wires. -/
set_option linter.unusedSectionVars false
namespace EitherOrderSigning
open LedgerRules LedgerRules.ChainCircuits LedgerRules.Safe List
section
variable {S B : Type} (h : S × B × Nat × Nat → S)
/-- st_(i+1) = h(st_i, block i, tag (n, i)) -/
def chain (n : Nat) : S → Nat → List B → S
  | s, _, [] => s | s, i, b :: r => chain n (h (s, b, n, i)) (i + 1) r
def steps (n : Nat) : S → Nat → List B → List (S × B × Nat × Nat)
  | _, _, [] => [] | s, i, b :: r => (s, b, n, i) :: steps n (h (s, b, n, i)) (i + 1) r
/-- for one row, collisions inside a class (n, i) are all that counts -/
theorem chain_inj' {D n} (nc : ∀ a ∈ D, ∀ b ∈ D, a.2.2 = b.2.2 → h a = h b → a = b) : ∀ {l l' : List B} {s s' i}, l.length = l'.length →
    steps h n s i l ⊆ D → steps h n s' i l' ⊆ D → chain h n s i l = chain h n s' i l' → s = s' ∧ l = l'
  | [], [], _, _, _, _, _, _, e => ⟨e, rfl⟩
  | _ :: _, _ :: _, _, _, _, l, a, b, e => by
    have a := cons_subset.1 a; have b := cons_subset.1 b
    obtain ⟨p, rfl⟩ := chain_inj' nc (Nat.succ.inj l) a.2 b.2 e
    cases nc _ a.1 _ b.1 rfl p; exact ⟨rfl, rfl⟩
end
/-- e1: byte 256 p + i holds at bit k bit p of v_k[i] -/
def e1 {b} (v : Fin 8 → Fin 256 → Fin (2 ^ b)) (p : Fin b) (i : Fin 256) : Fin (2 ^ 8) :=
  ⟨Nat.ofBits fun k => (v k i).val.testBit p, Nat.ofBits_lt_two_pow _⟩
theorem bits_ext {b} {x y : Fin (2 ^ b)} (h : ∀ p : Fin b, x.val.testBit p = y.val.testBit p) : x = y := by
  ext; rw [← Nat.mod_eq_of_lt x.2, ← Nat.mod_eq_of_lt y.2, ← Nat.ofBits_testBit, ← Nat.ofBits_testBit, funext h]
/-- e1 is one-to-one and onto all byte strings: no range row is needed for t1, h -/
theorem e1_bij (b) : Function.Injective (e1 (b := b)) ∧ Function.Surjective (e1 (b := b)) :=
  ⟨fun v w e => funext fun k => funext fun i => bits_ext fun p => by
      simpa [e1] using congrArg (fun y => (y p i).val.testBit k) e,
   fun y => ⟨fun k i => ⟨Nat.ofBits fun p => (y p i).val.testBit k, Nat.ofBits_lt_two_pow _⟩,
      funext fun p => funext fun i => bits_ext fun k => by simp [e1]⟩⟩
/-- the 20 blocks of 128 B of enc_10 t1 -/
def blocks (v : Fin 8 → Fin 256 → Fin (2 ^ 10)) : List (Fin 128 → Fin (2 ^ 8)) :=
  ofFn fun j : Fin 20 => fun t => e1 v ⟨j / 2, by omega⟩ ⟨128 * (j % 2) + t, by omega⟩
/-- JoinW's kd: the clause for kd follows from a clean record of the chain's steps -/
theorem kd_chain {S} (h : S × _ × Nat × Nat → S) {c c' n v v'} (nc : ∀ a ∈ steps h n c 0 (blocks v) ++ steps h n c' 0 (blocks v'),
    ∀ b ∈ steps h n c 0 (blocks v) ++ steps h n c' 0 (blocks v'), a.2.2 = b.2.2 → h a = h b → a = b)
    (e : chain h n c 0 (blocks v) = chain h n c' 0 (blocks v')) : c = c' ∧ v = v' :=
  (chain_inj' h nc (by simp [blocks]) (subset_append_left ..) (subset_append_right ..) e).imp_right fun q =>
    (e1_bij 10).1 <| funext fun p => funext fun i => by
      have := congrFun (congrFun (ofFn_injective q) ⟨p * 2 + i / 128, by omega⟩) ⟨i % 128, by omega⟩
      have a : (p.val * 2 + i / 128) / 2 = p := by omega
      have c : 128 * ((p.val * 2 + i / 128) % 2) + i % 128 = i := by omega
      simpa only [a, c] using this
/-- e1 as 8 b words of 32 bytes, little-endian -/
def e1W {W b} (o : Ops W) (v : Fin 8 → Fin 256 → Fin (2 ^ b)) : List W := ofFn fun j : Fin (b * 8) =>
  o.num (Nat.ofBits fun t : Fin 256 => (e1 v ⟨j / 8, by omega⟩ ⟨32 * (j % 8) + t / 8, by omega⟩).val.testBit (t % 8))
theorem e1W_inj {W b} {o : Ops W} (num : NumInj o) (v w : Fin 8 → Fin 256 → Fin (2 ^ b)) (e : e1W o v = e1W o w) : v = w :=
  (e1_bij b).1 <| funext fun p => funext fun i => bits_ext fun k => by
    have := num _ _ (Nat.ofBits_lt_two_pow _) (Nat.ofBits_lt_two_pow _) (congrFun (ofFn_injective e) ⟨p * 8 + i / 32, by omega⟩)
    have := congrArg (·.testBit (8 * (i % 32) + k)) this
    simp only [Nat.testBit_ofBits_lt _ _ (show 8 * (i.val % 32) + k < 256 by omega)] at this
    have a : (p.val * 8 + i / 32) / 8 = p := by omega
    have c : 32 * ((p.val * 8 + i / 32) % 8) + (8 * (i.val % 32) + k) / 8 = i := by omega
    have d : (8 * (i.val % 32) + k) % 8 = k := by omega
    simpa only [a, c, d] using this

section
variable {W : Type} [DecidableEq W] (E : Env W) (G : Cls W)
/-- R on wires: mu reads the word k -/
def RW (ch : Ch E) (k f : W) (n : Nat) (v : E.VK) (y : E.Wc × E.X) : Bool :=
  ((ch (muW E G k G.pid n f) y.1).any fun c => E.f y.2 - E.cY c (E.lift v) == E.rep y.1) && E.V y.2
inductive JR | w1a | w1b | w2a | w2b | w3a | w3b deriving DecidableEq
/-- a slot of JoinW: the leaf's record (fL, tL) with step 0's kd lanes, the chain's data lanes tC, R's wires -/
structure SlotW (E : Env W) where
  (fL fR : W)
  (tL tC tR : Nat → E.VK)
  (kd0 kdR : Nat → W)
  l : LWit E
  r : Nat → E.Wc × E.X
def SlotW.ok (off : List JR) (ch : Ch E) (item : W) (s : SlotW E) : Bool := EitherOrderSigning.ok G (L E G s.fL s.tL s.l) &&
  (.w3a ∈ off || s.fR == s.fL) && (.w3b ∈ off || item == s.fL) && (range G.T).all fun n => RW E G ch (s.kdR n) s.fR n (s.tR n) (s.r n) &&
    (.w1a ∈ off || s.tC n == s.tL n) && (.w1b ∈ off || s.tR n == s.tC n) &&
    (.w2a ∈ off || s.kd0 n == E.kd G.pid n (s.tC n)) && (.w2b ∈ off || s.kdR n == E.kd G.pid n (s.tC n))
def SlotW.ev (s : SlotW E) : Ev E := ⟨s.tL, s.l, s.fR, s.tR, s.r, false⟩
/-- a win of the trial game at the mu that the slot's wires name -/
def ForgedW (x : Run E) (sl : Nat → SlotW E) : Prop := ∃ j < x.c E, ∃ n < G.T, ∃ i c,
  x.ch (muW E G ((sl j).kdR n) G.pid n (sl j).fR) ((sl j).r n).1 = some c ∧ x.WinT E G i (muW E G ((sl j).kdR n) G.pid n (sl j).fR)
    ((sl j).r n).1 (((sl j).r n).2 - E.cX c (((sl j).l.row n).x - E.low (E.t i)))
/-- the join from slots; step 0 fixes the keys before any coin -/
def JoinW (off : List JR) : Prop := ∀ (W : Type) [DecidableEq W] (E : Env W) (G : Cls W), G.off = none' → G.M = false →
  (∀ (x : Run E) (sl : Nat → SlotW E) j p a bl, x.ev = (fun j => (sl j).ev E) → x.Bind E → x.Clean E G (tgtC E G p a bl) →
    (∀ j < x.c E, (sl j).ok E G off x.ch (x.b.f E G j)) → x.Holds E G j p a bl → ForgedW E G x sl ∨ (x.Approved E G j a ∧
      ∀ n < G.T, ∀ i ∈ x.shut, ((sl j).l.row n).ak E G = ak E G i → ∃ y ∈ x.hist, y.i = i ∧ y.vk E G = (sl j).tR n)) ∧
  ∀ ch f f' (s s' : SlotW E) n, n < G.T → s.ok E G off ch f → s'.ok E G off ch f' →
    NK [.kd G.pid n (s.tC n), .kd G.pid n (s'.tC n)] → s.kd0 n = s'.kd0 n → s.tL n = s'.tL n

namespace TermJoins
abbrev kd := 198
abbrev kt := 199
abbrev DL := 200      -- H_lk
abbrev jn := 201
abbrev rf := 202
end TermJoins
variable (eV : E.VK → List W)
def kdC (v : E.VK) : Call W := (TermJoins.kd, G.pid :: eV v)
def ktOf (ks : List W) : W := if G.T = 1 then ks.headD (z E) else E.o.H TermJoins.kt (G.pid :: ks)
def kds (v : Nat → E.VK) : List W := (range G.T).map fun n => hs E (kdC E G eV (v n))
/-- JoinK's two relations: L proves kdL from its keys; R's fact for row n opens kdR to ks n and hashes its key -/
structure SlotK (E : Env W) where
  (fL kdL fR kdR : W)
  (tL tR : Nat → E.VK)
  ks : Nat → List W
  l : LWit E
  r : Nat → E.Wc × E.X
def SlotK.ev (s : SlotK E) : Ev E := ⟨s.tL, s.l, s.fR, s.tR, s.r, false⟩
structure SlotK.Ok (ch : Ch E) (D : List (Call W)) (s : SlotK E) : Prop where
  l : EitherOrderSigning.ok G (L E G s.fL s.tL s.l) = true ∧ s.kdL = ktOf E G (kds E G eV s.tL) ∧ (TermJoins.kt, G.pid :: kds E G eV s.tL) ∈ D
  r : ∀ n < G.T, s.kdR = ktOf E G (s.ks n) ∧ (s.ks n)[n]? = some (hs E (kdC E G eV (s.tR n))) ∧
    RW E G ch (hs E (kdC E G eV (s.tR n))) s.fR n (s.tR n) (s.r n) = true ∧
    [(TermJoins.kt, G.pid :: s.ks n), kdC E G eV (s.tL n), kdC E G eV (s.tR n)] ⊆ D
/-- JoinK: the body keeps kd; items H_lk(f, kd) and (kd, f, n). dk: kd is left out of H_lk. -/
def JoinK (dk : Bool) : Prop := ∀ (W : Type) [DecidableEq W] (E : Env W) (G : Cls W) eV ch D (s : SlotK E) f kd, G.off = none' →
  Function.Injective eV → (∀ n v, E.kd G.pid n v = hs E (kdC E G eV v)) → NC E.o.H (z E) D → s.Ok E G eV ch D →
  let dl f k : Call W := (TermJoins.DL, [f, if dk then z E else k])
  [dl f kd, dl s.fL s.kdL] ⊆ D → hs E (dl f kd) = hs E (dl s.fL s.kdL) → s.kdR = kd → s.fR = f → S E G ch f f (s.ev E) = true
/-- Join0: L exports H_jn(item, H(kd, f)); the join node opens it to (it, R's fact) and stores it. df: f is left out of the fact. -/
def Join0 (df : Bool) : Prop := ∀ (W : Type) [DecidableEq W] (E : Env W) (G : Cls W) eV ch D (s : SlotK E) it, G.off = none' →
  Function.Injective eV → (∀ n v, E.kd G.pid n v = hs E (kdC E G eV v)) → NC E.o.H (z E) D → s.Ok E G eV ch D →
  let rf k f : Call W := (TermJoins.rf, [k, if df then z E else f]); let jn i k f : Call W := (TermJoins.jn, [i, hs E (rf k f)])
  [rf s.kdL s.fL, rf s.kdR s.fR, jn s.fL s.kdL s.fL, jn it s.kdR s.fR] ⊆ D → hs E (jn s.fL s.kdL s.fL) = hs E (jn it s.kdR s.fR) →
  S E G ch it it (s.ev E) = true

variable {E G eV}
theorem RW_R (on : G.off = none') {ch f n v y} : ok G (R E G ch f n v y) = RW E G ch (E.kd G.pid n v) f n v y := by
  simp [ok_on on, R, RW, muOf]
theorem SlotW.S (on : G.off = none') {ch f} {s : SlotW E} (h : s.ok E G [] ch f = true) : S E G ch f f (s.ev E) = true ∧
    ∀ n < G.T, s.kdR n = E.kd G.pid n (s.tR n) ∧ s.tR n = s.tL n ∧ s.tC n = s.tL n ∧ s.kd0 n = E.kd G.pid n (s.tC n) := by
  simp only [SlotW.ok, not_mem_nil, decide_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq, all_eq_true, mem_range] at h
  obtain ⟨⟨⟨a, b⟩, rfl⟩, d⟩ := h
  refine ⟨(S_iff on).2 ⟨rfl, (L_iff on).1 a, b, fun n l => ?_⟩, fun n l => ?_⟩ <;> obtain ⟨⟨⟨⟨p, q⟩, r⟩, t⟩, v⟩ := d n l
  · exact ⟨r.trans q, by rw [RW_R on]; simpa only [SlotW.ev, v, r] using p⟩
  · exact ⟨r ▸ v, r.trans q, q, t⟩
theorem joinW : JoinW [] := fun W _ E G on fm => by
  refine ⟨fun x sl j p a bl e bd cl ok h => ?_, fun ch f f' s s' n l a b nk e => ?_⟩
  · have acc : x.Accept E G := fun j l => by simpa only [Head.g, gOf, fm, e, Bool.false_eq_true, ite_false] using (SlotW.S on (ok j l)).1
    by_cases f : x.Forged E G
    · obtain ⟨j, l, n, ln, i, w⟩ := f
      have ⟨_, _, c, ec, _⟩ := w
      simp only [Run.cand, ec] at w
      simp only [e, Ev.mu, muOf, SlotW.ev, ← ((SlotW.S on (ok j l)).2 n ln).1] at w ec
      exact .inl ⟨j, l, n, ln, i, c, ec, w⟩
    · refine .inr ⟨(auth W E G x j p a bl on bd cl acc h).resolve_left f, fun n ln i mi q => ?_⟩
      obtain ⟨y, my, a, b, c⟩ := called_or_forged on cl acc f h.lt ln mi (by rw [e]; exact q)
      exact ⟨y, my, a, by rw [(call_at on cl h.lt ln my b c).1, e, ((SlotW.S on (ok j h.lt)).2 n ln).2.1]; rfl⟩
  · obtain ⟨_, _, p, q⟩ := (SlotW.S on a).2 n l; obtain ⟨_, _, p', q'⟩ := (SlotW.S on b).2 n l
    rw [← p, ← p']; exact kd_inj nk (.head _) (.tail _ (.head _)) (q.symm.trans (e.trans q'))
theorem SlotK.S (on : G.off = none') {ch D} {s : SlotK E} (inj : Function.Injective eV) (kd : ∀ n v, E.kd G.pid n v = hs E (kdC E G eV v))
    (nc : NC E.o.H (z E) D) (h : s.Ok E G eV ch D) (k : s.kdR = s.kdL) (f : s.fR = s.fL) : S E G ch s.fL s.fL (s.ev E) = true := by
  refine (S_iff on).2 ⟨rfl, (L_iff on).1 h.l.1, f, fun n l => ?_⟩
  obtain ⟨a, b, c, d⟩ := h.r n l
  simp only [cons_subset] at d
  refine ⟨inj ?_, by rw [RW_R on, kd]; exact c⟩
  have e := a.symm.trans (k.trans h.l.2.1)
  have : hs E (kdC E G eV (s.tR n)) = hs E (kdC E G eV (s.tL n)) := by
    unfold ktOf at e; split at e
    · next t =>
      obtain rfl : n = 0 := by omega
      cases q : s.ks 0 <;> simp_all [kds]
    · rw [(cons.inj (nc.args d.1 h.l.2.2 e).2).2] at b; simpa [kds, l, eq_comm] using b
  exact (cons.inj (nc.args d.2.2.1 d.2.1 this).2).2
theorem joinK : JoinK false := fun _ _ E G eV ch D s f kd on inj hk nc h d e a b => by
  simp only [cons_subset] at d
  have := (nc.args d.1 d.2.1 e).2
  simp only [Bool.false_eq_true, ite_false, cons.injEq, and_true] at this
  exact this.1 ▸ SlotK.S on inj hk nc h (a.trans this.2) (b.trans this.1)
theorem join0 : Join0 false := fun _ _ E G eV ch D s it on inj hk nc h d e => by
  simp only [cons_subset] at d
  have a := (nc.args d.2.2.1 d.2.2.2.1 e).2
  simp only [cons.injEq, and_true] at a
  have b := (nc.args d.1 d.2.1 a.2).2
  simp only [Bool.false_eq_true, ite_false, cons.injEq, and_true] at b
  exact a.1 ▸ SlotK.S on inj hk nc h b.1.symm b.2.symm
end
namespace Toy
def slot (t : Theft) (g : SlotW E → SlotW E) : SlotW E := let e := t.run.ev 0; let k n := E.kd (.adv 0) n (e.vk n)
  g ⟨e.fR, e.fR, e.vk, e.vk, e.vk, k, k, e.l, e.r⟩
def tw : JR → Theft × SlotW E
  | .w1a => let t := one1 [] (s []) [(1, 0)]; let k n := E.kd (.adv 0) n 70
      (t, slot t fun s => { s with tC := fun _ => 70, tR := fun _ => 70, kd0 := k, kdR := k, r := fun _ => neg 70 })
  | .w1b => let t := one1 [] (s []) [(1, 0)]; (t, slot t fun s => { s with tR := fun _ => 70, r := fun _ => neg 70 })
  | .w3a => let t := one1 [] (s []) [(1, 0)] (other []); (t, slot t fun s' => { s' with fR := (head 1 [cell [] (s []) 0 1 0]).f E (G []) 0 })
  | .w3b => (one1 [] (s []) [], slot (one1 [] (x []) [(5, 0)]) id)
  | _ => let t := one1 [] (s []) [(1, 0)] [p1 []] (shift 1); (t, slot t fun s => { s with kdR := fun n => E.kd (.adv 0) n 10 })
def runW (r : JR) : Run E := { (tw r).1.run with ev := fun _ => (tw r).2.ev E }
theorem joinW_mut : ∀ r, ¬ JoinW [r] := fun r A => by
  obtain ⟨A, A'⟩ := A _ E (G []) rfl rfl
  by_cases e : r = .w2a
  · subst e
    let t := one1 [] (s []) [(1, 0)]
    exact absurd (A' (fun _ _ => some ()) (slot t id).fL (slot t id).fL (slot t id) { slot (tw .w2a).1 id with kd0 := (slot t id).kd0 } 0
      (by decide) (by decide +kernel) (by decide +kernel) (nk _) rfl) (by decide +kernel)
  have c1 : ∀ j, j < (runW r).c E → j = 0 := fun j l => by cases r <;> exact Nat.lt_one_iff.1 l
  have cl := clean_ok (l := []) (M := false) (x := runW r) (tgtC E (G []) (tw r).1.p (s []) (.adv 1)) (by cases r <;> decide +kernel)
  rcases A (runW r) (fun _ => (tw r).2) 0 (tw r).1.p (s []) (.adv 1) rfl cl.1 cl.2
    (fun j l => by rw [c1 j l]; revert e; cases r <;> decide +kernel)
    ⟨by cases r <;> decide, rfl, by cases r <;> exact .head _, by cases r <;> decide +kernel, by cases r <;> decide +kernel⟩ with
    ⟨_, -, n, ln, i, ⟨⟩, -, mi, nc, ⟨⟩, -, q, -⟩ | ⟨a, b⟩
  · beta_reduce at nc q
    revert n i; cases r <;> decide +kernel
  · have a := approved_ok a; have b := b 0 (by decide) 1 (.head _)
    revert a b; cases r <;> decide +kernel
@[reducible] def EK : Env Term := { E with kd := fun c _ v => h 198 [c, .num v] }
def slotK (v : Int) (m : Nat) : SlotK EK := let w := thief []; let k t := kds EK (G []) (fun v => [.num v]) t
  let tL n : Int := if n = 0 then 50 else 70; let tR n := tL n + v
  ⟨(head 0 [cell [] (x []) 0 1 8]).f E (G []) 0, ktOf EK (G []) (k tL), (head m [cell [] (x []) 0 1 8]).f E (G []) 0, ktOf EK (G []) (k tR), tL, tR,
    fun _ => k tR, { w with row := fun n => { w.row n with } }, fun n => neg (tR n)⟩
def callsK (s : SlotK EK) : List (Call Term) := (TermJoins.kt, .adv 0 :: kds EK (G []) (fun v => [.num v]) s.tL) ::
  (range 2).flatMap fun n => [(TermJoins.kt, .adv 0 :: s.ks n), kdC EK (G []) (fun v => [.num v]) (s.tL n), kdC EK (G []) (fun v => [.num v]) (s.tR n)]
theorem slotK_ok (y) (m : y ∈ [(1, 0), (0, 1)]) (D) :
    (slotK y.1 y.2).Ok EK (G []) (fun v => [.num v]) (fun _ _ => some ()) (callsK (slotK y.1 y.2) ++ D) :=
  ⟨⟨by revert y; decide +kernel, rfl, .head _⟩, fun n l => ⟨rfl, by revert y n; decide +kernel, by revert y n; decide +kernel,
    fun _ q => .tail _ (mem_append_left _ (mem_flatMap.2 ⟨n, mem_range.2 l, q⟩))⟩⟩
theorem joinK_mut : ¬ JoinK true ∧ ¬ Join0 true :=
  ⟨fun A => absurd (A _ EK (G []) _ _ _ _ _ (slotK 1 0).kdR rfl enc (fun _ _ => rfl) (nc _) (slotK_ok (1, 0) (.head _) _) (subset_append_right ..) rfl rfl rfl)
    (by decide +kernel),
   fun A => absurd (A _ EK (G []) _ _ _ _ _ rfl enc (fun _ _ => rfl) (nc _) (slotK_ok (0, 1) (.tail _ (.head _)) _) (subset_append_right ..) rfl)
    (by decide +kernel)⟩
end Toy
end EitherOrderSigning
#print axioms EitherOrderSigning.kd_chain
#print axioms EitherOrderSigning.e1_bij
#print axioms EitherOrderSigning.e1W_inj
#print axioms EitherOrderSigning.joinW
#print axioms EitherOrderSigning.joinK
#print axioms EitherOrderSigning.join0
#print axioms EitherOrderSigning.Toy.joinW_mut
#print axioms EitherOrderSigning.Toy.joinK_mut
