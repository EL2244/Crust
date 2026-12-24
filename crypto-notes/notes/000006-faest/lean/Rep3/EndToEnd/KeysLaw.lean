import Rep3.EndToEnd.Defs
import Faest.Proof.Wire
/-! The law of the output of key generation. -/
namespace Faest.Rep3.E2E.Keys
open Prog hiding pure bind
open List (range)

def push {α : Type} (a : α) (e : Nat → α) : Nat → α | 0 => a | j + 1 => e j

/-- The mean over `n` uniform elements. -/
def elements (C : Ctx) (n : Nat) (Φ : (Nat → C.K) → Rat) : Rat := avg fun x : BitVec (C.P.lam * n) => Φ (element C x)

theorem elements_succ (C : Ctx) (n Φ) : elements C (n + 1) Φ = avg fun a : C.K => elements C n fun e => Φ (push a e) := by
  have r := Reg.extract2 (m := C.P.lam * (n + 1)) 0 C.P.lam C.P.lam (C.P.lam * n) (by omega) (by rw [Nat.mul_succ]; omega)
    fun p => Φ (push ⟨p.1⟩ (element C p.2))
  rw [avg_prod] at r
  rw [← Reg.gf_mk]
  refine Eq.trans (avg_congr fun x => congrArg Φ (funext fun j => ?_)) r
  cases j with
  | zero => rfl
  | succ j =>
    refine congrArg GF.mk (bv_ext fun i hi => ?_)
    have e : C.P.lam * (j + 1) + i = C.P.lam + (C.P.lam * j + i) := by rw [Nat.mul_succ]; omega
    simp only [BitVec.getLsbD_extractLsb', e]
    by_cases h : C.P.lam * j + i < C.P.lam * n
    · simp [h]
    · rw [BitVec.getLsbD_of_ge x _ (by rw [Nat.mul_succ]; omega)]; simp

def goodKeys (n : Nat) (g : BitVec n → Rat) : Rat :=
  avg fun t : Fin 3 => avg fun hi : BitVec (n - 2) => g (BitVec.ofNat n (4 * hi.toNat + t.val))

theorem avg_three (f : Fin 3 → Rat) : avg f = (f 0 + f 1 + f 2) / 3 := by
  show (f 0 + (f 1 + (f 2 + 0))) / 3 = _; grind
theorem avg_four (f : Fin 4 → Rat) : avg f = (f 0 + f 1 + f 2 + f 3) / 4 := by
  show (f 0 + (f 1 + (f 2 + (f 3 + 0)))) / 4 = _; grind

theorem reject {n : Nat} (hn : n = 128) (c : Rat) (g : BitVec n → Rat) :
    (avg fun k : BitVec n => if k.getLsbD 0 && k.getLsbD 1 then c else g k) = (3 * goodKeys n g + c) / 4 := by
  have r : Reg fun p : Fin 4 × BitVec (n - 2) => BitVec.ofNat n (4 * p.2.toNat + p.1.val) := by
    refine .of_inj_card (by rw [card_prod, card_fin, card_bitVec, card_bitVec, hn]) fun a b h => ?_
    subst hn
    have := congrArg BitVec.toNat h
    have := a.2.isLt
    have := b.2.isLt
    simp only [BitVec.toNat_ofNat] at *
    exact Prod.ext (Fin.ext (by omega)) (BitVec.eq_of_toNat_eq (by omega))
  have low (h : Nat) (t : Fin 4) :
      ((BitVec.ofNat n (4 * h + t.val)).getLsbD 0 && (BitVec.ofNat n (4 * h + t.val)).getLsbD 1) = true ↔ t = 3 := by
    simp only [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq, Bool.and_eq_true, decide_eq_true_eq]
    omega
  rw [← r, avg_prod]
  simp only [low]
  rw [avg_four, goodKeys, avg_three]
  simp only [Fin.reduceEq, ite_false, ite_true, avg_const]
  exact (by grind : ∀ x y z : Rat, (x + y + z + c) / 4 = (3 * ((x + y + z) / 3) + c) / 4) _ _ _

variable (D : Scenario)

theorem generated_succ (pk share n f) : (D.generated (S := Sig.empty) pk share (n + 1)).expect f =
    (3 * f ⟨false :: (toBits pk.x ++ toBits pk.y), fun i => bitsK (share i).toList⟩ +
      (D.generated (S := Sig.empty) pk share n).expect fun o => f ⟨true :: o.opened, o.given⟩) / 4 := by
  rw [Scenario.generated, expect_unif, avg_four]
  simp only [Fin.reduceEq, ite_false, ite_true, expect_bind, pure_eq, expect_pure]
  exact (by grind : ∀ x y : Rat, (x + x + x + y) / 4 = (3 * x + y) / 4) _ _

theorem candidates (hl : D.C.P.lam = 128) (coin : Nat → D.C.K) (n) (f : Output → Rat) :
    elements D.C n (fun e => f (generate D.C coin ((range n).map e))) = goodKeys D.C.P.lam fun k =>
      (D.generated (S := Sig.empty) ⟨(coin 4).val.setWidth _, D.C.owf ((coin 4).val.setWidth _) k⟩
        ((trio D.C).shareOf #v[⟨k⟩, coin 0, coin 0 ^ 3 + coin 0 * ⟨k⟩] #v[#v[coin 1, coin 2, coin 3]]) n).expect f := by
  induction n generalizing f with
  | zero => simp only [elements, goodKeys, List.range_zero, List.map_nil, generate, Scenario.generated, pure_eq, expect_pure, avg_const]
  | succ n ih =>
    have lin (a b : BitVec D.C.P.lam → Rat) : goodKeys _ (fun k => (3 * a k + b k) / 4) = (3 * goodKeys _ a + goodKeys _ b) / 4 := by
      simp only [goodKeys, avg_div, avg_add, avg_mul_left]
    have hm (a : D.C.K) (e) : (range (n + 1)).map (push a e) = a :: (range n).map e := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
    simp only [generated_succ, lin]
    rw [← ih, ← reject hl, elements_succ, ← Reg.gf_mk]
    refine avg_congr fun k => ?_
    simp only [hm, generate]
    split
    · rfl
    · simp only [elements, avg_const]

theorem generate_congr (C : Ctx) {c c' : Nat → C.K} (h : ∀ j, j < 5 → c j = c' j) (l) : generate C c l = generate C c' l := by
  induction l with
  | nil => rfl
  | cons k l ih => simp only [generate, ih, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide)]

theorem expect_deal (C : Ctx) (k : C.K) (g) : ((trio C).deal (S := Sig.empty) k).expect g =
    avg fun ξ : C.K => avg fun a : C.K => avg fun b : C.K => avg fun c : C.K =>
      g ((trio C).shareOf #v[k, ξ, ξ ^ 3 + ξ * k] #v[#v[a, b, c]]) := by
  have u := (Thr.samples_random C.P.lam).unif
  show (GF.random.bind fun ξ : C.K => (vec (vec GF.random 3) 1).bind fun r => .pure ((trio C).shareOf #v[k, ξ, ξ ^ 3 + ξ * k] r)).expect g = _
  simp only [vec, expect_bind, expect_pure, u]
  rfl

theorem keyGen_law (hl : D.C.P.lam = 128) (hx : D.C.P.nx ≤ D.C.P.lam) (pk input f) : (D.runProgram .keyGen pk input).expect f =
    (D.C.keyGen (S := Sig.empty)).expect fun kp => ((trio D.C).deal (S := Sig.empty) ⟨kp.1⟩).expect fun share =>
      (D.generated (S := Sig.empty) kp.2 share (D.retries + 1)).expect (f ∘ withhold D.helper) := by
  have e : (D.runProgram .keyGen pk input).expect f =
      elements D.C (5 + (D.retries + 1)) fun e => (f ∘ withhold D.helper) (generate D.C e ((range (D.retries + 1)).map fun n => e (5 + n))) := by
    simp only [Scenario.runProgram, expect_bind, expect_bits]; rfl
  rw [e]
  clear e
  generalize f ∘ withhold D.helper = f
  generalize D.retries + 1 = N
  simp only [Nat.add_comm 5, expect_deal]
  iterate 4
    rw [elements_succ, expect_avg_comm]
    refine avg_congr fun _ => ?_
  rename_i ξ a b c
  have hg (x : D.C.K) (e l) : generate D.C (push ξ (push a (push b (push c (push x e))))) l =
      generate D.C (push ξ (push a (push b (push c (push x fun _ => 0))))) l := by
    apply generate_congr
    exact fun | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
  rw [elements_succ]
  refine (avg_congr fun x => (congrArg (elements D.C N) (funext fun e => congrArg f (hg x e _))).trans (candidates D hl _ N f)).trans ?_
  simp only [Ctx.keyGen, expect_unif, expect_bind, expect_bits, expect_pure, goodKeys]
  rw [avg_comm]
  refine avg_congr fun t => ?_
  rw [avg_comm]
  refine avg_congr fun hi => ?_
  rw [← (Reg.setWidth hx).comp Reg.gf_val]
  rfl

theorem generated_leak (pk) {share share' : Party → Vector D.C.K 3} (h : ∀ c, D.corrupt = some c → share c = share' c) (n)
    (g : Result → Rat) : ((D.generated (S := Sig.empty) pk share n).expect fun o => g (o.leak D.corrupt)) =
      (D.generated (S := Sig.empty) pk share' n).expect fun o => g (o.leak D.corrupt) := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    have a := ih fun r => g (true :: r.1, r.2)
    have b : (D.corrupt.elim [] fun i => bitsK (share i).toList) = D.corrupt.elim [] fun i => bitsK (share' i).toList := by
      cases e : D.corrupt with
      | none => rfl
      | some c => simp only [Option.elim, h c e]
    simp only [Output.leak] at a
    simp only [generated_succ, Output.leak, a, b]

theorem readKey_accept (C : Ctx) (pk : PK C.P) (v : Vector C.K 3) :
    readKey C (false :: (toBits pk.x ++ toBits pk.y), bitsK v.toList) = some (pk, v) := by
  have : (Vector.ofFn fun c : Fin 3 => (⟨ofBits _ ((bitsK v.toList).drop (C.P.lam * c))⟩ : C.K)) = v := by
    refine Vector.ext fun i hi => ?_
    have := ofBits_drop_bitsL (v.toList.map (·.val)) [] i (by simpa using hi)
    rw [List.append_nil, ← bitsK_eq_bitsL, Nat.mul_comm] at this
    simp [this]
  simp [readKey, slice, this]

theorem generated_reads (pk share n) :
    All (fun o : Output => ∀ i h, readKey D.C (o.to i) = some h → h = (pk, share i)) (D.generated (S := Sig.empty) pk share n) := by
  induction n with
  | zero => exact fun _ _ e => nomatch e
  | succ n ih =>
    intro t
    dsimp only
    split
    · exact ih.bind fun o h => h
    · exact fun i h e => (Option.some.inj ((readKey_accept D.C pk (share i)).symm.trans e)).symm

theorem generated_simulate {S S' : Sig} {σ : Type} (h : Handler S S' σ) (s pk share n) :
    (D.generated pk share n).simulate h s = (D.generated pk share n).bind fun a => .pure (a, s) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Scenario.generated, simulate_unif, unif_bind, simulate_ite, ite_bind, simulate_bind, ih, pure_eq,
      simulate_pure, bind_assoc', pure_bind']

end Faest.Rep3.E2E.Keys
