import Shamir.EndToEnd.Defs
import Rep3.EndToEnd.KeysLaw
import Rep3.EndToEnd.BatchCoins
/-! The law of the output of key generation. -/
namespace Faest.Shamir.E2E.Keys
open Prog hiding pure bind
open List (range finRange)
open Rep3 (Output)
open Rep3.E2E.Keys (push elements elements_succ goodKeys reject avg_four)
open Rep3.E2E.Batching (mean mean_vec mean_flatMap)
open Rep3.E2E.Parse (At length_flatMap)

def app {α : Type} : List α → (Nat → α) → Nat → α
  | [], e => e
  | a :: l, e => push a (app l e)

theorem app_lt {α : Type} (z : α) (e : Nat → α) : ∀ (l : List α) j, j < l.length → app l e j = l.getD j z
  | _ :: _, 0, _ => rfl
  | _ :: l, j + 1, h => app_lt z e l j (Nat.lt_of_succ_lt_succ h)

theorem app_ge {α : Type} (e : Nat → α) (j) : ∀ l : List α, app l e (l.length + j) = e j
  | [] => by simp [app]
  | _ :: l => by rw [List.length_cons, Nat.add_right_comm]; exact app_ge e j l

theorem elements_add (C : Ctx) (k n Φ) : elements C (n + k) Φ = mean k fun l : List C.K => elements C n fun e => Φ (app l e) := by
  induction k generalizing Φ with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc, elements_succ]; simp only [ih]; rfl

def flat {α : Type} {m : Nat} (r : Vector (Vector α 3) m) : List α := r.toList.flatMap Vector.toList

theorem flat_length {α : Type} {m : Nat} (r : Vector (Vector α 3) m) : (flat r).length = 3 * m := by
  rw [flat, length_flatMap (k := 3) fun _ => Vector.length_toList, Vector.length_toList]

theorem flat_get {α : Type} {m : Nat} (r : Vector (Vector α 3) m) (e) :
    (Vector.ofFn fun d : Fin m => Vector.ofFn fun c : Fin 3 => app (flat r) e (3 * d + c)) = r := by
  refine Vector.ext fun d hd => Vector.ext fun c hc => ?_
  simp only [Vector.getElem_ofFn]
  rw [app_lt r[d][c] _ _ _ (by rw [flat_length]; omega)]
  have := ((At.refl (flat r)).flatMap (k := 3) (fun _ => Vector.length_toList) d (by simpa using hd)).getD (c := c) r[d][c] (by simpa using hc)
  rw [Nat.zero_add] at this
  rw [this]; simp [hc]

theorem elements_coeffs (C : Ctx) (m n Φ) :
    elements C (n + 3 * m) Φ = avg fun r : Vector (Vector C.K 3) m => elements C n fun e => Φ (app (flat r) e) := by
  rw [elements_add, mean_flatMap (mean_vec 3), mean_vec]; rfl

variable (D : Scenario)

theorem generated_succ (pk share n f) : (D.generated (S := Sig.empty) pk share (n + 1)).expect f =
    (3 * f ⟨false :: (toBits pk.x ++ toBits pk.y), allShares share⟩ +
      (D.generated (S := Sig.empty) pk share n).expect fun o => f ⟨true :: o.opened, o.given⟩) / 4 := by
  rw [Scenario.generated, expect_unif, avg_four]
  simp only [Fin.reduceEq, ite_false, ite_true, expect_bind, pure_eq, expect_pure]
  exact (by grind : ∀ x y : Rat, (x + x + x + y) / 4 = (3 * x + y) / 4) _ _

theorem candidates (hl : D.C.P.lam = 128) (ξ x : D.C.K) (r) (n) (c : (Nat → D.C.K) → Nat → D.C.K)
    (hc : ∀ e, c e 0 = ξ ∧ c e 1 = x ∧ (Vector.ofFn fun d : Fin (D.G.t - 1) => Vector.ofFn fun k : Fin 3 => c e (2 + (3 * d + k))) = r)
    (f : Output → Rat) :
    elements D.C n (fun e => f (generate D.G (c e) ((range n).map e))) = goodKeys D.C.P.lam fun k =>
      (D.generated (S := Sig.empty) ⟨x.val.setWidth _, D.C.owf (x.val.setWidth _) k⟩
        (D.G.shareOf #v[⟨k⟩, ξ, ξ ^ 3 + ξ * ⟨k⟩] r) n).expect f := by
  induction n generalizing f c with
  | zero => simp only [elements, goodKeys, List.range_zero, List.map_nil, generate, Scenario.generated, pure_eq, expect_pure, avg_const]
  | succ n ih =>
    have lin (a b : BitVec D.C.P.lam → Rat) : goodKeys _ (fun k => (3 * a k + b k) / 4) = (3 * goodKeys _ a + goodKeys _ b) / 4 := by
      simp only [goodKeys, avg_div, avg_add, avg_mul_left]
    have hm (a : D.C.K) (e) : (range (n + 1)).map (push a e) = a :: (range n).map e := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
    simp only [generated_succ, lin]
    rw [← reject hl, elements_succ, ← Reg.gf_mk]
    refine avg_congr fun k => ?_
    simp only [hm, generate]
    split
    · exact ih (fun e => c (push ⟨k⟩ e)) (fun e => hc _) fun o => f ⟨true :: o.opened, o.given⟩
    · refine Eq.trans (avg_congr fun e => ?_) (avg_const (α := BitVec (D.C.P.lam * n)) _)
      obtain ⟨h0, h1, h2⟩ := hc (push ⟨k⟩ (Rep3.element D.C e))
      rw [← h0, ← h1, ← h2]

theorem expect_deal (k : D.G.K) (g) : (D.G.deal (S := Sig.empty) k).expect g =
    avg fun ξ : D.G.K => avg fun r : Vector (Vector D.G.K 3) (D.G.t - 1) => g (D.G.shareOf #v[k, ξ, ξ ^ 3 + ξ * k] r) := by
  simp only [Group.deal, bind_eq, pure_eq, expect_bind, expect_pure, (Thr.samples_random _).unif, (((Thr.samples_random _).vec _).vec _).unif]

theorem keyGen_law (hl : D.C.P.lam = 128) (hx : D.C.P.nx ≤ D.C.P.lam) (pk input f) : (D.runProgram .keyGen pk input).expect f =
    (D.C.keyGen (S := Sig.empty)).expect fun kp => (D.G.deal (S := Sig.empty) ⟨kp.1⟩).expect fun share =>
      (D.generated (S := Sig.empty) kp.2 share (D.retries + 1)).expect f := by
  have e : (D.runProgram .keyGen pk input).expect f =
      elements D.C (2 + 3 * (D.G.t - 1) + (D.retries + 1)) fun e =>
        f (generate D.G e ((range (D.retries + 1)).map fun n => e (2 + 3 * (D.G.t - 1) + n))) := by
    simp only [Scenario.runProgram, expect_bind, expect_bits]; rfl
  rw [e]
  clear e
  generalize D.retries + 1 = N
  rw [show 2 + 3 * (D.G.t - 1) + N = N + 3 * (D.G.t - 1) + 1 + 1 by omega]
  simp only [expect_deal]
  rw [elements_succ, expect_avg_comm]
  refine avg_congr fun ξ => ?_
  rw [elements_succ]
  simp only [elements_coeffs]
  rw [avg_comm, expect_avg_comm]
  refine avg_congr fun r => ?_
  have hk (x : D.C.K) (e) : (fun n => push ξ (push x (app (flat r) e)) (2 + 3 * (D.G.t - 1) + n)) = e := funext fun n => by
    rw [show 2 + 3 * (D.G.t - 1) + n = (flat r).length + n + 1 + 1 by rw [flat_length]; omega]
    exact app_ge e n _
  simp only [hk]
  refine (avg_congr fun x => candidates D hl ξ x r N (fun e => push ξ (push x (app (flat r) e))) (fun e => ⟨rfl, rfl, ?_⟩) f).trans ?_
  · simp only [Nat.add_comm 2]; exact flat_get r e
  simp only [Ctx.keyGen, expect_unif, expect_bind, expect_bits, expect_pure, goodKeys]
  rw [avg_comm]
  refine avg_congr fun t => ?_
  rw [avg_comm]
  refine avg_congr fun hi => ?_
  rw [← (Reg.setWidth hx).comp Reg.gf_val]

theorem mask_blocks {α : Type} (Q : α → Bool) (z : α) {w : Nat} (hw : 0 < w) {f : α → Bits} (hf : ∀ a, (f a).length = w) (l : List α) :
    ((l.flatMap f).mapIdx fun k v => v && Q (l.getD (k / w) z)) = l.flatMap fun a => (f a).map (· && Q a) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.mapIdx_append, ← ih, hf]
    congr 1
    · refine List.ext_getElem (by simp) fun k h _ => ?_
      have : k < w := by simpa [hf] using h
      simp [Nat.div_eq_of_lt this]
    · congr 1; funext k v
      rw [Nat.add_div_right _ hw]; rfl

theorem only_shares (hl : D.C.P.lam = 128) (Q : Members D.G.n) (x) (share : D.G.Party → D.G.Triple) :
    (D.roles .keyGen).only Q ⟨x, allShares share⟩ =
      ⟨x, fun a => if a = 0 then (finRange D.G.n).flatMap fun i => (bitsK (share i).toList).map (· && Q i) else []⟩ := by
  refine congrArg (Output.mk x) (funext fun a => ?_)
  simp only [allShares]
  split
  · exact mask_blocks Q D.someone (by show 0 < 3 * D.C.P.lam; omega) (fun _ => by rw [bitsK_length, Vector.length_toList]) _
  · rfl

theorem generated_leak (hl : D.C.P.lam = 128) (pk) {share share' : D.G.Party → D.G.Triple} (h : ∀ c, c ∈ D.corrupt → share c = share' c) (n)
    (g : Output → Rat) : ((D.generated (S := Sig.empty) pk share n).expect fun o => g ((D.roles .keyGen).only D.corrupted o)) =
      (D.generated (S := Sig.empty) pk share' n).expect fun o => g ((D.roles .keyGen).only D.corrupted o) := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    have a := ih fun r => g ⟨true :: r.opened, r.given⟩
    have b (i) : (bitsK (share i).toList).map (· && D.corrupted i) = (bitsK (share' i).toList).map (· && D.corrupted i) := by
      by_cases c : i ∈ D.corrupt
      · rw [h i c]
      · simp [Scenario.corrupted, c, List.map_const', bitsK_length]
    simp only [generated_succ, only_shares D hl, b]
    exact congrArg (fun y => (_ + y) / 4) a

theorem readKey_accept (hl : D.C.P.lam = 128) (pk : PK D.C.P) (share) (i) :
    readKey i ((D.roles .keyGen).only (· = i) ⟨false :: (toBits pk.x ++ toBits pk.y), allShares share⟩) = some (pk, share i) := by
  have a := (At.refl ((finRange D.G.n).flatMap fun j => (bitsK (share j).toList).map (· && decide (j = i)))).flatMap
    (k := 3 * D.C.P.lam) (fun _ => by rw [List.length_map, bitsK_length, Vector.length_toList]) i (by simp)
  simp only [List.getElem_finRange, Fin.cast_mk, Fin.eta, decide_true, Bool.and_true, List.map_id', Nat.zero_add] at a
  have : (Vector.ofFn fun c : Fin 3 => (⟨Rep3.E2E.slice ((finRange D.G.n).flatMap fun j => (bitsK (share j).toList).map (· && decide (j = i)))
      (D.C.P.lam * (3 * i + c)) _⟩ : D.C.K)) = share i := by
    refine Vector.ext fun c hc => ?_
    have := a.sliceK c (by simpa using hc)
    rw [Vector.getElem_ofFn, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm _ 3, this]; simp
  rw [only_shares D hl]
  simp only [readKey, ite_true, this]
  simp [Rep3.E2E.slice]

theorem generated_reads (hl : D.C.P.lam = 128) (pk share n) :
    All (fun o : Output => ∀ i h, readKey i ((D.roles .keyGen).only (· = i) o) = some h → h = (pk, share i))
      (D.generated (S := Sig.empty) pk share n) := by
  induction n with
  | zero => exact fun _ _ e => nomatch e
  | succ n ih =>
    intro t
    dsimp only
    split
    · exact ih.bind fun o h => h
    · exact fun i h e => (Option.some.inj ((readKey_accept D hl pk share i).symm.trans e)).symm

theorem generated_simulate {S S' : Sig} {σ : Type} (h : Handler S S' σ) (s pk share n) :
    (D.generated pk share n).simulate h s = (D.generated pk share n).bind fun a => .pure (a, s) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Scenario.generated, simulate_unif, unif_bind, simulate_ite, ite_bind, simulate_bind, ih, pure_eq,
      simulate_pure, bind_assoc', pure_bind']

end Faest.Shamir.E2E.Keys
