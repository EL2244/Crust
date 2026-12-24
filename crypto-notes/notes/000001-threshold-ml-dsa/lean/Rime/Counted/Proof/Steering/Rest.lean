import Rime.Counted.Proof.Steering.Choose
import Rime.Model.ExpandA
open Cost Rime.Counted.Library
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 400
namespace Rime.Counted.Steering.In
open Classical Finset Cost.Val
open Rime
open Common (q Bytes Mat Vec Fq Out Pair Prog PK Sig scale modq high sampleInBall w1Encode modpm ringMul)
open Common.Negacyclic (divNat_pair modNat_pair pair_div_mod)
open Cost.Data (code)
open scoped Rime.Counted.Steering.In.Quick
variable {E : Library} {v w : Val} {c c' : Code} {a b k m m' n N : ℕ}
open Rime.Wide (Poly Stream triple taken)

theorem triple_eq (x : Wide.Stream) (j : Fin 448) :
    triple x j = lane 24 (lane 768 (body (List.ofFn x)) (j / 2 ^ 5)) (j % 2 ^ 5) % 2 ^ 23 := by
  have b (e : Fin 3) : Wide.byte x j e = body (List.ofFn x) / 2 ^ (8 * (3 * j.val + e.val)) % 2 ^ 8 := by
    have := j.isLt; have := e.isLt
    rw [body_getD, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; omega), List.getElem_ofFn]; rfl
  have e : lane 24 (lane 768 (body (List.ofFn x)) (j.val / 2 ^ 5)) (j.val % 2 ^ 5) = body (List.ofFn x) / 2 ^ (24 * j.val) % 2 ^ 24 := by
    have : j.val % 2 ^ 5 < 32 := Nat.mod_lt _ (by norm_num)
    rw [lane, lane, show 2 ^ 768 = 2 ^ (24 * (j.val % 2 ^ 5)) * 2 ^ (768 - 24 * (j.val % 2 ^ 5)) by rw [← pow_add]; congr 1; omega,
      Nat.mod_mul_right_div_self,
      Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega)), Nat.div_div_eq_div_mul, ← pow_add]
    congr 3; omega
  rw [e, triple, b, b, b, show 8 * (3 * j.val + (0 : Fin 3).val) = 24 * j by simp; omega,
    show 8 * (3 * j.val + (1 : Fin 3).val) = 24 * j + 8 by simp; omega, show 8 * (3 * j.val + (2 : Fin 3).val) = 24 * j + 16 by simp; omega,
    pow_add, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  omega
theorem triples_made : Made 200 fun c => ∀ E (x : Wide.Stream), Ev E (code x) (triple x) (table (sized 24)) c 1143500 :=
  ⟨_, fun E x => by
    have h0 : Ev E (code x) (List.ofFn x) (sized 10754) .id 1 := ev_id ⟨rfl, Small.out x⟩
    have h1 := h0.body.once (f := fun N (i : Fin 14) => lane 768 N i) (r' := table (sized 769)) fun _ => Ev.tabulate fun _ => inferInstance
    have h2 := h1.once (f := fun C (j : Fin 448) => lane 24 (C (.ofNat _ (j / 2 ^ 5))) (j % 2 ^ 5) % 2 ^ 23) (r' := table (sized 24))
      fun _ => Ev.tabulate fun _ => inferInstance
    refine (h2.as fun _ g j => ?_).le (by decide +kernel)
    have := g j; have := j.isLt
    rwa [triple_eq, ← Nat.mod_eq_of_lt (a := j / 2 ^ 5) (b := 14) (by omega)], Sized.out.trans (by decide +kernel)⟩
def kept (T : Fin 448 → ℕ) : List ℕ := (((List.ofFn T).filter (· < q)) ++ lit (List.replicate 256 0)).take 256
theorem rej_eq (x : Wide.Stream) : code (Wide.rej x) = code (kept (triple x)) := by
  have e : (List.ofFn (triple x)).filter (· < q) = (taken x).map (triple x) := by
    rw [List.ofFn_eq_map, List.filter_map]; rfl
  have lt : ∀ y ∈ (taken x).map (triple x), y < q := fun y h => by
    rw [← e] at h; exact of_decide_eq_true (List.mem_filter.1 h).2
  have : List.ofFn (fun k => (Wide.rej x k).val) = kept (triple x) := by
    refine List.ext_getElem (by rw [kept, lit, List.length_take, List.length_append, List.length_replicate, List.length_ofFn]; omega) fun k h h' => ?_
    simp only [kept, lit, e, List.getElem_ofFn, List.getElem_take, Wide.rej_form, ← List.getElem?_map, List.getElem_append]
    split_ifs with g
    · rw [List.getElem?_eq_getElem g, Option.getD_some, ZMod.val_cast_of_lt (lt _ (List.getElem_mem g))]
    · rw [List.getElem?_eq_none (by omega), List.getElem_replicate]; rfl
  rw [← this]; exact (code_listed _).trans (code_listed fun k => (Wide.rej x k).val).symm
theorem rej_fast : Made 2000 fun c => ∀ E (x : Wide.Stream), Ev E (code x) (Wide.rej x) (sized 6401) c 1404900 :=
  ⟨_, fun E x => by
    have z (v) : Ev E v (lit (List.replicate 256 0 : List ℕ)) (many (sized 24) 256) (quote (code (List.replicate 256 0 : List ℕ))) 513 :=
      ⟨_, _, run_quote .., (many_code fun y e => ⟨rfl, by rw [List.eq_of_mem_replicate e]; decide⟩).le (by simp [lit]), by decide +kernel⟩
    have h := ((triples_made.spec E x).once (f := fun T => (List.ofFn T).filter (· < q) ++ lit (List.replicate 256 0))
      (r' := many (sized (max 24 24)) (448 + 256)) fun _ => Ev.want).once (f := List.take 256) (r' := many (sized (max 24 24)) (448 + 256)) fun _ => Ev.want
    exact (h.as fun _ g => ⟨(code_of_many g).1.trans (rej_eq x).symm, by
      rw [(code_of_many g).1.trans (rej_eq x).symm]; exact (Small.out _).trans (by decide +kernel)⟩).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩

theorem ball_fast : Made 765 fun c => ∀ E (o : Out), Ev E (code o) (sampleInBall o) own c 2528200 :=
  ⟨_, fun E o => (ball_tight.spec E o _ ⟨rfl, Small.out o⟩).store.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem w1_fast : Made 325 fun c => ∀ E (x : Vec 6 (ZMod 16)), Ev E (code x) (w1Encode x) (sized 6146) c 1237900 :=
  ⟨_, fun E x => Common.w1Encode_form x ▸ (((loadVec_made _).spec (ZMod 16) (sized 5) E x fun i => ⟨rfl, Nat.succ_le_succ (Nat.size_le.2 (ZMod.val_lt _))⟩).comp
    fun w p => pack4_made.spec E (fun i => (x i).val) w p).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem encode_fast : Made 375 fun c => ∀ E (k : PK), Ev E (code (Core.pkParts k)) k.encode (sized 15620) c 2405600 :=
  ⟨_, fun E k => by
    have h1 : Ev E (code (Core.pkParts k)) (List.ofFn k.rho) (sized 258) .fst 1 := ⟨_, _, rfl, ⟨rfl, Small.out k.rho⟩, le_rfl⟩
    have h2 := (Ev.onCode (⟨_, _, rfl, rfl, le_rfl⟩ : Ev E (code (Core.pkParts k)) k.t1 own (.comp .snd .snd) 3)
      ((loadVec_made _).spec (Fin 1024) (sized 11) E k.t1 fun i => ⟨rfl, Nat.succ_le_succ (Nat.size_le.2 (Fin.isLt _))⟩)).comp
      fun w p => pack10_made.spec E (fun i => (k.t1 i).val) w p
    rewrite [PK.encode_form]
    exact (Ev.twice (s := sized _) (fun x y : Bytes => x ++ y) h1 h2 fun _ => inferInstance).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩

def sumAt (L : List (Vec 6 Fq)) (p : Fin (6 * 256)) : ℕ := (L.map fun x => (x p).val).sum
theorem sumAt_made : Made 60 fun c => ∀ E (L : List (Vec 6 Fq)) p u w, many (table (sized 24)) 10 L u → sized 12 p w →
    Ev E (pair u w) (sumAt L p) (sized 28) c 1180 :=
  ⟨walk .fst (.num 0) (ap .add (.comp .snd .fst) (ap .get .snd (.comp .snd (.comp .fst .fst)))), fun E L p u w g g' => by
    have bound (d : List (Vec 6 Fq)) (e : d.length ≤ 10) : (sumAt d p).size + 1 ≤ 28 := by
      have := List.sum_le_card_nsmul (d.map fun x => (x p).val) q fun z h => by
        obtain ⟨y, -, rfl⟩ := List.mem_map.1 h; exact (ZMod.val_lt _).le
      rw [List.length_map, smul_eq_mul] at this
      exact Nat.succ_le_succ (Nat.size_le.2 (by unfold sumAt; simp only [q] at *; omega))
    refine (Ev.walk (x := ()) (s₀ := fun _ s => s = num 0) (m := 1) (m' := 1) (m'' := 89) (fun d s => s = num (sumAt d p))
      (ev_fst' g) ⟨_, _, rfl, rfl, le_rfl⟩ (fun _ => id) (fun d y r e t s h hs => ?_)
      fun s hs => sized_num.2 ⟨hs, bound L g.1⟩).le (by decide +kernel)
    have h1 : Ev E (pair (pair (pair u w) s) t) (sumAt d p) (sized 28) (.comp .snd .fst) 3 :=
      ⟨_, _, rfl, sized_num.2 ⟨hs, bound d (by have := g.1; rw [e, List.length_append] at this; omega)⟩, le_rfl⟩
    have h2 : Ev E (pair (pair (pair u w) s) t) (y p).val (sized 24) (ap .get .snd (.comp .snd (.comp .fst .fst))) 32 :=
      (Ev.op .get (k := 24) (ev_snd h) (⟨_, _, rfl, g', le_rfl⟩ : Ev E _ p _ _ 5) fun _ _ a b =>
        ⟨b.1 ▸ a p, Nat.mul_le_mul_left 2 b.2⟩).le (by omega)
    exact ((inferInstance : Ev E _ (sumAt d p + (y p).val) (sized _) _ _).le (by omega)).as fun _ g => by
      rw [g.1]; simp [sumAt, code], by decide +kernel⟩
theorem sum_fast : Made 275 fun c => ∀ E (L : List (Vec 6 Fq)), L.length ≤ 10 → Ev E (code L) L.sum (sized 38401) c 4323100 :=
  ⟨_, fun E L l => by
    have h0 : Ev E (code L) L (many own 10) .id 1 := ev_id ((many_code (r := own) fun _ _ => rfl).le l)
    have h1 := h0.revMap (f := id) fun z => Ev.onCode (ev_snd z.ok) ((loadVec_made _).spec Fq _ E z.a fun _ => fq_sized _)
    have h2 := h1.comp (e' := fun p => (sumAt (L.map id).reverse p : Fq)) (r' := listed (sized 24)) fun u g => Ev.listBy fun p =>
      have := sumAt_made.spec E _ p.a u p.w g (sized_le (by decide +kernel) p.ok)
      Ev.tight inferInstance (fq_sized _).2
    have e : (fun p => (sumAt (L.map id).reverse p : Fq)) = L.sum := funext fun p => by
      simp [sumAt, Nat.cast_list_sum, List.sum_reverse, Pi.list_sum_apply, Function.comp_def]
    rw [e] at h2
    exact (Ev.ofCells (k := 6 * 256) (b := 24) (h2.as fun _ g => many_spine g le_rfl)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
end Rime.Counted.Steering.In
