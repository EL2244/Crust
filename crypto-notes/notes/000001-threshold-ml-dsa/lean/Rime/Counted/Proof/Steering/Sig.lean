import Rime.Counted.Proof.Steering.App
import Rime.Counted.Proof.Steering.Rest
open Common Cost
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
variable {α β : Type} {E : Library} {v w : Val} {c c' : Code} {a b k m m' n N : ℕ}
open Rime.Wide (Poly Stream triple taken)
open Common (useHint centred)

def fillAt (a : Wide.Poly) (u : Wide.Stream) (T K : Fin 448 → ℕ) (i : Fin 1344) (j : Fin 448) : Fin 256 :=
  if K j < 256 ∧ T j < q then .ofNat 256 ((a (.ofNat _ (K j))).val / 256 ^ (i.val % 3) % 256 + if i.val % 3 = 2 then 128 * ((u i).val / 128) else 0)
  else u i
def rank (T : Fin 448 → ℕ) (j : Fin 448) : ℕ := ((List.finRange 448).filter (T · < q)).findIdx (· == j)
theorem fill_eq (a : Wide.Poly) (u : Wide.Stream) : Wide.fill a u = fun i => fillAt a u (triple u) (rank (triple u)) i (.ofNat _ (i / 3)) :=
  funext fun i => by
    have e : Fin.ofNat 448 (i / 3) = ⟨i / 3, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
    rw [e]
    by_cases g : rank (triple u) ⟨i / 3, by omega⟩ < 256 ∧ triple u ⟨i / 3, by omega⟩ < q
    · rw [fillAt, if_pos g, show Fin.ofNat 256 (rank (triple u) ⟨i / 3, by omega⟩) = ⟨_, g.1⟩ from Fin.ext (Nat.mod_eq_of_lt g.1)]
      exact dif_pos g
    · rw [fillAt, if_neg g]; exact dif_neg g
theorem rank_made : Made 410 fun c => ∀ E (z : _root_.Cost.Held (table (sized 24) : _root_.Cost.Rep (Fin 448 → ℕ))), Ev E z.w (rank z.a) (table (sized 10)) c 27301000 :=
  ⟨_, fun E z => (Ev.once (x := (List.finRange 448).filter (z.a · < q)) (r := many (sized (wd 448)) 448)
    (f := fun L (j : Fin 448) => L.findIdx (· == j)) Ev.want fun _ => Ev.tabulate fun _ =>
      (inferInstance : Want E _ _ (upto 448) _ _).out.as fun _ g => sized_le (by decide +kernel) (upto_sized g)).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem fillAt_made : Made 360 fun c => ∀ E (z : _root_.Cost.Held (both (both residues (sized 10754 : _root_.Cost.Rep Wide.Stream)) (both (table (sized 24)) (table (sized 10))))),
    Ev E z.w (fun i => fillAt z.a.1.1 z.a.1.2 z.a.2.1 z.a.2.2 i (.ofNat _ (i / 3))) (sized 10754) c 60102000 :=
  ⟨_, fun E z => (evBytes (h := fun i => Ev.beside (s := Fin.ofNat 448 (i.a / 3)) (r := sized _)
    (f := fillAt z.a.1.1 z.a.1.2 z.a.2.1 z.a.2.2 i.a) inferInstance fun _ => Ev.wantCode (h := by unfold fillAt; infer_instance))).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem fill_fast : Made 1055 fun c => ∀ E (a : Wide.Poly) (u : Wide.Stream), Ev E (code (a, u)) (Wide.fill a u) (sized 10754) c 88567000 :=
  ⟨_, fun E a u => by
    have T := (Ev.onCode (codeSnd (E := E) (x := a)) (triples_made.spec E u)).once (f := fun T => (T, rank T))
      fun z => bothOf (ev_id z.ok) (rank_made.spec E z)
    have U : Ev E (code (a, u)) u (sized 10754) .snd 1 := codeSnd.as fun _ g => ⟨g, g ▸ Small.out u⟩
    rw [fill_eq]
    exact (Ev.twice (fun (x : Wide.Poly × Wide.Stream) (y : (Fin 448 → ℕ) × (Fin 448 → ℕ)) i => fillAt x.1 x.2 y.1 y.2 i (.ofNat _ (i / 3)))
      (bothOf (Ev.onCode codeFst (loadPoly a)) U) T fun z => by exact fillAt_made.spec E z).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩

abbrev signed' : _root_.Cost.Rep Sig := via sigParts (both (sized 386) (both (sized 32001) (sized 4609)))
theorem Ev.stored [Data α] [s : _root_.Cost.Small α a] {f : Fin n → α} [Fixed n] (h : Ev E v f (table (sized b)) c m) (e : n * (a + 1) + 1 ≤ k) :
    Ev E v f (sized k) (.comp (upToBy .snd (.num 0) storeRound) (.pair c (.num n)))
      (m + wd n + 1 + (n * (5 * n.size + 30 + 2 * n.size + 17) + 1 + 1 + 9) + 1) :=
  (h.store (hn := ⟨evFixedUpto⟩)).as fun _ g => ⟨g, g ▸ (Small.out f).trans e⟩
theorem written_made : Made 150 fun c => ∀ E (z : _root_.Cost.Held decoded), Ev E z.w z.a signed' c 349250 :=
  ⟨_, fun E z => by
    have h : Ev E z.w (sigParts z.a) _ .id 1 := ev_id z.ok
    exact ((bothOf (Ev.left h) (bothOf (Ev.stored (k := 32001) (Ev.left (Ev.right h)) (by decide +kernel))
      (Ev.stored (k := 4609) (Ev.right (Ev.right h)) (by decide +kernel)))).as (e' := z.a) (r' := signed') fun _ g => g).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem decode_fast : Made 1900 fun c => ∀ E a (y : Bytes) w, sized a y w →
    Ev E w (Shared.Games.Strong.sigDecode y) (maybe signed') c (31 * a + 51 * wd a + 653500000) :=
  ⟨_, fun E a y w p => (Ev.caseOption id (sig_made.spec E a y w p) evNone fun z =>
    ((ev_snd z.ok).once (f := id) (written_made.spec E)).tag 1 fun _ g => ⟨rfl, g⟩).le (by have := Nat.size_one; omega),
    Sized.out.trans (by decide +kernel)⟩
def raisedKey (t : Vec 6 (Fin 1024)) : Vec 6 Fq := fun i => ((t i).val * 2 ^ 13 : Fq)
theorem raisedKey_made : Made 105 fun c => ∀ E (t : Vec 6 (Fin 1024)), Ev E (code t) (raisedKey t) (sized 38401) c 184360 :=
  ⟨_, fun E t => (Ev.mapCells (g := fun y : Fin 1024 => ((y.val : Fq) * 2 ^ 13))
    (cellsOf (r := sized 11) fun i => ⟨rfl, Nat.succ_le_succ (Nat.size_le.2 (Fin.isLt _))⟩) fun z =>
      Ev.zmod (b := 11 + 13) (x := z.a.val * 2 ^ 13) inferInstance (by
        have := z.a.isLt
        rw [show ((z.a.val : Fq) * 2 ^ 13) = (z.a.val * 2 ^ 13 : ℕ) by push_cast; rfl, ZMod.val_cast_of_lt (by simp only [q]; omega)])).le
    (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
def rebuilt (k : PK) (s : Sig) (x : Challenge) : Vec 6 (ZMod 16) := fun i => useHint (s.h i) ((k.A.app s.z - scale x (raisedKey k.t1)) i)
theorem hints_made : Made 1740 fun c => ∀ E (z : _root_.Cost.Held (both (table (sized 2) : _root_.Cost.Rep (Vec 6 Bool))
    (both (table (sized 24) : _root_.Cost.Rep (Vec 6 Fq)) (table (sized 24) : _root_.Cost.Rep (Vec 6 Fq))))),
    Ev E z.w (fun i => useHint (z.a.1 i) (z.a.2.1 i - z.a.2.2 i)) (sized 10753) c 13163000 :=
  ⟨_, fun E z => (Ev.ofCells (k := 6 * 256) (b := 6) ((Ev.listBy (r := sized 6) fun _ =>
    Ev.tight inferInstance ((Small.out _).trans (by decide +kernel))).as fun _ g => many_spine g le_rfl)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem pairOwn [Data α] [Data β] {x : α} {y : β} (h : Ev E v x own c m) (h' : Ev E v y own c' m') :
    Ev E v (x, y) own (.pair c c') (m + m' + 1) := (h.two h').as fun _ ⟨_, _, e, g, g'⟩ => by rw [e, g, g']; rfl
theorem Ev.owned [Data α] {x : α} (h : Ev E v x (sized a) c m) : Ev E v x own c m := h.as fun _ g => g.1
theorem load6 {x : Vec 6 Fq} (h : Ev E v x (sized a) c m) : Ev E v x (table (sized 24)) (.comp (loadVec_made (6 * 256)).code c) (m + 130587 + 1) :=
  Ev.onCode (Ev.owned h) (((loadVec_made _).spec Fq _ E x fun _ => fq_sized _).le (by decide +kernel))
theorem rebuilt_made : Made 25760 fun c => ∀ E (k : PK) (s : Sig) (x : Challenge), (∀ k, |x k| ≤ 1) → #{k | x k ≠ 0} ≤ 49 →
    Ev E (code ((k.A, k.t1), (s.z, s.h), x)) (rebuilt k s x) (sized 10753) c 151860000 :=
  ⟨_, fun E k s x hx l => by
    have at' {γ : Type} [Data γ] (y : γ) (c : Code) (n : ℕ) (e : run E c (code ((k.A, k.t1), (s.z, s.h), x)) = pure (code y, n)) :
      Ev E (code ((k.A, k.t1), (s.z, s.h), x)) y own c n := ⟨_, _, e, rfl, le_rfl⟩
    have a := Ev.onCode (pairOwn (at' k.A (.comp .fst .fst) 3 rfl) (at' s.z (.comp .fst (.comp .fst .snd)) 5 rfl)) (app_fast.spec E _ _)
    have t := Ev.onCode (at' k.t1 (.comp .snd .fst) 3 rfl) (raisedKey_made.spec E _)
    have b := Ev.onCode (pairOwn (at' x (.comp .snd .snd) 3 rfl) (Ev.owned t)) (scale6_fast.spec E 49 _ _ hx l (by omega))
    have h := Ev.onCode (at' s.h (.comp .snd (.comp .fst .snd)) 5 rfl)
      ((loadVec_made _).spec Bool (sized 2) E _ fun _ => ⟨rfl, Small.out _⟩)
    exact (Ev.twice (fun (h : Vec 6 Bool) (y : Vec 6 Fq × Vec 6 Fq) i => useHint (h i) (y.1 i - y.2 i)) h (bothOf (load6 a) (load6 b))
      fun z => by exact hints_made.spec E z).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem short_made : Made 390 fun c => ∀ E (z : Vec 5 Fq), Ev E (code z) (Common.size (centred z) < 524288 - 196) (sized 2) c 700970 :=
  ⟨_, fun E z => (((loadVec_made _).spec Fq (sized (wd q)) E z fun _ => ⟨rfl, Small.out _⟩).once
    (f := fun z : Vec 5 Fq => Common.size (centred z) < 524288 - 196) (r' := sized 2) fun _ => inferInstance).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩

theorem point_fast : Made 55 fun c => ∀ E (mu : Bytes) (C : Cells) (j : Fin 8) w, both (sized 514) (both cellsAt (sized 5)) (mu, C, j) w →
    Ev E w (mu ++ w1Encode (C.w1 j)) (sized 6660) c 15479 :=
  ⟨_, fun E mu C j w p => by
    have h1 : Ev E w (w1Encode (C.w1 j)) (sized 6146) (ap .get (.comp .fst (.comp .fst .snd)) (.comp .snd .snd)) 20 :=
      (Ev.op .get (k := 10) (⟨_, _, rfl, p.2.1.1, le_rfl⟩ : Ev E w _ _ (.comp .fst (.comp .fst .snd)) 5)
        (⟨_, _, rfl, p.2.2, le_rfl⟩ : Ev E w j _ (.comp .snd .snd) 3) fun _ _ a b => ⟨b.1 ▸ a j, Nat.mul_le_mul_left 2 b.2⟩).le (by omega)
    exact (Ev.twice (s := sized _) (fun x y : Bytes => x ++ y) (⟨_, _, rfl, p.1, le_rfl⟩ : Ev E w mu _ .fst 1) h1
      fun _ => inferInstance).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
end Rime.Counted.Steering.In
