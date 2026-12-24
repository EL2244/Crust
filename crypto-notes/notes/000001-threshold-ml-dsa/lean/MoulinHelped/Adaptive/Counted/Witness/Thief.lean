import MoulinHelped.Adaptive.Counted.Witness.Reads
import MoulinHelped.Adaptive.Counted.Witness.Shapes
/-! # The thief behind the front is the thief of the game -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Counted.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common Cost Cost.Val
open Cost.Data (code)
open MoulinHelped.Adaptive.Witness (fallAll fallAll_cons)
variable {G : Setup}

/-- The parties of l fall, and k gives the output from the replies. -/
abbrev falling (l : List (Party G)) (k : List Val → Win) : Prog (Call G) Call.Reply Win :=
  (l.mapM fun j => (call (Call.fall j) : Prog (Call G) Call.Reply Val)) >>= fun s => pure (k s)
theorem falling_cons (j : Party G) (l k) : falling (j :: l) k = .ask (.fall j) fun v => falling l fun s => k (v :: s) := by
  rw [falling, List.mapM_cons]
  exact congrArg (Prog.ask _) (funext fun v => LawfulMonad.bind_assoc (l.mapM fun j => (call (Call.fall j) : Prog (Call G) Call.Reply Val))
    (fun s => pure (v :: s)) fun s => pure (k s))
theorem front_falling : ∀ (l : List (Party G)) (k : List Val → Win) b T, Prod.fst <$> ((falling l k).serve (front G Win).host b >>= fun r =>
    (front G Win).last r.1 r.2).serve (Common.keeps (front G Win).ν) T =
    fallAll l >>= fun ys => pure (k (List.zipWith (fun j y => (Call.fall j).shown b y) l ys))
  | [], _, _, _ => rfl
  | j :: l, k, b, T => by
    rw [falling_cons, fallAll_cons]
    exact congrArg (Prog.ask (Act.fall j)) (funext fun y => (front_falling l _ b T).trans 
      (LawfulMonad.bind_assoc (fallAll l) (fun s => pure (y :: s)) fun ys => pure (k (List.zipWith (fun j y => (Call.fall j).shown b y) (j :: l) ys))).symm)
theorem lookup_laid (key : KeyInfo) : ∀ l : List (KeyInfo × Vals), (l.map fun x => (x.1, vec x.2)).lookup key = (l.lookup key).map vec
  | [] => rfl
  | (k, _) :: l => by simp only [List.map_cons, List.lookup_cons, lookup_laid key l]; cases key == k <;> rfl
theorem read_share (key : KeyInfo) (j : Party G) (b) {n : ℕ} (h : n < 2 ^ 22) : ∀ y : Option (Shown G),
    ((Cost.decode ((Call.fall j).shown b y).snd.snd.snd.snd.fst : List (KeyInfo × Val)).lookup key).elim 0 (fun t => Cost.decode (t.get (num n).path)) =
      (y.bind fun y => y.stored.lookup key).getD 0 n
  | none => by rw [show ((Call.fall j).shown b none).snd.snd.snd.snd.fst = code ([] : List (KeyInfo × Val)) from rfl, decode_faithful]; rfl
  | some y => by
    rw [show ((Call.fall j).shown b (some y)).snd.snd.snd.snd.fst = code (y.stored.map fun x => (x.1, vec x.2)) from rfl, decode_faithful, lookup_laid,
      Option.bind_some]
    cases y.stored.lookup key with
    | none => rfl
    | some v => exact (congrArg _ (tabulated_get v h)).trans (decode_faithful _)
theorem lookup_zipWith {α β : Type} (f : Party G → α → β) (j : Party G) : ∀ (l : List (Party G)) (ys : List α),
    (l.zip (List.zipWith f l ys)).lookup j = ((l.zip ys).lookup j).map (f j)
  | [], _ | _ :: _, [] => rfl
  | i :: l, y :: ys => by
    simp only [List.zipWith_cons_cons, List.zip_cons_cons, List.lookup_cons, lookup_zipWith f j l ys]
    cases e : j == i
    · rfl
    · rw [eq_of_beq e]; rfl
theorem front_thief (l : List (Party G)) (no key) : (front G Win).run (thief l no key) () = Adaptive.Witness.thief l no key := by
  refine (front_falling l _ [] _).trans (congrArg _ (funext fun ys => congrArg (fun k => pure (Win.key no k)) ?_))
  have (n) (h : n < 2 ^ 22) (u v : Party G → Vals) (e : ∀ j, u j n = v j n) :
      (through G.point l.toFinset u 0 n).1.valMinAbs = (through G.point l.toFinset v 0 n).1.valMinAbs := by
    simp only [through, Finset.sum_apply, Pi.smul_apply, e]
  refine Prod.ext (funext fun i => this _ (by omega) _ _ fun j => ?_) (funext fun i => this _ (by omega) _ _ fun j => ?_) <;>
  · rw [lookup_zipWith]
    cases (l.zip ys).lookup j with
    | none => rfl
    | some y => exact read_share key j [] (by omega) y
theorem brief_falling {x : MoulinHelped.Counted.Caps} : ∀ (l : List (Party G)) (k : List Val → Win) {M}, l.length ≤ M → (∀ s, (code (k s)).size ≤ x.B) →
    Law.Calls (!Call.isOra ·) (falling l k) M ∧ Law.Calls (fun z => ¬ z.Tidy x.B) (falling l k) 0 ∧
      Law.Spends (fun _ => false) (falling l k) 0 fun a _ => (code a).size ≤ x.B
  | [], _, _, _, h => ⟨trivial, trivial, h _⟩
  | j :: l, k, M + 1, hM, h => by
    rw [falling_cons]
    have ih (v) := brief_falling l (fun s => k (v :: s)) (Nat.le_of_succ_le_succ hM) fun _ => h _
    exact ⟨⟨Nat.succ_pos _, fun v => (ih v).1⟩, ⟨by simp [Call.Tidy], fun v => by simpa [Call.Tidy] using (ih v).2.1⟩, le_rfl, fun v => (ih v).2.2⟩
theorem key_size {no : ℕ} (h : no < 2 ^ 256) (v : ℕ → Moulin.Fp) : (code (Win.key no (both fun i => (v i).valMinAbs))).size ≤ 2 ^ 18 := by
  have w {n} (u : Fin n → Moulin.Fp) : (code fun i => (u i).valMinAbs).size ≤ n * 49 + 1 := Met.fun_size' (b := 48) _ fun i => by
    have a := nat_size (k := 44) ((ZMod.natAbs_valMinAbs_le (u i)).trans_lt (by norm_num [Moulin.P]))
    have b : (if (u i).valMinAbs < 0 then 1 else 0 : ℕ).size ≤ 1 := by split_ifs <;> decide
    change (u i).valMinAbs.natAbs.size + 1 ≤ _ at a
    show (if (u i).valMinAbs < 0 then 1 else 0 : ℕ).size + 1 + ((u i).valMinAbs.natAbs.size + 1) + 1 ≤ 48
    omega
  have := w fun k : Fin (5 * 256) => v k; have := w fun k : Fin (6 * 256) => v (1280 + k); have := nat_size h; have := nat_size (k := 1) one_lt_two
  show (code (1, no, (fun k : Fin (5 * 256) => (v k).valMinAbs), fun k : Fin (6 * 256) => (v (1280 + k)).valMinAbs)).size ≤ _
  simp only [pair_size]; omega
end MoulinHelped.Adaptive.Counted.Witness
