import Gyre.Unfiltered.Proof.CarryDigits
import Gyre.Unfiltered.Proof.End
import Gyre.Unfiltered.Proof.EndSolve
import Gyre.Unfiltered.Proof.RingShort
import Gyre.Unfiltered.Proof.StrongPlan
open Common Common.Coin

noncomputable section
namespace Gyre.Unfiltered.StrongTop
open Classical Gyre.Unfiltered.Ending
open scoped ENNReal

variable {α : Type}

def Long (s : St) : Prop := ∀ x o, s.set x = some o → x.length = 832
def KeepsLong (fin : Finisher) : Prop := ∀ s r mu e, mu.length = 64 → Long s → Leaf (fin s r mu) e → Long e.2

theorem keepsLong_draw (A : Mat) (s1 : Vec 5 Fq) (s2 t : Vec 6 Fq) (b : ℕ → Option (Vec 6 Fq)) (swap : ℕ → Prop) :
    KeepsLong (draw A s1 s2 t b swap) := by
  intro s r mu e hmu hs he
  obtain ⟨rest, eq, hrest⟩ := draw_shape A s1 s2 t b swap s r mu
  rw [eq] at he
  obtain ⟨out, -, he⟩ := leaf_bind.1 he
  obtain ⟨o, -, he⟩ := leaf_bind.1 he
  obtain ⟨-, -, -, w1, hset⟩ := (hrest out o).2 e he
  intro x o' hx
  rw [hset] at hx
  rcases eq_or_ne x (mu ++ w1Encode w1) with rfl | hne
  · rw [List.length_append, hmu, encodings.1]
  · rw [Function.update_of_ne hne] at hx
    exact hs x o' hx

theorem keepsLong_drawFree (A : Mat) (s1 : Vec 5 Fq) (s2 t : Vec 6 Fq) (b : ℕ → Option (Vec 6 Fq)) (swap : ℕ → Prop) :
    KeepsLong (drawFree A s1 s2 t b swap) := by
  intro s r mu e hmu hs he
  obtain ⟨e', h1, he⟩ := leaf_bind.1 he
  obtain ⟨v, -, he⟩ := leaf_bind.1 he
  rw [leaf_pure.1 he]
  dsimp only
  split
  · exact hs
  · exact keepsLong_draw A s1 s2 t b swap s r mu e' hmu hs h1

theorem long_step {s : St} (hs : Long s) (i : ℕ) {r : List Fq × St} (hr : Leaf (s.step i) r) : Long r.2 := by
  obtain ⟨⟨v, c⟩, -, rfl⟩ := leaf_map.1 hr
  exact hs

theorem long_respond {fin : Finisher} (hfin : KeepsLong fin) (tr : Bytes) (x : Call) {s : St} (hs : Long s)
    {r : x.Reply × St} (hr : Leaf (respond tr fin x s) r) : Long r.2 := by
  cases x with
  | hash x =>
    obtain ⟨o, -, rfl⟩ := leaf_map.1 hr
    exact hs
  | step i => exact long_step hs i hr
  | message i m =>
    rw [respond] at hr
    split at hr
    · obtain ⟨o, -, hr⟩ := leaf_bind.1 hr
      obtain ⟨⟨c, s'⟩, h1, hr⟩ := leaf_bind.1 hr
      exact long_step (s := { s' with attempts := Function.update s'.attempts i c, msgs := m :: s'.msgs })
        (hfin s _ _ _ (length_take (by norm_num) o) hs h1) i hr
    · rw [leaf_pure.1 hr]
      exact hs

theorem long_serve {fin : Finisher} (hfin : KeepsLong fin) (tr : Bytes) (p : Coin.Prog Call Call.Reply α) :
    ∀ (s : St), Long s → ∀ r, Leaf (p.serve (respond tr fin) s) r → Long r.2 := by
  induction p with
  | ret a => intro s hs r hr; rw [leaf_pure.1 hr]; exact hs
  | coin n k ih =>
    intro s hs r hr
    obtain ⟨i, hr⟩ := Base.leaf_coin.1 hr
    exact ih i s hs r hr
  | ask x k ih =>
    intro s hs r hr
    obtain ⟨e, h1, hr⟩ := leaf_bind.1 hr
    exact ih e.1 e.2 (long_respond hfin tr x hs h1) r hr

def Knows (s : St) (T : Table) (x : Bytes) (o : Out) : Prop := s.set x = some o ∨ s.set x = none ∧ T x = some o

theorem knows_run {s : St} {T : Table} {x : Bytes} {r : Out × Table} (h : r ∈ (run (s.hash x) T).support) :
    Knows s r.2 x r.1 := by
  cases hs : s.set x with
  | some o =>
    rw [hash_some hs] at h
    exact .inl (hs.trans (congrArg some (leaf_pure.1 (leaf_of_run h)).symm))
  | none =>
    rw [hash_none hs] at h
    exact .inr ⟨hs, run_call h⟩
theorem Knows.keep {s : St} {T : Table} {x : Bytes} {o : Out} (h : Knows s T x o) {p : Coin.P α} {r : α × Table}
    (hr : r ∈ (run p T).support) : Knows s r.2 x o := h.imp_right fun h => ⟨h.1, run_keeps hr h.2⟩
theorem Knows.prob {s : St} {T : Table} {x : Bytes} {o : Out} (h : Knows s T x o) (f : Out → Coin.P Bool) :
    Unfiltered.prob (s.hash x >>= f) T = Unfiltered.prob (f o) T := by
  rcases h with h | h
  · rw [hash_some h, ret_bind]
  · rw [hash_none h.1, call_bind, prob_ask_some h.2]

theorem passesFree_eq (A : Mat) (rho : Fin 32 → Fin 256) (t : Vec 6 Fq) (f : Forgery) (s : St) :
    passesFree A rho t f s =
    s.hash (pkEncode rho t) >>= fun tr => s.hash (take 64 tr ++ f.msg) >>= fun mu => s.hash f.ct >>= fun o =>
    s.hash (pkEncode rho t) >>= fun tr' => s.hash (take 64 tr' ++ f.msg) >>= fun mu' => s.hash f.ct >>= fun o' =>
    s.hash (take 64 mu' ++ w1Encode (hinted A t f o')) >>= fun out =>
    .ret (decide (infNorm f.z < 524288 - 196 ∧ f.ct = take 48 out) &&
      (s.set (take 64 mu ++ w1Encode (hinted A t f o))).isNone) := by
  simp only [passesFree, verify, recompute, bind_assoc, pure_bind]; rfl

theorem last_call {A : Mat} {t : Vec 6 Fq} {f : Forgery} {s : St} {T : Table} {mu o : Out} (hs : Long s)
    (ho : Knows s T f.ct o) :
    prob (s.hash (take 64 mu ++ w1Encode (hinted A t f o)) >>= fun out =>
      .ret (decide (infNorm f.z < 524288 - 196 ∧ f.ct = take 48 out) &&
        (s.set (take 64 mu ++ w1Encode (hinted A t f o))).isNone)) T ≤
    prob (check A t (take 64 mu, hinted A t f o, f.z)) T := by
  have hlen : (take 64 mu).length = 64 := length_take (by norm_num) _
  cases hx : s.set (take 64 mu ++ w1Encode (hinted A t f o)) with
  | some out =>
    rw [hash_some hx, ret_bind, Option.isNone_some, Bool.and_false, prob_false]
    exact zero_le
  | none =>
    rw [hash_none hx, ← add_zero (prob (check ..) T)]
    refine prob_bind_le fun r hr => ?_
    by_cases hw : infNorm f.z < 524288 - 196 ∧ f.ct = take 48 r.1
    swap
    · rw [decide_eq_false hw, Bool.false_and, prob_false]; exact zero_le
    have hT : r.2 (take 48 r.1) = some o := by
      rcases ho.keep hr with hc | hc
      · have := hs _ _ hc
        rw [hw.2, length_take (by norm_num)] at this
        omega
      · exact hw.2 ▸ hc.2
    refine (prob_le_one _ _).trans ?_
    rw [add_zero, call_bind, prob_ask_some hT, pure_def,
      decide_eq_true ⟨hlen, by omega, solves scaleShort A t f.z f.h o⟩, prob_true]

theorem last_le {A : Mat} {rho : Fin 32 → Fin 256} {t : Vec 6 Fq} {f : Forgery} {s : St} (hs : Long s) (T : Table) :
    prob (passesFree A rho t f s) T ≤ prob (answer A rho t f s >>= check A t) T + 0 := by
  rw [passesFree_eq, answer_eq]
  refine prob_bind_le fun r1 h1 => prob_bind_le fun r2 h2 => prob_bind_le fun r3 h3 => ?_
  rw [(((knows_run h1).keep h2).keep h3).prob, ((knows_run h2).keep h3).prob, (knows_run h3).prob, add_zero]
  exact last_call hs (knows_run h3)

attribute [local irreducible] drawFree prepare in
theorem play_le {A : Mat} {rho : Fin 32 → Fin 256} {t : Vec 6 Fq} {fin : Finisher} (hfin : KeepsLong fin)
    (p : Coin.Prog Call Call.Reply Forgery) (T : Table) :
    prob (play p A rho t fin (passesFree A rho t)) T ≤
    prob (play p A rho t fin (answer A rho t) >>= check A t) T + 0 := by
  simp only [play, bind_assoc]
  refine prob_bind_le fun r1 _ => prob_bind_le fun r2 h2 => ?_
  exact last_le (long_serve hfin _ p (St.init A) (fun x o hx => by cases hx) r2.1 (leaf_of_run h2)) r2.2

attribute [local irreducible] setup play drawFree in
theorem games_le (𝒜 : Attacker) (A : Mat) (t : Vec 6 Fq) :
    prob (toKey' 𝒜 A t) (fun _ => none) ≤ prob (toSis' 𝒜 A t >>= check A t) (fun _ => none) + 0 := by
  rw [toKey', toSis', game_eq, game_eq, bind_assoc]
  refine noAsk_le (NoAsk.unif _) fun rho _ => ?_
  rw [bind_assoc]
  refine noAsk_le (NoAsk.setup A) fun ⟨v, key⟩ _ => ?_
  cases key with
  | none => simp only [Option.elim]; rw [pure_def, prob_false]; exact zero_le
  | some key => exact play_le (keepsLong_drawFree A 0 0 t _ _) (𝒜 rho A t v) _

end Gyre.Unfiltered.StrongTop

namespace Gyre.Unfiltered
open Gyre.Unfiltered.Ending
open scoped ENNReal

theorem strongEnd : StrongEnd := by
  intro 𝒜
  have h : prob (Coin.unif Mat >>= fun A => Coin.unif (Vec 6 Fq) >>= fun t => toKey' 𝒜 A t) (fun _ => none) ≤
      prob (Coin.unif Mat >>= fun A => Coin.unif (Vec 6 Fq) >>= fun t => toSis' 𝒜 A t >>= check A t) (fun _ => none) + 0 :=
    noAsk_le (NoAsk.unif _) fun A _ => noAsk_le (NoAsk.unif _) fun t _ => StrongTop.games_le 𝒜 A t
  rw [add_zero] at h
  rw [stmsis_eq, Pr_eq, Pr_eq]
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (prob_le_one _ _)) h

end Gyre.Unfiltered
