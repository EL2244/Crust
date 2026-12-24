import Gyre.Unfiltered.Proof.RingKernel
import Gyre.Unfiltered.Proof.RingShort
import Gyre.Unfiltered.Proof.StrongSplitLast
open Common Common.Coin

noncomputable section
namespace Gyre.Unfiltered.StrongSplit
open Classical Finset Gyre.Unfiltered.Ending
open scoped ENNReal

abbrev keyedFin (A : Mat) (s1 : Vec 5 Fq) (t : Vec 6 Fq) : Finisher :=
  drawFree A s1 (t - A.app s1) 0 (fun _ => none) fun _ => True

structure Inv (A : Mat) (t : Vec 6 Fq) (tr : Bytes) (s : St) (made : List Forgery) (T : Table) (L : Log) : Prop where
  apart : Apart L
  table : Held T L
  set : Held s.set L
  listed : Listed A t tr s.set made T L
  tries : ∀ j, NoHash (s.attempts j)

variable {A : Mat} {s1 : Vec 5 Fq} {t : Vec 6 Fq} {tr : Bytes} {s : St} {made : List Forgery} {T : Table} {L : Log}

theorem listing_hash (fin : Finisher) (y : Bytes) :
    respondListing A t tr fin (.hash y) (s, made) = s.hash y >>= fun o => pure (o, s, made) := by
  simp only [respondListing, respond, map_def, bind_assoc, pure_bind]
theorem listing_step (fin : Finisher) (i : ℕ) :
    respondListing A t tr fin (.step i) (s, made) = s.step i >>= fun r => pure (r.1, r.2, made) := rfl

theorem step_le (hI : Inv A t tr s made T L) (i : ℕ) {f g : List Fq × St → Coin.P Bool} {ε : ℝ≥0∞}
    (h : ∀ r, Inv A t tr r.2 made T L → prob (f r) T ≤ prob (g r) T + ε) :
    prob (s.step i >>= f) T ≤ prob (s.step i >>= g) T + ε := by
  refine noAsk_le (noAsk_step hI.tries i) fun r hr => ?_
  obtain ⟨-, h2, h3⟩ := leaf_step hI.tries i hr
  exact h r ⟨hI.apart, hI.table, h2 ▸ hI.set, h2 ▸ hI.listed, h3⟩

theorem message_le (k1 : infNorm s1 ≤ 4) (k2 : infNorm (t - A.app s1) ≤ 4) (hI : Inv A t tr s made T L) (i : ℕ)
    (m : Bytes) {f g : List Fq × St × List Forgery → Coin.P Bool} {D d : ℕ} (hD : L.length + 3 ≤ D)
    (h : ∀ r T' L', Inv A t tr r.2.1 r.2.2 T' L' → L'.length ≤ L.length + 3 →
      prob (f r) T' ≤ prob (g r) T' + cost D d) :
    prob (respondListing A t tr (keyedFin A s1 t) (.message i m) (s, made) >>= f) T ≤
    prob (respondListing A t tr (keyedFin A s1 t) (.message i m) (s, made) >>= g) T + cost D (d + 3) := by
  simp only [respondListing]
  split
  swap
  · exact (h _ T L hI (by omega)).trans (add_le_add le_rfl (cost_mono (by omega)))
  rename_i r _
  simp only [bind_assoc]
  refine (known_le (ε := cost D (d + 2)) hI.apart hI.table hI.set _ fun o1 T1 hA1 hT1 c1 _ => ?_).trans
    (add_le_add le_rfl (cost_succ (by omega)))
  obtain ⟨rest, e, hrest⟩ := drawFree_shape appScale scaleShort k1 k2 s r (take 64 o1)
  rw [keyedFin, e]
  simp only [bind_assoc]
  rw [prob_unif_bind, prob_unif_bind]
  refine (mean_fresh (ε := cost D (d + 1)) ((tr ++ m, o1) :: L) (fun _ => prob_le_one _ _) fun out hout => ?_).trans
    (add_le_add le_rfl (cost_succ (by simp; omega)))
  refine (known_le (ε := cost D d) hA1 hT1 (hI.set.cons _) _ fun o T2 hA2 hT2 c2 n2 => ?_).trans
    (add_le_add le_rfl (cost_succ (by simp; omega)))
  refine noAsk_le (hrest out o).1 fun ⟨c, s'⟩ he => ?_
  obtain ⟨hc, hend⟩ := (hrest out o).2 _ he
  have hN : ∀ j, NoHash (Function.update s.attempts i c j) := noHash_update hI.tries i hc
  have hL : Listed A t tr s.set made T2 ((take 48 out, o) :: (tr ++ m, o1) :: L) :=
    hI.listed.mono (List.Subset.refl _) (c1.trans c2) fun a ha => by simp [ha]
  rcases hend with ⟨hs, hg⟩ | ⟨w1, z, hs, hn, hg⟩
  · obtain rfl : s' = s := hs
    simp only [hg, pure_bind, List.nil_append]
    refine step_le (L := (take 48 out, o) :: (tr ++ m, o1) :: L) ?_ i fun r hr => h (r.1, r.2, made) T2 _ hr (by simp)
    exact ⟨hA2, hT2, (hI.set.cons _).cons _, hL, hN⟩
  · obtain rfl : s' = _ := hs
    have hlen : (take 64 o1 ++ w1Encode w1).length = 832 := by
      rw [List.length_append, length_take (by norm_num), length_w1Encode]
    have ho : T2 (take 48 out) = some o := n2.table (hI.listed.unset out)
    have hL' : Listed A t tr (Function.update s.set (take 64 o1 ++ w1Encode w1) (some out))
        (triple A t m w1 z out o :: made) T2
        ((take 64 o1 ++ w1Encode w1, out) :: (take 48 out, o) :: (tr ++ m, o1) :: L) := by
      intro x o' hx
      rcases eq_or_ne x (take 64 o1 ++ w1Encode w1) with rfl | hne
      · rw [Function.update_self] at hx
        obtain rfl := Option.some.inj hx
        exact ⟨hlen, m, o1, w1, z, o, by simp, rfl, ho, hn, List.mem_cons_self⟩
      · rw [Function.update_of_ne hne] at hx
        exact hL.mono (List.subset_cons_self ..) (.refl _) (List.subset_cons_self ..) x o' hx
    have n3 : Knows { s with set := Function.update s.set (take 64 o1 ++ w1Encode w1) (some out) } T2
        (take 64 o1 ++ w1Encode w1) out := .inl (Function.update_self ..)
    have n4 : Knows { s with set := Function.update s.set (take 64 o1 ++ w1Encode w1) (some out) } T2
        (take 48 out) o := .inr ⟨hL'.unset out, ho⟩
    simp only [hg, bind_assoc, pure_bind, List.cons_append, List.nil_append]
    rw [n3.hash, n3.hash, n4.hash, n4.hash]
    refine step_le (L := (take 64 o1 ++ w1Encode w1, out) :: (take 48 out, o) :: (tr ++ m, o1) :: L)
      ⟨hA2.cons fun b hb lb => ?_, hT2.cons _, ((hI.set.cons _).cons _).update _ _, hL', hN⟩ i
      fun r hr => h (r.1, r.2, triple A t m w1 z out o :: made) T2 _ hr (by simp)
    rcases List.mem_cons.1 hb with rfl | hb
    · rw [length_take (by norm_num)] at lb; omega
    · exact hout b hb

theorem serve_le (k1 : infNorm s1 ≤ 4) (k2 : infNorm (t - A.app s1) ≤ 4) {rho : Fin 32 → Fin 256}
    (htr : tr.length = 64) {D : ℕ} (p : Coin.Prog Call Call.Reply Forgery) :
    ∀ (a b : ℕ) (s : St) (made : List Forgery) (T : Table) (L : Log),
    Inv A t tr s made T L → p.Calls isHash a → p.Calls isMessage b → L.length + (a + 3 * b + 3) ≤ D →
    prob (p.serve (respondListing A t tr (keyedFin A s1 t)) (s, made) >>= fun r => winsStrongly A rho t r.1 r.2) T ≤
    prob (p.serve (respondListing A t tr (keyedFin A s1 t)) (s, made) >>= fun r => either A rho t r.1 r.2) T +
      cost D (a + 3 * b + 3) := by
  induction p with
  | ret f =>
    intro a b s made T L hI _ _ hD
    rw [serve_ret, ret_bind, ret_bind]
    exact (last_le (D := D) htr hI.apart hI.table hI.set hI.listed (by omega)).trans
      (add_le_add le_rfl (cost_mono (by omega)))
  | coin n k ih =>
    intro a b s made T L hI ha hb hD
    rw [serve_coin, coin_bind, coin_bind]
    exact prob_coin_le fun i => ih i a b s made T L hI (ha i) (hb i) hD
  | ask x k ih =>
    intro a b s made T L hI ha hb hD
    rw [serve_ask, bind_assoc, bind_assoc]
    cases x with
    | hash y =>
      obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by have : 1 ≤ a := ha.1; omega⟩
      simp only [listing_hash, bind_assoc, pure_bind]
      refine (known_le (ε := cost D (a + 3 * b + 3)) hI.apart hI.table hI.set y fun o T' hA hT c _ => ?_).trans
        (add_le_add le_rfl ((cost_succ (by omega)).trans (cost_mono (by omega))))
      exact ih o a b s made T' _ ⟨hA, hT, hI.set.cons _,
        hI.listed.mono (List.Subset.refl _) c (List.subset_cons_self ..), hI.tries⟩ (ha.2 o) (hb.2 o) (by simp; omega)
    | step i =>
      simp only [listing_step, bind_assoc, pure_bind]
      exact step_le hI i fun r hr => ih r.1 a b r.2 made T L hr (ha.2 _) (hb.2 _) hD
    | message i m =>
      obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by have : 1 ≤ b := hb.1; omega⟩
      refine (message_le (d := a + 3 * b + 3) k1 k2 hI i m (by omega) fun r T' L' hI' hL => ?_).trans
        (add_le_add le_rfl (cost_mono (by omega)))
      exact ih r.1 a b r.2.1 r.2.2 T' L' hI' (ha.2 _) (hb.2 _) (by omega)

theorem play_le (k1 : infNorm s1 ≤ 4) (k2 : infNorm (t - A.app s1) ≤ 4) {rho : Fin 32 → Fin 256} {qH N : ℕ}
    {p : Coin.Prog Call Call.Reply Forgery} (hp : Caps p qH N) :
    prob (playListing p A rho t (keyedFin A s1 t) (winsStrongly A rho t)) (fun _ => none) ≤
    prob (playListing p A rho t (keyedFin A s1 t) (either A rho t)) (fun _ => none) +
      cost (qH + 3 * N + 4) (qH + 3 * N + 4) := by
  have hS : ∀ L, Held (St.init A).set L := fun L x o hx => by cases hx
  have := known_le (s := St.init A) (T := fun _ => none) (L := []) (fun a ha => by cases ha) (hS _) (hS _)
    (pkEncode rho t) fun o T hA hT _ _ => serve_le k1 k2 (rho := rho) (D := qH + 3 * N + 4)
      (length_take (by norm_num) o) p qH N (St.init A) [] T _
      ⟨hA, hT, hS _, fun x o hx => (by cases hx), fun _ => by
        simp only [St.init]; exact NoHash.prepare A⟩ hp.1 hp.2 (by simp; omega)
  rw [hash_none rfl] at this
  exact this.trans (add_le_add le_rfl ((cost_succ (by simp)).trans (cost_mono (by omega))))

end Gyre.Unfiltered.StrongSplit
