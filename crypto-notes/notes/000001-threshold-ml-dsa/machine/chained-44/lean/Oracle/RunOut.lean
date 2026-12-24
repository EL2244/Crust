import Oracle.Verify
import Oracle.RunOutA
import Calls.Answers
/-! A bounded stream runs out with small chance, whatever was asked before. -/
namespace Threshold.Orc
open Skel Skel.Prog Skel.Dist Classical
open E2E (Y)
open MM (univ)
open Vecs (askAll)

/-- Groups are disjoint lists of points. c counts at least the queries to points of groups. -/
theorem groups_le {X A G : Type} [DecidableEq X] {uY : List A} (hY : uY ≠ []) (P : G → List X) (bad : G → List A → Bool) {p : Rat}
    (hn : ∀ g, (P g).Nodup) (hd : ∀ g g' x, x ∈ P g → x ∈ P g' → g = g')
    (hp : ∀ g, (iid (unif uY) (P g).length).Pr (bad g) ≤ p) (h0 : 0 ≤ p) (c : X → Nat) (hc : ∀ g, ∀ x ∈ P g, 1 ≤ c x)
    (T : Prog X A (List G)) (n m : Nat) (hT : Budget c T n) (hm : LazyTools.Rets (fun l => l.length ≤ m) T) :
    ((T.bind (anyBad P bad)).run (lazy uY) []).E (fun r => ind r.1) ≤ ((n + m : Nat) : Rat) * p :=
  groups_from hY hn hd hp h0 c hc T n m hT hm [] fun _ => .inl fun _ _ => rfl
/-- A stream of SampleInBall runs out. -/
theorem ball_short_le : (octets 256).Pr (fun s => decide
    ((Sig.sibLoop (fun t => (s.getD (t / 8) 0).testBit (t % 8)) (s.drop 8) 217 fun _ => 0).2 < 256)) ≤ 1 / 2 ^ 400 := by
  unfold octets Dist.Pr
  refine Rat.le_trans (le_of_eq' (iid_add (E2E.unifNat 256) 8 248 _)) ?_
  refine E_le_const _ (by decide +kernel) fun a ha => Rat.le_trans (E_mono_supp fun b hb => ?_)
    (Rat.le_trans (sib_short (fun t => (a.getD (t / 8) 0).testBit (t % 8)) 248 39 (Nat.le_refl _) fun _ => 0) ballPot_end)
  dsimp only
  rw [List.drop_left' (iid_length _ _ ha), sib_pos _ (fun t => (a.getD (t / 8) 0).testBit (t % 8)) b 217 _ fun _ => 0]

/-- The streams that the verifier reads: of ExpandA (true) and of SampleInBall (false). -/
def grpPts : Bool × Bytes → List XQ
  | (true, x) => pts .shake128 x 16
  | (false, x) => pts .shake256 x 4
def grpBad : Bool × Bytes → List Y → Bool
  | (true, _), ys => decide ((Fips.coeffs (join 1008 ys)).length < 256)
  | (false, _), ys => decide ((Sig.sibLoop (fun t => ((join 256 ys).getD (t / 8) 0).testBit (t % 8)) ((join 256 ys).drop 8) 217
      fun _ => 0).2 < 256)
def grpOf : Option (Bytes × Bytes × Bytes) → List (Bool × Bytes)
  | some o => (false, Sig.Encode.sigC o.2.2) :: (List.range 16).map fun n => (true, rhoOf o.1 ++ [n % 4, n / 4])
  | none => []

theorem gives_hash' (O : XQ → Y) (d : Dom) (x : Bytes) (n : Nat) :
    Gives O (hash d x n) (join n ((pts d x ((n + 63) / 64)).map O)) := by
  rw [hash_eq]; exact (gives_askAll O _).map _

attribute [local irreducible] Fips.coeffs Sig.sibLoop join pts Fips.ntt Fips.nttInv Fips.poly hash in
theorem none_bad (O : XQ → Y) (pk M σ : Bytes) (h : Gives O (Fips.verify pk M σ) none) :
    (grpOf (some (pk, M, σ))).any (fun c => grpBad c ((grpPts c).map O)) = true := by
  have hA : Gives O (Fips.expandA (rhoOf pk)) ((List.range 16).map fun n =>
      (Fips.coeffs (join 1008 ((pts .shake128 (rhoOf pk ++ [n % 4, n / 4]) 16).map O))).take 256) :=
    gives_mapM _ fun n _ => (gives_hash' O .shake128 _ 1008).bind rfl
  have hc : Gives O (Fips.sampleInBall (Sig.Encode.sigC σ)) _ := (gives_hash' O .shake256 _ 256).bind rfl
  rw [verify_eq] at h
  split at h
  · cases h
  · split at h
    · cases h
    · rw [gives_then hA, gives_then (gives_hash' O _ _ _), gives_then (gives_hash' O _ _ _), gives_then hc] at h
      split at h
      · next hb =>
        simp only [grpOf, List.any_cons, List.any_map, Bool.or_eq_true, List.any_eq_true]
        rcases hb with ⟨a, ha, hl⟩ | hb
        · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 ha
          refine .inr ⟨n, hn, ?_⟩
          rw [List.length_take] at hl
          exact decide_eq_true (p := (Fips.coeffs (join 1008 ((pts .shake128 (rhoOf pk ++ [n % 4, n / 4]) 16).map O))).length < 256)
            (by omega)
        · exact .inl (decide_eq_true hb)
      · rw [gives_then (gives_hash' O _ _ _)] at h
        cases h

theorem rets_map {Q A α β : Type} {p : β → Prop} {f : α → β} (h : ∀ a, p (f a)) (T : Prog Q A α) : LazyTools.Rets p (T.map f) := by
  induction T with
  | ret a => exact h a
  | ask q k ih => exact ih
  | coin d k ih => exact fun b _ => ih b

theorem none_le [DecidableEq XQ] (T : Orc (Option (Bytes × Bytes × Bytes))) (n : Nat) (hT : Budget (fun _ => 1) T n) :
    ((T.bind fun o => match o with
      | some o => (Fips.verify o.1 o.2.1 o.2.2).map (· == none)
      | none => .ret false).run (lazy (univ Y)) []).E (fun r => ind r.1) ≤ ((n + 17 : Nat) : Rat) / 2 ^ 400 := by
  have hY : univ Y ≠ [] := E2E.PF.univ_ne
  have b := groups_le hY grpPts grpBad (p := 1 / 2 ^ 400)
    (fun ⟨b, x⟩ => by cases b <;> exact nodup_pts ..)
    (fun ⟨b, x⟩ ⟨b', x'⟩ z h h' => by
      cases b <;> cases b' <;> simp only [grpPts, mem_pts] at h h'
      · rw [← h.2.1, ← h'.2.1]
      · exact absurd (h.1.symm.trans h'.1) (by decide)
      · exact absurd (h.1.symm.trans h'.1) (by decide)
      · rw [← h.2.1, ← h'.2.1])
    (fun ⟨b, x⟩ => by
      cases b
      · rw [grpPts, length_pts]
        exact Rat.le_trans (le_of_eq' (iid_hash 256 fun s => ind (decide ((Sig.sibLoop (fun t => (s.getD (t / 8) 0).testBit (t % 8))
          (s.drop 8) 217 fun _ => 0).2 < 256)))) ball_short_le
      · rw [grpPts, length_pts]
        exact Rat.le_trans (le_of_eq' (iid_hash 1008 fun s => ind (decide ((Fips.coeffs s).length < 256))))
          (Rat.le_trans short_le (by decide +kernel)))
    (by decide +kernel) (fun _ => 1) (fun _ _ _ => Nat.le_refl 1) (T.map grpOf) n 17 (budget_map hT _)
    (rets_map (fun o => by cases o <;> simp [grpOf]) T)
  rw [Rat.div_def, Rat.one_mul, ← Rat.div_def] at b
  refine Rat.le_trans (lazy_le_of_under hY _ _ [] ind ind fun O _ => ?_) b
  rw [map_bind', under_bind, under_bind]
  refine E_mono _ fun o => ?_
  rw [gives_under (gives_anyBad O grpPts grpBad (grpOf o))]
  cases o with
  | none => exact Rat.le_trans (le_of_eq' (under_ret O false ind)) (ind_nonneg _)
  | some o =>
    obtain ⟨r, hr⟩ := (verify_noCoin o.1 o.2.1 o.2.2).gives O
    rw [gives_under (hr.map _)]
    cases r with
    | none => rw [none_bad O _ _ _ hr]; exact Rat.le_refl
    | some r => exact ind_nonneg _

end Threshold.Orc
