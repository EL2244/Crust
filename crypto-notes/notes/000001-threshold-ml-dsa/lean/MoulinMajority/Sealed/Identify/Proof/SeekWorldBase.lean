import MoulinMajority.Sealed.Identify.Proof.SeekPlan
import MoulinMajority.Sealed.Proof.CountsWorld
/-! # The machines with the last step, and their counts -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Seek
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Sessions (types pairOf mine corruptPairs serve_bind' serve_nest pair_swap pair_opened lookup_keys mem_opened Open)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {V α β γ : Type} {D : Form G V}

theorem testing_play (A : Threshold.Adversary (layered D) (Out G α)) : (testing D).run A () = Hop.play (opening' D) moving' (fun y _ => tested y.1.2 y.2) A := by
  rw [← alone_aside (testing (α := α) D).ν (Hop.play ..), alone, via_play]; rfl
theorem testing_on {Z τ : Type} {W : Z → Type} (ν : (z : Z) → PMF (W z)) (f : Prog Z W (Unit × τ)) (h : (x : Svc G) → τ → Prog Z W (x.Ans × τ))
    (l : Bool → τ → Prog Z W Bool) (A : Threshold.Adversary (layered D) (Out G α)) : (Game.on ν f h l).chance ((testing D).run A) =
      (Game.on ν (f >>= fun y => (fun r => (r.1.1, r.1.2, r.2)) <$> (opening' D).serve h y.2) (Law.nest moving' h)
        fun a s => (tested a.1.2 a.2).serve h s.2 >>= fun r => l r.1 r.2).chance A := by
  rw [chance_on, chance_on]
  refine congrArg (fun p => (lazy ν p (fun _ => none) true).toReal) ?_
  simp only [Hop.play, LawfulMonad.bind_assoc]
  refine congrArg _ (funext fun y => ?_)
  rw [testing_play, Hop.play, serve_bind', LawfulMonad.bind_assoc, bind_map_left]
  refine congrArg _ (funext fun r => ?_)
  rw [serve_bind', LawfulMonad.bind_assoc, serve_nest, bind_map_left]
theorem noDraw_tested (R : List (Read G)) (L : Traces G) : NoDraw (tested R L) := by
  have w (i) (x : Want G) : NoDraw (wish i x) := fun _ => trivial
  unfold tested; dsimp only
  split
  · trivial
  split_ifs
  swap; · trivial
  refine noDraw_bind (noDraw_mapM (fun _ => by exact w _ _) _) fun _ => noDraw_ite (noDraw_bind (noDraw_mapM (fun _ => by exact noDraw_map _ (w _ _)) _) fun Z =>
    noDraw_map _ (noDraw_mapM (fun z => ?_) _)) (noDraw_pure _)
  refine noDraw_bind (noDraw_mapM (fun j => ?_) _) fun _ => noDraw_bind (w _ _) fun _ => noDraw_pure _
  unfold tagOf; dsimp only; split_ifs
  exacts [fun _ => w _ _, trivial]

variable {w : Svc G → ℕ} {b c p : ℕ}
theorem pay_wish {i} {x : Want G} {n} (h : w (.want i x) ≤ n) : Pay w (wish i x) n fun _ => True := .ask _ id h fun _ => trivial
theorem pay_pairs {δ : Type} {f : γ → Served G δ} {n} (l : List γ) (h : ∀ j ∈ l, Pay w (f j) n fun _ => True) :
    Pay w (l.mapM fun e => (e, ·) <$> f e) (l.length * n) fun Z => Z.length = l.length ∧ ∀ z ∈ Z, z.1 ∈ l := by
  induction l with
  | nil => exact .ret ⟨rfl, nofun⟩
  | cons a l ih =>
    rw [List.mapM_cons]
    refine (Pay.bind (P := fun z => z.1 = a) (.map _ ((h a (.head _)).mono le_rfl fun _ _ => rfl)) fun z e => Pay.bind (m := 0) (ih fun j m => h j (.tail _ m))
      fun Z u => .ret ⟨congrArg (· + 1) u.1, fun y m => ?_⟩).up (by simp only [List.length_cons, Nat.succ_mul]; omega)
    exact (List.mem_cons.1 m).elim (fun v => by rw [v, e]; exact .head _) fun m => .tail _ (u.2 y m)
theorem pay_tested (hk : ∀ q, w (.key q) = 0) (hb : ∀ i ∉ G.corrupt, ∀ x, w (.want i (.hash x)) ≤ b)
    (hc : ∀ i ∉ G.corrupt, ∀ l v s, #s ≤ 128 → w (.want i (.close l v s false [])) ≤ c) (hp : ∀ i ∉ G.corrupt, ∀ x, w (.want i (.pub x)) ≤ p)
    (R : List (Read G)) (L : Traces G) : Pay w (tested R L) (b * L.length + (c + 129 * p) * R.length) fun _ => True := by
  have le : (sums R).length ≤ R.length := List.length_filterMap_le ..
  unfold tested; dsimp only
  generalize sums R = E at le
  split
  · exact .ret trivial
  rename_i e E
  split_ifs with fair
  swap; · exact .ret trivial
  have hon {x} (m : x ∈ e :: E) : x.2.2.2.1 ∉ G.corrupt := (mem_sdiff.1 (fair x m).1).2
  refine Pay.up (n := L.length * b + ((e :: E).length * c + (e :: E).length * (128 * p + (p + 0))))
    (Pay.bind (Pay.mapM L fun x _ => by exact pay_wish (hb _ (hon (.head _)) _)) fun _ _ => ?_)
    (by nlinarith [Nat.mul_le_mul_right c le, Nat.mul_le_mul_right p le])
  split_ifs
  swap; · exact .ret trivial
  refine Pay.bind (pay_pairs _ fun x m => by exact pay_wish (hc _ (hon m) _ _ _ (fair x m).2.1)) fun Z u => .map _ ?_
  rw [← u.1]
  refine (Pay.mapM Z fun z m => ?_).mono le_rfl fun _ _ => trivial
  refine Pay.bind (Pay.mapM' _ ((others_card ..).trans (fair _ (u.2 z m)).2.1) fun j _ => ?_) fun _ _ =>
    Pay.bind (pay_wish (hp _ (hon (u.2 z m)) _)) fun _ _ => .ret trivial
  unfold tagOf; dsimp only; split_ifs
  · exact ⟨by simp [hk], fun _ => pay_wish (by simpa [hk] using hp _ (hon (u.2 z m)) _)⟩
  · exact .ret trivial
variable {o a p' d k t c' s u e : ℕ}
theorem testing_calls (hG : G.Ok) (f : Svc G → Bool) (h₀ : ∀ z, f (.side z) = false) (h₁ : ∀ p, f (.key p) = false) (h₂ : ∀ i, f (.hedge i) = false)
    (h₃ : ∀ z, f (.ora z) = false) (h₄ : ∀ x, f (.ask x) = false) (h : ∀ i ∉ G.corrupt, Rates (fun x => (f (.want i x)).toNat) o a p' d k t c' s u e)
    (hp : ∀ i ∉ G.corrupt, ∀ x, (f (.want i (.pub x))).toNat ≤ p') {A : Threshold.Adversary (layered D) (Out G α)} {M n} (fit : Fits A M)
    (l : rate G o a p' d k t c' s u e * M + (a * M + (s + 129 * p') * (G.n * M)) ≤ n) : Law.Calls f ((testing D).run A ()) n := by
  obtain ⟨x, y, -⟩ := world_pays (D := D) (w := fun x => (f x).toNat) hG (by simp [h₀]) (by simp [h₁]) (by simp [h₂]) h
  have last := pay_tested (w := fun x => (f x).toNat) (by simp [h₁]) (fun i m => (h i m).hash) (fun i m l v S z => (h i m).close l v S false [] z (by simp)) hp
  rw [testing_play]
  refine Law.calls_mono (Pay.calls (P := fun _ => True) (Pay.bind (m := n) x fun z hz => ?_)) (by omega)
  have (q : Prog _ _ (Out G α)) : ∀ z m j n, z.Fit → Law.Calls (!·.isOracle) q m → Tally (!·.isOracle) G.n q j (fun y k => y.1.2.length ≤ k) →
      Leaves (·.2.length ≤ M) q → rate G o a p' d k t c' s u e * m + (a * M + (s + 129 * p') * (j + G.n * m)) ≤ n →
      Pay (fun x => (f x).toNat) (q.serve (moving' (D := D)) z >>= fun r => tested r.1.1.2 r.1.2) n fun _ => True := by
    induction q with
    | ret y =>
      refine fun z m j n _ _ t sh l => (last y.1.2 y.2).up (le_trans ?_ l)
      have t : y.1.2.length ≤ j := t
      have := Nat.mul_le_mul_left a (show y.2.length ≤ M from sh); have := Nat.mul_le_mul_left (s + 129 * p') (t.trans (Nat.le_add_right j (G.n * m)))
      omega
    | draw r g ih => exact fun z m j n v c t sh l x hx => ih x z m j n v (c x hx) (t x) (sh x) l
    | ask x g ih =>
      intro z m j n v c t sh l
      show Pay _ ((moving' x z >>= fun r => (g r.1).serve moving' r.2) >>= _) _ _
      rw [LawfulMonad.bind_assoc]
      by_cases w : x.isOracle
      · refine Pay.up (n := 0 + n) (Pay.bind (P := fun r => r.2.Fit) ?_ fun r v' => ih r.1 r.2 m j n v' (by simpa [w] using c.2 r.1) (by simpa [w] using t r.1) (sh _) l) (by omega)
        rcases x with (x | x) | _ | _ | _
        exacts [.ask _ _ (by simp [h₃]) fun _ => v, .ask _ _ (by simp [h₄]) fun _ => v, (nomatch w), (nomatch w), (nomatch w)]
      · have c₁ := c.1; simp only [w, Bool.not_false, Bool.toNat_true] at c₁
        obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        refine Pay.up ((y x z w v).bind fun r v' => ih r.1 r.2 m (j + G.n) _ v' (by simpa [w] using c.2 r.1) (by simpa [w] using t r.1) (sh _) le_rfl) (le_trans (le_of_eq ?_) l)
        ring
  exact this _ _ M 0 n hz (fit.sends _) (fit.tally _) (fit.short _) (by simpa using l)
theorem tamed : Tamed := fun G V α D A M v hG fit => by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun hv => ?_⟩
  · exact testing_calls (o := 0) (a := 1) (p' := 1) (d := 1) (k := 1) (t := 1) (c' := 1) (s := 1) (u := 1) (e := 1) hG _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ _ => by constructor <;> intros <;> exact le_rfl) (fun _ _ _ => le_rfl) fit
      (by unfold rate widened; nlinarith [Nat.zero_le (G.n * M), Nat.zero_le (G.n * G.n * M), Nat.zero_le M])
  · exact testing_calls (o := 0) (a := 0) (p' := 0) (d := 0) (k := 0) (t := 0) (c' := 1) (s := 0) (u := 0) (e := 0) hG _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ _ => by constructor <;> intros <;> exact le_rfl) (fun _ _ _ => le_rfl) fit
      (by unfold rate widened; nlinarith [Nat.zero_le (G.n * G.n * M)])
  · exact testing_calls (o := 0) (a := 0) (p' := 0) (d := 0) (k := 0) (t := 0) (c' := 0) (s := 1) (u := 0) (e := 0) hG _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ _ => by constructor <;> intros <;> exact le_rfl) (fun _ _ _ => le_rfl) fit (by unfold rate widened; nlinarith)
  · exact testing_calls (o := 0) (a := 0) (p' := 0) (d := 0) (k := 0) (t := 0) (c' := 0) (s := 0) (u := 1) (e := 0) hG _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ _ => by constructor <;> intros <;> exact le_rfl) (fun _ _ _ => le_rfl) fit
      (by unfold rate widened; nlinarith [Nat.zero_le (G.n * M)])
  · exact testing_calls (o := 0) (a := 0) (p' := 0) (d := 0) (k := 0) (t := 0) (c' := 0) (s := 0) (u := 0) (e := 1) hG _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ _ => by constructor <;> intros <;> exact le_rfl) (fun _ _ _ => le_rfl) fit
      (by unfold rate widened; nlinarith [Nat.zero_le (G.n * M)])
  · exact testing_calls (o := 0) (a := 0) (p' := 0) (d := 1) (k := 0) (t := 0) (c' := 0) (s := 0) (u := 0) (e := 0) hG _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ _ => by constructor <;> intros <;> exact le_rfl) (fun _ _ _ => le_rfl) fit
      (by unfold rate widened; nlinarith [Nat.zero_le (G.n * M)])
  · exact testing_calls (o := 0) (a := 0) (p' := 0) (d := 0) (k := 0) (t := 0) (c' := 0) (s := 0) (u := 0) (e := 0) hG _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ _ => by constructor <;> intros <;> simp [*]) (fun _ _ _ => by simp [*]) fit (by simp [rate])
  · exact testing_calls (o := 0) (a := 0) (p' := 0) (d := 0) (k := 0) (t := 0) (c' := 0) (s := 0) (u := 0) (e := 0) hG _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ _ => by constructor <;> intros <;> first | exact le_rfl | (simp; omega)) (fun _ _ _ => le_rfl) fit (by simp [rate])
  obtain ⟨x, y, -⟩ := world_pays (D := D) (w := fun x => x.marked.toNat) (o := 0) (a := 0) (p := 0) (d := 0) (k := 0) (t := 0) (c := 0) (s := 0) (u := 0) (e := 0) hG
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ _ => by constructor <;> intros <;> exact le_rfl
  have z := pay_tested (G := G) (w := fun x => x.marked.toNat) (b := 0) (c := 0) (p := 0) (fun _ => rfl) (fun _ _ _ => le_rfl) (fun _ _ _ _ _ _ => le_rfl) fun _ _ _ => le_rfl
  rw [← under_id v]
  refine (tools.passes _ _ _ _ _ _ _ _ (testing D) _ Svc.marked id fun m s u => ?_).1 ⟨⟨⟨([], (some_value D).some), []⟩, [], fun _ => {}⟩⟩ A v _
    ((Nat.zero_mul (M + 2)) ▸ ((tools.owns _ _ _ _ _ _ _ _ (testing D) _ _ A M fit.sends).1 Seats.Fit 0 ⟨fun _ => (pay_alone x).spends le_rfl fun _ _ u _ => u,
      fun m s u hs => (pay_alone ((y m s u hs).up (by simp [rate]))).spends le_rfl fun _ _ u _ => u, fun f s _ => (pay_alone ((z _ _).up (by simp))).calls⟩)) hv
  rcases m with (m | m) | _ | _ | _
  exacts [⟨.ask (.inl (.ora m)) .ret, rfl, fun k => And.intro rfl ⟨le_rfl, fun _ => trivial⟩⟩,
    ⟨.ask (.inl (.ask m)) .ret, rfl, fun k => And.intro rfl ⟨le_rfl, fun _ => trivial⟩⟩, (nomatch u), (nomatch u), (nomatch u)]
end MoulinMajority.Sealed.Identify.Seek
