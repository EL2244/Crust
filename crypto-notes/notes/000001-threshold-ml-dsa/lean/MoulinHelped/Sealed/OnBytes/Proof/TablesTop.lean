import MoulinHelped.Sealed.OnBytes.Proof.TablesEcho
import MoulinHelped.Sealed.OnBytes.Proof.TablesDraw
/-! # From keys and oracles to private tables -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes
open Classical Function Common Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {V α β : Type}
attribute [local irreducible] pairOf
set_option exponentiation.threshold 600

theorem near_then {a b c x x' e e' : ℝ} (h : Near a b x e) (h' : Near b c x' e') (le : 0 ≤ e) (lx : 0 ≤ x') (lc : 0 ≤ c + e') :
    Near a c (x + x') (e + e') := by
  unfold Near at *
  have u : √(b + e) ≤ √(c + (e + e')) + x' := by
    have s1 := Real.sq_sqrt lc; have s0 := Real.sqrt_nonneg (c + e')
    have s2 := Real.sq_sqrt (show 0 ≤ c + (e + e') by linarith); have s3 := Real.sqrt_nonneg (c + (e + e'))
    have m : √(c + e') ≤ √(c + (e + e')) := Real.sqrt_le_sqrt (by linarith)
    have hb : b ≤ (√(c + e') + x') ^ 2 := by
      rcases le_total b 0 with n | n
      · exact n.trans (sq_nonneg _)
      · rw [← Real.sq_sqrt n]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h' 2
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [mul_le_mul_of_nonneg_right m lx]
  linarith
theorem near_widen {a a' b b' x x' e e' : ℝ} (h : Near a b x e) (l : a' ≤ a) (r : b + e ≤ b' + e') (u : x ≤ x') : Near a' b' x' e' :=
  (Real.sqrt_le_sqrt l).trans (le_trans h (add_le_add (Real.sqrt_le_sqrt r) u))
theorem calls_fewer {Q : Type} {R : Q → Type} {c c' : Q → Bool} (h : ∀ x, c' x → c x) {p : Prog Q R α} : ∀ {n}, Law.Calls c p n → Law.Calls c' p n := by
  induction p with
  | ret a => exact fun _ => trivial
  | draw q k ih => exact fun u b m => ih b (u b m)
  | ask x k ih =>
    have : (c' x).toNat ≤ (c x).toNat := by have := h x; cases e : c' x <;> cases e' : c x <;> simp_all
    intro n u
    exact ⟨this.trans u.1, fun r => Law.calls_mono (ih r (u.2 r)) (Nat.sub_le_sub_left this _)⟩
theorem upto_alone {Q : Type} {R : Q → Type} {c : Q → Bool} {p : Prog Q R α} {n} (h : Upto c p n) : Upto (onBelow c) (alone p) n :=
  h.via fun x => .ask (Sum.inl x) id le_rfl
def Svc.wide : Svc G → Bool := fun | .want i (.close _ _ S ..) | .want i (.due _ S _) => i ∈ G.corrupt ∨ 128 < S.card | .want i _ => i ∈ G.corrupt | _ => false
theorem calls_or {Q : Type} {R : Q → Type} {c c' : Q → Bool} {p : Prog Q R α} : ∀ {a b}, Law.Calls c p a → Law.Calls c' p b → Law.Calls (fun x => c x || c' x) p (a + b) := by
  induction p with
  | ret a => exact fun _ _ => trivial
  | draw q k ih => exact fun u v y m => ih y (u y m) (v y m)
  | ask x k ih =>
    intro a b u v
    have := u.1; have := v.1
    have : (c x || c' x).toNat ≤ (c x).toNat + (c' x).toNat ∧ (c x).toNat ≤ (c x || c' x).toNat := by cases c x <;> cases c' x <;> simp
    refine ⟨by show (c x || c' x).toNat ≤ _; omega, fun r => ?_⟩
    by_cases e : c x
    · exact Law.calls_mono (ih r (u.2 r) (Law.calls_mono (v.2 r) (Nat.sub_le b _))) (by simp only [e, Bool.true_or, Bool.toNat_true] at *; omega)
    · exact Law.calls_mono (ih r (u.2 r) (v.2 r)) (by simp only [e, Bool.false_or, Bool.toNat_false] at *; omega)
def Svc.broad : Svc G → Bool | .want _ (.deposit _ _ S) | .want _ (.padded _ S ..) | .want _ (.verdict _ S ..) => 128 < S.card | _ => false
def Svc.long : Svc G → Bool | .want _ (.due ..) | .want _ (.deposit ..) | .want _ (.padded ..) | .want _ (.verdict ..) => true | _ => false
def Svc.cost : Svc G → ℕ
  | .want _ (.ora _) => 0 | .want _ (.close ..) => 385 | .want _ (.due ..) | .want _ (.deposit ..) | .want _ (.padded ..) | .want _ (.verdict ..) => 128 | .want .. => 1 | _ => 0
theorem upto_using {c : Prim G → Bool} (K : Keys G) (u) : Upto c (using' K u) 1 := by
  unfold using'; split_ifs <;> exact .ask _ id (Bool.toNat_le _)
theorem quiet_using (K : Keys G) (u) : Upto Prim.draws (using' K u) 0 := by
  unfold using'; split_ifs <;> exact .ask _ id le_rfl
theorem others_le {S : Finset (Party G)} (h : S.card ≤ 128) (i) : (others S i).length ≤ 128 := by
  rw [others, Finset.length_sort]; exact Finset.card_erase_le.trans h
theorem upto_pad {c : Prim G → Bool} {n} (K : Keys G) (h : ∀ u, Upto c (using' K u) n) (i S v) :
    Upto c (padOf i S fun j => using' K (.pad v (pairOf i j))) ((others S i).length * n) := .map _ (.mapM (fun _ => .map _ (h _)) _)
theorem thin_cost (x : Svc G) (K) (o : ¬ x.marked) (nb : ¬ (x.wide || x.broad)) : Upto Prim.marked (thinning x K) x.cost := by
  obtain ⟨nb, nc⟩ : ¬ x.wide ∧ ¬ x.broad := by simpa using nb
  cases x with
  | ora | ask => exact absurd rfl o
  | side => exact .ask _ _ le_rfl
  | key | hedge => exact .ret _
  | want i x =>
    refine .map _ ?_
    cases x with
    | ora => exact .ask _ id le_rfl
    | hash | pub => exact .ask _ id le_rfl
    | nonce | seeds => exact .ask _ id (Nat.zero_le _)
    | runKey | tag => exact upto_using ..
    | check | expects => exact .map _ (upto_using ..)
    | deposit _ v S => exact (upto_pad K (upto_using K) i S v).mono (by simpa [Svc.cost] using others_le (S := S) (by simpa [Svc.broad] using nc) i)
    | padded v S | verdict v S =>
      exact .map _ ((upto_pad K (upto_using K) i S v).mono (by simpa [Svc.cost] using others_le (S := S) (by simpa [Svc.broad] using nc) i))
    | due v S y =>
      have := others_le (S := S) (by simp [Svc.wide] at nb; exact nb.2) i
      exact .map _ ((Upto.mapM (fun j => upto_using K (.mark .view j i v)) _).mono (by simpa [Svc.cost] using this))
    | close l v S last m =>
      have := others_le (S := S) (by simp [Svc.wide] at nb; exact nb.2) i
      have a (f g : Party G → Party G) : Upto Prim.marked ((others S i).mapM fun j => using' K (.mark l (f j) (g j) v)) 128 :=
        (Upto.mapM (fun j => upto_using K (.mark l (f j) (g j) v)) _).mono (by simpa using this)
      refine ((a (fun _ => i) id).bind fun give => (a id fun _ => i).bind (m := 129) fun due => ?_).mono le_rfl
      cases last
      · exact .ask _ _ ((Bool.toNat_le _).trans (by omega))
      · exact Upto.bind (n := 128) (m := 1) ((Upto.mapM (n := 1) (fun y : Party G × Mark => Upto.ask (Prim.ask (.markHash v y.1 i y.2)) id le_rfl) _).mono
          (by rw [mul_one, List.length_zip]; exact (min_le_left ..).trans this)) fun _ => .ask _ _ le_rfl
def Svc.draws : Svc G → Bool := fun | .want _ (.nonce _) | .want _ (.seeds ..) => true | _ => false
theorem thin_draws (x : Svc G) (K) : Upto Prim.draws (thinning x K) x.draws.toNat := by
  cases x with
  | ora | ask | side => exact .ask _ _ le_rfl
  | key | hedge => exact .ret _
  | want i x =>
    refine .map _ ?_
    cases x with
    | ora | hash | pub | nonce | seeds => exact .ask _ id le_rfl
    | runKey | tag => exact quiet_using ..
    | check | expects => exact .map _ (quiet_using ..)
    | deposit => exact upto_pad K (quiet_using K) ..
    | padded | verdict => exact .map _ (upto_pad K (quiet_using K) ..)
    | due v => exact .map _ (Upto.mapM (fun j => quiet_using K (.mark .view j i v)) _)
    | close l v S last m =>
      refine Upto.then (Upto.mapM (fun j => quiet_using K (.mark l i j v)) _) fun _ => Upto.then (Upto.mapM (fun j => quiet_using K (.mark l j i v)) _) fun _ => ?_
      cases last
      · exact .ask _ _ le_rfl
      · exact Upto.then (Upto.mapM (n := 0) (fun y : Party G × Mark => Upto.ask (Prim.ask (.markHash v y.1 i y.2)) id le_rfl) _) fun _ => .ask _ _ le_rfl
theorem thin_profile (o : Prim G → Bool) (h : ∀ z, o (.ora z) = true) (h' : ∀ x, o (.ask x) = true) : (thin G).Profile Svc.marked o id := fun x s u => by
  cases x with
  | ora z => exact ⟨.ask (.inl (.ora z)) .ret, rfl, fun k => And.intro (h z) ⟨le_rfl, fun _ => trivial⟩⟩
  | ask x => exact ⟨.ask (.inl (.ask x)) .ret, rfl, fun k => And.intro (h' x) ⟨le_rfl, fun _ => trivial⟩⟩
  | _ => cases u
variable {B : Caller (Svc.Ans (G := G))} {v : Gains} {M : ℕ}
theorem thin_gains (hv : v.Bounds Svc.marked B) (t : Tame B M) :
    (v.under id ((6 * G.n + 2 ^ 10) * M + 384 * M + 127 * (M + M + M))).Bounds Prim.marked ((thin G).run B) :=
  have nb : Law.Calls (fun x : Svc G => x.wide || x.broad) (B ()) 0 := calls_or (a := 0) (b := 0) t.narrow (calls_fewer (fun x u => by
    rcases x with _ | _ | _ | _ | _ | ⟨_, x⟩; rotate_right; cases x <;> simp_all [Svc.broad]; all_goals cases u) t.sized)
  have lg : Law.Calls Svc.long (B ()) (M + M + M) := calls_fewer (fun x u => by
    rcases x with _ | _ | _ | _ | _ | ⟨_, x⟩; rotate_right; cases x <;> simp_all [Svc.long]; all_goals cases u) (calls_or (calls_or t.dues t.pads) t.verdicts)
  (tools.passes _ _ _ _ _ _ _ _ (thin G) _ _ id (thin_profile _ (fun _ => rfl) fun _ => rfl)).1 ⟨(0, 0)⟩ B v _
    (own_of_cost (thin G) Svc.marked _ Svc.cost (fun x => x.wide || x.broad) (fun _ => ⟨fun _ _ => trivial⟩) (fun x s o nb => upto_alone (thin_cost x s o nb)) (fun _ _ => .ret _) B _
      (fun _ => weighs_of (bad := fun x => x.wide || x.broad) (fun x _ => by
        rcases x with _ | _ | _ | _ | _ | ⟨_, x⟩; rotate_right; cases x <;> simp [Svc.cost, Svc.long]; all_goals simp [Svc.cost])
        _ _ _ _ t.wants t.closes lg nb) fun _ => nb) hv
theorem thin_few (t : Tame B M) : Law.Calls Prim.draws ((thin G).run B ()) (2 * M) := by
  have e : (fun x : Prim G => !!Prim.draws x) = Prim.draws := funext fun _ => Bool.not_not _
  have := (tools.passes _ _ _ _ _ _ _ _ (thin G) _ (!Prim.draws ·) id (thin_profile _ (fun _ => rfl) fun _ => rfl)).2.1 B (2 * M + 0 * 0 + 0 * 0)
    (own_of_cost (thin G) Svc.marked _ (fun x => x.draws.toNat) (fun _ => false) (fun _ => ⟨fun _ _ => trivial⟩)
      (fun x s _ _ => by rw [e]; exact upto_alone (thin_draws x s)) (fun _ _ => .ret _) B _
      (fun _ => weighs_of (c₁ := Svc.draws) (bad := fun _ => false) (fun x _ => by simp) _ _ _ _ t.draws (Sessions.calls_none _) (Sessions.calls_none _) (Sessions.calls_none _))
      fun _ => Sessions.calls_none _) ()
  rw [e] at this; exact this
def boxAsk : Hop.Keyed.Call Dig (mayRead (G := G)) → Bool | .ask .. => true | _ => false
theorem keys_gains {B : Caller (Prim.Ans (G := G))} (hv : v.Bounds Prim.marked B) : (v.under (max · 1) 0).Bounds boxAsk ((toKeys G).run B) :=
  (tools.passes _ _ _ _ _ _ _ _ (toKeys G) _ boxAsk (max · 1) fun x s u => by
    rcases x with z | _ | x | _ | _ | _
    · exact ⟨_, rfl, fun k => And.intro (le_max_right ..) fun _ => trivial⟩
    · cases u
    · cases x with
      | keyed | draw => exact ⟨_, rfl, fun k => And.intro rfl ⟨le_max_left .., fun _ => trivial⟩⟩
      | _ => exact ⟨_, rfl, fun k => And.intro (le_max_right ..) fun _ => trivial⟩
    all_goals cases u).1 ⟨()⟩ B v 0
    (own_of_cost (toKeys G) Prim.marked _ (fun _ => 0) (fun _ => false) (fun _ => .ret _) (fun x s o _ => .map _ (by
      rcases x with _ | _ | _ | _ | _ | _
      any_goals exact absurd rfl o
      exacts [⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩,
        ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩])) (fun _ _ => .ret _) B 0 (fun _ => weighs_zero _) fun _ => Sessions.calls_none _) hv
theorem keys_hidden {B : Caller (Prim.Ans (G := G))} (hv : v.Bounds Prim.marked B) (b : ℕ) (hb : G.n * G.n + G.n ≤ b) :
    Near ((openKeys G).chance B) ((primed G 1).chance B) (v.hideX 1 0 (b / 2 ^ 512)) (v.hideE 1 0 (b / 2 ^ 512) + b ^ 2 / 2 ^ 513) := by
  have : ∀ x : Rest G, Countable (Rest.Ans G x) := fun x => by rcases x with x | x; cases x; all_goals infer_instance
  have card : Fintype.card (Holder G) = G.n * G.n + G.n := by simp
  have k := tools.keyed Dig (Holder G) (Rest G) (Rest.Ans G) mayRead (restLaw G) b ((toKeys G).run B) _
    (fun x => (Finset.card_le_univ _).trans (card.trans_le hb)) (by convert keys_gains hv using 2; rename_i x; cases x <;> rfl)
  simp only [Gains.under, max_self, mul_zero, add_zero, Fintype.card_fun, Fintype.card_fin, card] at k
  rw [show ((256 ^ 64 : ℕ) : ℝ) = 2 ^ 512 by norm_num] at k
  refine near_widen k (opened_le B) (add_le_add (late_le' B) (add_le_add le_rfl ?_)) le_rfl
  rw [show (2 : ℝ) ^ 513 = 2 * 2 ^ 512 by norm_num]
  gcongr
theorem toTables : ToTables := fun G B v M mono hv t => by
  let n := (6 * G.n + 2 ^ 10) * M + 384 * M + 127 * (M + M + M); let s := secrets G M
  have hn : n ≤ own G M := by simp only [n, own]; nlinarith [Nat.zero_le (G.n * M), Nat.zero_le G.n]
  have s₁ : G.n * G.n + G.n ≤ s := by simp only [s, secrets]; nlinarith [Nat.zero_le (G.n * M), Nat.zero_le (G.n ^ 2 * M), Nat.zero_le G.n]
  have s₂ : 2 * M ≤ s := by simp only [s, secrets]; nlinarith [Nat.zero_le (G.n * M), Nat.zero_le (G.n ^ 2 * M), Nat.zero_le G.n, Nat.zero_le (G.n ^ 2)]
  have g := thin_gains hv t
  have few := Law.calls_mono (thin_few t) s₂
  have nb : Law.Calls Svc.bad (B ()) 0 := calls_fewer (fun x u => by
    rcases x with _ | _ | _ | _ | _ | ⟨i, x⟩
    rotate_right
    · have : i ∈ G.corrupt := by simpa [Svc.bad] using u
      cases x <;> simp [this]
    all_goals cases u) t.narrow
  have a := keys_hidden g s s₁
  have b := drawsHidden G _ _ s g few 1 (.inl rfl)
  have c := drawsHidden G _ _ s g few 2 (.inr rfl)
  simp only [Gains.under, id, one_mul, zero_add] at a b c
  obtain ⟨m₁, m₂, p₁, p₂⟩ := mono.hide n (own G M) (s / 2 ^ 512) (s / 2 ^ 512) hn (by positivity) le_rfl
  have e0 : 0 ≤ v.hideE 1 n (s / 2 ^ 512) + (s : ℝ) ^ 2 / 2 ^ 513 := by positivity
  have d := near_then (near_then a b e0 p₁ (add_nonneg (chance_nonneg ..) e0)) c (add_nonneg e0 e0) p₁ (add_nonneg (chance_nonneg ..) e0)
  simp only [n, s] at m₁ m₂ d
  refine near_widen d (keyed_le B nb) ?_ (by linarith)
  have := primed_le B (M * G.n) t.checks nb
  push_cast at this
  rw [mul_div_assoc 3]
  linarith
end MoulinHelped.Sealed.OnBytes
