import MoulinMajority.Sealed.Adaptive.Moves.Proof.RingKeys
import MoulinMajority.Sealed.Adaptive.Moves.Proof.RingDraw
import MoulinMajority.Sealed.Adaptive.Moves.Proof.RingLast
/-! # From keys and purses to the service over the KEM -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Ringing
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Adaptive.Sessions hiding Room
open MoulinMajority.Sessions (Mac Upto serve_bind' via_call' mean_map mean_bind mean_draw mean_ret)
open MoulinMajority.Threshold (serve_map')
open MoulinMajority.Sealed (via_mapM Only.mapM')
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open MoulinMajority.Adaptive.Sealed.OnBytes.Many (runOut Up low lowLaw Ghost Fair)
open MoulinMajority.Adaptive.Sealed.OnBytes.Thin (Single pair_comm upto_only only_more)
open scoped ENNReal
set_option exponentiation.threshold 600
variable {G : Setup} {Z α β : Type} {U : Z → Type}
open MoulinMajority.Sealed (own_of_cost weighs_of near_then near_widen)
attribute [local irreducible] pairOf

theorem upto_alone {Q : Type} {R : Q → Type} {c : Q → Bool} {p : Prog Q R α} {n} (h : Upto c p n) : Upto (onBelow c) (alone p) n :=
  h.via fun x => .ask (Sum.inl x) id le_rfl
/-- A bound on the calls of the oracles for a wish, and the wishes that draw. -/
def span (i : Party G) : Wish G → ℕ | .old _ (.ora _) => 0 | .old _ x => 5 * (peers i x).length + 1 | _ => 5
def draws : Wish G → ℕ | .old _ (.nonce _) => 1 | _ => 0
theorem upto_wish (W : Gear G) {c : Prim G → Bool} {n m : ℕ} (ask : ∀ x, (c (.ask x)).toNat ≤ n) (more : ∀ x, (c (.more x)).toNat ≤ n)
    (nonce : ∀ i s, (c (.nonce i s)).toNat ≤ m) (rest : ∀ x, x matches .side _ | .eval _ | .seeds .. | .coins .. → c x = false) (F : Hand G) (i x) :
    Upto c (F.wish W i x) (span i x * n + draws x * m) := by
  have a (x) : Upto c (prim (.ask x)) n := .ask _ id (ask x)
  have b (x) : Upto c (prim (.more x)) n := .ask _ id (more x)
  have d (x) (u : x matches .side _ | .eval _ | .seeds .. | .coins ..) : Upto c (prim x) 0 := .ask _ id (by simp [rest x u])
  have form (F y) : Upto c (Hand.form W i F y) (2 * n) := by
    obtain ⟨j, _ | h⟩ := y
    · exact .ret _
    simp only [Hand.form, Option.elim_some]; split_ifs
    exacts [.ret _, ((b _).bind fun _ => (b _).bind (m := 0) fun _ => .ret _).mono (by omega)]
  have forms (l : List _) (F) : Upto c (l.foldlM (Hand.form W i) F) (l.length * (2 * n)) := by
    induction l generalizing F with
    | nil => exact .ret _
    | cons y l ih => rw [List.foldlM_cons]; exact ((form F y).bind ih).mono (by simp [Nat.add_mul, Nat.add_comm])
  have under (F : Hand G) (j o R u) : Upto c (F.under i j o R u) n := by cases o; exacts [(d (.eval _) rfl).mono (Nat.zero_le _), by cases u <;> exact a _]
  have padded (F : Hand G) (j o R rid y) : Upto c (F.padded i j o R rid y) n := by cases o; exacts [(d (.eval _) rfl).mono (Nat.zero_le _), b _]
  cases x with
  | cts => exact ((a _).map _).mono (by simp only [span]; omega)
  | context => exact ((b _).map _).mono (by simp only [span]; omega)
  | wide => exact (Upto.then (d (.seeds ..) rfl) fun _ => (b _).bind fun _ => (b _).map _).mono (by simp only [span]; omega)
  | send u t j =>
    rw [Hand.wish]; cases F.sends.lookup (i, u, t, j)
    exacts [((d (.coins ..) rfl).map _).mono (Nat.zero_le _), .ret _]
  | flow j o rid out R =>
    exact ((form F _).bind fun F => (under F ..).bind fun _ => (a _).bind fun _ => (padded F ..).bind (m := 0) fun _ => .ret _).mono (by simp only [span]; omega)
  | old κ x =>
    have all (k) (u : ∀ F : Hand G, Upto c (answering i κ (fun z => prim (.side z)) (fun y => prim (.ask y)) secretly (fun j => F.under i j (κ j) κ.new) x) k)
        (l : (peers i x).length * (2 * n) + k ≤ span i (.old κ x) * n + draws (.old κ x) * m) :
        Upto c (F.wish W i (.old κ x)) (span i (.old κ x) * n + draws (.old κ x) * m) :=
      ((forms _ F).bind fun F => (u F).map _).mono (by rwa [List.length_map])
    cases x with
    | ora z => exact all 0 (fun _ => d (.side z) rfl) (by simp [peers])
    | hash => exact all n (fun _ => a _) (by simp [peers, span])
    | pub => exact all n (fun _ => (a _).map _) (by simp [peers, span])
    | nonce => exact all m (fun _ => .ask _ id (nonce ..)) (by simp [peers, draws])
    | seeds => exact all 0 (fun _ => d (.seeds ..) rfl) (by simp [peers])
    | runKey j rid => exact all n (fun F => under F j _ _ (.run rid (pairOf i j))) (by simp only [peers, span, List.length_singleton]; omega)
    | tag j th e => exact all n (fun F => under F j _ _ (.echo i j th e)) (by simp only [peers, span, List.length_singleton]; omega)
    | check j th e => exact all n (fun F => (under F j _ _ (.echo j i th e)).map _) (by simp only [peers, span, List.length_singleton]; omega)
    | expects v j => exact all n (fun F => (under F j _ _ (.mark .view j i v)).map _) (by simp only [peers, span, List.length_singleton]; omega)
    | due v S => exact all _ (fun F => (Upto.mapM (fun j => under F j _ _ (.mark .view j i v)) _).map _) (by simp only [peers, span]; nlinarith [Nat.zero_le ((others S i).length * n)])
    | close l v S last y =>
      refine all ((others S i).length * n + ((others S i).length * n + ((others S i).length * n + n))) (fun F => (Upto.mapM (fun j => under F j _ _ (.mark l i j v)) _).bind
        fun _ => (Upto.mapM (fun j => under F j _ _ (.mark l j i v)) _).bind fun due => ?_) (by simp only [peers, span]; nlinarith)
      cases last
      · exact ((a _).bind (m := 0) fun _ => .ret _).mono (by omega)
      · exact ((Upto.mapM (fun y : Party G × Mark => a (.markHash v (number κ.new y.1) (number κ.new i) y.2)) _).mono (Nat.mul_le_mul_right _ (by rw [List.length_zip]; exact min_le_left ..))).bind
          fun _ => (a _).bind (m := 0) fun _ => .ret _
def wide : Svc G → Bool := fun | .wish _ (.old _ (.close _ _ S ..)) | .wish _ (.old _ (.due _ S _)) => 256 < S.card | _ => false
def wishing : Svc G → Bool := fun | .wish _ (.old _ (.ora _)) => false | .wish .. => true | _ => false
def drawing : Svc G → Bool := fun | .wish _ (.old _ (.nonce _)) | .wish _ (.old _ (.seeds ..)) | .wish _ (.wide ..) => true | _ => false
variable (W : Gear G)
theorem thin_upto {c : Prim G → Bool} {n : ℕ} (x : Svc G) (F) (o : ¬ x.marked) (a : ∀ z, c (.side z) = false) (b : ∀ i, c (.fall i) = false)
    (h : ∀ i y, x = .wish i y → Upto c (F.wish W i y) n) : Upto c (thinning W x F) n := by
  cases x with
  | ora | ask | more => exact absurd rfl o
  | pk => exact .ret _
  | side => exact .ask _ _ (by simp [a])
  | fall i => rw [thinning]; split_ifs; exacts [.ret _, .ask _ _ (by simp [b])]
  | wish i x => rw [thinning]; split_ifs; exacts [.ret _, h i x rfl]
theorem thin_cost (x : Svc G) (F) (o : ¬ x.marked) (nb : ¬ wide x) : Upto Prim.marked (thinning W x F) (1281 * (wishing x).toNat) := by
  refine thin_upto W x F o (fun _ => rfl) (fun _ => rfl) ?_
  rintro i x rfl
  refine (upto_wish W (n := 1) (m := 0) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ => le_rfl) (fun x u => by cases x <;> first | rfl | cases u) F i x).mono ?_
  have (S : Finset (Party G)) (h : ¬ 256 < S.card) : (others S i).length ≤ 256 := by
    rw [others, Finset.length_sort]; exact Finset.card_erase_le.trans (not_lt.1 h)
  rcases x with ⟨κ, x⟩ | _ | _ | _ | _ | _
  any_goals simp [span, wishing]
  cases x with
  | close _ _ S | due _ S => have := this S (by simpa [wide] using nb); simp only [peers, Bool.toNat_true]; omega
  | _ => simp [peers]
theorem thin_draws (x : Svc G) (F) (o : ¬ x.marked) : Upto Prim.draws (thinning W x F) (drawing x).toNat := by
  refine thin_upto W x F o (fun _ => rfl) (fun _ => rfl) ?_
  rintro i x rfl
  refine (upto_wish W (n := 0) (m := 1) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ => le_rfl) (fun x u => by cases x <;> first | rfl | cases u) F i x).mono ?_
  rcases x with ⟨κ, x⟩ | _ | _ | _ | _ | _
  · cases x <;> simp [draws, drawing]
  all_goals simp [draws]
theorem thin_profile (o : Prim G → Bool) (h : ∀ x : Prim G, x.marked → o x) : (thin W).Profile Svc.marked o id := fun x s u => by
  cases x with
  | ora z => exact ⟨.ask (.inl (.ora z)) .ret, rfl, fun k => And.intro (h (.ora z) rfl) ⟨le_rfl, fun _ => trivial⟩⟩
  | ask x => exact ⟨.ask (.inl (.ask x)) .ret, rfl, fun k => And.intro (h (.ask x) rfl) ⟨le_rfl, fun _ => trivial⟩⟩
  | more x => exact ⟨.ask (.inl (.more x)) .ret, rfl, fun k => And.intro (h (.more x) rfl) ⟨le_rfl, fun _ => trivial⟩⟩
  | _ => cases u
variable {B : Caller (Svc.Ans (G := G))} {v : Gains} {M : ℕ}
theorem thin_gains (hv : v.Bounds Svc.marked B) (t : Tame B M) :
    (v.under id (0 + 1281 * ((6 * G.n + 2 ^ 10) * M) + 0 * 0)).Bounds Prim.marked ((thin W).run B) :=
  (tools.passes _ _ _ _ _ _ _ _ (thin W) _ _ id (thin_profile W _ fun _ => id)).1 ⟨{ seeds := 0 }⟩ B v _
    (own_of_cost (thin W) Svc.marked _ (fun x => 1281 * (wishing x).toNat) wide (fun _ => ⟨fun _ _ => trivial⟩) (fun x s o nb => upto_alone (thin_cost W x s o nb))
      (fun _ _ => .ret _) B _ (fun _ => weighs_of (c₁ := fun _ => false) (c₂ := wishing) (c₃ := fun _ => false) (bad := fun _ => false) (fun x _ => by simp)
        _ _ _ _ (calls_none _) t.wishes (calls_none _) (calls_none _)) fun _ => t.narrow) hv
theorem thin_few (t : Tame B M) : Law.Calls Prim.draws ((thin W).run B ()) (2 * M) := by
  have e : (fun x : Prim G => !!Prim.draws x) = Prim.draws := funext fun _ => Bool.not_not _
  have := (tools.passes _ _ _ _ _ _ _ _ (thin W) _ (!Prim.draws ·) id (thin_profile W _ fun x u => by cases x <;> first | rfl | cases u)).2.1 B (2 * M + 0 * 0 + 0 * 0)
    (own_of_cost (thin W) Svc.marked _ (fun x => (drawing x).toNat) (fun _ => false) (fun _ => ⟨fun _ _ => trivial⟩)
      (fun x s o _ => by rw [e]; exact upto_alone (thin_draws W x s o)) (fun _ _ => .ret _) B _
      (fun _ => weighs_of (c₁ := drawing) (bad := fun _ => false) (fun x _ => by simp) _ _ _ _ t.draws (calls_none _) (calls_none _) (calls_none _))
      fun _ => calls_none _) ()
  rw [e] at this; exact this
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Ringing
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves
open Common Ringing
open MoulinMajority.Sealed (near_then near_widen)
set_option exponentiation.threshold 600
theorem toRing : ToRing := fun G W P r B v M mono hv t o d p _ => by
  obtain ⟨n, hn, g⟩ : ∃ n ≤ inside G M, (v.under id n).Bounds Prim.marked ((thin W).run B) :=
    ⟨_, by simp only [inside]; nlinarith [Nat.zero_le (G.n * M), Nat.zero_le G.n], thin_gains W hv t⟩
  have s₁ : G.n * G.n + G.n ≤ secrets G M := by simp only [secrets]; nlinarith [Nat.zero_le (G.n * M), Nat.zero_le (G.n ^ 2 * M), Nat.zero_le G.n]
  have s₂ : 2 * M ≤ secrets G M := by simp only [secrets]; nlinarith [Nat.zero_le (G.n * M), Nat.zero_le (G.n ^ 2 * M), Nat.zero_le G.n, Nat.zero_le (G.n ^ 2)]
  generalize secrets G M = s at s₁ s₂ ⊢
  have few := Law.calls_mono (thin_few W t) s₂
  have a := keysHidden _ _ s g few s₁
  have b := drawsHidden _ _ s g few s₁
  have c := secretsHidden _ _ s g few s₁
  simp only [Gains.under, id, one_mul, zero_add] at a b c
  obtain ⟨m₁, m₂, p₁, p₂⟩ := mono.hide n (inside G M) (s / 2 ^ 512) (s / 2 ^ 512) hn (by positivity) le_rfl
  have e0 : 0 ≤ v.hideE 1 n (s / 2 ^ 512) + (s : ℝ) ^ 2 / 2 ^ 513 := by positivity
  have e := near_then (near_then a b e0 p₁ (add_nonneg ENNReal.toReal_nonneg e0)) c (add_nonneg e0 e0) p₁ (add_nonneg ENNReal.toReal_nonneg e0)
  refine near_widen e (keyed_le W B o d) ?_ (by linarith)
  have := last_le (W := W) B p
  rw [mul_div_assoc 3]
  linarith
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves
