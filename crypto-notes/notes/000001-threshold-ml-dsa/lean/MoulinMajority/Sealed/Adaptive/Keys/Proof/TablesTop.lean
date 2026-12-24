import MoulinMajority.Sealed.Adaptive.Keys.Proof.TablesKeeps
/-! # From the KEM with hidden secrets to private tables: the gains through the layer, and the sum of the steps -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Keys.Veiled
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Upto)
open MoulinMajority.Sealed (own_of_cost weighs_of calls_fewer near_then near_widen)
open MoulinMajority.Adaptive.Sealed.Thin (ask_both)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α β : Type} {W : Gear G} {m M : ℕ} {s : Chest G} {a : Aux G m}
set_option exponentiation.threshold 600

/-! ## One call for a call -/
def boxAsk : Call' G m → Bool := (· matches .ask ..)
theorem box_profile : (toBox W m).Profile Svc.marked boxAsk (max · 1) := by
  rintro x ⟨s, a⟩ u
  have side (z) {β : Type} (f : Below G z → β) (k) : Weigh boxAsk k (.ask (.inr z) fun y => .ret (f y) : Prog _ (Up G m) β) (max k 1) :=
    ⟨le_max_right .., fun _ => trivial⟩
  have one (p : Atoms G x.Ans) (e : code W x s = (·, s) <$> p) (f : (boxWay G W m).pre x s a = pure a)
      (w : ∀ k, Weigh boxAsk k (p.via ((boxWay G W m).run s a)) (max k 1)) :
      ∃ f, (toBox W m).host x (s, a) = (·, (s, a)) <$> f ∧ ∀ k, Weigh boxAsk k f (max k 1) :=
    ⟨_, by show Way.host W _ x (s, a) = _; rw [Way.host, f, pure_bind, e, Hop.via_map, Functor.map_map]; rfl, w⟩
  cases x with
  | ora z => exact one (atom (.ora z)) rfl rfl (side _ id)
  | ask y =>
    refine one (pub s.vault y) rfl rfl (ask_both s.vault (rd := spared cell extra) (rest := fun | .keyed y u => atom (.keyed y u) | x => cell (.base x))
      (rd' := spared cell extra) (rest' := pub s.vault) (fun _ p _ => ∀ k, Weigh boxAsk k (p.via ((boxWay G W m).run s a)) (max k 1)) y (fun c u => ?_) ?_)
    · cases u <;> exact side _ id
    · cases y with
      | keyed => exact fun k => ⟨rfl, le_max_left .., fun _ => trivial⟩
      | _ => exact side _ id
  | more y =>
    refine one (more s.vault y) rfl rfl ?_
    cases y with
    | half k y =>
      show ∀ n, Weigh boxAsk n (seen _ a (s.ring.point true k y) >>= pure) _
      rw [bind_pure, seen]; generalize s.ring.point true k y = p; cases a.fixed.lookup p
      · obtain ⟨_ | _, _⟩ := p <;> exact side _ id
      · exact fun _ => trivial
    | coins y t i j =>
      rw [more]; cases s.vault.draws.find? _
      · exact side _ id
      · dsimp only [Option.elim]; split <;> exact side _ id
    | _ => exact side _ id
  | _ => cases u

/-! ## The calls under keys that honest code makes -/
def keying : Atom G → Bool := (· matches .keyed ..)
def wide : Svc G → Bool := fun | .wish _ (.old _ (.close _ _ S ..)) | .wish _ (.old _ (.due _ S _)) => 256 < S.card | _ => false
def cost : Svc G → ℕ | .wish _ (.old _ (.ora _)) => 0 | .wish _ (.old _ (.close ..)) => 512 | .wish _ (.old _ (.due ..)) => 256 | .wish .. => 1 | _ => 0
theorem upto_atom (y : Atom G) : Upto keying (atom y) 1 := .ask _ id (Bool.toNat_le _)
theorem upto_pub (k : Vault G) (y : Point G) : Upto keying (pub k y) 1 :=
  ask_both k (rd := spared cell extra) (rest := fun | .keyed y u => atom (.keyed y u) | x => cell (.base x)) (rd' := spared cell extra) (rest' := pub k)
    (fun _ p _ => Upto keying p 1) y (fun c u => by cases u <;> exact .ask _ id (Bool.toNat_le _)) (by cases y <;> exact .ask _ id (Bool.toNat_le _))
theorem upto_key (i j o) (u : Keyed G) : Upto keying (key W s i j o u) 1 := by
  rw [key]; cases s.found W i j o with
  | none => cases u <;> exact .ask _ id (Bool.toNat_le _)
  | some z =>
    dsimp only [Option.elim]; split
    exacts [upto_atom _, Upto.then (.ask _ id le_rfl) fun y => upto_pub _ (.keyed y u)]
theorem code_cost (x : Svc G) (o : ¬ x.marked) (nb : ¬ wide x) : Upto keying (code W x s) (cost x) := by
  cases x with
  | ora | ask | more => exact absurd rfl o
  | side => exact .ask _ _ le_rfl
  | pk => exact .ret _
  | fall j =>
    rw [code]; split
    · exact .ret _
    · exact .map _ (Upto.then (Upto.mapM (n := 0) (fun _ => by exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩) _) fun _ => .ret _)
  | wish i y =>
    rw [code]; split
    · exact .ret _
    have few {S : Finset (Party G)} (h : S.card ≤ 256) (κ : Ring G) (f : Party G → Label × Party G × Party G × Dig) :
        Upto keying ((others S i).mapM fun j => key W s i j (κ j) (.mark (f j).1 (f j).2.1 (f j).2.2.1 (f j).2.2.2)) 256 :=
      (Upto.mapM (fun j => upto_key (W := W) (s := s) i j (κ j) (.mark (f j).1 (f j).2.1 (f j).2.2.1 (f j).2.2.2)) (others S i)).mono
        ((mul_one _).trans_le ((Finset.length_sort _).trans_le (Finset.card_erase_le.trans h)))
    cases y with
    | cts => exact .ask _ _ (Nat.zero_le _)
    | send u t j =>
      rw [wishing, Chest.send]; cases s.sends.lookup (i, u, t, j)
      exacts [.ask _ _ (Nat.zero_le _), .ret _]
    | flow j h rid out => exact (upto_key i j h (.run ..)).bind (m := 0) fun _ => .ask _ _ le_rfl
    | wide => exact ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩
    | old κ y =>
      refine .map _ ?_
      cases y with
      | ora => exact .ask _ id le_rfl
      | nonce | seeds => exact upto_atom _
      | hash x => exact upto_pub _ (.hash x)
      | pub => exact upto_pub ..
      | runKey j rid => exact upto_key i j _ (.run ..)
      | tag j => exact upto_key i j _ (.echo ..)
      | check j => exact .map _ (upto_key i j _ (.echo ..))
      | expects v j => exact .map _ (upto_key i j _ (.mark ..))
      | due v S => exact .map _ (few (by simpa [wide] using nb) κ fun j => (.view, j, i, v))
      | close l v S last b =>
        have h : S.card ≤ 256 := by simpa [wide] using nb
        refine (few h κ fun j => (l, i, j, v)).bind (m := 256) fun _ => (few h κ fun j => (l, j, i, v)).bind (m := 0) fun _ => ?_
        cases last
        · exact .ask _ _ le_rfl
        · exact Upto.then (Upto.mapM (n := 0) (fun y : Party G × Mark => Upto.ask (Atom.cell (.base (.markHash v y.1 i y.2))) id le_rfl) _) fun _ => .ask _ _ le_rfl
theorem upto_raw (p) : Upto (onBelow boxAsk) (raw (V := Up G m) (fun z => .ask (.inr z) .ret) p) 0 := by
  obtain ⟨_ | _, _⟩ := p <;> exact .ask _ id le_rfl
theorem upto_seen (p) : Upto (onBelow boxAsk) (seen (V := Up G m) (fun z => .ask (.inr z) .ret) a p) 0 := by
  rw [seen]; cases a.fixed.lookup p
  exacts [upto_raw p, .ret _]
theorem upto_run (y : Atom G) : Upto (onBelow boxAsk) ((boxWay G W m).run s a y) (keying y).toNat := by
  cases y with
  | ora | cell | extra | keyed => exact .ask _ id le_rfl
  | half => exact upto_seen _
  | value => exact Upto.then (upto_seen _) fun _ => Upto.then (upto_seen _) fun _ => .ret _
  | use z u =>
    show Upto _ (Option.elim _ _ _) _
    cases slot a.nums (sign z)
    · exact .ret _
    · dsimp only [Option.elim]; split
      exacts [.ask _ id le_rfl, .ret _]
theorem upto_foldl {Q A : Type} {R : Q → Type} {c : Q → Bool} {f : β → A → Prog Q R β} (h : ∀ b x, Upto c (f b x) 0) (l : List A) (b) : Upto c (l.foldlM f b) 0 := by
  induction l generalizing b with
  | nil => exact .ret _
  | cons x l ih => rw [List.foldlM_cons]; exact (h b x).then ih
theorem upto_pre (x : Svc G) : Upto (onBelow boxAsk) ((boxWay G W m).pre x s a) 0 := by
  cases x with
  | fall j =>
    show Upto _ (ite _ _ _) _
    split
    · exact .ret _
    refine upto_foldl (fun b z => ?_) _ _
    cases slot b.nums (sign z)
    · exact .ret _
    · exact ⟨le_rfl, fun _ => (Upto.then (upto_raw _) fun _ => Upto.then (upto_raw _) fun _ => .ret _).1⟩
  | _ => exact .ret _
variable {B : Caller (Svc.Ans (G := G))} {v : Gains}
theorem box_gains (hv : v.Bounds Svc.marked B) (t : Tame B M) :
    (v.under (max · 1) ((6 * G.n + 2 ^ 10) * M + 511 * M + 255 * M)).Bounds boxAsk ((toBox W m).run B) :=
  (tools.passes _ _ _ _ _ _ _ _ (toBox W m) _ _ _ box_profile).1 ⟨({ vault := { keys := (0, 0) }, ring := { seeds := 0 } }, {})⟩ B v _
    (own_of_cost (toBox W m) Svc.marked _ cost wide (fun _ => ⟨fun _ _ _ _ => trivial⟩)
      (fun x _ o nb => (upto_pre x).then fun _ => .map _ ((code_cost x o nb).via upto_run)) (fun _ _ => .ret _) B _
      (fun _ => weighs_of (bad := wide) (fun x _ => by
        rcases x with _ | _ | _ | _ | _ | _ | ⟨_, ⟨_, x⟩ | _ | _ | _ | _⟩
        rotate_left 6
        · cases x <;> simp [cost]
        all_goals simp [cost]) _ _ _ _ t.wishes t.closes t.dues t.narrow) fun _ => t.narrow) hv

/-! ## The sum -/
theorem card_slot : Fintype.card (Slot G (2 * M)) ≤ G.n * G.n * M := by
  have := Fintype.card_le_of_injective (fun x : {p : Party G × Party G // p.1 < p.2} × Bool => if x.2 then x.1.1 else x.1.1.swap) (by
    rintro ⟨⟨⟨a, b⟩, u⟩, _ | _⟩ ⟨⟨⟨c, d⟩, w⟩, _ | _⟩ e <;> cases e
    exacts [rfl, (lt_asymm u w).elim, (lt_asymm u w).elim, rfl])
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at this ⊢
  rw [← mul_assoc]; exact Nat.mul_le_mul_right _ this
theorem real_le {x y ε : ℝ} {n : ℕ} (h : ENNReal.ofReal x ≤ ENNReal.ofReal y + n * .ofReal ε) (y0 : 0 ≤ y) (e0 : 0 ≤ ε) : x ≤ y + n * ε := by
  rwa [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_add y0 (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
theorem slots_room : Fintype.card (Slot G (2 * M)) ^ 2 + 2 * (2 * G.n * M) ≤ secrets G M ^ 2 := by
  have e : secrets G M = G.n * G.n * M + (2 ^ 9 * G.n * M + G.n ^ 2 + 2 ^ 9 * G.n + 2 ^ 11 * (M + 1)) := by unfold secrets; ring
  have := Nat.pow_le_pow_left (card_slot (G := G) (M := M)) 2
  have l : 2 * (2 * G.n * M) ≤ 2 ^ 9 * G.n * M + G.n ^ 2 + 2 ^ 9 * G.n + 2 ^ 11 * (M + 1) := by nlinarith [Nat.zero_le (G.n * M)]
  rw [e]
  exact (add_le_add this (l.trans (Nat.le_self_pow two_ne_zero _))).trans (pow_add_pow_le (Nat.zero_le _) (Nat.zero_le _) two_ne_zero)
theorem calls_room : (6 * G.n + 2 ^ 10) * M + 511 * M + 255 * M ≤ inside G M := by unfold inside; nlinarith [Nat.zero_le (G.n * M), Nat.zero_le G.n]
theorem sum_up {p q q' r x x' e e' h n s t N : ℝ} (k : Near q q' x (e + h ^ 2 / (2 * N))) (a : p ≤ q + n * (1 / N)) (b : q' ≤ r + t) (q0 : 0 ≤ q') (x0 : 0 ≤ x)
    (e0 : 0 ≤ e) (n0 : 0 ≤ n) (pos : 0 < N) (lx : x ≤ x') (le : e ≤ e') (room : h ^ 2 + 2 * n ≤ s ^ 2) : Near p r x' (e' + s ^ 2 / (2 * N) + t) := by
  have d := near_then (x := 0) (e := n * (1 / N)) (le_add_of_le_of_nonneg (Real.sqrt_le_sqrt a) le_rfl) k (by positivity) x0 (by positivity)
  have := div_le_div_of_nonneg_right room (show (0 : ℝ) ≤ 2 * N by linarith)
  rw [add_div, mul_div_mul_left _ _ two_ne_zero, ← mul_one_div n N] at this
  exact near_widen d le_rfl (by linarith) (by linarith)
theorem toTables_of (h₁ : Opened) (h₂ : Planted) (h₃ : Guessed) : ToTables := fun G W P r B v M mono hv t ow dr pa len => by
  have good (o n) (c : Law.Calls o (B ()) n) : Good o (B ()) (start P r (2 * M) n) := ⟨ow, dr, pa, t.pairs, c⟩
  have : ∀ x : Keyed G, Countable x.Ans := fun x => by cases x <;> infer_instance
  have k := tools.keyed Dig (Slot G (2 * M)) (Keyed G) Keyed.Ans may Keyed.law (secrets G M) ((toBox W (2 * M)).run B) _
    (fun x => (Finset.card_le_univ _).trans (Nat.pow_le_pow_iff_left two_ne_zero |>.1 ((Nat.le_add_right ..).trans slots_room)))
    (by convert box_gains (W := W) hv t using 2; rename_i x; cases x <;> rfl)
  have card : ((Fintype.card Dig : ℕ) : ℝ) = 2 ^ 512 := by simp only [Fintype.card_fun, Fintype.card_fin]; norm_num
  simp only [Gains.under, max_self, one_mul, zero_add, card] at k
  obtain ⟨m₁, m₂, p₁, p₂⟩ := mono.hide _ _ (secrets G M / 2 ^ 512) _ (calls_room (G := G) (M := M))
    (div_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two _)) le_rfl
  rw [show (2 : ℝ) ^ 513 = 2 * 2 ^ 512 from pow_succ' 2 512, ← mul_one_div (M * G.n : ℝ), ← Nat.cast_mul]
  obtain ⟨a, b⟩ := h₂ G W P r _ _ B (good flows _ t.flows)
  exact sum_up k ((real_le ((h₁ G W P r _ B len (good _ _ (calls_none _))).trans a) (chance_nonneg ..) (by positivity)).trans
      (add_le_add (Many.boxed_early ..) le_rfl))
    ((Many.boxed_late ..).trans (real_le (b.trans (h₃ G W P r _ _ B (good checks _ t.checks))) (chance_nonneg ..) (by positivity))) (chance_nonneg ..) p₁ p₂
    (Nat.cast_nonneg _) (by positivity) m₁ m₂ (by exact_mod_cast slots_room)
end MoulinMajority.Adaptive.Sealed.Keys.Veiled
