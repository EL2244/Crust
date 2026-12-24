import MoulinHelped.Sealed.Keys.Proof.TablesEcho
import MoulinHelped.Sealed.Proof.TablesTop
/-! # From keys and oracles to private tables -/
noncomputable section
namespace MoulinHelped.Sealed.Keys
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α β : Type}
attribute [local irreducible] pairOf
set_option exponentiation.threshold 600

theorem weighs_three {Q : Type} {R : Q → Type} {cost : Q → ℕ} {c₁ c₂ c₃ bad : Q → Bool} {w₁ w₂ w₃ : ℕ}
    (h : ∀ x, ¬ bad x → cost x ≤ w₁ * (c₁ x).toNat + w₂ * (c₂ x).toNat + w₃ * (c₃ x).toNat) (p : Prog Q R α) :
    ∀ a b c, Law.Calls c₁ p a → Law.Calls c₂ p b → Law.Calls c₃ p c → Law.Calls bad p 0 → Weighs cost p (w₁ * a + w₂ * b + w₃ * c) := by
  induction p with
  | ret a => intros; trivial
  | draw q k ih => exact fun a b c u₁ u₂ u₃ u y m => ih y a b c (u₁ y m) (u₂ y m) (u₃ y m) (u y m)
  | ask x k ih =>
    intro a b c u₁ u₂ u₃ u
    have nb : ¬ bad x := by simpa using u.1
    have := h x nb
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le u₁.1
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le u₂.1
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le u₃.1
    refine ⟨by rw [mul_add, mul_add, mul_add]; omega, fun r => (ih r a b c (by simpa using u₁.2 r) (by simpa using u₂.2 r) (by simpa using u₃.2 r)
      (by simpa using u.2 r)).mono (by rw [mul_add, mul_add, mul_add]; omega)⟩
theorem weighs_four {Q : Type} {R : Q → Type} {cost : Q → ℕ} {c₁ c₂ c₃ c₄ bad : Q → Bool} {w₁ w₂ w₃ w₄ : ℕ}
    (h : ∀ x, ¬ bad x → cost x ≤ w₁ * (c₁ x).toNat + w₂ * (c₂ x).toNat + w₃ * (c₃ x).toNat + w₄ * (c₄ x).toNat) (p : Prog Q R α) :
    ∀ a b c d, Law.Calls c₁ p a → Law.Calls c₂ p b → Law.Calls c₃ p c → Law.Calls c₄ p d → Law.Calls bad p 0 →
      Weighs cost p (w₁ * a + w₂ * b + w₃ * c + w₄ * d) := by
  induction p with
  | ret a => intros; trivial
  | draw q k ih => exact fun a b c d u₁ u₂ u₃ u₄ u y m => ih y a b c d (u₁ y m) (u₂ y m) (u₃ y m) (u₄ y m) (u y m)
  | ask x k ih =>
    intro a b c d u₁ u₂ u₃ u₄ u
    have nb : ¬ bad x := by simpa using u.1
    have := h x nb
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le u₁.1
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le u₂.1
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le u₃.1
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le u₄.1
    refine ⟨by rw [mul_add, mul_add, mul_add, mul_add]; omega, fun r => (ih r a b c d (by simpa using u₁.2 r) (by simpa using u₂.2 r) (by simpa using u₃.2 r)
      (by simpa using u₄.2 r) (by simpa using u.2 r)).mono (by rw [mul_add, mul_add, mul_add, mul_add]; omega)⟩
def Svc.broad : Svc G → Bool
  | .wish _ (.old _ (.deposit _ _ S)) | .wish _ (.old _ (.padded _ S ..)) | .wish _ (.old _ (.verdict _ S ..)) => 128 < S.card | _ => false
def Svc.padding : Svc G → Bool | .wish _ (.old _ (.deposit ..)) | .wish _ (.old _ (.padded ..)) | .wish _ (.old _ (.verdict ..)) => true | _ => false
def Svc.large : Svc G → Bool := fun
  | .wish i (.old _ (.close _ _ S ..)) | .wish i (.old _ (.due _ S _)) => i ∈ G.corrupt ∨ 256 < S.card | .wish i _ => i ∈ G.corrupt
  | .kem c _ => ∃ i ∈ c, i ∉ G.corrupt | _ => false
def Svc.wide (x : Svc G) : Bool := x.large || x.broad
/-- A use of a key costs a, and another call of an oracle costs b. -/
def Svc.cost (a b : ℕ) : Svc G → ℕ
  | .wish _ (.old _ (.ora _)) => 0 | .wish _ (.old _ (.close ..)) => 512 * a + 257 * b | .wish _ (.old _ (.due ..)) => 256 * a
  | .wish _ (.old _ (.deposit ..)) | .wish _ (.old _ (.padded ..)) | .wish _ (.old _ (.verdict ..)) => 128 * a | .wish .. => a + b | _ => 0
/-- The calls that c marks are calls of oracles, halves and values under keys. -/
structure Counts (c : Prim G → Bool) (a b : ℕ) : Prop where
  use : ∀ K i j h u, Upto c (using' K i j h u) a
  (ask : ∀ x, (c (.ask x)).toNat ≤ b) (more : ∀ x, (c (.more x)).toNat ≤ b)
  rest : (∀ z, c (.side z) = false) ∧ (∀ i s, c (.nonce i s) = false) ∧ (∀ i s th, c (.seeds i s th) = false) ∧ (∀ i s t j, c (.send i s t j) = false) ∧
    (∀ j m, c (.encaps j m) = false) ∧ ∀ j y, c (.reveal j y) = false
theorem others_le' {S : Finset (Party G)} (h : S.card ≤ 256) (i) : (others S i).length ≤ 256 := by
  rw [others, Finset.length_sort]; exact Finset.card_erase_le.trans h
theorem one_call {c : Prim G → Bool} (x : Prim G) {n} (h : (c x).toNat ≤ n) : Upto c (prim x) n := .ask x id h
theorem thin_cost {c : Prim G → Bool} {a b} (h : Counts c a b) (x : Svc G) (K) (o : ¬ x.marked) (nb : ¬ x.wide) : Upto c (thinning x K) (x.cost a b) := by
  obtain ⟨r₁, r₂, r₃, r₄, r₅, r₆⟩ := h.rest
  obtain ⟨nb, nc⟩ : ¬ x.large ∧ ¬ x.broad := by simpa [Svc.wide] using nb
  have pd (i) (κ : Ring G) (v) (S : Finset (Party G)) (w : S.card ≤ 128) : Upto c (padOf i S fun j => using' K.1 i j (κ j) (.pad v (pairOf i j))) (128 * a) :=
    .map _ ((Upto.mapM (fun j => .map _ (h.use K.1 i j (κ j) (.pad v (pairOf i j)))) _).mono (Nat.mul_le_mul_right _ (others_le w i)))
  have no (x : Prim G) (e : c x = false) {n} : Upto c (prim x) n := one_call x (by simp [e])
  cases x with
  | ora | ask | more => exact absurd rfl o
  | side z => exact .ask _ _ (by simp [r₁])
  | key | hedge => exact .ret _
  | kem k x =>
    cases x with
    | encaps j m => exact .ask _ _ (by simp [r₅])
    | secret j y => simp only [thinning]; split_ifs; exacts [.ask _ _ (by simp [r₆]), .ret _]
  | wish i x =>
    refine .map _ ?_
    rcases x with ⟨κ, x⟩ | _ | _ | ⟨j, y, rid, out⟩ | _
    rotate_left
    · exact one_call _ ((h.more _).trans le_add_self)
    · exact no _ (r₄ ..)
    · exact (h.use ..).bind fun _ => one_call _ (h.ask _)
    · exact Upto.then (no _ (r₃ ..)) fun _ => .map _ (one_call _ ((h.more _).trans le_add_self))
    cases x with
    | ora => exact no _ (r₁ _)
    | hash | pub => exact one_call _ ((h.ask _).trans le_add_self)
    | nonce => exact no _ (r₂ ..)
    | seeds => exact no _ (r₃ ..)
    | runKey | tag => exact (h.use ..).mono le_self_add
    | check | expects => exact .map _ ((h.use ..).mono le_self_add)
    | deposit _ v S => exact pd i κ v S (by simpa [Svc.broad] using nc)
    | padded v S | verdict v S => exact .map _ (pd i κ v S (by simpa [Svc.broad] using nc))
    | due v S y =>
      have := others_le' (S := S) (by simp [Svc.large] at nb; exact nb.2) i
      exact .map _ ((Upto.mapM (fun j => h.use K.1 i j (κ j) (.mark .view j i v)) _).mono (Nat.mul_le_mul_right _ this))
    | close l v S last m =>
      have := others_le' (S := S) (by simp [Svc.large] at nb; exact nb.2) i
      have u (f g : Party G → Party G) : Upto c ((others S i).mapM fun j => using' K.1 i j (κ j) (.mark l (f j) (g j) v)) (256 * a) :=
        (Upto.mapM (fun j => h.use K.1 i j (κ j) (.mark l (f j) (g j) v)) _).mono (Nat.mul_le_mul_right _ this)
      refine ((u (fun _ => i) id).bind fun give => (u id fun _ => i).bind (m := 256 * b + b) fun due => ?_).mono (by simp only [Svc.cost]; omega)
      cases last
      · exact .ask _ _ ((h.ask _).trans le_add_self)
      · exact Upto.bind ((Upto.mapM (n := b) (fun y : Party G × Mark => one_call (.ask (.markHash v y.1 i y.2)) (h.ask _)) _).mono
          (Nat.mul_le_mul_right _ (by rw [List.length_zip]; exact (min_le_left ..).trans this))) fun _ => .ask _ _ (h.ask _)
theorem use_three (c : Prim G → Bool) (K i j h u) : Upto c (using' K i j h u) 3 := by
  unfold using'; split_ifs
  · cases h
    · exact (one_call _ (Bool.toNat_le _)).mono (by omega)
    · exact (one_call _ (Bool.toNat_le _)).bind (m := 2) fun _ => (one_call _ (Bool.toNat_le _)).bind (m := 1) fun _ => one_call _ (Bool.toNat_le _)
  · exact (one_call _ (Bool.toNat_le _)).mono (by omega)
theorem use_eval (K : Keys G) (i j h u) : Upto Prim.evals (using' K i j h u) 1 := by
  unfold using'; split_ifs
  · cases h
    exacts [⟨Nat.zero_le _, fun _ => trivial⟩, ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩⟩]
  · exact ⟨le_rfl, fun _ => trivial⟩
theorem thin_profile (o : Prim G → Bool) (h : ∀ z, o (.ora z) = true) (h' : ∀ x, o (.ask x) = true) (h'' : ∀ x, o (.more x) = true) :
    (thin G).Profile Svc.marked o id := fun x s u => by
  cases x with
  | ora z => exact ⟨.ask (.inl (.ora z)) .ret, rfl, fun k => And.intro (h z) ⟨le_rfl, fun _ => trivial⟩⟩
  | ask x => exact ⟨.ask (.inl (.ask x)) .ret, rfl, fun k => And.intro (h' x) ⟨le_rfl, fun _ => trivial⟩⟩
  | more x => exact ⟨.ask (.inl (.more x)) .ret, rfl, fun k => And.intro (h'' x) ⟨le_rfl, fun _ => trivial⟩⟩
  | _ => cases u
variable {B : Caller (Svc.Ans (G := G))} {v : Gains} {M : ℕ}
theorem Tame.wide (t : Tame B M) : Law.Calls Svc.wide (B ()) 0 := calls_or (a := 0) (b := 0) t.narrow (calls_fewer (fun x u => by
  rcases x with _ | _ | _ | _ | _ | _ | _ | ⟨_, ⟨_, x⟩ | _ | _ | _ | _⟩
  rotate_left 7
  · cases x <;> simp_all [Svc.broad]
  all_goals cases u) t.sized)
theorem Tame.padding (t : Tame B M) : Law.Calls Svc.padding (B ()) (M + M) := calls_fewer (fun x u => by
  rcases x with _ | _ | _ | _ | _ | _ | _ | ⟨_, ⟨_, x⟩ | _ | _ | _ | _⟩
  rotate_left 7
  · cases x <;> simp_all [Svc.padding]
  all_goals cases u) (calls_or t.pads t.verdicts)
theorem thin_own {c : Prim G → Bool} (cost : Svc G → ℕ) (h : ∀ x K, ¬ x.marked → ¬ x.wide → Upto c (thinning x K) (cost x)) (t : Tame B M) {n}
    (w : Weighs cost (B ()) n) : (thin G).Own Svc.marked (onBelow c) B n :=
  own_of_cost (thin G) Svc.marked _ cost Svc.wide (fun _ => ⟨fun _ _ => trivial⟩) (fun x s o nb => upto_alone (h x s o nb)) (fun _ _ => .ret _) B _
    (fun _ => w) fun _ => t.wide
theorem weighs_cost (t : Tame B M) (a b : ℕ) :
    Weighs (Svc.cost a b) (B ()) ((a + b) * ((6 * G.n + 2 ^ 10) * M) + (511 * a + 256 * b) * M + (255 * a) * M + (127 * a) * (M + M)) :=
  weighs_four (bad := Svc.wide) (fun x _ => by
    rcases x with _ | _ | _ | _ | _ | _ | _ | ⟨_, ⟨_, x⟩ | _ | _ | _ | _⟩
    rotate_left 7
    · cases x <;> simp [Svc.cost, Svc.padding] <;> omega
    all_goals simp [Svc.cost, Svc.padding]) _ _ _ _ _ t.wishes t.closes t.dues t.padding t.wide
theorem thin_calls {c : Prim G → Bool} (h : ∀ z, c (.ora z) = false) (h' : ∀ x, c (.ask x) = false) (h'' : ∀ x, c (.more x) = false) {n}
    (u : (thin G).Own Svc.marked (onBelow c) B n) : Law.Calls c ((thin G).run B ()) n := by
  have e : (fun x : Prim G => !!c x) = c := funext fun _ => Bool.not_not _
  have := (tools.passes _ _ _ _ _ _ _ _ (thin G) _ (!c ·) id (thin_profile _ (by simp [h]) (by simp [h']) (by simp [h'']))).2.1 B n (by rw [e]; exact u) ()
  rw [e] at this; exact this
/-- Nonces, seeds and wide draws (d), ciphertexts sent (s), and the adversary's encapsulations (e). -/
def Svc.few (d s e : ℕ) : Svc G → ℕ
  | .wish _ (.old _ (.nonce _)) | .wish _ (.old _ (.seeds ..)) | .wish _ (.wide ..) => d | .wish _ (.send ..) => s | .kem .. => e | _ => 0
theorem thin_few {c : Prim G → Bool} {d s e : ℕ} (n : ∀ i u, (c (.nonce i u)).toNat ≤ d) (y : ∀ i u th, (c (.seeds i u th)).toNat ≤ d)
    (z : ∀ i u t j, (c (.send i u t j)).toNat ≤ s) (k : ∀ j m, (c (.encaps j m)).toNat ≤ e)
    (r : ∀ x : Prim G, x.draws = false → x.encs = false → c x = false) (x : Svc G) (K) : Upto c (thinning x K) (x.few d s e) := by
  have no (x : Prim G) (a : x.draws = false) (b : x.encs = false) {m} : Upto c (prim x) m := one_call x (by simp [r x a b])
  have use (i j h u) : Upto c (using' K.1 i j h u) 0 := by
    unfold using'; split_ifs
    · cases h
      · exact no _ rfl rfl
      · rename_i y
        exact (no (.half i j y) rfl rfl (m := 0)).bind (m := 0) fun _ => (no (.half j i y) rfl rfl (m := 0)).bind (m := 0) fun _ => no _ rfl rfl
    · exact no _ rfl rfl
  cases x with
  | ora | ask | more | side => exact .ask _ _ (by rw [r _ rfl rfl]; rfl)
  | key | hedge => exact .ret _
  | kem _ x =>
    cases x with
    | encaps j m => exact .ask _ _ (k ..)
    | secret j y => simp only [thinning]; split_ifs; exacts [.ask _ _ (by rw [r _ rfl rfl]; exact Nat.zero_le _), .ret _]
  | wish i x =>
    refine .map _ ?_
    rcases x with ⟨κ, x⟩ | _ | _ | _ | _
    rotate_left
    · exact no _ rfl rfl
    · exact one_call _ (z ..)
    · exact Upto.then (use ..) fun _ => no _ rfl rfl
    · exact (one_call _ (y ..)).bind (m := 0) fun _ => .map _ (no _ rfl rfl)
    cases x with
    | ora | hash | pub => exact no _ rfl rfl
    | nonce => exact one_call _ (n ..)
    | seeds => exact one_call _ (y ..)
    | runKey | tag => exact use ..
    | check | expects => exact .map _ (use ..)
    | due v => exact .map _ (Upto.mapM (fun j => use i j (κ j) (.mark .view j i v)) _)
    | deposit _ v => exact .map _ (Upto.mapM (n := 0) (fun j => .map _ (use i j (κ j) (.pad v (pairOf i j)))) _)
    | padded v | verdict v => exact .map _ (.map _ (Upto.mapM (n := 0) (fun j => .map _ (use i j (κ j) (.pad v (pairOf i j)))) _))
    | close l v S last m =>
      refine Upto.then (Upto.mapM (fun j => use i j (κ j) (.mark l i j v)) _) fun _ => Upto.then (Upto.mapM (fun j => use i j (κ j) (.mark l j i v)) _) fun _ => ?_
      cases last
      · exact .ask _ _ (by rw [r _ rfl rfl]; rfl)
      · exact Upto.then (Upto.mapM (n := 0) (fun y : Party G × Mark => no (.ask (.markHash v y.1 i y.2)) rfl rfl) _) fun _ =>
          .ask _ _ (by rw [r _ rfl rfl]; rfl)
theorem weighs_few (t : Tame B M) (d s e : ℕ) : Weighs (Svc.few d s e) (B ()) (d * (2 * M) + s * (256 * M) + e * M) :=
  weighs_three (bad := fun _ => false) (fun x _ => by
    rcases x with _ | _ | _ | _ | _ | _ | _ | ⟨_, ⟨_, x⟩ | _ | _ | _ | _⟩
    rotate_left 7
    · cases x <;> simp [Svc.few]
    all_goals simp [Svc.few]) _ _ _ _ t.draws t.sends t.kems (Sessions.calls_none _)
theorem telling_one (x : Prim G) (l) : ∃ y : Prim G, ∃ f : y.Ans → x.Ans × Learnt G, learning x l = .ask y (fun r => .ret (f r)) ∧ (y = x ∨ y.halves ∧ x.marked) ∧ (x.marked → ∀ r, (f r).2 = l) := by
  rcases x with _ | _ | _ | x | _ | _ | _ | _ | _ | _ | _
  rotate_left 3
  · cases x with
    | half k a b h => simp only [learning]; split_ifs; exacts [⟨_, _, rfl, .inr ⟨rfl, rfl⟩, fun _ _ => rfl⟩, ⟨_, _, rfl, .inl rfl, fun _ _ => rfl⟩]
    | _ => exact ⟨_, _, rfl, .inl rfl, fun _ _ => rfl⟩
  all_goals first | exact ⟨_, _, rfl, .inl rfl, fun _ _ => rfl⟩ | exact ⟨_, _, rfl, .inl rfl, nofun⟩
theorem tell_calls {c : Prim G → Bool} (h : ∀ x : Prim G, x.halves → c x = false) {B : Caller (Prim.Ans (G := G))} {n} (u : Law.Calls c (B ()) n) :
    Law.Calls c ((learner G).run B ()) n := by
  have {p : Prims G Bool} : ∀ n l, Law.Calls c p n → Law.Calls c (p.serve learning l >>= fun r => pure r.1) n := by
    induction p with
    | ret a => exact fun _ _ _ => trivial
    | draw q k ih => exact fun n l u b m => ih b n l (u b m)
    | ask x k ih =>
      intro n l u
      obtain ⟨y, f, e, s, -⟩ := telling_one x l
      show Law.Calls c ((learning x l >>= _) >>= _) n
      rw [e]
      have le : (c y).toNat ≤ (c x).toNat := by rcases s with rfl | s; exacts [le_rfl, by simp [h y s.1]]
      exact ⟨le.trans u.1, fun r => Law.calls_mono (ih _ _ _ (u.2 _)) (Nat.sub_le_sub_left le _)⟩
  rw [tell_run]; exact this n [] u
theorem tell_gains {B : Caller (Prim.Ans (G := G))} (hv : v.Bounds Prim.marked B) {n} (h : Law.Calls Prim.halves (B ()) n) :
    (v.under id (n + 0 * 0 + 0 * 0)).Bounds Prim.marked' ((learner G).run B) :=
  (tools.passes _ _ _ _ _ _ _ _ (learner G) _ Prim.marked' id fun x s u => by
    obtain ⟨y, f, e, w, k⟩ := telling_one x s
    refine ⟨.ask (.inl y) fun r => .ret (f r).1, ?_, fun _ => And.intro ?_ ⟨le_rfl, fun _ => trivial⟩⟩
    · show alone (learning x s) = _
      rw [e]; exact congrArg (Prog.ask _) (funext fun r => congrArg Prog.ret (Prod.ext rfl (k u r)))
    · rcases w with rfl | w
      · cases y <;> first | rfl | cases u
      · cases y <;> first | rfl | cases w.1).1 ⟨[]⟩ B v _
    (own_of_cost (learner G) Prim.marked _ (fun x => x.halves.toNat) (fun _ => false) (fun _ => .ret _) (fun x s o _ => upto_alone (by
      obtain ⟨y, f, e, w, -⟩ := telling_one x s
      rw [e]; rcases w with rfl | w
      · exact .ask _ _ (by cases y <;> first | exact le_rfl | exact absurd rfl o)
      · exact absurd w.2 o)) (fun _ _ => .ret _) B _
      (fun _ => weighs_of (c₁ := Prim.halves) (bad := fun _ => false) (fun x _ => by simp) _ _ _ _ h (Sessions.calls_none _) (Sessions.calls_none _) (Sessions.calls_none _))
      fun _ => Sessions.calls_none _) hv
theorem small_terms (M : ℕ) : ((M : ℕ) * (256 * M : ℕ) / 2 ^ 256 + (256 * M : ℕ) ^ 2 / 2 ^ 257 + ((256 * M : ℕ) + (M : ℕ)) ^ 2 / 2 ^ 512 : ℝ) ≤
    2 ^ 17 * M ^ 2 / 2 ^ 256 := by
  have z : (1 : ℝ) ≤ 2 ^ 256 := one_le_pow₀ one_le_two
  rw [show (2 : ℝ) ^ 257 = 2 * 2 ^ 256 from pow_succ' .., show (2 : ℝ) ^ 512 = 2 ^ 256 * 2 ^ 256 from pow_add 2 256 256]
  generalize (2 : ℝ) ^ 256 = P at *
  have q : ((256 * M + M : ℝ)) ^ 2 / (P * P) ≤ (256 * M + M) ^ 2 / P := div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by nlinarith)
  push_cast
  refine (add_le_add le_rfl q).trans ?_
  rw [← sub_nonneg]
  have : (2 ^ 17 * M ^ 2 / P - (M * (256 * M) / P + (256 * M) ^ 2 / (2 * P) + (256 * M + M) ^ 2 / P) : ℝ) = 31999 * M ^ 2 / P := by
    have : P ≠ 0 := by linarith
    field_simp; ring
  rw [this]; exact div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith)
theorem toTables_of (p₀ : Thinned) (p₁ : DrawsHidden) (p₂ : CoinsHidden) (p₃ : HalvesHidden) (p₄ : KeptSafe) (p₅ : KeysNamed) (p₆ : KeysHidden) :
    ToTables := fun G B v M mono hv t named => by
  let n := (3 + 1) * ((6 * G.n + 2 ^ 10) * M) + (511 * 3 + 256 * 1) * M + (255 * 3) * M + (127 * 3) * (M + M); let s := secrets G M
  have hn : n + n ≤ own G M := by simp only [n, own]; nlinarith [Nat.zero_le (G.n * M), Nat.zero_le G.n]
  have s₁ : 1 * (2 * M) + 1 * (256 * M) + 0 * M ≤ s := by
    simp only [s, secrets]; nlinarith [Nat.zero_le (G.n * M), Nat.zero_le (G.n ^ 2 * M), Nat.zero_le G.n, Nat.zero_le (G.n ^ 2)]
  have s₂ : (1 + 0) * ((6 * G.n + 2 ^ 10) * M) + (511 * 1 + 256 * 0) * M + (255 * 1) * M + (127 * 1) * (M + M) ≤ s := by
    simp only [s, secrets]; nlinarith [Nat.zero_le (G.n * M), Nat.zero_le (G.n ^ 2 * M), Nat.zero_le G.n, Nat.zero_le (G.n ^ 2)]
  have busy (c : Prim G → Bool) (r) : (thin G).Own Svc.marked (onBelow c) B n :=
    thin_own _ (thin_cost ⟨use_three c, fun _ => Bool.toNat_le _, fun _ => Bool.toNat_le _, r⟩) t (weighs_cost t 3 1)
  have g := (tools.passes _ _ _ _ _ _ _ _ (thin G) _ _ id (thin_profile Prim.marked (fun _ => rfl) (fun _ => rfl) fun _ => rfl)).1 ⟨((0, 0), [])⟩ B v _
    (busy _ ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩) hv
  have g' := tell_gains g (thin_calls (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (busy Prim.halves ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩))
  have few (c : Prim G → Bool) (d s e a b c' d') (r : ∀ x : Prim G, x.draws = false → x.encs = false → c x = false) :=
    thin_calls (fun _ => r _ rfl rfl) (fun _ => r _ rfl rfl) (fun _ => r _ rfl rfl) (thin_own _ (fun x K _ _ => thin_few (c := c) (d := d) (s := s) (e := e) a b c' d' r x K) t (weighs_few t d s e))
  have dr := Law.calls_mono (few Prim.draws 1 1 0 (fun _ _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl) (fun _ _ => le_rfl) fun x a _ => a) s₁
  have se := Law.calls_mono (few Prim.sends 0 1 0 (fun _ _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl) (fun _ _ => le_rfl)
    fun x a _ => by cases x <;> first | rfl | cases a) (show _ ≤ 256 * M by omega)
  have en := Law.calls_mono (few Prim.encs 0 0 1 (fun _ _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl) (fun _ _ => le_rfl) fun x _ a => a)
    (show _ ≤ M by omega)
  have ev := Law.calls_mono (thin_calls (c := Prim.evals) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (thin_own _ (thin_cost ⟨use_eval, fun _ => le_rfl, fun _ => le_rfl,
    fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩) t (weighs_cost t 1 0))) s₂
  have nb : Law.Calls Svc.bad (B ()) 0 := calls_fewer (fun x u => by
    rcases x with _ | _ | _ | _ | _ | _ | _ | ⟨i, x⟩
    rotate_right 2
    · exact u
    · have : i ∈ G.corrupt := by simpa [Svc.bad] using u
      rcases x with ⟨_, x⟩ | _ | _ | _ | _
      · cases x <;> simp [this]
      all_goals simp [this]
    all_goals cases u) t.narrow
  have half {c : Prim G → Bool} (h : ∀ a b y, c (.half a b y) = false) (x : Prim G) (u : x.halves) : c x = false := by cases x <;> first | exact h .. | cases u
  have a₀ := p₁ G _ _ s g dr 0 (by omega); have a₁ := p₁ G _ _ s g dr 1 (by omega); have a₂ := p₁ G _ _ s g dr 2 (by omega)
  have a₃ := p₂ G _ _ _ se en; have a₄ := p₃ G _ _ g
  have a₅ := p₅ G _ _ _ (tell_calls (half fun _ _ _ => rfl) se) (tell_calls (half fun _ _ _ => rfl) en) (p₄ G B nb named)
  have a₆ := p₆ G _ _ s g' (tell_calls (half fun _ _ _ => rfl) ev)
  have a₇ := primed_le B (M * G.n) t.checks nb
  simp only [Gains.under, id, one_mul, zero_add, mul_zero, add_zero] at a₀ a₁ a₂ a₄ a₆
  have frac {x : ℝ} (h : 0 ≤ x) (k : ℕ) : 0 ≤ x / 2 ^ k := div_nonneg h (pow_nonneg zero_le_two k)
  obtain ⟨m₁, m₂, x₁, e₁⟩ := mono.hide n (own G M) (s / 2 ^ 512) (s / 2 ^ 512) (by omega) (frac (Nat.cast_nonneg _) _) le_rfl
  obtain ⟨m₃, m₄, x₂, e₂⟩ := mono.hide n (own G M) (1 / 2 ^ 256) (1 / 2 ^ 256) (by omega) (frac zero_le_one _) le_rfl
  obtain ⟨m₅, m₆, x₃, e₃⟩ := mono.hide (n + n) (own G M) (s / 2 ^ 512) (s / 2 ^ 512) hn (frac (Nat.cast_nonneg _) _) le_rfl
  have e0 := add_nonneg e₁ (frac (sq_nonneg (s : ℝ)) 513)
  have e6 := add_nonneg e₃ (frac (sq_nonneg (s : ℝ)) 513)
  have plus {a b e : ℝ} (h : a ≤ b + e) : Near a b 0 e := (Real.sqrt_le_sqrt h).trans (add_zero _).ge
  have c₃ := add_nonneg (frac (mul_nonneg (Nat.cast_nonneg M) (Nat.cast_nonneg (256 * M))) 256) (frac (sq_nonneg ((256 * M : ℕ) : ℝ)) 257)
  have c₅ := frac (sq_nonneg (((256 * M : ℕ) : ℝ) + (M : ℕ))) 512
  have k₂ := add_nonneg e0 e0; have k₃ := add_nonneg k₂ e0; have k₄ := add_nonneg k₃ c₃; have k₅ := add_nonneg k₄ e₂; have k₆ := add_nonneg k₅ c₅
  have d := near_then (near_then (near_then (near_then (near_then (near_then a₀ a₁ e0 x₁ (add_nonneg (chance_nonneg ..) e0)) a₂ k₂ x₁
    (add_nonneg (chance_nonneg ..) e0)) (plus a₃) k₃ le_rfl (add_nonneg (chance_nonneg ..) c₃)) a₄ k₄ x₂
    (add_nonneg (chance_nonneg ..) e₂)) (plus a₅) k₅ le_rfl (add_nonneg (chance_nonneg ..) c₅)) a₆ k₆ x₃
    (add_nonneg (chance_nonneg ..) e6)
  have small := small_terms M
  simp only [n, s] at m₁ m₂ m₃ m₄ m₅ m₆ d
  refine near_widen d (p₀ G B nb named) ?_ (by linarith)
  rw [Nat.cast_mul] at a₇
  rw [mul_div_assoc 4]
  linarith
end MoulinHelped.Sealed.Keys
