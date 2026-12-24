import ShortLived.ReadsOn.Statement
import ShortLived.Proof.Sets
import Common.KeyOnly.ReadsOn.Proof
noncomputable section
namespace ShortLived.ReadsOn
open Common Common.Hop Classical _root_.ReadsOn

section
variable {Q Z α β σ : Type} {R : Q → Type} {V : Z → Type} {c : Z → Bool}
/-- A host pays for its answer to x from k calls if o marks x and from a budget on its states. The adversary's results meet P. -/
theorem calls_budget {o : Q → Bool} {h : (x : Q) → σ → Prog Z V (R x × σ)} {Inv : σ → Prop} {left : σ → ℕ} {k : ℕ}
    (hh : ∀ x s, Inv s → ∃ n ≤ k * (o x).toNat + left s, Law.Spends c (h x s) n fun y _ => Inv y.2 ∧ n + left y.2 ≤ k * (o x).toNat + left s)
    {A : Prog Q R α} {P : α → Prop} {q : ℕ} (hq : Law.Calls o A q) (hP : Leaves P A) {s} (hs : Inv s) {t : ℕ} {f : α × σ → Prog Z V β}
    (hf : ∀ y, P y.1 → Inv y.2 → Law.Calls c (f y) t) : Law.Calls c (A.serve h s >>= f) (k * q + left s + t) := by
  induction A generalizing q s with
  | ret a => exact Law.calls_mono (hf (a, s) hP hs) (Nat.le_add_left ..)
  | draw p g ih => exact fun b hb => ih b (hq b hb) (hP b) hs
  | ask x g ih =>
    obtain ⟨n, hn, u⟩ := hh x s hs
    have e : k * q = k * (o x).toNat + k * (q - (o x).toNat) := by rw [← Nat.mul_add, Nat.add_sub_cancel' hq.1]
    refine Law.calls_bind.2 (spends_then (P' := fun a m => Law.Calls c (f a) m)
      (spends_more (spends_room u (k * q + left s + t - n)) (by omega)) fun y r hy => ?_)
    exact Law.calls_bind.1 (Law.calls_mono (ih y.1 (hq.2 _) (hP _) hy.1.1) (by have := hy.1.2; have := hy.2; omega))
/-- The same for a game's own calls. A step is paid from w calls if o' marks it and from the budget, which starts at b or less. -/
theorem counts_budget {I : Type} {ν : (z : Z) → PMF (V z)} (H : HashAt ν) {f : Prog Z V (I × σ)} {h : (x : Q) → σ → Prog Z V (R x × σ)}
    {l : α → σ → Prog Z V Bool} {o o' : Q → Bool} {left : σ → ℕ} {w N t k b n : ℕ} {A : I → Prog Q R α} {P : α → Prop}
    (one : ∀ x, o x → ∃ (z : Z) (u : V z → R x), ∀ s, h x s = .ask z fun r => .ret (u r, s))
    (first : Law.Spends H.isH f k fun y _ => left y.2 ≤ b)
    (step : ∀ x s, ¬ o x → ∃ j ≤ w * (o' x).toNat + left s, Law.Spends H.isH (h x s) j fun y _ => j + left y.2 ≤ w * (o' x).toNat + left s)
    (last : ∀ a s, P a → Law.Calls H.isH (l a s) t) (hN : ∀ i, Law.Calls o' (A i) N) (hP : ∀ i, Leaves P (A i))
    (e : k + (w * N + b + t) ≤ n) :
    (Game.on ν f h l).Profile o (fun _ => false) (fun _ => 1) ∧ (Game.on ν f h l).Own o (onSide H.isH) A n := by
  have mine (p : Prog Q R α) (N m s) (hN : Law.Calls o' p N) (hP : Leaves P p) (e : w * N + left s + t ≤ m) :
      (Game.on ν f h l).Mine o (onSide H.isH) p s m := by
    induction p generalizing N m s with
    | ret a => exact calls_lowered (Law.calls_mono (last a s hP) (by omega))
    | draw p g ih => exact fun b hb => ih b N m s (hN b hb) (hP b) e
    | ask x g ih =>
      have d : w * N = w * (o' x).toNat + w * (N - (o' x).toNat) := by rw [← Nat.mul_add, Nat.add_sub_cancel' hN.1]
      show if o x then _ else _
      split_ifs with hx
      · exact fun r => ih r _ m s (hN.2 r) (hP r) (by omega)
      · obtain ⟨j, hj, u⟩ := step x s hx
        exact spends_lowered (spends_weaken (spends_more (spends_room u (m - j)) (by omega)) fun y r hy =>
          ih y.1 _ r y.2 (hN.2 _) (hP _) (by have := hy.1; have := hy.2; omega))
  refine ⟨fun x s e => ?_, fun _ => spends_lowered (spends_weaken
    (spends_more (spends_room first (w * N + b + t)) e) fun y r hy => mine _ N r y.2 (hN _) (hP _) (by have := hy.1; have := hy.2; omega))⟩
  obtain ⟨z, u, e⟩ := one x e
  exact ⟨.ask (.inr z) fun r => .ret (u r), congrArg lower (e s), fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
theorem within_budget {I : Type} {ν : (z : Z) → PMF (V z)} (H : HashAt ν) {f : Prog Z V (I × σ)} {h : (x : Q) → σ → Prog Z V (R x × σ)}
    {l : α → σ → Prog Z V Bool} {o o' : Q → Bool} {left : σ → ℕ} {w N t k b n : ℕ} {v : Gains} {A : I → Prog Q R α} {P : α → Prop}
    (one : ∀ x, o x → ∃ (z : Z) (u : V z → R x), ∀ s, h x s = .ask z fun r => .ret (u r, s))
    (first : Law.Spends H.isH f k fun y _ => left y.2 ≤ b)
    (step : ∀ x s, ¬ o x → ∃ j ≤ w * (o' x).toNat + left s, Law.Spends H.isH (h x s) j fun y _ => j + left y.2 ≤ w * (o' x).toNat + left s)
    (last : ∀ a s, P a → Law.Calls H.isH (l a s) t) (hv : v.Bounds o A) (hN : ∀ i, Law.Calls o' (A i) N) (hP : ∀ i, Leaves P (A i))
    (e : k + (w * N + b + t) ≤ n) :
    WithinGames (Game.on ν f h l) H o A ((Game.on ν f h l).chance A + max 0 (v.search 1 n (1 / 2 ^ 425))) :=
  have c := counts_budget H one first step last hN hP e; within_gains H c.1 hv c.2 le_rfl
/-- With no budget. -/
theorem counts_moves {I : Type} {ν : (z : Z) → PMF (V z)} (H : HashAt ν) {f : Prog Z V (I × σ)} {h : (x : Q) → σ → Prog Z V (R x × σ)}
    {l : α → σ → Prog Z V Bool} {o : Q → Bool} {w N t k n : ℕ} {A : I → Prog Q R α} {P : α → Prop}
    (one : ∀ x, o x → ∃ (z : Z) (u : V z → R x), ∀ s, h x s = .ask z fun r => .ret (u r, s))
    (first : Law.Calls H.isH f k) (step : ∀ x s, ¬ o x → Law.Calls H.isH (h x s) w)
    (last : ∀ a s, P a → Law.Calls H.isH (l a s) t) (hN : Sends o A N) (hP : ∀ i, Leaves P (A i)) (e : k + (w * N + t) ≤ n) :
    (Game.on ν f h l).Profile o (fun _ => false) (fun _ => 1) ∧ (Game.on ν f h l).Own o (onSide H.isH) A n :=
  counts_budget H (left := fun _ => 0) (b := 0) one (spends_weaken (spends_of first (leaves_true _)) fun _ _ _ => le_rfl)
    (fun x s hx => ⟨w, by simp [hx], spends_weaken (spends_of (step x s hx) (leaves_true _)) fun _ _ _ => by simp [hx]⟩) last hN hP e
end

theorem calls_step (S : Signer) (a) (x : Move S.X S.Off) (st) : ∃ n ≤ 1 * x.isHash.toNat + 4 * Sets.free S st,
    Law.Spends (fun _ => true) (ShortLived.step S a x st) n fun y _ => True ∧ n + 4 * Sets.free S y.2 ≤ 1 * x.isHash.toNat + 4 * Sets.free S st := by
  cases x with
  | hash y => exact ⟨1, Nat.le_add_right .., le_rfl, fun _ => ⟨trivial, le_rfl⟩⟩
  | key r o =>
    obtain ⟨z, st', e, hs⟩ := Sets.step_key S a r o st
    exact ⟨0, Nat.zero_le _, e ▸ ⟨trivial, by simp [Sets.free_congr S hs]⟩⟩
  | answer j =>
    obtain ⟨z, e⟩ := Sets.step_answer S a j st
    exact ⟨0, Nat.zero_le _, e ▸ ⟨trivial, by simp⟩⟩
  | «open» j msg g o =>
    simp only [ShortLived.step]
    split
    · rename_i t ht hs
      split
      · rename_i hk
        have e := Sets.free_open S hk hs
        refine ⟨4, by have := e ⟨[], 0, 0, 0⟩; omega, fun y _ =>
          ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨trivial, ?_⟩⟩⟩⟩⟩⟩
        rw [← e, Nat.mul_add, Nat.add_comm]
        exact Nat.le_add_left ..
      · exact ⟨0, Nat.zero_le _, trivial, by simp⟩
    · exact ⟨0, Nat.zero_le _, trivial, by simp⟩
theorem step : Step := by
  intro S 𝒜 q m hq hm
  refine within_pr (fun a _ s _ => ?_) le_rfl
  have := calls_budget (c := fun _ => true) (o := Move.isHash) (h := ShortLived.step S a) (Inv := fun _ => True) (k := 1)
    (left := fun st => 4 * Sets.free S st) (fun x st _ => calls_step S a x st) (hq a).law (hm a) (s := ⟨s, none, 0, fun _ => none⟩) trivial (t := 7 * m + 2)
    (f := fun r => winsWith S call a r.1 r.2.t r.2.sessions) fun y hy _ => Law.calls_mono (Sets.calls_wins S a _ _ _) (by have : y.1.2.length ≤ m := hy; omega)
  exact Law.calls_mono this (by have := Sets.free_le S ⟨s, none, 0, fun _ => none⟩; omega)
theorem lead_of (h : AtRows) : Lead := fun w hw cap hc 𝒜 q m a b hq hm =>
  (step (w.signer cap) 𝒜 q m hq hm).mono (add_le_add (h w hw cap hc 𝒜 q m a b hq hm) le_rfl)
theorem quantum_of (h : AtRowsQuantum) : Quantum := by
  have u : ∀ (S : Signer) (𝒜 : Adversary S) (v : Gains) (m : ℕ), v.Bounds Move.isHash 𝒜 → (∀ a, Leaves (fun r => r.2.length ≤ m) (𝒜 a)) → _ ∧ _ :=
    fun S 𝒜 v m hv hm => by
    have e : (parts S).chance 𝒜 = chance S 𝒜 := by
      rw [parts, chance_on, chance, Pr, Ladder.law_eq_lazy, ← KeyOnly.ReadsOn.lazy_decide]
      congr 3
      simp only [Hop.play, game, _root_.map_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, bind_map_left, KeyOnly.ReadsOn.serve_const (ShortLived.step S)]
    refine ⟨e, (?_ : WithinGames (parts S) alone Move.isHash 𝒜 (chance S 𝒜 + max 0 (v.search 1 (4 * S.cap + 7 * m + 2) (1 / 2 ^ 425))))⟩
    refine e ▸ within_budget alone (o' := fun _ => false) (left := fun s => 4 * Sets.free S s.2) (w := 0) (N := 0) (k := 0) (b := 4 * S.cap) (t := 7 * m + 2)
      (fun x hx => ?_) (fun a _ s _ => Nat.mul_le_mul_left _ (Sets.free_le ..)) (fun x s hx => ?_)
      (fun o s ho => Law.calls_map.2 (Law.calls_mono (Sets.calls_wins S _ _ _ _) (by have : o.2.length ≤ m := ho; omega))) hv
      (fun _ => (Prog.Calls.none _ 0).law) hm (by omega)
    · cases x with
      | hash y => exact ⟨y, id, fun _ => rfl⟩
      | _ => cases hx
    · obtain ⟨j, hj, c⟩ := calls_step S s.1 x s.2
      simp only [hx, Bool.toNat_false] at hj c
      exact ⟨j, by omega, Law.spends_map.2 (spends_weaken c fun y _ hy => by have := hy.2; dsimp only; omega)⟩
  exact ⟨u, fun w hw cap hc 𝒜 q d k m a b c caps hm => (u (w.signer cap) 𝒜.shadow _ m ((meets _ _ _ _ _).2 𝒜 q d k caps) hm).2.mono
    (add_le_add (h w hw cap hc 𝒜 q d k m a b c caps hm) le_rfl)⟩
end ShortLived.ReadsOn
