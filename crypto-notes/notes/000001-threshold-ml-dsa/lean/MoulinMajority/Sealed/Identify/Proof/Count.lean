import MoulinMajority.Sealed.Identify.Proof.Plan
import MoulinMajority.Sealed.Proof.CountsStep
import MoulinMajority.Sealed.Proof.NodesDepth
/-! # The calls and steps of the coordinator -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Function Common Common.Threshold
open MoulinMajority.Sessions (answered)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {V α β γ : Type} {D : Form G V}

/-! ## The number of rounds -/
abbrev Within {O Q : Type} {R : Q → Type} (d n : ℕ) (p : PartySteps G O Q R β) (E : ℕ → β → Prop) : Prop := Along (fun k _ => k < d) E n p
variable {t : Task G} {i : Party G}
theorem within_shows (Pl : Plan) (p : Program Affine β) : ∀ d c seen m x n, Exact (fun _ => True) p d → n + d ≤ 18 →
    Within 18 n (Pl.openings t i p c seen m x) fun k _ => k = n + d := by
  induction p with
  | done b => exact fun _ _ _ _ _ _ e _ => by show _ = _; rw [e.1]; rfl
  | fail => exact fun _ _ _ _ _ _ _ _ => trivial
  | step c k ih =>
    exact fun d _ _ _ _ n e u => ⟨by have := e.1; omega, fun _ _ =>
      (ih _ _ _ _ _ _ _ (e.2 _) (by have := e.1; omega)).imp (fun _ _ a => a) fun _ _ a => by have := e.1; omega⟩
theorem within_packed (r : Broadcast G) (p : Program Affine β) : ∀ n seen u, 3 ≤ n → n ≤ 11 →
    Within 18 (n - 1) (Packed.openings t i r p n seen u) fun k _ => k = 11 := by
  induction p with
  | done b => exact fun _ _ _ _ _ => trivial
  | fail => exact fun _ _ _ _ _ => trivial
  | step c k ih =>
    intro n seen u a b
    unfold Packed.openings
    split
    · refine ⟨by omega, fun _ _ => ?_⟩
      have := ih ((List.range c.length).map fun j => (0, Packed.out t n j)) (n + 1)
      rw [show n - 1 + 1 = n + 1 - 1 by omega]
      exact this _ _ (by omega) (by omega)
    · refine ⟨by omega, fun _ _ => ?_⟩
      dsimp only
      split
      · show n - 1 + 1 = 11; omega
      · trivial
theorem within_coin {n} (h : n < 18) (x) : Within 18 n (openCoin t i x) fun k _ => k = n + 1 :=
  (along_listing fun _ => h).bind fun _ _ e => e ▸ (along_fitted ..).bind fun _ _ e => e
theorem within_party (b : t matches .batch ..) (h : 4 ≤ t.attempts) (i : Party G) : Within 18 0 (t.plan.party t i) fun _ _ => True := by
  refine (along_exchange (by omega)).bind fun _ _ e => ?_
  subst e
  split
  · have fold {k} (e : k < 18) (a b c d f g) : Within 18 k (Packed.foldRound t i a b c d f g) fun j _ => j = k + 1 := (along_exchange e).bind fun _ _ e => e
    refine (along_exchange (by omega)).bind fun _ _ e₀ => (along_exchange (by omega)).bind fun m _ e₁ => (along_require ..).bind fun m' _ e₂ => ?_
    obtain rfl : m' = 4 - 1 := by omega
    refine (within_packed _ _ 4 _ _ (by omega) (by omega)).bind fun _ _ e₃ => Along.bind (E := fun k _ => k = 17) ?_ fun _ _ e₄ =>
      (along_exchange (by omega)).bind fun _ _ e₅ => (along_require ..).bind fun _ _ _ => trivial
    refine (along_listing fun _ => by omega).bind fun _ _ e₀ => (along_fitted ..).bind fun _ _ e₀' =>
      (along_require ..).bind fun _ _ e₁ => (fold (by omega) ..).bind fun _ _ e₂ => (within_coin (by omega) _).bind fun _ _ e₃ =>
      (fold (by omega) ..).bind fun _ _ e₄ => (within_coin (by omega) _).bind fun _ _ e₅ => (along_require ..).bind fun _ _ e₆ =>
      (along_listing fun _ => by omega).bind fun _ _ e₇ => (along_fitted ..).bind fun _ _ e₈ =>
      (along_fitted ..).bind fun _ _ e₉ => (along_require ..).imp (fun _ _ a => a) fun _ _ e => ?_
    omega
  · have fold {k} (e : k < 18) (a b c) : Within 18 k (foldRound t i a b c) fun j _ => j = k + 1 := (along_exchange e).bind fun _ _ e => e
    refine (along_exchange (by omega)).bind fun _ _ e₀ => ?_
    rw [if_pos (by cases t <;> first | rfl | cases b)]
    refine (along_exchange (by omega)).bind fun _ _ e₁ => (along_require ..).bind fun _ _ e₂ =>
      (within_shows _ _ 7 _ _ _ _ _ ?_ (by omega)).bind fun _ _ e₃ => Along.bind (E := fun k _ => k = 16) ?_ fun _ _ e₄ =>
      (along_exchange (by omega)).bind fun _ _ _ => trivial
    · cases t with
      | batch S key K => exact exact_batch _ _ _ h _
      | _ => cases b
    refine (within_coin (by omega) _).bind fun _ _ e₁ => (fold (by omega) ..).bind fun _ _ e₂ => (within_coin (by omega) _).bind fun _ _ e₃ =>
      (fold (by omega) ..).bind fun _ _ e₄ => (within_coin (by omega) _).bind fun _ _ e₅ => (along_require ..).bind fun _ _ e₆ =>
      (along_listing fun _ => by omega).bind fun _ _ e₇ => (along_fitted ..).bind fun _ _ e₈ =>
      (along_require ..).bind fun _ _ e₉ => (along_fitted ..).bind fun _ _ e => ?_
    show _ = _; omega
theorem within_batched {d k} (h : k + 1 < d) (n x more step) : Within d k (openBatched t i n x more step) fun j _ => j = k + 2 :=
  (along_exchange (by omega)).bind fun _ _ e₁ => (along_fitted ..).bind fun _ _ e₂ =>
    (along_listing fun _ => by omega).bind fun _ _ e₃ => (along_fitted ..).bind fun _ _ e₄ => by show _ = _; omega
theorem within_checked {d k} (h : k < d) (x step) : Within d k (openChecked t i x step) fun j _ => j = k + 1 :=
  (along_listing fun _ => h).bind fun _ _ e => e ▸ (along_fitted ..).bind fun _ _ e => e
theorem within_load (key word told) : Within 2 0 (openMaskedKey t i key word told) fun _ _ => True :=
  (within_batched (by omega) ..).bind fun _ _ _ _ => trivial
theorem within_signing (p ts m) : Within 6 0 (signing t i p ts m) fun _ _ => True := fun _ =>
  (along_exchange (by omega)).bind fun _ _ e₀ => (within_batched (by omega) ..).bind fun _ _ e₁ _ => (along_require ..).bind fun _ _ e₂ =>
    (within_checked (by omega) ..).bind fun _ _ e₃ => (within_checked (by omega) ..).bind fun _ _ e₄ => (along_require ..).bind fun _ _ e₅ =>
      ⟨by omega, fun _ _ => trivial⟩

/-! ## Weights -/
variable (o s a : ℕ)
def weight : Threshold.Move (layered D) ⊕ Held G × Seen G V → ℕ := Sum.elim (fun x => if x.isOracle then o else s) fun _ => a
structure Cost (p : Coordinator D α) (n : ℕ) : Prop where out : ∀ h, Pay (weight o s a) (p h) n fun _ => True
variable {o s a} {n m : ℕ}
theorem Cost.bind {p : Coordinator D α} {f : α → Coordinator D β} (h : Cost o s a p n) (h' : ∀ x, Cost o s a (f x) m) : Cost o s a (p >>= f) (n + m) :=
  ⟨fun z => Pay.bind (p := p z) (h.out z) fun r _ => (h' r.1).out r.2⟩
theorem Cost.up {p : Coordinator D α} (h : Cost o s a p n) (l : n ≤ m) : Cost o s a p m := ⟨fun z => (h.out z).up l⟩
theorem Cost.ret (x : α) : Cost o s a (pure x : Coordinator D α) n := ⟨fun _ => .ret trivial⟩
theorem Cost.map {p : Coordinator D α} (f : α → β) (h : Cost o s a p n) : Cost o s a (f <$> p) n := ⟨fun z => Pay.bind (m := 0) (p := p z) (h.out z) fun _ _ => .ret trivial⟩
theorem Cost.last {p : Coordinator D α} {f : α → β} (h : Cost o s a p n) : Cost o s a (p >>= fun x => pure (f x)) n := h.bind (m := 0) fun _ => .ret _
theorem Cost.free {p : Coordinator D α} {f : α → Coordinator D β} (h : Cost o s a p 0) (h' : ∀ x, Cost o s a (f x) m) : Cost o s a (p >>= f) m :=
  (h.bind h').up (by omega)
theorem Cost.ite {u : Prop} {_ : Decidable u} {p q : Coordinator D α} (h : Cost o s a p n) (h' : Cost o s a q n) : Cost o s a (if u then p else q) n := by
  split_ifs; exacts [h, h']
theorem Cost.elim {x : Option γ} {p : Coordinator D α} {f : γ → Coordinator D α} (h : Cost o s a p n) (h' : ∀ x, Cost o s a (f x) n) : Cost o s a (x.elim p f) n := by
  cases x; exacts [h, h' _]
theorem Cost.each {k : ℕ} {f : Fin k → Coordinator D α} (h : ∀ j, Cost o s a (f j) n) : Cost o s a (each k f) (k * n) := by
  induction k with
  | zero => exact .ret _
  | succ k ih => exact ((h 0).bind fun _ => (ih fun j => h j.succ).last).up (by simp [Nat.succ_mul, Nat.add_comm])
theorem Cost.mapM {f : γ → Coordinator D α} (h : ∀ x, Cost o s a (f x) n) (l : List γ) {k} (e : l.length ≤ k) : Cost o s a (l.mapM f) (k * n) := by
  refine Cost.up (n := l.length * n) ?_ (Nat.mul_le_mul_right _ e)
  clear e
  induction l with
  | nil => exact .ret _
  | cons x l ih => rw [List.mapM_cons]; exact ((h x).bind fun _ => ih.last).up (by simp [Nat.succ_mul, Nat.add_comm])
theorem Cost.filterMapM {f : γ → Coordinator D (Option α)} (h : ∀ x, Cost o s a (f x) n) (l : List γ) {k} (e : l.length ≤ k) : Cost o s a (l.filterMapM f) (k * n) := by
  refine Cost.up (n := l.length * n) ?_ (Nat.mul_le_mul_right _ e)
  clear e
  induction l with
  | nil => exact .ret _
  | cons x l ih =>
    rw [List.filterMapM_cons]
    refine ((h x).bind (m := l.length * n) fun y => ?_).up (by simp [Nat.succ_mul, Nat.add_comm])
    cases y
    exacts [ih, ih.last]
theorem cost_ask (v : Seen G V) : Cost o s a (askCorrupt (D := D) v) a := ⟨fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
theorem cost_point (x : Point G) : Cost o s a (point (D := D) x) o := ⟨fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
theorem cost_expand (u rid salt j k) : Cost o s a (expand (D := D) u rid salt j k) o := by
  unfold expand; first | exact cost_point _ | exact (cost_point _).map _
theorem cost_tell (j x) : Cost o s a (tell (D := D) j x) s := .map _ ⟨fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
theorem cost_drawn (p : PMF α) : Cost o s a (drawn (D := D) p) n := ⟨fun _ _ _ => trivial⟩
theorem cost_modify (f : Held G → Held G) : Cost o s a (modify f : Coordinator D _) 0 := ⟨fun _ => trivial⟩
theorem cost_oracles {p : X α} {k} (h : Law.Calls (fun _ => true) p k) : Cost o s a (oracles (D := D) p) (k * o) :=
  ⟨fun _ => .map _ ((Pay.ofCalls (w := fun _ => o) h fun _ => by simp).via fun z => ⟨le_rfl, fun _ => trivial⟩)⟩
theorem cost_matrix (rho) : Cost o s a (oracles (D := D) (call (Ora.a rho))) o := (cost_oracles (Hop.calls_one _)).up (by omega)
theorem others_le (S : Finset (Party G)) (i) : (others S i).length ≤ G.n := (others_card S i).trans (by simpa using card_le_univ S)
theorem cost_gather (S v opens x) : Cost o s a (gather (D := D) S v opens x) (G.n * s + 2 * a) :=
  ((cost_ask _).bind fun _ => (Cost.each fun j => .ite (cost_tell ..) (.ret _)).bind fun _ => (cost_ask _).bind (m := 0) fun _ =>
    (cost_modify _).free fun _ => .ret _).up (by omega)
theorem cost_give (S opens c x) : Cost o s a (give (D := D) S opens c x) (G.n * s + 2 * a) := cost_gather ..
theorem cost_unwrapped (l v S S' last c w) : Cost o s a (unwrapped (D := D) l v S S' last c w) (G.n * o + (G.n * (G.n * o) + (G.n * s + 2 * a))) := by
  unfold unwrapped; dsimp only
  exact .ite (.ret _) ((cost_modify _).free fun _ => (Cost.each fun i => .ite ((cost_point _).map _) (.ret _)).bind fun m =>
    (Cost.each fun i => .ite (.filterMapM (fun _ => (cost_point _).map _) _ ((List.length_zip ..).trans_le ((min_le_left ..).trans (others_le ..)))) (.ret _)).bind fun _ =>
    .ite (.ret _) (.ite (.ret _) (cost_give ..).last))
variable (dec : Reader G) (t : Task G) (h : Record G)
theorem cost_opened (S last c w) : Cost o s a (h.opened (D := D) dec t S last c w) (G.n * o + (G.n * (G.n * o) + (G.n * s + 2 * a)) + G.n * (64 * o)) := by
  unfold Record.opened
  refine (cost_unwrapped ..).bind fun y => ?_
  split
  swap; · exact .ret _
  exact .ite (.ret _) (.map _ (.each fun j => (Cost.each fun k => .elim (.ret _) fun _ => (cost_expand ..).map _).last))
theorem cost_wrap (S m v) : Cost o s a (h.wrap (D := D) S m v) (G.n * o + o) :=
  (Cost.each fun j => .ite (by exact cost_point _) (.ret _)).bind fun _ => (cost_point _).last
theorem cost_unbound (audited m) : Cost o s a (h.unbound (D := D) t audited m) (G.n * (64 * o)) :=
  (Cost.each fun i => .ite (.each fun k => .ite (.elim (.ret _) fun _ => (cost_point _).map _) (.ret _)) (.ret _)).last
theorem cost_salted (x : Shot G) : Cost o s a (salted (D := D) x) a :=
  Cost.free ⟨fun _ => trivial⟩ fun _ => (cost_ask _).bind (m := 0) fun _ => (cost_modify _).free fun _ => .ret _
/-- A bound on the weight of one round. -/
def unit (G : Setup) (o s a : ℕ) : ℕ := (4 * G.n ^ 2 + 2 ^ 9 * G.n + 2 ^ 11) * o + 2 * G.n * s + 5 * a
theorem cost_disclose (c) : Cost o s a (h.disclose (D := D) t c) (unit G o s a) := by
  unfold Record.disclose
  refine ((cost_give ..).bind fun _ => (cost_unwrapped ..).bind (m := G.n * (64 * o + G.n * o) + G.n * (G.n * (o + o) + 64 * o)) fun y => ?_).up
    (by unfold unit; ring_nf; omega)
  split
  swap; · exact .ret _
  exact .ite (.ret _) ((Cost.each fun i => .ite ((Cost.mapM (fun _ => by exact cost_point _) _ (places_le ..)).bind fun _ =>
      (Cost.mapM (fun _ => by exact cost_point _) _ ((List.length_filter_le ..).trans (others_le ..))).last) (.ret _)).bind fun _ =>
    .ite (.ret _) ((cost_modify _).free fun _ => (Cost.each fun i => .ite ((Cost.each fun j => .ite ((cost_point _).bind fun _ => (cost_point _).last) (.ret _)).bind fun _ =>
      (Cost.each fun k => .ite (cost_expand ..) (.ret _)).last) (.ret _)).last))
theorem cost_early (key c) (p : PreCommit G (PrepResult G)) : ∀ k h x, Within 18 k p (fun _ _ => True) →
    Cost o s a (early (D := D) dec t key c p h x) ((18 - k) * unit G o s a + unit G o s a) := by
  induction p with
  | done κ => exact fun _ _ _ _ => .ret _
  | fail => exact fun _ h _ _ => ((cost_disclose t h c).map _).up (Nat.le_add_left ..)
  | ask z => exact z.elim
  | send u f ih =>
    intro k h x e
    let rest := (18 - (k + 1)) * unit G o s a + unit G o s a
    rw [early]
    extract_lets j₁
    have u₁ (y) : Cost o s a (j₁ y) (o + (G.n * (64 * o) + (G.n * o + o + rest))) := by
      rcases y with y | ⟨h', m⟩
      · exact .ret _
      simp -zeta only [j₁]
      extract_lets b j₂
      have u₂ (r) : Cost o s a (j₂ r) (G.n * (64 * o) + (G.n * o + o + rest)) := by
        simp -zeta only [j₂]
        extract_lets v v' j₃
        have u₃ (names) : Cost o s a (j₃ names) (G.n * o + o + rest) :=
          .ite (.ret _) ((cost_wrap ..).bind fun y => .ite (((cost_disclose ..).map _).up (Nat.le_add_left ..)) (ih _ _ _ _ _ (e.2 _ _)))
        exact .ite ((cost_unbound ..).bind u₃) ((Cost.ret _).bind u₃)
      refine .ite (((cost_matrix _).map _).bind u₂) (.ite ((Cost.ret _).bind u₂) ?_)
      clear_value j₂
      split
      exacts [(Cost.ret _).bind u₂, (cost_drawn _).bind u₂, ((cost_matrix _).map _).bind u₂, (Cost.ret _).bind u₂]
    refine ((cost_give ..).bind fun w => .ite (Cost.bind ?_ u₁) (((cost_opened ..).map _).bind u₁)).up ?_
    · cases Record.dealt t h w
      exacts [.ret _, ((cost_salted _).map _).up (by omega)]
    · have := e.1
      rw [show 18 - k = 18 - (k + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
      have : G.n * s + 2 * a + (G.n * o + (G.n * (G.n * o) + (G.n * s + 2 * a)) + G.n * (64 * o)) + (o + (G.n * (64 * o) + (G.n * o + o))) ≤ unit G o s a := by
        unfold unit; ring_nf; omega
      simp only [rest]; omega
theorem calls_answered (x : Ask) : Law.Calls (fun _ => true) (answered x) x.cost := by
  cases x with
  | matrix | weights => exact Hop.calls_one _
  | spend => exact Chain.calls_digest (fun _ => Hop.calls_one _) ..
  | offsets r A mu wt =>
    refine Law.calls_map.2 (Law.calls_mono (Hop.calls_each (n := 32) fun τ => ?_) (by simp [Ask.cost]))
    cases wt τ with
    | none => trivial
    | some w => exact Chain.calls_steer (fun _ => Hop.calls_one _) ..
  | _ => trivial
theorem give_le : G.n * s + 2 * a ≤ unit G o s a := by unfold unit; ring_nf; omega
theorem cost_late (i c phase d) (p : PostCommit G β) : ∀ k f h x opens due, Within d k p (fun _ _ => True) → MoulinMajority.Fine p f (fun _ _ => True) →
    Cost o s a (late (D := D) dec t i c phase p h x opens due) (f * o + ((d - k) * unit G o s a + unit G o s a)) := by
  induction p with
  | done b => exact fun _ _ _ _ _ _ _ _ => (cost_give ..).last.up (by have := give_le (G := G) (o := o) (s := s) (a := a); omega)
  | fail => exact fun _ _ _ _ _ _ _ _ => (cost_give ..).last.up (by have := give_le (G := G) (o := o) (s := s) (a := a); omega)
  | ask z g ih =>
    exact fun k f _ _ _ _ e u => ((cost_oracles (calls_answered z)).bind fun y => ih y k _ _ _ _ _ (e y) (u.2 y)).up
      (by rw [← add_assoc, ← Nat.add_mul, Nat.add_sub_of_le u.1])
  | send u g ih =>
    intro k f h x opens due e w
    let rest := 1024 * o + ((d - (k + 1)) * unit G o s a + unit G o s a)
    rw [late]
    extract_lets j₁
    have u₁ (y) : Cost o s a (j₁ y) (G.n * o + o + rest) := by
      rcases y with y | m
      · exact .ret _
      simp only [j₁]
      refine .ite (.ret _) ?_
      split
      swap; · exact .ret _
      exact .ite (.ret _) (Cost.bind (.elim (cost_wrap ..) fun _ => .ret _) fun _ => ih _ _ _ _ _ _ _ _ (e.2 _ _) (w _ _))
    refine ((cost_give ..).bind fun w => .ite ((cost_opened ..).bind u₁) ((Cost.ret _).bind u₁)).up ?_
    have := e.1
    rw [show d - k = d - (k + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
    have : G.n * s + 2 * a + (G.n * o + (G.n * (G.n * o) + (G.n * s + 2 * a)) + G.n * (64 * o)) + (G.n * o + o + 1024 * o) ≤ unit G o s a := by
      unfold unit; ring_nf; omega
    simp only [rest]; omega
theorem small_le : 1024 * o + 3 * o + 2 * a ≤ unit G o s a := by unfold unit; ring_nf; omega
theorem cost_phases (pub i c) (n : ℕ) : ∀ p signed, Cost o s a (phases (D := D) dec t pub i c h n p signed) (n * (8 * unit G o s a)) := by
  induction n with
  | zero => exact fun _ _ => .ret _
  | succ n ih =>
    intro p signed
    rw [phases]
    refine ((cost_ask _).bind (m := 1024 * o + ((6 - 0) * unit G o s a + unit G o s a) + (a + n * (8 * unit G o s a))) fun _ => ?_).up
      (by have := small_le (G := G) (o := o) (s := s) (a := a); rw [Nat.add_mul, Nat.one_mul]; omega)
    split
    swap; · exact .ret _
    refine (cost_late dec t i c _ 6 _ 0 1024 _ _ _ _ (within_signing _ _ _) (calm_signing _ _ _ _ _)).bind fun y => ?_
    split
    exacts [.ret _, (cost_ask _).bind fun _ => ih _ _]
theorem cost_batch (pub S i key) {K : Size} (hK : 4 ≤ K.attempts) (n) : Cost o s a (batch (D := D) dec pub S i key K n) ((24 + 8 * n) * unit G o s a) := by
  have first : Within 18 1 (match (Task.batch S.toFinset key K).plan.party (.batch S.toFinset key K) i with | .send _ k => k {} 0 | p => p) fun _ _ => True :=
    (within_party (t := .batch S.toFinset key K) rfl hK i).2 {} 0
  unfold batch; dsimp only
  refine ((cost_ask _).bind fun _ => (cost_modify _).free fun _ => (cost_gather ..).bind fun _ => .ite (.ret _) ((cost_point _).bind fun _ =>
    (cost_point _).bind fun _ => (cost_point _).bind fun _ => (cost_early dec _ key _ _ 1 _ _ first).bind
      (m := 1024 * o + ((2 - 0) * unit G o s a + unit G o s a) + n * (8 * unit G o s a)) fun y => ?_)).up ?_
  · split
    swap; · exact .ret _
    refine (cost_late dec _ i _ _ 2 _ 0 1024 _ _ _ _ (within_load _ _ _) (calm_loading _ _ _ _ _)).bind fun y => ?_
    split
    exacts [cost_phases .., .ret _]
  · have := small_le (G := G) (o := o) (s := s) (a := a); have := give_le (G := G) (o := o) (s := s) (a := a)
    rw [Nat.add_mul, Nat.mul_comm 8 n, Nat.mul_assoc]; omega
theorem cost_lifetime (pub key) {K} (hK : 4 ≤ K) (n : ℕ) : ∀ p, Cost o s a (lifetime (D := D) dec pub key K n p) (n * ((25 + 8 * n) * unit G o s a)) := by
  induction n with
  | zero => exact fun _ => .ret _
  | succ n ih =>
    intro p
    rw [lifetime]
    refine ((cost_ask _).bind (m := (24 + 8 * n) * unit G o s a + n * ((25 + 8 * n) * unit G o s a)) fun _ => ?_).up ?_
    · split
      swap; · exact .ret _
      exact (cost_batch dec pub _ _ key (by dsimp only; split_ifs <;> omega) n).bind fun _ => (ih _).last
    · have := small_le (G := G) (o := o) (s := s) (a := a)
      nlinarith [Nat.zero_le (n * unit G o s a)]
theorem pay_joined (B : Cheaters D) (n : ℕ) (w : Threshold.Move (layered D) → ℕ) (hw : ∀ x, w x ≤ if x.isOracle then o else s)
    (act : ∀ x z, Pay w (B.act x z) a fun _ => True) (z) : Pay w (B.joined dec n z) (rounds n * unit G o s a) fun _ => True := by
  refine .map _ (Pay.via (w := Sum.elim w fun _ => 0) (.map _ ((Pay.serve (w := weight o s a) (P := fun _ => True) (Cost.out (n := rounds n * unit G o s a) ?_ _)
    (fun x z => ?_) _).mono le_rfl fun _ _ => trivial)) fun x => ?_)
  · refine ((cost_ask _).bind fun y => (cost_lifetime dec _ _ (by split_ifs with e; exacts [by simp at e; omega, le_rfl]) n _).last).up ?_
    have := small_le (G := G) (o := o) (s := s) (a := a)
    unfold rounds; nlinarith
  · rcases x with x | x
    · exact .ask (Sum.inl x) _ (hw x) fun _ => trivial
    · refine Pay.bind (m := 0) ((act x z).via fun m => .ask (Sum.inl m) id le_rfl fun _ => trivial) fun y _ => ?_
      cases x.2.salt
      exacts [.ret trivial, .ask (Sum.inr _) _ le_rfl fun _ => trivial]
  · rcases x with x | x
    exacts [⟨le_rfl, fun _ => trivial⟩, fun _ _ => trivial]
theorem counted_holds : Counted := fun G V D dec B n q m hq hm =>
  ⟨fun z => Law.calls_mono (pay_joined (o := 1) (s := 0) (a := q) dec B n (fun x => x.isOracle.toNat) (fun x => by cases x.isOracle <;> simp)
      (fun x y => by simpa using Pay.ofCalls (k := 1) (hq x y) fun _ => by simp) z).calls (by unfold unit; simp),
    fun z => Law.calls_mono (pay_joined (o := 0) (s := 1) (a := m) dec B n (fun x => (!x.isOracle).toNat) (fun x => by cases x.isOracle <;> simp)
      (fun x y => by simpa using Pay.ofCalls (k := 1) (hm x y) fun _ => by simp) z).calls (by unfold unit; simp)⟩
end MoulinMajority.Sealed.Identify
