import RerandomisableKeys.RareBadReads
/-! The spend-authority game AUTH, with keys and masks derived from seeds. A device is a function of its seed and the request, so an approval (a press) may be repeated, which covers clones and resets. For any front whose witnesses
    reduce to the trial game, the chance of Win is at most that of Col plus gameD of the wrapped attacker, which makes Q + 1 queries, lc·R trials and q openings (wbound). Definitions, statement, proof. -/
namespace EitherOrderSigning
open DecisionTreeGames Classical Function
variable (Sg : Sig) (Λ : Lay) {n : ℕ}
/-- Rq: one row of a press; go: the device's checks pass; nm y k: the leaf that gives the coins of trial k; Out: body and witnesses.
    Events read the presses, the opened slots, the output and the table of Hc. -/
structure Front (t : Fin n → Sg.Y) where
  (Rq Out : Type)
  key : Rq → Fin n
  go : Rq → Bool
  mu : Rq → Sg.Mu
  kl : Rq → Sg.Kl
  nm : Rq → ℕ → Λ.U
  leaf : ∀ y k, nm y k ≠ Λ.root ∧ nm y k ≠ Λ.key ∧ ∀ u, Λ.up u ≠ nm y k
  stop : Rq → Sg.O → Bool
  (Win Col : List Rq → List (Fin n) → Out → (Sg.Mu → Sg.Wc → Option Sg.C) → Prop)
  clash : ∀ h op o ch, ∀ y ∈ h, ∀ y' ∈ h, ∀ k k', go y → go y' → key y = key y' → nm y k = nm y' k' → Col h op o ch ∨ (kl y, mu y) = (kl y', mu y')
  pick : List Rq → List (Fin n) → Out → Fin n × Sg.Mu × Sg.Wc × (Sg.C → Sg.X)   -- the reduction's key, point and vector
  red : ∀ h op o ch i m w v, pick h op o = (i, m, w, v) → Win h op o ch → Col h op o ch ∨ i ∉ op ∧
    (∀ y ∈ h, key y = i → go y → mu y ≠ m) ∧ ∃ c, ch m w = some c ∧ Sg.f (v c) - Sg.cY c (t i) = Sg.rep w ∧ ∀ s, Sg.S s → Sg.Gam (v c - Sg.cX c s)
variable {Sg Λ} {t : Fin n → Sg.Y} (φ : Front Sg Λ t) (lc : ℕ)
inductive AdvW
  | hash (x : Sg.Pt) (k : Sg.Ct → AdvW) | orc (x : Λ.Pnt) (k : Val Sg Λ → AdvW)
  | press (y : φ.Rq) (k : List Sg.O → AdvW) | opn (i : Fin n) (k : Λ.Sd → AdvW) | fin (o : φ.Out)
variable {φ}
/-- Q queries, R presses, q openings; A runs opened keys itself -/
def AdvW.Le : AdvW φ → ℕ → ℕ → ℕ → List (Fin n) → Prop
  | hash _ k, Q, R, q, O => 0 < Q ∧ ∀ c, (k c).Le (Q - 1) R q O
  | orc _ k, Q, R, q, O => 0 < Q ∧ ∀ c, (k c).Le (Q - 1) R q O
  | press y k, Q, R, q, O => 0 < R ∧ φ.key y ∉ O ∧ ∀ a, (k a).Le Q (R - 1) q O
  | opn i k, Q, R, q, O => 0 < q ∧ i ∉ O ∧ ∀ s, (k s).Le Q R (q - 1) (i :: O)
  | fin _, _, _, _, _ => True
/-- the class is as wide as its budgets: one query of each oracle, one press and one opening, in either order on two keys -/
theorem AdvW.le_all (x z) (y : φ.Rq) (i) (h : φ.key y ≠ i) (o) : (hash x fun _ => orc z fun _ => press y fun _ => opn i fun _ => fin o : AdvW φ).Le 2 1 1 [] ∧
    (opn i fun _ => press y fun _ => fin o : AdvW φ).Le 0 1 1 [] ∧ (press y fun _ => opn (φ.key y) fun _ => fin o : AdvW φ).Le 0 1 1 [] := by
  simp [AdvW.Le, h]
abbrev Tb (Sg : Sig) (n : ℕ) := Sg.Pt → Option (Sg.Ct × Option (Fin n))
/-- the device's search; v = the values that its seed gives to the names -/
noncomputable def srch (v : Λ.U → Val Sg Λ) (y : φ.Rq) (k : List Sg.O → Tb Sg n → ℝ) : ℕ → List Sg.O → Tb Sg n → ℝ
  | 0, a, τ => k a τ
  | m + 1, a, τ => look τ (φ.mu y, Sg.pt (φ.kl y) (Sg.f (Sg.sk (v Λ.key).2.2.1)) (v (φ.nm y a.length)).2.2.2) (·, some (φ.key y)) fun c τ =>
      let o := Sg.run (φ.kl y) (v Λ.key).2.2.1 c.1 (v (φ.nm y a.length)).2.2.2
      if φ.stop y o then k (o :: a) τ else srch v y k m (o :: a) τ
abbrev Cache (Sg : Sig) (Λ : Lay) (n : ℕ) := Fin n × Λ.U → Option (Sg.Kl × Sg.Mu × Sg.O)
/-- the wrapper answers a repeated leaf from its cache -/
noncomputable def loopD (y : φ.Rq) (k : List Sg.O → Cache Sg Λ n → AdvD Sg Λ n) : ℕ → List Sg.O → Cache Sg Λ n → AdvD Sg Λ n
  | 0, a, C => k a C
  | m + 1, a, C => let nx o C := if φ.stop y o then k (o :: a) C else loopD y k m (o :: a) C
      match C (φ.key y, φ.nm y a.length) with
      | some e => nx e.2.2 C
      | none => .trial (φ.key y) (φ.kl y) (φ.mu y) (φ.nm y a.length) fun o => nx o (update C (φ.key y, φ.nm y a.length) (some (φ.kl y, φ.mu y, o)))
noncomputable def wrapD : AdvW φ → List φ.Rq → List (Fin n) → Cache Sg Λ n → AdvD Sg Λ n
  | .hash x k, h, op, C => .hash x fun c => wrapD (k c) h op C
  | .orc x k, h, op, C => .orc x fun c => wrapD (k c) h op C
  | .press y k, h, op, C => loopD y (fun a => wrapD (k a) (y :: h) op) (if φ.go y then lc else 0) [] C
  | .opn i k, h, op, C => .opn i fun s => wrapD (k s) h (i :: op) C
  | .fin o, h, op, _ => let r := φ.pick h op o
      .hash (r.2.1, Sg.wp r.2.2.1) fun c => .fin r.1 r.2.1 r.2.2.1 (((Sg.sib c r.2.2.1).map r.2.2.2).getD 0)
variable [Fintype Sg.Mu] [Fintype Sg.Wp]
noncomputable def realW (F : Λ.Pnt → Val Sg Λ) (sd : Fin n → Λ.Sd) (Φ : List φ.Rq → List (Fin n) → φ.Out → (Sg.Mu → Sg.Wc → Option Sg.C) → Prop) :
    AdvW φ → List φ.Rq → List (Fin n) → Tb Sg n → ℝ
  | .hash x k, h, op, τ => look τ x (·, none) fun c τ => realW F sd Φ (k c.1) h op τ
  | .orc x k, h, op, τ => realW F sd Φ (k (F x)) h op τ
  | .press y k, h, op, τ => srch (vl F (sd (φ.key y))) y (fun a => realW F sd Φ (k a) (y :: h) op) (if φ.go y then lc else 0) [] τ
  | .opn i k, h, op, τ => realW F sd Φ (k (sd i)) h (i :: op) τ
  | .fin o, h, op, τ => avg fun H : Sg.Pt → Sg.Ct => ind (Φ h op o fun mu w => Sg.sib (((τ (mu, Sg.wp w)).map (·.1)).getD (H (mu, Sg.wp w))) w)
/-- chance of Win (b true) or of Col (b false); the front and A read every export (t, kap0) -/
noncomputable def gameW (φ : ∀ x : Fin n → Sg.Y × Λ.Pb, Front Sg Λ fun i => (x i).1) (A : ∀ x, AdvW (φ x)) (b : Bool) : ℝ :=
  avg fun sd : Fin n → Λ.Sd => avg fun F => let x i := (Sg.f (Sg.sk (vl F (sd i) Λ.key).2.2.1), (vl F (sd i) Λ.root).2.1)
    realW lc F sd (if b then (φ x).Win else (φ x).Col) (A x) [] [] fun _ => none
def WBound : Prop := ∀ (Sg : Sig) (Λ : Lay) [Fintype Sg.Mu] [Fintype Sg.Wp] [Nonempty Sg.Wc] (n lc : ℕ)
  (φ : ∀ x : Fin n → Sg.Y × Λ.Pb, Front Sg Λ fun i => (x i).1) (A : ∀ x, AdvW (φ x)),
  gameW lc φ A true ≤ gameW lc φ A false + gameD (fun x => wrapD lc (A x) [] [] fun _ => none) ∧
  ∀ Q R q x, (A x).Le Q R q [] → (wrapD lc (A x) [] [] fun _ => none).Le (Q + 1) (lc * R) q (D0 Λ n) []

variable {lc} {F : Λ.Pnt → Val Sg Λ} {sd : Fin n → Λ.Sd}
omit [Fintype Sg.Mu] [Fintype Sg.Wp] in
theorem srch_mono {v} {y : φ.Rq} {k k'} (h : ∀ a τ, k a τ ≤ k' a τ) (m) : ∀ a τ, srch v y k m a τ ≤ srch v y k' m a τ := by
  induction m with
  | zero => exact h
  | succ m ih => exact fun a τ => look_mono fun c τ => by dsimp only; split; exact h ..; exact ih ..
theorem realW_mono {Φ Ψ} (A : AdvW φ) : ∀ h op τ, (∀ h' op o ch, h ⊆ h' → Ψ h' op o ch) → realW lc F sd Φ A h op τ ≤ realW lc F sd Ψ A h op τ := by
  induction A with
  | hash x k ih => exact fun h op τ e => look_mono fun _ _ => ih _ _ _ _ e
  | orc x k ih => exact fun h op τ e => ih _ _ _ _ e
  | press y k ih => exact fun h op τ e => srch_mono (fun _ _ => ih _ _ _ _ fun _ _ _ _ s => e _ _ _ _ (List.cons_subset.1 s).2) ..
  | opn i k ih => exact fun h op τ e => ih _ _ _ _ e
  | fin o => exact fun h op τ e => avg_mono fun _ => ind_mono fun _ => e _ _ _ _ (List.Subset.refl _)
structure WInv (F : Λ.Pnt → Val Sg Λ) (sd : Fin n → Λ.Sd) (h : List φ.Rq) (σ : St Sg n) (C : Cache Sg Λ n) : Prop where
  cal : ∀ p ∈ σ.called, ∃ y ∈ h, φ.key y = p.1 ∧ φ.go y ∧ φ.mu y = p.2
  hit : ∀ a e, C a = some e → (∃ y ∈ h, ∃ k, φ.go y ∧ a = (φ.key y, φ.nm y k) ∧ (e.1, e.2.1) = (φ.kl y, φ.mu y)) ∧
    ∃ c, σ.τ (e.2.1, Sg.pt e.1 (Sg.f (Sg.sk (vl F (sd a.1) Λ.key).2.2.1)) (vl F (sd a.1) a.2).2.2.2) = some c ∧
      e.2.2 = Sg.run e.1 (vl F (sd a.1) Λ.key).2.2.1 c.1 (vl F (sd a.1) a.2).2.2.2
omit [Fintype Sg.Mu] [Fintype Sg.Wp] in
theorem look_add' {τ : Tb Sg n} {x} {mk : Sg.Ct → _} {a b c}
    (h : ∀ v τ', τ' x = some v → (∀ y u, τ y = some u → τ' y = some u) → a v τ' ≤ b v τ' + c v τ') :
    look τ x mk a ≤ look τ x mk b + look τ x mk c := by
  unfold look; split
  · next e => exact h _ _ e fun _ _ => id
  · next e =>
    rw [← avg_add]
    exact avg_mono fun _ => h _ _ (update_self ..) fun y u z => by rwa [update_of_ne fun r : y = x => by rw [r, e] at z; cases z]
theorem wrap_le (ht : ∀ i, t i = Sg.f (Sg.sk (vl F (sd i) Λ.key).2.2.1)) (A : AdvW φ) : ∀ h (σ : St Sg n) C, WInv F sd h σ C →
    realW lc F sd φ.Win A h σ.opened σ.τ ≤ realW lc F sd φ.Col A h σ.opened σ.τ + realD F sd (wrapD lc A h σ.opened C) σ := by
  induction A with
  | hash x k ih =>
    exact fun h σ C v => look_add' fun c τ _ s => ih _ h { σ with τ } C ⟨v.1, fun a e z => (v.2 a e z).imp_right fun ⟨c, p, q⟩ => ⟨c, s _ _ p, q⟩⟩
  | orc x k ih => exact fun h σ C v => ih _ h σ C v
  | opn i k ih => exact fun h σ C v => ih _ h { σ with opened := i :: σ.opened } C ⟨v.1, v.2⟩
  | press y k ih =>
    intro h σ C v
    replace v : WInv F sd (y :: h) σ C := ⟨fun p m => let ⟨u, a, b⟩ := v.1 p m; ⟨u, .tail _ a, b⟩,
      fun a e z => (v.2 a e z).imp_left fun ⟨u, a, b⟩ => ⟨u, .tail _ a, b⟩⟩
    simp only [realW, wrapD]
    split
    swap; · exact ih _ _ σ C v
    next g =>
    generalize ([] : List Sg.O) = a
    suffices ∀ m, srch _ y _ m a σ.τ ≤ srch _ y _ m a σ.τ + realD F sd (loopD y _ m a C) σ from this lc
    intro m
    induction m generalizing a σ C with
    | zero => exact ih _ _ σ C v
    | succ m ihm =>
      rw [loopD]; split
      · next e z =>
        obtain ⟨⟨y', my, j, g', n1, n2⟩, c, p, q⟩ := v.2 _ e z
        by_cases s : (e.1, e.2.1) = (φ.kl y, φ.mu y)
        · obtain ⟨s1, s2⟩ := Prod.mk.inj s
          rw [s1] at q p; rw [s2] at p
          simp only [srch, look, p, ← q]
          split; exact ih _ _ σ C v; exact ihm σ C v _
        · refine le_add_of_le_of_nonneg (srch_mono (fun _ _ => realW_mono _ _ _ _ fun h' op o ch sb => ?_) ..) (realD_bd ..).1
          exact (φ.clash h' op o ch y (sb (.head _)) y' (sb my) _ j g g' (Prod.mk.inj n1).1 (Prod.mk.inj n1).2).resolve_right fun r => s (n2.trans r.symm)
      · simp only [srch, realD]
        refine look_add' fun c τ p s => ?_
        have v' : ∀ u, WInv F sd (y :: h) { σ with τ, past := u, called := (φ.key y, φ.mu y) :: σ.called } (update C (φ.key y, φ.nm y a.length)
            (some (φ.kl y, φ.mu y, Sg.run (φ.kl y) (vl F (sd (φ.key y)) Λ.key).2.2.1 c.1 (vl F (sd (φ.key y)) (φ.nm y a.length)).2.2.2))) := fun u =>
          ⟨List.forall_mem_cons.2 ⟨⟨y, .head _, rfl, g, rfl⟩, v.1⟩, fun b e z => by
            by_cases r : b = (φ.key y, φ.nm y a.length)
            · subst r; rw [update_self] at z; cases z; exact ⟨⟨y, .head _, _, g, rfl, rfl⟩, c, p, rfl⟩
            · rw [update_of_ne r] at z; exact (v.2 b e z).imp_right fun ⟨c, p, q⟩ => ⟨c, s _ _ p, q⟩⟩
        split
        · exact ih _ _ { σ with τ, past := _, called := _ } _ (v' _)
        · exact ihm { σ with τ, past := _, called := _ } _ (v' _) _
  | fin o =>
    intro h σ C v
    rcases e : φ.pick h σ.opened o with ⟨i, m, w, u⟩
    have r := fun ch => φ.red h σ.opened o ch _ _ _ _ e
    simp only [realW, wrapD, realD, real, ← ht, e]
    set g : Sg.Ct → ℝ := fun c => ind (i ∉ σ.opened ∧ (i, m) ∉ σ.called ∧ Sol (t i) w (((Sg.sib c w).map u).getD 0) c) * 1
    refine le_trans ?_ (add_le_add_right (le_of_eq (show (avg fun H : Sg.Pt → Sg.Ct => g (((σ.τ (m, Sg.wp w)).map (·.1)).getD (H (m, Sg.wp w)))) = _ by
      cases e : σ.τ (m, Sg.wp w) with
      | some v => simp only [look, e, Option.map_some, Option.getD_some, avg_const]; rfl
      | none => rw [avg_upd (m, Sg.wp w)]; simp only [look, e, Option.map_none, Option.getD_none, update_self, avg_const]; rfl)) _)
    rw [← avg_add]
    refine avg_mono fun H => (ind_mono fun z => (r _ z).imp_right fun ⟨a, b, c, d, e⟩ => ?_).trans ((ind_or _ _).trans_eq (congrArg _ (mul_one _).symm))
    exact ⟨a, fun m => let ⟨y, c1, c2, c3, c4⟩ := v.1 _ m; b y c1 c2 c3 c4, c, d, by rw [d]; exact e⟩
omit [Fintype Sg.Mu] [Fintype Sg.Wp] in
theorem wrap_Le (A : AdvW φ) : ∀ Q R R' q D op h (C : Cache Sg Λ n), A.Le Q R q op → lc * R ≤ R' →
    (∀ a ∈ D, C a = none → a.2 = Λ.root ∨ a.2 = Λ.key ∨ ∃ u, Λ.up u = a.2) → (wrapD lc A h op C).Le (Q + 1) R' q D op := by
  induction A with
  | hash x k ih => rintro (_ | Q) R R' q D op h C b l v; cases b.1; exact ⟨Nat.succ_pos _, fun c => ih c Q _ _ _ _ _ _ _ (b.2 c) l v⟩
  | orc x k ih => rintro (_ | Q) R R' q D op h C b l v; cases b.1; exact ⟨Nat.succ_pos _, fun c => ih c Q _ _ _ _ _ _ _ (b.2 c) l v⟩
  | opn i k ih => exact fun Q R R' q D op h C b l v => ⟨b.1, b.2.1, fun s => ih s _ _ _ _ _ _ _ _ (b.2.2 s) l v⟩
  | fin => intros; exact ⟨Nat.succ_pos _, fun _ => trivial⟩
  | press y k ih =>
    rintro Q (_ | R) R' q D op h C b l v; cases b.1
    have : lc * R + (if φ.go y then lc else 0) ≤ R' := by rw [Nat.mul_succ] at l; split <;> omega
    rw [wrapD]; clear l
    generalize (if φ.go y then lc else 0) = m at *; generalize ([] : List Sg.O) = a
    induction m generalizing a R' D C with
    | zero => exact ih _ _ R _ _ _ _ _ _ (b.2.2 _) this v
    | succ m ihm =>
      rw [loopD]; split
      · dsimp only; split; exact ih _ _ R _ _ _ _ _ _ (b.2.2 _) (by omega) v; exact ihm _ _ _ v (by omega) _
      · next z =>
        obtain ⟨f1, f2, f3⟩ := φ.leaf y a.length
        refine ⟨by omega, fun m => (v _ m z).elim f1 (·.elim f2 fun ⟨u, e⟩ => f3 u e), b.2.1, fun o => ?_⟩
        have ch : ∀ u, ∀ c ∈ anc (φ.key y) u, c = (φ.key y, u) ∨ ∃ u, Λ.up u = c.2 := fun u => by
          fun_induction anc (φ.key y) u with
          | case1 => exact nofun
          | case2 u _ _ ih => exact List.forall_mem_cons.2 ⟨.inl rfl, fun c m => .inr ((ih c m).elim (fun e => ⟨u, e ▸ rfl⟩) id)⟩
        have v' : ∀ c ∈ anc (φ.key y) (φ.nm y a.length) ++ D, update C (φ.key y, φ.nm y a.length) (some (φ.kl y, φ.mu y, o)) c = none →
            c.2 = Λ.root ∨ c.2 = Λ.key ∨ ∃ u, Λ.up u = c.2 := fun c m e => by
          have r : c ≠ (φ.key y, φ.nm y a.length) := fun r => by simp [r] at e
          rw [update_of_ne r] at e
          exact (List.mem_append.1 m).elim (fun m => .inr (.inr ((ch _ c m).resolve_left r))) (v c · e)
        dsimp only; split; exact ih _ _ R _ _ _ _ _ _ (b.2.2 _) (by omega) v'; exact ihm _ _ _ v' (by omega) _
theorem wbound : WBound := fun Sg Λ _ _ _ n lc φ A => ⟨by
    simp only [gameW, gameD, ← avg_add]
    exact avg_mono fun sd => avg_mono fun F => wrap_le (fun _ => rfl) _ [] .init _ ⟨nofun, nofun⟩,
  fun Q R q x b => wrap_Le _ _ _ _ _ _ _ _ _ b le_rfl fun a m _ => by
    simp only [D0, List.mem_append, List.mem_map] at m; rcases m with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp⟩
end EitherOrderSigning
#print axioms EitherOrderSigning.AdvW.le_all
#print axioms EitherOrderSigning.wbound
