import Ml87.Nilas.Proof.Steps.EarlyInv
-- A copy of `Nilas.Proof.Steps.EarlySteps` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The real game is the early box's game while at most `U` runs are made -/
noncomputable section
namespace Nilas.Steps.Early
open Common Common.Hop ShortLived Classical Function Nilas.Plan Nilas.Plan.Early
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ} {C : Set ℕ}
variable (g : (z : Point I.PK P.b ⊕ Label × Seed) → Both P I z) {s : Held P I} {e : Box P U}

/-- What the continuations meet on related states. -/
def Ends {ρ : Type} (F : ρ × Held P I → ℝ≥0∞) (F' : (ρ × Held P I) × Box P U → ℝ≥0∞) : Prop :=
  ∀ r s' e' C', Inv C' s'.2 e' → F (r, s') ≤ F' ((r, s'.1, veil C' s'.2), e')
/-- The bound for one move: `F` on the real game's side and `F'` on the box's. -/
def Along (C : Set ℕ) (x : Move P I) (s : Held P I) (e : Box P U) : Prop :=
  ∀ (F : x.Reply × Held P I → ℝ≥0∞) (F' : (x.Reply × Held P I) × Box P U → ℝ≥0∞),
    (∀ r s', U < s'.2.next → F (r, s') = 0) → Ends F F' →
    avg (fixed (seen g) (Plan.step P I x s)) F ≤ avg (boxed g (boxHost P I U x (s.1, veil C s.2)) e) F'
theorem along_plain {x : Move P I} (inv : Inv C s.2 e) (q : Plain x) : Along g C x s e := fun F F' _ h => by
  have : boxHost P I U x (s.1, veil C s.2) = plain P I U x (s.1, veil C s.2) := by cases x <;> first | rfl | exact q.elim
  rw [this, plain, boxed_code, step_veil q, fixed_map, Hop.avg_map, Hop.avg_map]
  exact avg_le_avg fun y hy => h y.1 y.2 e C
    (fixed_leaves _ (leaves_step (X := fun t => Inv C t e) (inv_plain s.1.1 inv q)) y hy).2
theorem along_point (inv : Inv C s.2 e) (x) : Along g C (.point x) s e := fun F F' _ h => by
  rw [show boxHost P I U (.point x) (s.1, veil C s.2) = (·, s.1, veil C s.2) <$> route P I U x from rfl, boxed_map,
    boxed_route, PMF.pure_bind, avg_pure]
  exact (avg_pure ..).le.trans (h _ s e C inv)
/-- The end of a move of one run. -/
theorem close {ρ : Type} {F : ρ × Held P I → ℝ≥0∞} {F' : (ρ × Held P I) × Box P U → ℝ≥0∞} (h : Ends F F') (s : Held P I)
    (y : ρ) {ℓ : ℕ} (out : ℓ ∉ C) (r r' : Run I.PK P.b) (nx log e') (eq : r' = blankRun r)
    (inv : Inv C (State.mk s.2.keys s.2.corrupt (update s.2.runs ℓ (some r)) nx log : State P I) e') :
    F (y, s.1, State.mk s.2.keys s.2.corrupt (update s.2.runs ℓ (some r)) nx log) ≤
      F' ((y, s.1, State.mk s.2.keys s.2.corrupt (update (veilRuns C s.2.runs) ℓ (some r')) nx log), e') := by
  rw [eq, update_out _ out]; exact h _ _ _ C inv
theorem refused {α : Type} {t : State P I} {ℓ : ℕ} (h : ∀ r, t.runs ℓ = some r → r.p ∈ t.corrupt)
    (f : Run I.PK P.b → Code I.PK P.b (Result I.PK P.b α)) : onRun P I ℓ t f = pure (.error .state, t) := by
  unfold onRun; split
  next r hr => exact if_pos (h r hr)
  · rfl
theorem veil_refused {t : State P I} {ℓ : ℕ} (h : ∀ r, t.runs ℓ = some r → r.p ∈ t.corrupt) (r) (hr : (veil C t).runs ℓ = some r) :
    r.p ∈ t.corrupt := by
  rcases hs : t.runs ℓ with _ | x
  · rw [show (veil C t).runs ℓ = none from veil_none hs] at hr; cases hr
  · obtain ⟨x', a, b⟩ := veil_some (C := C) hs
    obtain rfl : x' = r := Option.some.inj (a.symm.trans hr)
    exact b ▸ h x hs
/-- A run that takes requests: the layer holds its blank record, and the box what it has not shown. -/
theorem live (inv : Inv C s.2 e) {ℓ : ℕ} (q : ¬ ∀ r, s.2.runs ℓ = some r → r.p ∈ s.2.corrupt) :
    ∃ r, s.2.runs ℓ = some r ∧ r.p ∉ s.2.corrupt ∧ ℓ ∉ C ∧ Fine r ∧ Has ℓ r e ∧ (veil C s.2).runs ℓ = some (blankRun r) := by
  simp only [not_forall] at q
  obtain ⟨r, hr, c⟩ := q
  obtain ⟨f, -, i, h⟩ := inv.run ℓ r hr
  have out : ℓ ∉ C := fun m => c (i.1 m)
  exact ⟨r, hr, c, out, f, h out, by show veilRuns C _ ℓ = _; rw [veil_out _ out, hr]; rfl⟩
theorem Inv.same {t : State P I} (inv : Inv C t e) {ℓ r} (hr : t.runs ℓ = some r) :
    Inv C (State.mk t.keys t.corrupt (update t.runs ℓ (some r)) t.next t.log : State P I) e := by
  rw [same_runs hr]; exact inv

theorem along_offer (good : s.2.Good) (inv : Inv C s.2 e) (p L i) : Along g C (.offer p L i) s e := by
  intro F F' z h
  rcases hk : s.2.keys[p]? with _ | k
  · simp only [Plan.step, host, boxHost, veil, hk]
    exact (avg_pure ..).le.trans ((h _ s e C inv).trans (Eq.ge (avg_pure ..)))
  have hk' : (veil C s.2).keys[p]? = some k := hk
  by_cases c : p ∉ s.2.corrupt ∧ L.Ok ∧ L.t = P.T ∧ L.key i = some k.1
  swap
  · simp only [Plan.step, host, boxHost, hk, hk']
    rw [if_neg c, if_neg (c := p ∉ (veil C s.2).corrupt ∧ _) c]
    exact (avg_pure ..).le.trans ((h _ s e C inv).trans (Eq.ge (avg_pure ..)))
  have nr : s.2.runs s.2.next = none := Option.eq_none_iff_forall_ne_some.2 fun r hr => by have := (good _ r hr).1; omega
  let d := seen g (.list L)
  have l : fixed (seen g) (Plan.step P I (.offer p L i) s) = P.share.bind fun w => (unif Seed).bind fun op =>
      let v := g (.inr (.share d i, op))
      .pure (.ok (v.1, image s.1.1.2 w + v.2), s.1, { s.2 with
        runs := update s.2.runs s.2.next (some ⟨p, L, d, i, w, op, v.1, none, none, fun _ => none, 0, 0, 0, fun _ => 0, []⟩)
        next := s.2.next + 1 }) := by
    simp only [Plan.step, host, hk]
    rw [if_pos c]; rfl
  rw [l]
  by_cases lt : s.2.next < U
  swap
  · exact (const_draws fun _ _ => (z _ _ (by dsimp only; omega)).le).trans zero_le
  have out : s.2.next ∉ C := fun m => lt_irrefl _ (inv.lt _ m)
  simp only [boxHost, hk']
  rw [if_pos (c := p ∉ (veil C s.2).corrupt ∧ _) c, boxed_bind, boxed_list, PMF.pure_bind, boxed_bind,
    boxed_commitAt g (ℓ := (veil C s.2).next) lt (Nat.succ_pos _) _ _ _ _ fun m => by
      obtain ⟨r, hr, -⟩ := inv.used _ m
      exact absurd (nr.symm.trans hr) (by simp)]
  refine two_draws fun w op => le_trans ?_ (Eq.ge (avg_pure ..))
  refine close h s _ out _ _ _ _ _ rfl ⟨fun ℓ m => (inv.lt ℓ m).trans (Nat.lt_succ_self _), fun x hx => ?_, fun ℓ r hr => ?_⟩
  · rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, update_self .., le_rfl⟩
    · obtain ⟨r, hr, m⟩ := inv.used x hx
      exact ⟨r, (update_of_ne (good _ r hr).1.ne ..).trans hr, m⟩
  · by_cases q : ℓ = s.2.next
    · subst q
      obtain rfl := Option.some.inj ((update_self s.2.next _ s.2.runs).symm.trans hr)
      refine ⟨⟨fun _ _ => rfl, fun _ => rfl⟩, by simp [hk], ⟨fun m => (out m).elim, fun m => (c.1 m).elim⟩,
        fun _ => ⟨fun _ => ?_, fun _ _ n => by cases n⟩⟩
      unfold madeAt handle
      rw [dif_pos ⟨lt, Nat.succ_pos _⟩]
      exact upd_self ..
    · obtain ⟨a, b, d, f⟩ := inv.run ℓ r ((update_of_ne q ..).symm.trans hr)
      exact ⟨a, b, d, fun n => (f n).congr fun x hx => upd_ne _ (fun y => q (by rw [← hx, y]; rfl)) _⟩
theorem along_open (inv : Inv C s.2 e) (ℓ S ds salt sum terms) : Along g C (.open ℓ S ds salt sum terms) s e := by
  intro F F' _ h
  by_cases q : ∀ r, s.2.runs ℓ = some r → r.p ∈ s.2.corrupt
  · have : boxHost P I U (.open ℓ S ds salt sum terms) (s.1, veil C s.2) = pure (.error .state, s.1, veil C s.2) := by
      simp only [boxHost]; split
      next r hr => exact if_pos (veil_refused q r hr)
      · rfl
    rw [this]; simp only [Plan.step, host, refused q]
    exact (avg_pure ..).le.trans ((h _ s e C inv).trans (Eq.ge (avg_pure ..)))
  obtain ⟨r, hr, c, out, fine, has, hv⟩ := live inv q
  simp only [boxHost, hv]
  rw [if_neg (c := (blankRun r).p ∈ (veil C s.2).corrupt) c, boxed_bind, boxed_code, fixed_eval _ (noDraw_open ..), PMF.pure_map, PMF.pure_bind, Plan.step, fixed_map,
    show host P I s.1.1 (.open ℓ S ds salt sum terms) s.2 = onRun P I ℓ s.2 («open» P S ds salt sum terms) from rfl,
    fixed_onRun _ hr c (noDraw_open ..), PMF.pure_map, avg_pure]
  rcases open_pair (seen g) S ds salt sum terms r with ⟨err, a, b⟩ | ⟨n, k, a, b⟩ <;> rw [a, b]
  · rw [show boxed g _ _ = _ from boxed_pure .., avg_pure]
    exact close h s _ out r _ _ _ _ rfl (inv.same hr)
  · simp only [showShareBox]
    rw [boxed_bind, boxed_notes, PMF.pure_bind, boxed_map, boxed_bind, boxed_showAt, PMF.pure_bind, has.1 n, boxed_pure,
      PMF.pure_bind, avg_pure]
    refine close h s _ out { r with opened := some k } _ _ _ _ rfl (inv.put (r' := { r with opened := some k }) hr rfl le_rfl
      ⟨fine.1, fun n => nomatch n⟩ (fun _ => ⟨fun n => (nomatch n), fun j x hx b => ?_⟩) (fun x hx => .inl (clear_used e ℓ 0 ▸ hx))
      (fun x hx => clear_made _ _ _ (.inl hx)) _)
    exact (madeAt_congr fun y _ b => clear_made _ _ _ (.inr (by omega))).trans (has.2 j x hx b)
theorem along_commit (good : s.2.Good) (nb : s.2.next ≤ U) (inv : Inv C s.2 e) (ℓ) : Along g C (.commit ℓ) s e := by
  intro F F' _ h
  by_cases q : ∀ r, s.2.runs ℓ = some r → r.p ∈ s.2.corrupt
  · have : boxHost P I U (.commit ℓ) (s.1, veil C s.2) = pure (.error .state, s.1, veil C s.2) := by
      simp only [boxHost]; split
      next r hr => exact if_pos (veil_refused q r hr)
      · rfl
    have l : fixed (seen g) (Plan.step P I (.commit ℓ) s) = P.nonce.bind fun _ => (unif Seed).bind fun _ =>
        .pure (.error .state, s) := by
      simp only [Plan.step, host, refused q]; rfl
    rw [this, l]
    exact (const_draws fun _ _ => h _ s e C inv).trans (Eq.ge (avg_pure ..))
  obtain ⟨r, hr, c, out, fine, has, hv⟩ := live inv q
  have lt : ℓ < U := (good ℓ r hr).1.trans_le nb
  have l : fixed (seen g) (Plan.step P I (.commit ℓ) s) = P.nonce.bind fun y => (unif Seed).bind fun op =>
      let v := eval (seen g) (commit P s.1.1 y op r)
      .pure (v.1, s.1, { s.2 with runs := update s.2.runs ℓ (some v.2) }) := by
    refine congrArg (P.nonce.bind ·) (funext fun y => congrArg ((unif Seed).bind ·) (funext fun op => ?_))
    exact (fixed_map _ _ _).trans ((congrArg _ (fixed_onRun _ hr c (noDraw_commit y op r) _)).trans (PMF.pure_map ..))
  have keep (err) : F (.error err, s.1, { s.2 with runs := update s.2.runs ℓ (some r) }) ≤ F' ((.error err, s.1, veil C s.2), e) := by
    rw [same_runs hr]; exact h _ s _ C inv
  simp only [boxHost, hv]
  rw [if_neg (c := (blankRun r).p ∈ (veil C s.2).corrupt) c, l, show (blankRun r).opened = r.opened from rfl]
  simp only [commit]
  rcases ho : r.opened with _ | k
  · exact (const_draws fun _ _ => keep _).trans (Eq.ge (avg_pure ..))
  dsimp only
  by_cases m : r.made < P.cap
  swap
  · rw [if_neg (c := (blankRun r).made < P.cap) m]
    simp only [if_neg m]
    exact (const_draws fun _ _ => keep _).trans (Eq.ge (avg_pure ..))
  rw [if_pos (c := (blankRun r).made < P.cap) m, boxed_bind,
    boxed_commitAt g (k := (blankRun r).made + 1) lt (Nat.succ_lt_succ m) _ _ _ _ fun u => by
      obtain ⟨x, hx, le⟩ := inv.used _ u
      obtain rfl : r = x := Option.some.inj (hr.symm.trans hx)
      exact Nat.not_succ_le_self _ le]
  simp only [if_pos m]
  refine two_draws fun y op => le_trans ?_ (Eq.ge (avg_pure ..))
  let d := (g (.inr (.nonce k.kid r.i, op))).1
  have := update_nonces r.nonces r.made (some ⟨y, op, d, none⟩)
  rw [Option.map_some, blankNonce, if_pos rfl] at this
  let r' : Run I.PK P.b := { r with opened := some k, nonces := update r.nonces r.made (some ⟨y, op, d, none⟩), made := r.made + 1 }
  refine close h s _ out r' _ _ _ _ ?_ (inv.put (r' := r') hr rfl (Nat.le_succ _) ⟨fun j le => ?_, fun n => nomatch n⟩
      (fun _ => ⟨fun n => (nomatch n), fun j x hx b => ?_⟩) (fun x hx => ?_)
      (fun x hx => upd_ne _ (fun t => hx (congrArg (·.1.val) t)) _) _)
  · simp only [r', blankRun, ho]
    rw [← this]
  · have le : r.made + 1 ≤ j := le
    exact (update_of_ne (by omega) _ r.nonces).trans (fine.1 j (by omega))
  · by_cases cj : j = r.made
    · subst cj
      obtain rfl := Option.some.inj ((update_self r.made _ r.nonces).symm.trans hx)
      unfold madeAt handle
      rw [dif_pos ⟨lt, Nat.succ_lt_succ m⟩]
      exact upd_self ..
    · exact (madeAt_congr fun y _ b => upd_ne _ (fun t => cj (by rw [t] at b; exact (Nat.succ_injective b).symm)) _).trans
        (has.2 j x ((update_of_ne cj _ r.nonces).symm.trans hx) b)
  · rcases List.mem_cons.1 hx with rfl | hx
    · exact .inr ⟨rfl, le_rfl⟩
    · exact .inl hx
theorem along_reveal (inv : Inv C s.2 e) (ℓ n salt ds sum ctx M) : Along g C (.reveal ℓ n salt ds sum ctx M) s e := by
  intro F F' _ h
  by_cases q : ∀ r, s.2.runs ℓ = some r → r.p ∈ s.2.corrupt
  · have : boxHost P I U (.reveal ℓ n salt ds sum ctx M) (s.1, veil C s.2) = pure (.error .state, s.1, veil C s.2) := by
      simp only [boxHost]; split
      next r hr => exact if_pos (veil_refused q r hr)
      · rfl
    rw [this]; simp only [Plan.step, host, refused q]
    exact (avg_pure ..).le.trans ((h _ s e C inv).trans (Eq.ge (avg_pure ..)))
  obtain ⟨r, hr, c, out, fine, has, hv⟩ := live inv q
  simp only [boxHost, hv, Plan.step, host]
  rw [if_neg (c := (blankRun r).p ∈ (veil C s.2).corrupt) c, boxed_bind, boxed_code, fixed_eval _ (noDraw_reveal ..), PMF.pure_map, PMF.pure_bind, fixed_map,
    Hop.via_bind, fixed_bind, fixed_onRun _ hr c (noDraw_reveal ..), PMF.pure_bind, Hop.via_pure, fixed_pure, PMF.pure_map, avg_pure]
  have op' := eval_reveal (a := s.1.1) (seen g) n salt ds sum ctx M r
  rcases reveal_pair s.1.1 (seen g) n salt ds sum ctx M r with ⟨err, a, b⟩ | ⟨y, op, cm, β, hn, a, b⟩ <;> rw [a, b]
  · rw [show boxed g _ _ = _ from boxed_pure .., avg_pure]
    exact close h s _ out r _ _ _ _ rfl (inv.same hr)
  · obtain ⟨k, ho⟩ : ∃ k, r.opened = some k := by
      rcases op' with ⟨_, n⟩ | ⟨k, -, -, ho, -⟩
      · rw [a] at n; cases n
      · exact ⟨k, ho⟩
    simp only [update_self, hr, show (blankRun r).opened = some k from ho, showNonceBox]
    rw [boxed_bind, boxed_notes, PMF.pure_bind, boxed_map, boxed_bind, boxed_showAt, PMF.pure_bind, has.2 n _ hn rfl,
      boxed_pure, PMF.pure_bind, avg_pure]
    let r' : Run I.PK P.b := { r with nonces := update r.nonces n (some ⟨y, op, cm, some β⟩), count := r.count + 1 }
    have inv' (log) : Inv C (State.mk s.2.keys s.2.corrupt (update s.2.runs ℓ (some r')) s.2.next log : State P I)
        (clear e ℓ (n + 1)) := by
      refine inv.put (r' := r') hr rfl le_rfl ⟨fun j le => ?_, fine.2⟩ (fun _ => ⟨fun o => ?_, fun j x hx b => ?_⟩)
        (fun x hx => .inl (clear_used e ℓ _ ▸ hx)) (fun x hx => clear_made _ _ _ (.inl hx)) _
      · exact (update_of_ne (fun t => by subst t; rw [fine.1 j le] at hn; cases hn) _ r.nonces).trans (fine.1 j le)
      · rw [show r'.opened = some k from ho] at o; cases o
      · by_cases cj : j = n
        · subst cj
          obtain rfl := Option.some.inj ((update_self j _ r.nonces).symm.trans hx)
          cases b
        · exact (madeAt_congr fun y _ b => clear_made _ _ _ (.inr (by omega))).trans
            (has.2 j x ((update_of_ne cj _ r.nonces).symm.trans hx) b)
    have e₁ := update_nonces r.nonces n (some ⟨y, op, cm, some β⟩)
    rw [Option.map_some, blankNonce, if_neg (by simp)] at e₁
    have e₂ : ({ blankRun r with
        nonces := update (update (blankRun r).nonces n (some ⟨0, 0, cm, some β⟩)) n (some ⟨y, op, cm, some β⟩)
        count := r.count + 1 } : Run I.PK P.b) = blankRun r' := by
      rw [update_idem]
      exact congrArg (fun ns => ({ blankRun r with nonces := ns, count := r.count + 1 } : Run I.PK P.b)) e₁
    have fin := close h s (.ok op) out r' _ s.2.next
      (match r.vouch s.1.1 with | some v => (r.p, v, formatted ctx M) :: s.2.log | none => s.2.log) _ e₂ (inv' _)
    refine le_trans (le_of_eq ?_) (fin.trans (le_of_eq ?_))
    · refine congrArg F (Prod.ext rfl (Prod.ext rfl ?_))
      dsimp only
      generalize hv : (some _ >>= Run.vouch s.1.1) = vo
      rw [show r.vouch s.1.1 = vo from hv]
      cases vo <;> rfl
    · simp only [Held.put, Run.vouch, blankRun, ho]; rfl
theorem along_corrupt (good : s.2.Good) (inv : Inv C s.2 e) (p) : Along g C (.corrupt p) s e := by
  intro F F' _ h
  let l := (List.range s.2.next).filter fun ℓ => p ∉ s.2.corrupt ∧ ∃ r, s.2.runs ℓ = some r ∧ r.p = p
  have same : ((List.range (veil C s.2).next).filter fun ℓ => p ∉ (veil C s.2).corrupt ∧
      ∃ r, (veil C s.2).runs ℓ = some r ∧ r.p = p) = l := by
    refine List.filter_congr fun ℓ _ => decide_eq_decide.2 (and_congr Iff.rfl ?_)
    rcases hr : s.2.runs ℓ with _ | r
    · simp [show (veil C s.2).runs ℓ = none from veil_none hr]
    · obtain ⟨r', a, b⟩ := veil_some (C := C) hr
      simp [show (veil C s.2).runs ℓ = some r' from a, b]
  have mem {ℓ} : ℓ ∈ l ↔ p ∉ s.2.corrupt ∧ ∃ r, s.2.runs ℓ = some r ∧ r.p = p := by
    simp only [l, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨fun m => m.2, fun m => ⟨by obtain ⟨-, r, hr, -⟩ := m; exact (good ℓ r hr).1, m⟩⟩
  obtain ⟨e', he, u, m⟩ := show_runs (D := C) (e := e) g s.1 (t := s.2) l (List.nodup_range.filter _) fun ℓ hℓ => by
    obtain ⟨c, r, hr, rfl⟩ := mem.1 hℓ
    obtain ⟨f, -, i, has⟩ := inv.run ℓ r hr
    exact ⟨fun k => c (i.1 k), r, hr, f, has fun k => c (i.1 k)⟩
  simp only [boxHost]
  rw [same, boxed_bind, he, PMF.pure_bind, plain, boxed_code]
  rcases hk : s.2.keys[p]? with _ | k
  · have nil : l = [] := List.eq_nil_iff_forall_not_mem.2 fun ℓ hℓ => by
      obtain ⟨-, r, hr, rfl⟩ := mem.1 hℓ
      have := (inv.run ℓ r hr).2.1
      rw [hk] at this; cases this
    simp only [Plan.step, host, veil, hk]
    refine (avg_pure ..).le.trans (le_trans ?_ ((Hop.avg_map ..).trans (avg_pure ..)).ge)
    refine h _ s e' (C ∪ {ℓ | ℓ ∈ l}) ?_
    have : C ∪ {ℓ | ℓ ∈ l} = C := by simp [nil]
    rw [this]
    exact ⟨inv.lt, u ▸ inv.used, fun ℓ r hr => by
      obtain ⟨a, b, c, d⟩ := inv.run ℓ r hr
      exact ⟨a, b, c, fun n => (d n).congr fun x _ => m x (by simp [nil])⟩⟩
  · have iff (ℓ r) (hr : s.2.runs ℓ = some r) : ℓ ∈ C ∪ {ℓ | ℓ ∈ l} ↔ r.p ∈ p :: s.2.corrupt := by
      rw [Set.mem_union, Set.mem_ofPred_eq, mem, (inv.run ℓ r hr).2.2.1, List.mem_cons, hr]
      by_cases c : r.p = p
      · simp [c, Classical.em]
      · simp [c]
    have runs (ℓ) : (veilRuns (C ∪ {ℓ | ℓ ∈ l}) s.2.runs ℓ).filter (·.p = p) = (s.2.runs ℓ).filter (·.p = p) := by
      rcases hr : s.2.runs ℓ with _ | r
      · rw [veil_none hr]
      · by_cases c : r.p = p
        · rw [veil_in _ ((iff ℓ r hr).2 (c ▸ List.mem_cons_self)), hr]
        · obtain ⟨r', a, b⟩ := veil_some (C := C ∪ {ℓ | ℓ ∈ l}) hr
          simp [a, Option.filter, b, c]
    simp only [Plan.step, host, veil, hk, runs]
    refine (avg_pure ..).le.trans (le_trans ?_ ((Hop.avg_map ..).trans (avg_pure ..)).ge)
    refine h _ (s.1, { s.2 with corrupt := p :: s.2.corrupt }) e' (C ∪ {ℓ | ℓ ∈ l}) ?_
    refine ⟨fun ℓ hℓ => hℓ.elim (inv.lt ℓ) fun k => ?_, u ▸ inv.used, fun ℓ r hr => ?_⟩
    · obtain ⟨-, r, hr, -⟩ := mem.1 k; exact (good ℓ r hr).1
    · obtain ⟨a, b, -, d⟩ := inv.run ℓ r hr
      exact ⟨a, b, iff ℓ r hr, fun n => (d fun k => n (.inl k)).congr fun x hx => m x fun k => n (.inr (hx ▸ k))⟩
theorem along (good : s.2.Good) (nb : s.2.next ≤ U) (inv : Inv C s.2 e) (x : Move P I) : Along g C x s e := by
  cases x with
  | point x => exact along_point g inv x
  | offer p L i => exact along_offer g good inv p L i
  | «open» => exact along_open g inv _ _ _ _ _ _
  | commit => exact along_commit g good nb inv _
  | reveal => exact along_reveal g inv _ _ _ _ _ _ _
  | corrupt p => exact along_corrupt g good inv p
  | _ => exact along_plain g inv trivial
end Nilas.Steps.Early
