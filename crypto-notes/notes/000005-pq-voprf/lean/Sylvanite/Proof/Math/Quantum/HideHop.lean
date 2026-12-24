import Sylvanite.Proof.Math.Quantum.HideDefs
import Sylvanite.Proof.Math.Quantum.Equiv
import Sylvanite.Proof.Math.Quantum.HybridTwo
import Sylvanite.Proof.Math.Quantum.Block
/-! Hiding the pending points, for a fixed table. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum.Hide
open Hidden (fill show_ Cons)
variable {Q : Type} {R : Q → Type} {J : Type} {N : J → Type} [Fintype J] [DecidableEq J]
  [∀ j, Fintype (N j)] [∀ j, Nonempty (N j)] {G : Hide R N}
  [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {M : Reg Q} {α : Type}

theorem get_filterMap {K : Type} {F F' : K → Option (Σ q, R q)} {q : Q}
    (h : ∀ k, F k = F' k ∨ F' k = none ∧ ∀ e, F k = some e → e.1 ≠ q) (l : List K) :
    Log.get (l.filterMap F) q = Log.get (l.filterMap F') q := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    rcases h k with e | ⟨e, e'⟩
    · cases h' : F' k with
      | none => simp only [List.filterMap_cons, e, h', ih]
      | some x =>
        simp only [List.filterMap_cons, e, h']
        obtain ⟨c, r⟩ := x
        by_cases hc : q = c
        · subst hc; rw [Log.get_cons_self, Log.get_cons_self]
        · rw [Log.get_cons_ne hc, Log.get_cons_ne hc, ih]
    · cases h' : F k with
      | none => simp only [List.filterMap_cons, e, h', ih]
      | some x =>
        simp only [List.filterMap_cons, e, h']
        obtain ⟨c, r⟩ := x
        rw [Log.get_cons_ne (e' _ h').symm, ih]

theorem Known.read {γ : Type} {ρ : Hidden.Part N} {e : (∀ j, N j) → γ} (h : Known ρ e) {ω}
    (hω : Cons ρ ω) (ω') : e (fill ρ ω') = e ω := by rw [h ω' ω, hω.fill_eq]

theorem all_get {s : G.St} {ω} (hω : Cons s.ρ ω) {q : Q} (h : ¬ s.Pending ω q) :
    (s.all ω).get q = s.shown.get q := by
  refine get_filterMap (fun k => ?_) _
  cases e : s.ent k with
  | none => exact .inl rfl
  | some x =>
    by_cases hk : Known s.ρ x.e
    · exact .inl (by simp [hk, hk.read hω])
    · refine .inr ⟨by simp [hk], ?_⟩
      rintro _ ⟨rfl⟩ e'
      exact h ⟨k, x, e, hk, e'⟩

theorem get_append_congr {T T' : Log Q R} {q : Q} (h : T.get q = T'.get q) (L : Log Q R) :
    Log.get (T ++ L) q = Log.get (T' ++ L) q := by
  simp only [Log.get, List.dlookup_append] at h ⊢; rw [h]

theorem cquery_at {L L' : Log Q R} {q : Query R M} {b : Bas R M}
    (h : ∀ c, q.at' b.1 = some c → L.get c = L'.get c) (ψ) : cquery L q ψ b = cquery L' q ψ b := by
  have ht : target L q b.1 = target L' q b.1 := target_congr rfl h
  have hc : ∀ φ db, ctrl L q φ (b.1, db) = ctrl L' q φ (b.1, db) := fun φ db => by
    rw [ctrl_apply, ctrl_apply, src_congr (L' := L') (b' := (b.1, db)) rfl fun c e => by
      simp [view, h c e]]
  cases e : target L q b.1 with
  | none => rw [cquery_of_none e, cquery_of_none (ht ▸ e)]; exact hc ..
  | some x => rw [cquery_of_some e, cquery_of_some (ht ▸ e)]; exact swap_congr fun o => hc ..

theorem cquery_off {L L' : Log Q R} {q : Query R M} {P : Q → Prop}
    (h : ∀ c, ¬ P c → L.get c = L'.get c) (ψ) :
    cquery L q (proj (fun b => ¬ ∃ c, q.at' b.1 = some c ∧ P c) ψ) =
      cquery L' q (proj (fun b => ¬ ∃ c, q.at' b.1 = some c ∧ P c) ψ) := by
  rw [cquery_proj fun b b' e _ => by rw [e], cquery_proj fun b b' e _ => by rw [e]]
  funext b
  by_cases hb : ∃ c, q.at' b.1 = some c ∧ P c
  · simp [proj, hb]
  · simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, hb, not_false_eq_true, if_true]
    exact cquery_at (fun c e => h c fun hp => hb ⟨c, e, hp⟩) ψ

/-- A read of an input that no database holds draws a uniform value. -/
theorem cread_empty {q : Q} {L : Log Q R} {f : R q → Vec (Bas R M) → ℝ≥0∞} (hf : ∀ r, Eff (f r))
    {φ : Vec (Bas R M)} (h : ∀ b : Bas R M, view L b.2 q ≠ none → φ b = 0) :
    wp (cread q L) (fun o => f o.1) φ = Ex (unif R q) fun r => f r φ := by
  unfold cread
  split
  · next r e =>
    have : φ = 0 := funext fun b => h b (by simp [view_of_get e])
    have z : ∀ r, f r 0 = 0 := fun r => le_zero_iff.1 (((hf r).le 0).trans (by simp [nsq]))
    simp [this, wp, z, Ex]
  · next e =>
    rw [wp_map]
    split_ifs with hq
    · rw [wp_measure, Ex, tsum_fintype]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [LinearMap.comp_apply, take_swap_empty (x := ⟨q, hq⟩)
        (fun b hb => h b (by rwa [view_of_none ⟨q, hq⟩ e])), (hf r).smul, enorm_neg, enorm_vec_some,
        PMF.uniformOfFintype_apply]
    · rw [wp_coin]

theorem ex_equiv {A D : Type} [Fintype A] [Nonempty A] [Fintype D] [Nonempty D] (e : A ≃ D)
    (f : D → ℝ≥0∞) :
    (Ex (PMF.uniformOfFintype A) fun a => f (e a)) = Ex (PMF.uniformOfFintype D) f := by
  simp only [Ex, PMF.uniformOfFintype_apply, Fintype.card_congr e]
  exact e.tsum_eq fun d => _ * f d

theorem sub_map {B β γ : Type} [Fintype B] {m : KProg B β} (h : Sub m) (g : β → γ) :
    Sub (g <$> m) := h.bind fun _ => .pure _

theorem readT_sub (T : Log Q R) (q L) : Sub (readT (M := M) T q L) := by
  unfold readT; split
  · exact .pure _
  · exact co_sub (.inr (.ask q)) L

theorem act_sub {σ : Type} (I : Instr M.W) (s : σ) : Sub (B := Bas R M)
    (.query ⟨I.n, fun j => onW (I.K j)⟩ fun j => .pure (j, s)) := by
  have := co_sub (R := R) (M := M) (.inl (.act I)) []
  cases this with | query _ _ h _ => exact .query _ _ h fun _ => .pure _

theorem apply_sub (L : Log Q R) (q : Query R M) : Sub (apply (cquery L q)) :=
  .query _ _ (fun ψ => by simp [nsq_cquery]) fun _ => .pure _

theorem coin_sub {B β : Type} [Fintype B] (p : PMF β) : Sub (B := B) (Comp.coin p) :=
  .sample _ _ fun _ => .pure _

theorem realK_sub (ω : ∀ j, N j) (x : Op R M ⊕ G.X) (s) : Sub (realK ω x s) := by
  rcases x with (I | q) | (q | ⟨A, h⟩ | ⟨k, x⟩ | φ)
  · exact act_sub ..
  · exact sub_map (apply_sub ..) _
  · exact sub_map (readT_sub ..) _
  · exact .pure _
  · simp only [realK]; split_ifs
    · exact .pure _
    · exact sub_map (co_sub (.inr (.ask _)) _) _
  · exact .pure _

theorem idealK_sub (rev) (x : Op R M ⊕ G.X) (s) : Sub (idealK rev x s) := by
  rcases x with (I | q) | (q | ⟨A, h⟩ | ⟨k, x⟩ | φ)
  · exact act_sub ..
  · exact sub_map (apply_sub ..) _
  · exact sub_map (readT_sub ..) _
  · exact sub_map (coin_sub _) _
  · simp only [idealK]; split_ifs
    · exact .pure _
    · exact sub_map (coin_sub _) _
    · exact sub_map (sub_map (co_sub (.inr (.ask _)) _) _) _
  · exact .pure _

theorem always_map {B β γ : Type} [Fintype B] (m : KProg B β) {g : β → γ} {P : γ → Vec B → Prop}
    (h : ∀ a φ, P (g a) φ) (ψ) : Always (g <$> m) P ψ := by
  induction m generalizing ψ with
  | pure a => exact h ..
  | query i k ih => exact fun j => ih j _
  | sample p k ih => exact fun b _ => ih b _

theorem bet_ρ (s : G.St) (φ) : (s.bet φ).ρ = s.ρ := by unfold St.bet; split_ifs <;> rfl

theorem ideal_inv (ω : ∀ j, N j) (x : Op R M ⊕ G.X) (s : G.St × Log Q R) (ψ)
    (h : G.Ok s.1.ρ ∧ Cons s.1.ρ ω) :
    Always (idealK (eager ω) x s) (fun o _ => G.Ok o.2.1.ρ ∧ Cons o.2.1.ρ ω) ψ := by
  rcases x with (I | q) | (q | ⟨A, hA⟩ | ⟨k, x⟩ | φ)
  · exact fun _ => h
  · exact always_map _ (fun _ _ => h) _
  · exact always_map _ (fun _ _ => h) _
  · intro b hb
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hb
    refine ⟨hA _ _ h.1, fun j v e => ?_⟩
    simp only [show_] at e
    split_ifs at e
    · exact Option.some.inj e
    · exact h.2 j v e
  · simp only [idealK]; split_ifs
    · exact h
    · exact always_map _ (fun _ _ => h) _
    · exact always_map _ (fun _ _ => h) _
  · show G.Ok (s.1.bet φ).ρ ∧ Cons (s.1.bet φ).ρ ω
    rwa [bet_ρ]

theorem dev_of_eq {B β : Type} [Fintype B] {m m' : KProg B β} {ψ d}
    (h : ∀ f, wp m f ψ = wp m' f ψ) : Dev m m' ψ d ∧ Dev m' m ψ d :=
  ⟨fun f _ => by rw [h]; exact le_self_add, fun f _ => by rw [h]; exact le_self_add⟩

theorem dev_both {B β : Type} [Fintype B] {m m' : KProg B β} (hm : Sub m) (hm' : Sub m')
    (p : B → Prop) (ψ) {d} (hd : rt (4 * nsq (proj p ψ)) ≤ d)
    (h : ∀ f : β → Vec B → ℝ≥0∞, (∀ a, Eff (f a)) →
      wp m f (proj (fun b => ¬ p b) ψ) = wp m' f (proj (fun b => ¬ p b) ψ)) :
    Dev m m' ψ d ∧ Dev m' m ψ d :=
  ⟨fun f hf => (Two.dev_split hm hm' p ψ h f hf).trans (add_le_add le_rfl hd), fun f hf =>
    (Two.dev_split hm' hm p ψ (fun f hf => (h f hf).symm) f hf).trans (add_le_add le_rfl hd)⟩

theorem cread_cast {D : Type} {q q' : Q} (e : R q ≃ D) (e' : R q' ≃ D) [Nonempty D]
    (h : ∀ d, (⟨q, e.symm d⟩ : Σ q, R q) = ⟨q', e'.symm d⟩) (L : Log Q R) :
    ((fun o => e o.1) <$> cread (M := M) q L) = (fun o => e' o.1) <$> cread q' L := by
  obtain rfl : q = q' := congrArg Sigma.fst (h (Classical.arbitrary _))
  obtain rfl : e = e' := Equiv.symm_bijective.injective (Equiv.ext fun d => by simpa using h d)
  rfl

theorem step_dev (ω : ∀ j, N j) (x : Op R M ⊕ G.X) (s : G.St × Log Q R) (ψ)
    (h : G.Ok s.1.ρ ∧ Cons s.1.ρ ω) :
    Dev (realK ω x s) (idealK (eager ω) x s) ψ (rt (4 * pend ω x s ψ) + rt (4 * hit ω x s ψ)) ∧
    Dev (idealK (eager ω) x s) (realK ω x s) ψ (rt (4 * pend ω x s ψ) + rt (4 * hit ω x s ψ)) := by
  have hr := realK_sub ω x s
  have hi := idealK_sub (eager ω) x s
  rcases x with (I | q) | (q | ⟨A, hA⟩ | ⟨k, x⟩ | φ)
  · exact dev_of_eq fun _ => rfl
  · refine dev_both hr hi _ ψ le_self_add fun f _ => ?_
    simp only [realK, idealK, wp_map, wp_apply]
    rw [cquery_off fun c hc => get_append_congr (all_get h.2 hc) _]
  · by_cases hp : s.1.Pending ω q
    · refine dev_both hr hi (fun _ => True) ψ ?_ fun f hf => ?_
      · have : proj (fun _ => True) ψ = ψ := by funext b; simp [proj]
        rw [this]; simp only [pend, hp, if_true]; exact le_self_add
      · have : proj (fun _ => ¬ True) ψ = 0 := by funext b; simp [proj]
        have z : nsq (0 : Vec (Bas R M)) = 0 := by simp [nsq]
        rw [this, le_zero_iff.1 (((Eff.wp hr hf).le 0).trans z.le),
          le_zero_iff.1 (((Eff.wp hi hf).le 0).trans z.le)]
    · refine dev_of_eq fun f => ?_
      simp only [realK, idealK, readT, all_get h.2 hp]
  · refine dev_of_eq fun f => ?_
    simp only [idealK, wp_map, wp_coin, eager, ex_pure]; rfl
  · by_cases hk : (s.1.ent k).isSome
    · exact dev_of_eq fun f => by simp only [realK, idealK, hk, if_true]
    by_cases hs : G.Spread s.1.ρ x.pt
    · refine dev_both hr hi (fun b => view s.2 b.2 (x.pt ω) ≠ none) ψ ?_ fun f hf => ?_
      · simp only [hit, Option.not_isSome_iff_eq_none.1 hk, hs, and_self, if_true]
        exact le_add_self
      · simp only [realK, idealK, hk, hs, if_true, Bool.false_eq_true, if_false, wp_map, wp_coin]
        rw [cread_empty (f := fun r => f (x.eq ω r, s.1.put (x.ent (x.eq ω r)), s.2))
          (fun _ => hf _) fun b hb => by simp [proj, hb]]
        exact ex_equiv (x.eq ω) fun d => f (d, s.1.put (x.ent d), s.2) _
    · refine dev_of_eq fun f => ?_
      simp only [realK, idealK, hk, hs, Bool.false_eq_true, if_false]
      rw [cread_cast _ (x.eq ω) fun d => ((x.dich _ h.1).resolve_right hs d).read h.2 _]
      simp only [wp_map]
  · exact dev_of_eq fun _ => rfl

theorem tot_cmul {B X σ : Type} {RX : X → Type} [Fintype B] (h : ∀ x, σ → KProg B (RX x × σ))
    (a : ℝ≥0∞) (e : X → σ → Vec B → ℝ≥0∞) (c : Comp X RX α) (s ψ) :
    tot h (fun x s ψ => a * e x s ψ) c s ψ = a * tot h e c s ψ := by
  induction c generalizing s ψ with
  | pure a => simp [tot]
  | query x k ih => simp only [tot, ih, Two.wp_cmul, mul_add]
  | sample p k ih => simp only [tot, ih, ← ENNReal.tsum_mul_left, mul_left_comm]

/-- Both directions, for every table `ω`. -/
theorem hop (ω : ∀ j, N j) {c : Prog R M G.X G.XR α} {T n : ℕ}
    (hT : c.Cost (weight 1 G.wAsk) T) (hn : c.Cost (weight 0 G.wHide) n)
    {f : α × G.St × Log Q R → Vec (Bas R M) → ℝ≥0∞} (hf : ∀ a, Eff (f a))
    {s : G.St × Log Q R} (hs : G.Ok s.1.ρ) (hω : Cons s.1.ρ ω) (ψ) :
    let d := 2 * rt (T * tot (idealK (eager ω)) (pend ω) c s ψ) +
      2 * rt (n * tot (idealK (eager ω)) (hit ω) c s ψ)
    rt (wp (c.sim (realK ω) s) f ψ) ≤ rt (wp (c.sim (idealK (eager ω)) s) f ψ) + d ∧
    rt (wp (c.sim (idealK (eager ω)) s) f ψ) ≤ rt (wp (c.sim (realK ω) s) f ψ) + d := by
  have e : ∀ (a t : ℝ≥0∞), rt (a * (4 * t)) = 2 * rt (a * t) := fun a t => by
    rw [mul_left_comm, rt_mul, show (4 : ℝ≥0∞) = 2 ^ 2 by norm_num, rt_of_sq]
  have := Two.hybrid (realK_sub ω) (fun s => G.Ok s.1.ρ ∧ Cons s.1.ρ ω) _ _
    (fun x s ψ => 4 * pend ω x s ψ) (fun x s ψ => 4 * hit ω x s ψ) ?_ ?_ (ideal_inv ω) (step_dev ω)
    hT hn hf ⟨hs, hω⟩ ψ
  · simpa only [tot_cmul, e] using this
  · rintro ((I | q) | (q | ⟨A, hA⟩ | ⟨k, x⟩ | φ)) s ψ hw <;> simp [pend, weight, wAsk] at hw ⊢
    rintro ⟨k, x, -, -, rfl⟩
    simp [x.key] at hw
  · rintro ((I | q) | (q | ⟨A, hA⟩ | ⟨k, x⟩ | φ)) s ψ hw <;> simp [hit, weight, wHide] at hw ⊢

end Sylvanite.Quantum.Hide
