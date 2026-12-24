import Sylvanite.Proof.Math.Protocol.Omu.IdealDefs
/-! The total weight of the bets of the ideal game. -/
open ENNReal
namespace Sylvanite.Suite
open Params Hidden
variable {S : Suite} {ω : S.Ω} {α β : Type}

/-- Every run of `c` returns some `a` after adding a weight of at most `w`, with `P a w`. -/
def Tr (ω : S.Ω) (c : S.MB α) (P : α → ℝ≥0∞ → Prop) : Prop :=
  ∀ bs, ∀ o ∈ (c.run (hb ω) bs).support, ∃ w, P o.1 w ∧ o.2.wt ≤ bs.wt + w

namespace Tr
theorem pure {a : α} {P : α → ℝ≥0∞ → Prop} (h : P a 0) : Tr ω (Pure.pure a) P := by
  intro bs o ho; simp at ho; subst ho; exact ⟨0, h, by simp⟩

theorem bind {c : S.MB α} {f : α → S.MB β} {Q : α → ℝ≥0∞ → Prop} {P : β → ℝ≥0∞ → Prop}
    (hc : Tr ω c Q) (hf : ∀ a w, Q a w → Tr ω (f a) fun b w' => P b (w + w')) :
    Tr ω (c >>= f) P := by
  intro bs o ho
  rw [Comp.run_bind, PMF.mem_support_bind_iff] at ho
  obtain ⟨o₁, h₁, h₂⟩ := ho
  obtain ⟨w, hq, hw⟩ := hc bs o₁ h₁
  obtain ⟨w', hp, hw'⟩ := hf _ _ hq _ o h₂
  exact ⟨w + w', hp, hw'.trans (by rw [← add_assoc]; gcongr)⟩

theorem mono {c : S.MB α} {Q P : α → ℝ≥0∞ → Prop} (hc : Tr ω c Q) (h : ∀ a w, Q a w → P a w) :
    Tr ω c P := fun bs o ho => let ⟨w, hq, hw⟩ := hc bs o ho; ⟨w, h _ _ hq, hw⟩

theorem map {c : S.MB α} {f : α → β} {P : β → ℝ≥0∞ → Prop}
    (hc : Tr ω c fun a w => P (f a) w) : Tr ω (f <$> c) P := by
  rw [Comp.map_def]
  exact hc.bind fun a w h => pure (by simpa using h)

theorem coin {p : PMF α} {P : α → ℝ≥0∞ → Prop} (h : ∀ a ∈ p.support, P a 0) :
    Tr ω (Comp.coin p) P := by
  intro bs o ho
  rw [Comp.run_coin, PMF.mem_support_map_iff] at ho
  obtain ⟨a, ha, rfl⟩ := ho
  exact ⟨0, h a ha, by simp⟩

theorem coin_bind {p : PMF α} {f : α → S.MB β} {P : β → ℝ≥0∞ → Prop}
    (h : ∀ a ∈ p.support, Tr ω (f a) P) : Tr ω (Comp.coin p >>= f) P :=
  (coin (P := fun a w => a ∈ p.support ∧ w = 0) fun _ ha => ⟨ha, rfl⟩).bind fun a w hw => by
    simpa [hw.2] using h a hw.1

theorem reveal_bind {A : Set S.J} {f : Part S.JM → S.MB β} {P : β → ℝ≥0∞ → Prop}
    (h : ∀ ρ, Tr ω (f ρ) P) : Tr ω (reveal A >>= f) P := by
  refine bind (Q := fun _ w => w = 0) (fun bs o ho => ?_) fun a w hw => by simpa [hw] using h a
  simp [reveal, hb] at ho; subst ho; exact ⟨0, rfl, by simp⟩

theorem bet_bind {φ : S.Ω → Prop} {v : ℝ≥0∞} {f : Unit → S.MB β} {P : β → ℝ≥0∞ → Prop}
    (h : Tr ω (f ()) fun b w => P b (v + w)) : Tr ω (bet φ v >>= f) P := by
  refine bind (Q := fun _ w => w = v) (fun bs o ho => ?_) fun a w hw => by simpa [hw] using h
  simp only [bet, Comp.run_ask, hb, PMF.support_pure, Set.mem_singleton_iff] at ho
  subst ho
  refine ⟨v, rfl, ?_⟩
  dsimp only; split_ifs <;> simp
end Tr

variable (ε₁ εT : ℝ≥0∞)

theorem tr_revT (n kid tag) : Tr ω (revT εT n kid tag) fun _ w => w ≤ n * εT :=
  .reveal_bind fun _ => .bet_bind <| .reveal_bind fun _ => .pure (by simp)

theorem tr_revX (n kid tag input) : Tr ω (revX ε₁ n kid tag input) fun _ w => w ≤ n * ε₁ :=
  .reveal_bind fun _ => .bet_bind <| .reveal_bind fun _ => .pure (by simp)

theorem tr_h2I (n kid tag input F) : Tr ω (h2I ε₁ εT n kid tag input F)
    fun _ w => w ≤ (S.P.l : ℝ≥0∞)⁻¹ + n * (ε₁ + εT) :=
  (tr_revT εT n kid tag).bind fun _ w hw => (tr_revX ε₁ n kid tag input).bind fun _ w' hw' =>
    .reveal_bind fun _ => .bet_bind <| .reveal_bind fun _ => .pure <|
      calc w + (w' + (_ + 0)) ≤ n * εT + (n * ε₁ + ((S.P.l : ℝ≥0∞)⁻¹ + 0)) := by gcongr
        _ = _ := by ring

theorem tr_checkI (n kid tag input out) : Tr ω (checkI ε₁ εT n kid tag input out)
    fun _ w => w ≤ (Fintype.card S.H.Out : ℝ≥0∞)⁻¹ + n * (ε₁ + εT) := by
  refine (tr_revT εT n kid tag).bind fun r w hw => ?_
  have key : ∀ w' v : ℝ≥0∞, w' ≤ n * ε₁ → v ≤ (Fintype.card S.H.Out : ℝ≥0∞)⁻¹ →
      w + (w' + v) ≤ (Fintype.card S.H.Out : ℝ≥0∞)⁻¹ + n * (ε₁ + εT) := fun w' v h h' =>
    calc w + (w' + v) ≤ n * εT + (n * ε₁ + (Fintype.card S.H.Out : ℝ≥0∞)⁻¹) := by gcongr
      _ = _ := by ring
  dsimp only
  split
  · refine (tr_revX ε₁ n kid tag input).bind fun _ w' hw' => .reveal_bind fun ρ => ?_
    split
    · exact .reveal_bind fun _ => .pure (key w' 0 hw' zero_le)
    · exact .bet_bind <| .pure (key w' _ hw' (by simp))
  · exact .pure (by simpa using key 0 0 zero_le zero_le)

open Classical in
/-- Check-hash entries for ciphertexts on which the server has not hashed yet. -/
noncomputable def pendAll (kid : S.H.Kid) (L : Log S.HQ S.HR)
    (hon : S.H.Tag → S.P.Ct → Option ((S.Ω → S.Key) × S.H.Dig)) : ℕ :=
  L.countP fun x => ∃ tag ct y c, x.1 = .hc kid tag ct y c ∧ hon tag ct = none

theorem pendAll_ro {kid q} {L : Log S.HQ S.HR} {hon} {o} (ho : o ∈ (roH q L).support) :
    pendAll kid o.2 hon ≤ pendAll kid L hon + 1 ∧
    ((¬ ∃ tag ct y c, q = .hc kid tag ct y c ∧ hon tag ct = none) →
      pendAll kid o.2 hon = pendAll kid L hon) := by
  rcases mem_support_ro _ ho with ⟨-, e⟩ | ⟨-, -, e⟩ <;> rw [e]
  · simp
  · simp only [pendAll, List.countP_cons]
    refine ⟨by split_ifs <;> simp, fun h => ?_⟩
    rw [if_neg (by simpa using h)]; simp

theorem pendAll_set (kid) (L : Log S.HQ S.HR) (hon) (tag ct e) :
    pendAll kid L (fun t' c => if t' = tag ∧ c = ct then some e else hon t' c)
      + (if hon tag ct = none then pend L kid tag ct else 0) ≤ pendAll kid L hon := by
  induction L with
  | nil => simp [pendAll, pend]
  | cons x L ih =>
    simp only [pendAll, pend, List.countP_cons, decide_eq_true_eq] at ih ⊢
    by_cases h1 : ∃ y c, x.1 = .hc kid tag ct y c
    · obtain ⟨y, c, h1⟩ := h1
      by_cases hh : hon tag ct = none <;> simp [h1, hh] at ih ⊢ <;> omega
    · have : (∃ tag' ct' y c, x.1 = .hc kid tag' ct' y c ∧
          (if tag' = tag ∧ ct' = ct then some e else hon tag' ct') = none) →
          ∃ tag' ct' y c, x.1 = .hc kid tag' ct' y c ∧ hon tag' ct' = none := by
        rintro ⟨t, c', y, c, h, h'⟩
        split_ifs at h'
        exact ⟨t, c', y, c, h, h'⟩
      rw [if_neg h1]
      split_ifs at ih ⊢ <;> first | omega | exact absurd (this ‹_›) ‹_›

theorem lazyQ_spec {q : S.Q} {s : S.ExtState} {o} (ho : o ∈ (lazyQ q s).support) (kid hon) :
    o.2.cnt = s.cnt ∧ pendAll kid o.2.logs.1 hon ≤ pendAll kid s.logs.1 hon + 1 ∧
    ((¬ ∃ tag ct y c, q = .inl (.hc kid tag ct y c) ∧ hon tag ct = none) →
      pendAll kid o.2.logs.1 hon = pendAll kid s.logs.1 hon) := by
  rw [lazyQ, PMF.mem_support_map_iff] at ho
  obtain ⟨o, ho, rfl⟩ := ho
  refine ⟨rfl, ?_⟩
  rcases q with q | q
  · rw [rom, sumH, PMF.mem_support_map_iff] at ho
    obtain ⟨o, ho, rfl⟩ := ho
    refine ⟨(pendAll_ro ho).1, fun h => (pendAll_ro ho).2 ?_⟩
    rintro ⟨t, c, y, c', rfl, h'⟩
    exact h ⟨t, c, y, c', rfl, h'⟩
  · rw [rom, sumH, PMF.mem_support_map_iff] at ho
    obtain ⟨o, ho, rfl⟩ := ho
    simp

/-- The weight set aside for the pending entries. -/
noncomputable def resv (k : S.Pub) (t : S.IState) : ℝ≥0∞ :=
  pendAll k.kid t.s.logs.1 t.hon * (S.P.l : ℝ≥0∞)⁻¹

/-- What `a` hash, `e` evaluation and `b` verification queries may cost. -/
def Step (k : S.Pub) (T a e b : ℕ) (t t' : S.IState) (w : ℝ≥0∞) : Prop :=
  w + resv k t' ≤ resv k t + a * (S.P.l : ℝ≥0∞)⁻¹ + b * (Fintype.card S.H.Out : ℝ≥0∞)⁻¹
      + (a + e + b : ℕ) * (T * (ε₁ + εT)) ∧
    t'.n ≤ t.n + (a + e + b) ∧ ∀ tag, t'.s.cnt tag ≤ t.s.cnt tag + e

variable {ε₁ εT}
theorem Step.trans {k : S.Pub} {T a e b a' e' b' : ℕ} {t t' t'' w w'}
    (h : Step ε₁ εT k T a e b t t' w) (h' : Step ε₁ εT k T a' e' b' t' t'' w') :
    Step ε₁ εT k T (a + a') (e + e') (b + b') t t'' (w + w') := by
  refine ⟨?_, by have := h.2.1; have := h'.2.1; omega,
    fun tag => by have := h.2.2 tag; have := h'.2.2 tag; omega⟩
  calc w + w' + resv k t'' = w + (w' + resv k t'') := add_assoc ..
    _ ≤ w + (resv k t' + a' * (S.P.l : ℝ≥0∞)⁻¹ + b' * (Fintype.card S.H.Out : ℝ≥0∞)⁻¹
      + (a' + e' + b' : ℕ) * (T * (ε₁ + εT))) := add_le_add le_rfl h'.1
    _ = w + resv k t' + (a' * (S.P.l : ℝ≥0∞)⁻¹ + b' * (Fintype.card S.H.Out : ℝ≥0∞)⁻¹
      + (a' + e' + b' : ℕ) * (T * (ε₁ + εT))) := by ring
    _ ≤ _ := (add_le_add_left h.1 _).trans (le_of_eq (by push_cast; ring))

theorem Step.refl {k : S.Pub} {T a e b : ℕ} {t} : Step ε₁ εT k T a e b t t 0 :=
  ⟨by rw [zero_add, add_assoc, add_assoc]; exact le_self_add, by omega, fun _ => by omega⟩

theorem step_hash {k : S.Pub} {T : ℕ} {t t' : S.IState} {w} (hT : t.n ≤ T)
    (hw : w + resv k t' ≤ resv k t + ((S.P.l : ℝ≥0∞)⁻¹ + t.n * (ε₁ + εT)))
    (hn : t'.n = t.n + 1) (hc : t'.s.cnt = t.s.cnt) : Step ε₁ εT k T 1 0 0 t t' w :=
  ⟨hw.trans (by simp only [Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, add_zero, add_assoc]
                gcongr), by omega, fun _ => by simp [hc]⟩

theorem step_eval {k : S.Pub} {T : ℕ} {t t' : S.IState} {w w'} (hT : t.n ≤ T)
    (hw : w ≤ t.n * εT) (hw' : w' + resv k t' ≤ resv k t)
    (hn : t'.n = t.n + 1) (hc : ∀ tag, t'.s.cnt tag ≤ t.s.cnt tag + 1) :
    Step ε₁ εT k T 0 1 0 t t' (w + w') := by
  refine ⟨?_, by omega, hc⟩
  simp only [Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, add_zero, zero_add]
  rw [add_assoc, add_comm]
  gcongr
  exact hw.trans (by gcongr; exact le_add_self)

theorem tr_lazyI {k : S.Pub} (q : S.Q) (t : S.IState) : Tr ω (lazyI q t) fun o w =>
    w = 0 ∧ o.2.n = t.n + 1 ∧ o.2.s.cnt = t.s.cnt ∧
    resv k o.2 ≤ resv k t + (S.P.l : ℝ≥0∞)⁻¹ ∧
    ((¬ ∃ tag ct y c, q = .inl (.hc k.kid tag ct y c) ∧ t.hon tag ct = none) →
      resv k o.2 = resv k t) :=
  .map <| .coin fun o ho => by
    obtain ⟨h1, h2, h3⟩ := lazyQ_spec ho k.kid t.hon
    refine ⟨rfl, rfl, h1, ?_, fun h => by simp only [resv, h3 h]⟩
    simp only [resv]
    calc _ ≤ ((pendAll k.kid t.s.logs.1 t.hon + 1 : ℕ) : ℝ≥0∞) * (S.P.l : ℝ≥0∞)⁻¹ := by gcongr
      _ = _ := by push_cast; ring

theorem tr_lazyI' {k : S.Pub} {T : ℕ} (q : S.Q) (t : S.IState) (hT : t.n ≤ T) :
    Tr ω (lazyI q t) fun o w => Step ε₁ εT k T 1 0 0 t o.2 w :=
  (tr_lazyI (k := k) q t).mono fun _ _ ⟨h0, hn, hc, h, _⟩ => step_hash hT
    (by rw [h0, zero_add, ← add_assoc]; exact h.trans le_self_add) hn hc

theorem tr_honHash (kid tag ct κ ρ) (L : Log S.HQ S.HR) (hon) :
    Tr ω (honHash kid tag ct κ ρ L (hon tag ct)) fun o w =>
      w + pendAll kid o.2 (fun t' c => if t' = tag ∧ c = ct then some (κ, o.1) else hon t' c)
        * (S.P.l : ℝ≥0∞)⁻¹ ≤ pendAll kid L hon * (S.P.l : ℝ≥0∞)⁻¹ := by
  have key := fun e => pendAll_set kid L hon tag ct e
  cases hh : hon tag ct with
  | some e =>
    refine .pure ?_
    rw [zero_add]; gcongr
    exact le_self_add.trans (key _)
  | none =>
    rw [honHash]
    split_ifs
    · refine .coin fun o ho => ?_
      rw [zero_add, (pendAll_ro ho).2]
      · gcongr; exact le_self_add.trans (key _)
      · rintro ⟨t, c, y, c', h, h'⟩
        cases h; simp at h'
    · refine .bet_bind <| .map <| .coin fun d _ => ?_
      have := key (κ, d)
      rw [if_pos hh] at this
      rw [add_zero, ← add_mul, ← Nat.cast_add]; gcongr
      dsimp only; omega

theorem next_cnt (s : S.ExtState) (tag ct m L t) : (s.next tag ct m L).cnt t ≤ s.cnt t + 1 := by
  simp only [ExtState.next, Function.update_apply]; split_ifs with h <;> simp [h]

theorem tr_idealO (ext : S.Ext) (k : S.Pub) {T : ℕ} (q : S.OQ) (t : S.IState) (hT : t.n ≤ T) :
    Tr ω (idealO ε₁ εT ext k q t) fun o w => Step ε₁ εT k T q.wH q.wE q.wV t o.2 w := by
  rcases q with ((s | ⟨pk, π⟩ | ⟨kid, tag, input⟩ | ⟨kid, tag⟩ | ⟨kid, tag, ct, y, c⟩ |
    ⟨kid, tag, input, F⟩) | q) | ⟨tag, req⟩ | ⟨tag, input, out⟩
  · exact tr_lazyI' _ t hT
  · exact tr_lazyI' _ t hT
  · refine .map <| (tr_revX ε₁ _ _ _ _).mono fun _ w hw => step_hash hT ?_ rfl rfl
    rw [add_comm]
    exact add_le_add le_rfl (hw.trans (le_add_left (by gcongr; exact le_self_add)))
  · refine .map <| (tr_revT εT _ _ _).mono fun _ w hw => step_hash hT ?_ rfl rfl
    rw [add_comm]
    exact add_le_add le_rfl (hw.trans (le_add_left (by gcongr; exact le_add_self)))
  · rw [idealO]
    split
    · exact tr_lazyI' _ t hT
    · rename_i e he
      refine .reveal_bind fun ρ => ?_
      split_ifs
      · exact .pure (step_hash hT (by rw [zero_add]; exact le_self_add) rfl rfl)
      · refine .bet_bind <| (tr_lazyI (k := k) _ t).mono fun _ _ ⟨h0, hn, hc, _, h⟩ =>
          step_hash hT ?_ hn hc
        rw [h0, add_zero, h, add_comm]
        · gcongr; exact le_self_add
        · rintro ⟨t', c', y', c'', h, h'⟩
          cases h; simp [h'] at he
  · refine .map <| (tr_h2I ε₁ εT _ _ _ _ _).mono fun _ w hw => step_hash hT ?_ rfl rfl
    rw [add_comm]
    exact add_le_add le_rfl hw
  · exact tr_lazyI' _ t hT
  · rw [idealO]
    refine (tr_revT εT _ _ _).bind fun r w hw => ?_
    dsimp only
    split
    · refine .coin_bind fun ⟨om, Lc⟩ _ => ?_
      dsimp only
      split
      · refine .reveal_bind fun ρ => ?_
        split_ifs
        · exact .pure (step_eval hT hw (by rw [zero_add]; exact le_rfl) rfl (next_cnt _ _ _ _ _))
        · refine (tr_honHash _ _ _ _ _ _ _).bind fun o w' hw' => .pure ?_
          exact step_eval hT hw (by rw [add_zero]; exact hw') rfl (next_cnt _ _ _ _ _)
      · exact .pure (step_eval hT hw (by rw [zero_add]; exact le_rfl) rfl fun _ => by simp)
    · exact .pure (step_eval hT hw (by rw [zero_add]; exact le_rfl) rfl fun _ => by simp)
  · refine .map <| (tr_checkI ε₁ εT _ _ _ _ _).mono fun _ w hw => ⟨?_, le_rfl, fun _ => le_rfl⟩
    simp only [OQ.wH, OQ.wE, OQ.wV, Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, add_zero,
      zero_add, add_assoc]
    rw [add_comm]
    exact add_le_add le_rfl (hw.trans (by gcongr))

theorem tr_sim (ext : S.Ext) (k : S.Pub) {T : ℕ} (c : Comp S.OQ S.OR α) {a e b : ℕ}
    (ha : c.Cost OQ.wH a) (he : c.Cost OQ.wE e) (hb : c.Cost OQ.wV b) (t : S.IState)
    (hT : t.n + (a + e + b) ≤ T) :
    Tr ω (c.sim (idealO ε₁ εT ext k) t) fun o w => Step ε₁ εT k T a e b t o.2 w := by
  induction c generalizing a e b t with
  | pure x => exact .pure .refl
  | query q f ih =>
    obtain ⟨h1, ha⟩ := ha.of_query
    obtain ⟨h2, he⟩ := he.of_query
    obtain ⟨h3, hb⟩ := hb.of_query
    refine (tr_idealO ext k q t (T := T) (by omega)).bind fun o w hw => ?_
    refine (ih o.1 (ha _) (he _) (hb _) o.2 (by have := hw.2.1; omega)).mono fun o' w' hw' => ?_
    have := hw.trans hw'
    rwa [Nat.add_sub_cancel' h1, Nat.add_sub_cancel' h2, Nat.add_sub_cancel' h3] at this
  | sample p f ih =>
    exact Tr.coin_bind (p := p) fun x _ =>
      ih x (ha.of_sample x) (he.of_sample x) (hb.of_sample x) t hT

theorem cost_checks (w : S.OQ → ℕ) (v : ℕ) (hw : ∀ t i o, w (.check t i o) = v) (tag)
    (l : List (S.H.Input × S.H.Out)) :
    (allC (l.map fun io => Comp.ask (Q := S.OQ) (R := S.OR) (.check tag io.1 io.2))).Cost w
      (l.length * v) := by
  induction l with
  | nil => exact .pure _ _
  | cons io l ih =>
    refine (Comp.Cost.ask _).bind' (fun _ => ih.bind (m := 0) fun _ => .pure _ _) ?_
    rw [hw, List.length_cons]; exact le_of_eq (by ring)

theorem weightLe (S : Suite) (ε₁ εT : ℝ≥0∞) : WeightLe S ε₁ εT := by
  intro A ext k L qH qE qV hA hL ω o ho
  set n := qE * S.P.nMain + 1 with hn
  have h0 : resv k (.init L) = 0 := by
    have : pendAll k.kid L.1 (fun _ _ => none) = 0 := by
      rw [pendAll, List.countP_eq_zero]
      intro x hx
      rcases hL x hx with ⟨s, h⟩ | ⟨pk, π, h⟩ <;> simp [h]
    simp [resv, this]
  have main : Tr ω (idealPlay ε₁ εT A ext k L) fun o w => ∃ b ≤ qV + n,
      Step ε₁ εT k (qH + qE + qV + n) qH qE b (.init L) o.2 w := by
    obtain ⟨h1, h2, h3⟩ := hA k.pk k.π
    refine (tr_sim ext k (T := qH + qE + qV + n) _ h1 h2 h3 _ (by simp)).bind fun o w hw => ?_
    dsimp only
    split_ifs with h
    · have hl : o.1.2.length ≤ n := by
        have := hw.2.2 o.1.1
        rw [h.1, hn]; gcongr; simpa using this
      refine (tr_sim ext k (T := qH + qE + qV + n) _ (cost_checks _ 0 (fun _ _ _ => rfl) _ _)
        (cost_checks _ 0 (fun _ _ _ => rfl) _ _) (cost_checks _ 1 (fun _ _ _ => rfl) _ _) _
        (by have := hw.2.1; simp at this ⊢; omega)).mono fun o' w' hw' => ?_
      refine ⟨qV + o.1.2.length, by omega, ?_⟩
      simpa only [mul_zero, add_zero, mul_one] using hw.trans hw'
    · exact .pure ⟨qV, by omega, by simpa using hw⟩
  obtain ⟨w, ⟨b, hb, hs⟩, hw⟩ := main _ o ho
  refine hw.trans ?_
  rw [zero_add]
  refine le_self_add.trans (hs.1.trans ?_)
  rw [h0, zero_add, idealBound, ← hn, sq, mul_assoc]
  have h1 : qH + qE + b ≤ qH + qE + qV + n := by omega
  exact add_le_add (by gcongr) (mul_le_mul' (Nat.cast_le.2 h1) le_rfl)

end Sylvanite.Suite
