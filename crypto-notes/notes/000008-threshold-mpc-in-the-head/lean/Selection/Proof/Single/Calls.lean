import Selection.Spec.Digest
import Faest.Proof.ProbAtMost
/-! Counts of calls, and the last term at level 1. -/
namespace Selection.Single
open Faest Scheme
open Faest.Prog hiding pure bind
variable {S : Scheme} {α : Type}

/-- Counting with a potential `Φ` of the state and of the remaining budget for the class `p₂`. -/
theorem atMost_potential {T T' : Sig} {σ : Type} {h : Handler T T' σ} {p p₂ : T.Q → Bool} {p' : T'.Q → Bool}
    (Φ : Nat → σ → Nat) (I : Nat → σ → Prop)
    (step : ∀ q s m, I m s → (p₂ q → 1 ≤ m) → ∃ c, AtMost p' (h q s) c ∧ c ≤ (if p q then 1 else 0) + Φ m s ∧
      All (fun r => I (if p₂ q then m - 1 else m) r.2 ∧
        c + Φ (if p₂ q then m - 1 else m) r.2 ≤ (if p q then 1 else 0) + Φ m s) (h q s))
    {a : Prog T α} {n m : Nat} {s : σ} (h₁ : AtMost p a n) (h₂ : AtMost p₂ a m) (hs : I m s) :
    AtMost p' (a.simulate h s) (n + Φ m s) := by
  induction a generalizing n m s with
  | pure a => trivial
  | unif j k ih => exact fun i => ih i (h₁ i) (h₂ i) hs
  | query q k ih =>
    rw [atMost_query] at h₁ h₂
    obtain ⟨c, hc, hle, hall⟩ := step q s m hs h₂.1
    refine (hc.bind_on (m := n + Φ m s - c) hall (f := fun rs => (k rs.1).simulate h rs.2) fun r hr =>
      (ih r.1 (h₁.2 r.1) (h₂.2 r.1) hr.1).mono ?_).mono ?_
    · have := hr.2; have := h₁.1
      by_cases hq : p q <;> simp [hq] at * <;> omega
    · have := h₁.1
      by_cases hq : p q <;> simp [hq] at * <;> omega

theorem atMost_query_pure {T : Sig} {p : T.Q → Bool} (q : T.Q) (g : T.R q → α) :
    AtMost p (.query q fun y => .pure (g y)) (if p q then 1 else 0) :=
  atMost_query.2 ⟨fun h => by simp [h], fun _ => trivial⟩

theorem atMost_callBook (P : Query S → Bool) (q : S.All.Q) (b : Book S) :
    AtMost P (S.callBook q b) (if P q then 1 else 0) := by
  cases q with
  | last ι μ ctr =>
    simp only [callBook]
    split
    · trivial
    · exact atMost_query_pure ..
  | other q => exact atMost_query_pure ..
  | g j x => exact atMost_query_pure ..

theorem atMost_chain {P : Query S → Bool} {c : Nat} (hP : ∀ j x, (if P (.g j x) then 1 else 0) ≤ c)
    (pub : S.Pub) (a : S.Hidden) (l : List (Fin S.d)) (v : Bits) :
    AtMost P (S.chain pub a l v) (l.length * c) := by
  induction l generalizing v with
  | nil => trivial
  | cons j js ih =>
    refine ((atMost_ask (S := S.All) (p := P) (.g j (S.link j pub a v))).bind
      (f := fun (w : BitVec S.γ) => S.chain pub a js (toBits w)) fun w => ih _).mono ?_
    have := hP j (S.link j pub a v)
    rw [List.length_cons, Nat.succ_mul]; omega

theorem atMost_finBook {P : Query S → Bool} {c : Nat} (hP : ∀ j x, (if P (.g j x) then 1 else 0) ≤ c)
    (t : S.Session) (μ : Bits) (b : Book S) : AtMost P (S.finBook t μ b) (S.d * c) := by
  have := atMost_chain hP t.2.1 t.2.2.1 (List.finRange S.d) (vecBits t.2.2.1)
  rw [List.length_finRange] at this
  exact (this.map _).map _

theorem atMost_others_zero {P : Query S → Bool} (hP : ∀ q, P (.other q) = false) (p : Prog S.O α) :
    AtMost P (S.others p) 0 :=
  atMost_lift_zero (fun q => by simpa [hP] using atMost_ask (S := S.All) (p := P) (.other q)) p

theorem atMost_others {P : S.O.Q → Bool} {p : Prog S.O α} {n : Nat} (h : AtMost P p n) :
    AtMost (Query.otherIn P) (S.others p) n :=
  h.lift fun q => atMost_ask (S := S.All) (p := Query.otherIn P) (.other q)

theorem atMost_pre {P : Query S → Bool} {sim : S.Simulator} {pk : S.PK} {c : Nat} {o} (s : Programming S)
    (h : s.waiting = [] → AtMost P (S.others (S.simSession sim pk)) c) :
    AtMost P (S.programming sim pk (.pre o) s) c := by
  refine AtMost.map ?_ _
  cases hw : s.waiting with
  | nil => exact h hw
  | cons t ts => trivial

theorem atMost_fin {P : Query S → Bool} (hP : ∀ j x, P (.g j x) = false) (sim : S.Simulator) (pk : S.PK)
    (j : Nat) (μ : Bits) (s : Programming S) : AtMost P (S.programming sim pk (.fin j μ) s) 0 := by
  simp only [programming]
  split
  · exact (atMost_finBook (c := 0) (by simp [hP]) ..).map _
  · trivial

theorem countP_set_none' {τ : Type} {l : List (Option τ)} {j : Nat} {t : τ} (h : l.getD j none = some t) :
    (l.set j none).countP (·.isSome) + 1 = l.countP (·.isSome) := by
  induction l generalizing j with
  | nil => simp at h
  | cons x xs ih =>
    cases j with
    | zero => simp at h; simp [h]
    | succ j =>
      have := ih (j := j) (by simpa using h)
      simp only [List.set_cons_succ, List.countP_cons]; omega

theorem atMost_programming_hash (sim : S.Simulator) (pk : S.PK) {a : Prog S.PreSig α} {q qp : Nat}
    (h₁ : AtMost PreQ.isHash a q) (h₂ : AtMost PreQ.isPre a qp) (waiting : List S.Session) :
    AtMost Query.isHash (a.simulate (S.programming sim pk) { waiting }) (q + S.d * qp) := by
  refine atMost_potential (fun m (s : Programming S) => S.d * (m + s.sessions.countP (·.isSome)))
    (fun _ _ => True) (fun q s m _ hm => ?_) h₁ h₂ trivial
  cases q with
  | fn q =>
    exact ⟨_, (atMost_callBook _ q s.book).map _, Nat.le_add_right ..,
      all_bind.2 (all_of_forall (fun _ => ⟨trivial, Nat.le_refl _⟩) _)⟩
  | pre =>
    refine ⟨0, atMost_pre s fun _ => atMost_others_zero (fun _ => rfl) _, Nat.zero_le _,
      all_bind.2 (all_of_forall (fun _ => ⟨trivial, ?_⟩) _)⟩
    have := hm rfl
    simp only [PreQ.isPre, PreQ.isHash, ite_true, List.countP_append, List.countP_singleton, Option.isSome_some]
    simp only [Bool.false_eq_true, ite_false, Nat.zero_add]
    exact Nat.mul_le_mul_left _ (by omega)
  | fin j μ =>
    simp only [programming, PreQ.isPre, PreQ.isHash, Bool.false_eq_true, ite_false, Nat.zero_add]
    split
    · next t ht =>
      have := countP_set_none' ht
      refine ⟨S.d * 1, (atMost_finBook (fun _ _ => Nat.le_refl _) ..).map _, Nat.mul_le_mul_left _ (by omega),
        all_bind.2 (all_of_forall (fun _ => ⟨trivial, ?_⟩) _)⟩
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left _ (by dsimp only; omega)
    · exact ⟨0, trivial, Nat.zero_le _, trivial, by simp⟩

theorem hashCalls : HashCalls := by
  intro S sim A q qp hA pk
  refine ⟨(atMost_programming_hash sim pk (hA pk).1 (hA pk).2 []).map _, AtMost.map ?_ _, fun v hv sessions =>
    (atMost_programming_hash sim pk (hA pk).1 (hA pk).2 sessions).bind fun _ => (hv ..).map _⟩
  have := atMost_simulate₂ (h := S.programming sim pk) (p' := Query.isLast) (c₁ := 1) (c₂ := 0)
    (fun q s => ?_) (hA pk).1 (hA pk).2 { waiting := [] }
  · simpa using this
  · cases q with
    | fn q => exact ((atMost_callBook _ q s.book).map _).mono (by cases q <;> simp [Query.isLast, PreQ.isHash, Query.isHash])
    | pre => exact (atMost_pre s fun _ => atMost_others_zero (fun _ => rfl) _).mono (Nat.zero_le _)
    | fin j μ => exact (atMost_fin (fun _ _ => rfl) ..).mono (Nat.zero_le _)

theorem atMost_lazy (P : S.O.Q → Bool) (q : S.All.Q) (c : Cache S) :
    AtMost P (S.lazy q c) (if Query.otherIn P q then 1 else 0) := by
  cases q with
  | other q => exact atMost_query_pure ..
  | g j x => simp only [lazy]; split; trivial; exact (atMost_bits _ _).map _
  | last ι μ ctr => simp only [lazy]; split; trivial; exact (atMost_bits _ _).map _

theorem otherCalls : OtherCalls := by
  intro S sim A pk P n qp h₁ h₂
  refine ⟨fun m m' hm hm' => AtMost.map ?_ _, fun v hv sessions hs => AtMost.map ?_ _⟩
  · have := atMost_simulate₂ (h := S.programming sim pk) (p' := Query.otherIn P) (c₁ := 1) (c₂ := m + m')
      (fun q s => ?_) h₁ h₂ { waiting := [] }
    · simpa [Nat.mul_comm] using this
    · cases q with
      | fn q => exact (atMost_callBook _ q s.book).map _
      | pre =>
        refine (atMost_pre (c := S.c * 0 + (m + m')) s fun _ => atMost_others ?_).mono (by simp [PreQ.isPre])
        exact (atMost_vec (atMost_bits _ _) _).bind fun R => (hm R).bind fun ch => (hm' ch).map _
      | fin j μ => exact (atMost_fin (fun _ _ => rfl) ..).mono (Nat.zero_le _)
  · have run : AtMost (Query.otherIn P) ((A pk).simulate (S.programming sim pk) { waiting := sessions }) n := by
      refine atMost_potential (fun _ _ => 0) (fun m (s : Programming S) => m ≤ s.waiting.length)
        (fun q s m hI hm => ?_) h₁ h₂ (Nat.le_of_eq hs.symm)
      cases q with
      | fn q =>
        exact ⟨_, (atMost_callBook _ q s.book).map _, Nat.le_refl _,
          all_bind.2 (all_of_forall (fun _ => ⟨hI, Nat.le_refl _⟩) _)⟩
      | pre =>
        have := hm rfl
        refine ⟨0, atMost_pre s fun e => ?_, Nat.zero_le _,
          all_bind.2 (all_of_forall (fun _ => ⟨?_, Nat.zero_le _⟩) _)⟩
        · rw [e] at hI; simp at hI; omega
        · simp [PreQ.isPre]; omega
      | fin j μ =>
        refine ⟨0, atMost_fin (fun _ _ => rfl) .., Nat.zero_le _, ?_⟩
        simp only [programming, PreQ.isPre, PreQ.calls, Bool.false_eq_true, ite_false]
        split
        · exact all_bind.2 (all_of_forall (fun _ => ⟨hI, Nat.zero_le _⟩) _)
        · exact ⟨hI, Nat.zero_le _⟩
    have all : AtMost (Query.otherIn P) (S.winOrBad sim A pk sessions) (n + v) := run.bind fun _ => (hv ..).map _
    have := atMost_simulate₂ (h := S.lazy) (p' := P) (c₁ := 1) (c₂ := 0)
      (fun q s => by simpa using atMost_lazy P q s) all all {}
    simpa using this

theorem strings_of_atMost {p : Prog S.All α} {q : Nat} (h : AtMost Query.isLast p q) (seen : List Bits) :
    S.Strings p seen q := by
  induction p generalizing q seen with
  | pure a => trivial
  | unif j k ih => exact fun i => ih i (h i) _
  | query x k ih =>
    cases x with
    | other x => exact fun y => ih y (h y) _
    | g j x => exact fun y => ih y (h y) _
    | last ι μ ctr =>
      simp only [Strings]
      split
      · exact fun y => ih y ((h.2 y).mono (Nat.sub_le ..)) _
      · exact ⟨h.1, fun y => ih y (h.2 y) _⟩

theorem atMost_viaDigest (n : Nat) (P : Query S → Bool) (hP : ∀ ι μ μ' ctr, P (.last ι μ ctr) = P (.last ι μ' ctr))
    (q : S.All.Q) : AtMost (MsgQ.calls P) (S.viaDigest n q) (if P q then 1 else 0) := by
  cases q with
  | other x => exact atMost_ask (S := S.MsgSig n) (p := MsgQ.calls P) (.fn (.other x))
  | g j x => exact atMost_ask (S := S.MsgSig n) (p := MsgQ.calls P) (.fn (.g j x))
  | last ι μ ctr =>
    intro y
    rw [hP ι μ (toBits y)]
    exact atMost_ask (S := S.MsgSig n) (p := MsgQ.calls P) (.fn (.last ι (toBits y) ctr))

theorem digestCalls : DigestCalls := by
  intro S n B pk q
  refine ⟨fun h => ⟨h.lift fun x => ?_, strings_of_atMost h []⟩,
    fun h => h.lift (atMost_viaDigest n _ fun _ _ _ _ => rfl),
    fun P h => h.lift (atMost_viaDigest n _ fun _ _ _ _ => rfl)⟩
  cases x with
  | other x => exact fun _ => trivial
  | g j x => exact fun _ => trivial
  | last ι μ ctr => exact ⟨Nat.le_refl _, fun _ _ => trivial⟩

theorem guessTermLevel : GuessTermLevel := by
  intro S q qp p hd hγ hp hqp
  have hq : (0 : Rat) ≤ q + qp := Rat.add_nonneg Rat.natCast_nonneg Rat.natCast_nonneg
  have hqp' : (qp : Rat) ≤ 2 ^ 64 := by exact_mod_cast hqp
  have hqp0 : (0 : Rat) ≤ qp := Rat.natCast_nonneg
  have hd' : (S.d : Rat) / 2 ^ S.γ ≤ 2 / 2 ^ 256 := by
    have hx : (0 : Rat) < 2 ^ S.γ := Rat.pow_pos (by decide)
    have h1 : (2 : Rat) ^ 256 ≤ 2 ^ S.γ := by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hγ
    have h2 : (S.d : Rat) ≤ 2 := by exact_mod_cast hd
    have h3 := div_le_div_right' (Rat.le_of_lt hx) h1
    have h4 := div_le_div_right' (Rat.le_of_lt hx) h2
    grind
  have h3 : p + S.d / 2 ^ S.γ ≤ 4 / 2 ^ 256 := by grind
  have h4 : (qp : Rat) * (p + S.d / 2 ^ S.γ) ≤ 1 / 2 ^ 190 :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h3 hqp0) (by grind)
  have := Rat.mul_le_mul_of_nonneg_left h4 hq
  unfold guessTerm
  grind

end Selection.Single
