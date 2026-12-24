import Ogive.Proof.Three.NamesEval
/-! # A closing: true values, the digest and the tables -/
noncomputable section
namespace Ogive.Three.Proof.Naming
open Classical Finset Function Common Common.Hop Three.Front
variable {Γ : Setting} {G : (z : Ora .three Γ) → z.Ans} {A : Mat} {x₀ : Option Pair} {β : Books Γ} {e : Extra Γ} {v : Way}
  {st : Γ.Party × Hash → List (Scored Γ)} {cl : Hash → List (Closed Γ)} {k : (Γ.Party → Pair) × Vec 6 Fq} {i : Γ.Party} {d : Hash}
  {l : Listed (Ask .three Γ)} {P : Pool Γ}
variable (T : Tidy v β e) (D : TidyDigests β e) (V : Valued G A x₀ β e st) (hk : β.key = some k) (h : β.at i d = some (l, P))
  {t : ℕ} {y : Scored Γ} {z : Dig Γ} (hy : (β.stages (i, d))[t]? = some y) (hz : (e.digs (i, d))[t]? = some z) (M : Met e P.S d t z.d)
include D hz M in
theorem met_same {q} (hq : P.S q ≠ Γ.u) {j} (hj : j < t + 1) : (e.digs (P.S q, d))[j]? = (e.digs (i, d))[j]? := take_get (met_take D hz M hq) hj
include T D V hk h hz M in
theorem shown_true {β' : Books Γ} (s₁ : β'.stages = st) : β'.shown P.S d t (namedOf P.S P.p (trueO G A P l.pid k.1 x₀ z.kit z.places)) = trueO G A P l.pid k.1 x₀ z.kit z.places := by
  funext g; simp only [Books.shown, namedOf]
  split_ifs with c c'
  · have hq := ((hidden_iff _ _).1 c).1
    have hz' := (met_same D hz M hq (Nat.lt_succ_self t)).trans hz
    obtain ⟨y', hy'⟩ := stage_of_dig D hz'
    have a := D.dig _ _ y' z hy' hz'
    have b := (T.lists.stage _ d l t y' (at_some (at_other T h (listed_of_stage T hy'))).1 hy').1
    rw [s₁, V.other k _ d l _ hk (at_other T h (listed_of_stage T hy')), List.getElem?_map, hy']
    simp only [Option.map_some, Option.elim, ren, namedOf, ne_eq, not_true, and_false, if_false, b, ← a.2.1, ← a.2.2.1]; rfl
  · exact absurd c'.1 c
  · rfl
include T D V hk h hy hz M in
/-- In case I the vault forms the digest of a closing from known values. -/
theorem close_digest (W : Shut G A x₀ β e cl fun d' t' => d' = d ∧ t' = t) (ln : (cl d).length = t) (hu : Γ.u ∈ univ.image P.S) :
    stageOf G ((cl d).getLast?.elim y.d₂ fun c => G (pt (claimAt P c 0 c.st.places.length))) z = z.d := by
  obtain ⟨S, seat, hon, -, -⟩ := at_facts T h
  rcases t with _ | t
  · rw [List.eq_nil_of_length_eq_zero ln]; exact (V.zero _ y z hy hz).symm
  · obtain ⟨c, hc⟩ : ∃ c, (cl d)[t]? = some c := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨z₁, h₁, sh⟩ := W.closed k i d l P t c hk h hc
    obtain ⟨own, none⟩ := told_true T D V hk h (fun q hq => ⟨h₁ q hq, (met_same D hz M hq (Nat.lt_succ_self _)).trans hz⟩) (q := P.p) (seat ▸ hon)
    rw [seat, hy, Option.map_some, Option.some.injEq] at own
    have h₂ := h₁ P.p (seat ▸ hon); rw [seat] at h₂
    have c₁ := (V.succ k i d l P t y z₁ z _ _ _ hk h h₂ hy hz own).2
    have tr := truthful_zero.2 none
    rw [claimOf_true G A P l.pid k.1 x₀ z₁.kit z₁.places P.p tr] at c₁
    obtain ⟨w, -, hw⟩ := mem_image.1 hu
    have : c = ⟨z₁.d, ⟨z₁.places, z₁.kit, trueO G A P l.pid k.1 x₀ z₁.kit z₁.places⟩, c.first⟩ := by rw [← sh.1, ← sh.2.2 hu]
    rw [c₁, last_get ln, hc, this]
    exact congrArg (stageOf G · z) (claimAt_val G A P l.pid k.1 x₀ z₁.kit z₁.places S hw P.p z₁.d c.first le_rfl tr)

/-! ## The records after a Score -/
theorem get_grown {α γ : Type} [DecidableEq α] {f : α → List γ} {x x' : α} {a b : γ} {t : ℕ} :
    (update f x (f x ++ [a]) x')[t]? = some b ↔ (f x')[t]? = some b ∨ x' = x ∧ t = (f x).length ∧ b = a := by
  by_cases c : x' = x
  · subst c; rw [update_self, List.getElem?_append]
    split_ifs with h
    · simp [h.ne]
    · rw [List.getElem?_eq_none (not_lt.1 h), List.getElem?_singleton]
      by_cases e : t = (f x').length
      · simp [e, eq_comm]
      · simp [e, show t - (f x').length ≠ 0 by omega]
  · simp [update_of_ne c, c]
/-- The notes after a Score. -/
abbrev noteDig (e : Extra Γ) (i : Γ.Party) (d : Hash) (z : Dig Γ) (kits : Γ.Party × Hash → ℕ) : Extra Γ :=
  { e with digs := update e.digs (i, d) (e.digs (i, d) ++ [z]), kits := kits }
variable {kits : Γ.Party × Hash → ℕ} {y₁ : Scored Γ} {z₁ : Dig Γ}
include D in
theorem Shut.grow (W : Shut G A x₀ β e cl fun _ _ => False) :
    Shut G A x₀ (noteStage β i d y₁) (noteDig e i d z₁ kits) cl fun d' t' => d' = d ∧ t' = (β.stages (i, d)).length := by
  refine ⟨fun k i' d' l P t c hk h hc => ?_, fun i' d' l P t D' h M s => W.met i' d' l P t D' h (fun q hq => ?_) id, W.nil⟩
  · obtain ⟨z, hz, sh⟩ := W.closed k i' d' l P t c hk h hc
    exact ⟨z, fun q hq => get_grown.2 (.inl (hz q hq)), sh⟩
  · obtain ⟨z, a, b⟩ := Option.map_eq_some_iff.1 (M q hq)
    rcases get_grown.1 a with o | ⟨o, o', -⟩
    · rw [o, ← b]; rfl
    · exact (s ⟨(Prod.mk.inj o).2, o'.trans (D.length _)⟩).elim
include T D hk h in
theorem Shut.short {skip} (W : Shut G A x₀ β e cl skip) : (cl d).length ≤ (β.stages (i, d)).length := by
  obtain ⟨-, seat, hon, -, -⟩ := at_facts T h
  by_contra c
  obtain ⟨z, hz, -⟩ := W.closed k i d l P _ _ hk h (List.getElem?_eq_getElem (not_le.1 c))
  have := (List.getElem?_eq_some_iff.1 (hz P.p (seat ▸ hon))).1
  rw [seat, D.length] at this; omega
include T h in
theorem same_set {i' l' P'} (h' : β.at i' d = some (l', P')) : l' = l ∧ P' = sit P P'.p := by
  obtain rfl := T.lists.same _ _ _ _ _ (at_some h').1 (at_some h).1
  obtain ⟨P₁, a, b, -⟩ := seat_p (at_some h).2; obtain ⟨P₂, a', b', -⟩ := seat_p (at_some h').2
  obtain rfl : P₁ = P₂ := Option.some.inj (a.symm.trans a')
  exact ⟨rfl, by rw [b', b]⟩
include T h hz in
theorem Shut.apart (W : Shut G A x₀ β e cl fun d' t' => d' = d ∧ t' = t) (no : ¬ Met e P.S d t z.d) : Shut G A x₀ β e cl fun _ _ => False := by
  refine ⟨W.closed, fun i' d' l' P' t' D' h' M _ => W.met i' d' l' P' t' D' h' M ?_, W.nil⟩
  rintro ⟨rfl, rfl⟩
  obtain ⟨-, seat, hon, -, -⟩ := at_facts T h
  rw [show P'.S = P.S by rw [(same_set T h h').2]] at M
  have := M P.p (seat ▸ hon); rw [seat, hz] at this
  exact no ((show z.d = D' from Option.some.inj this) ▸ M)
include T D h hk hz M in
theorem Shut.close (W : Shut G A x₀ β e cl fun d' t' => d' = d ∧ t' = t) (ln : (cl d).length = t) {c} (sh : Shuts G A x₀ k l.pid P z c) (lv : (β.live d).isSome) :
    Shut G A x₀ β e (update cl d (cl d ++ [c])) fun _ _ => False := by
  refine ⟨fun k' i' d' l' P' t' c' hk' h' hc => ?_, fun i' d' l' P' t' D' h' M' _ => ?_, fun d' n => ?_⟩
  · rcases get_grown.1 hc with o | ⟨rfl, o, rfl⟩
    · exact W.closed k' i' d' l' P' t' c' hk' h' o
    · obtain rfl : k' = k := Option.some.inj (hk'.symm.trans hk)
      obtain ⟨rfl, e₁⟩ := same_set T h h'
      rw [e₁, o, ln]; exact ⟨z, fun q hq => (met_same D hz M hq (Nat.lt_succ_self t)).trans hz, sh⟩
  · by_cases s : d' = d
    · subst s; rw [update_self, List.length_append, List.length_singleton]
      by_cases s : t' = t
      · omega
      · have := W.met i' d' l' P' t' D' h' M' fun c => s c.2; omega
    · rw [update_of_ne s]; exact W.met i' d' l' P' t' D' h' M' fun c => s c.1
  · rw [update_of_ne (by rintro rfl; rw [n] at lv; cases lv)]; exact W.nil d' n
end Ogive.Three.Proof.Naming
