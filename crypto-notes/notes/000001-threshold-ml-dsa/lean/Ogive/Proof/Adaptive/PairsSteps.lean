import Ogive.Proof.Adaptive.Keepers
/-! # Two pairs: the steps of one party in two settings -/
noncomputable section
namespace Ogive.Pairs.Adaptive
open Classical Finset Function Common Common.Hop Ogive.Adaptive
variable {slots : Bool} {Γ : Setting} {j : Γ.Party} {α : Type}

abbrev Alike (j : Γ.Party) (k : Keeper slots Γ) (k' : Keeper slots (Γ.beside j)) : Prop := Sim (fun _ _ => Eq) Eq k k'
theorem holds_own (p : Fin 4) : (Form.pairs slots).Holds p (groupOf p) := rfl
theorem group_ne {S : Seats slots Γ} {p : Fin 4} (h : Seated _ S) (e : S p = Γ.u) : groupOf p ≠ hidden Γ := by
  obtain ⟨-, -, h₀, h₁, h₂, h₃⟩ := h
  unfold hidden; rw [← e]
  fin_cases p <;> simp_all [groupOf]
theorem mate_ne {S : Seats slots Γ} (h : Seated _ S) (p : Fin 4) : S (mateOf p) ≠ S p := by
  obtain ⟨-, -, h₀, h₁, h₂, h₃⟩ := h
  intro e
  fin_cases p <;> simp_all [mateOf]
theorem seat_group : ∀ (c b : Fin 2), groupOf (seat (c + 1) b) + 1 = c := by decide
theorem mate_group : ∀ p : Fin 4, groupOf (mateOf p) + 1 = groupOf p := by decide

variable {g : Table (.pairs slots) Γ} {g' : Table (.pairs slots) (Γ.beside j)}
theorem tw_both {c : Fin 2} {x : Fin 4 → Code slots Γ α} {x' : Fin 4 → Code slots (Γ.beside j) α} (h : ∀ b, Tw g g' (x (seat c b)) (x' (seat c b)) Eq) :
    Tw g g' (both c x) (both c x') Eq := Tw.next (h 0) fun _ => Tw.next (h 1) fun _ => Tw.pure rfl
variable (a : Agree j g g') (pid : Hash) {S : Seats slots Γ} {p : Fin 4} {c : Fin 2} (A : Mat) (t : Vec 6 Fq) {s s' : Fin 2 → Pair}
include a
theorem tw_link {l : Fin 4} (e : groupOf l + 1 = c) (own : Γ.u ∈ S.group c) : Tw g g' (link pid S l) (link (Γ := Γ.beside j) pid S l) Eq :=
  a.onStream pid S _ (e ▸ own) (.link (S l))
theorem tw_taken (e : S p = Γ.u) (x) : Tw g g' (taken pid S p x) (taken (Γ := Γ.beside j) pid S p x) Eq := Tw.onto (a.onF (.link _ _ pid) (.inr e)) fun _ => rfl
theorem tw_coinOf (own : Γ.u ∈ S.group c) (d₁) : Tw g g' (coinOf pid S d₁ c) (coinOf (Γ := Γ.beside j) pid S d₁ c) Eq :=
  Tw.next (tw_both fun b => Tw.next (tw_link a pid (seat_group c b) own) fun _ => a.onH (.across _ d₁)) fun _ =>
    Tw.next (tw_halves a pid own d₁) fun _ => Tw.pure rfl
theorem tw_keys (own : Γ.u ∈ S.group c) (d n b) : Tw g g' (keys pid S c d n b) (keys (Γ := Γ.beside j) pid S c d n b) Eq :=
  tw_both fun m => Tw.next (tw_link a pid (seat_group c m) own) fun _ => a.onH (.key _ d n b)
theorem tw_begin (own : Γ.u ∈ S.group c) (d) : Tw g g' (begin pid S c d) (begin (Γ := Γ.beside j) pid S c d) Eq :=
  Tw.next (tw_both fun _ => a.onStream pid S c own (.mate d _)) fun _ =>
    Tw.next (tw_both fun m => Tw.next (tw_link a pid (seat_group c m) own) fun _ => a.onH (.start _ d)) fun _ => a.onH (.begin d _ _ _)
theorem tw_tested (own : Γ.u ∈ S.group c) (hs : s c = s' c) (x ch) : Tw g g' (tested S A s c x ch) (tested (Γ := Γ.beside j) S A s' c x ch) Eq :=
  Tw.next (tw_nonce a A x.pid own _ _) fun _ => Tw.next (a.onStream x.pid S c own (.accept x.j)) fun _ => Tw.pure (by rw [hs])
theorem tw_bodies (e : S p = Γ.u) (x w) {how how'} (hh : ∀ y, Tw g g' (how y) (how' y) Eq) (l m used out ch) :
    Tw g g' (bodies pid S p x w how l m used out ch) (bodies (Γ := Γ.beside j) pid S p x w how' l m used out ch) Eq := by
  have own : Γ.u ∈ S.group (groupOf p) := e ▸ mem_group (holds_own p)
  induction l generalizing m used out ch with
  | nil => exact Tw.pure rfl
  | cons y l ih =>
    refine Tw.next (hh y) ?_
    rintro ⟨flag, z⟩
    refine Tw.next (a.onH (.body _ _ x)) fun _ => Tw.next (tw_taken a pid e x) fun _ => Tw.next (a.onH (.key _ _ _ flag)) fun _ =>
      Tw.next (tw_keys a pid own _ _ _) fun _ => Tw.next (a.onH (.shows _ _)) fun _ => Tw.next (a.onH (.slot _ _ _ x)) fun _ => ?_
    cases flag
    · exact Tw.next (Tw.pure rfl) fun _ => Tw.next (a.onH (.chain _ _ _)) fun _ => ih _ _ _ _
    · exact Tw.next (tw_keys a pid own _ _ _) fun _ => Tw.next (a.onH (.chain _ _ _)) fun _ => ih _ _ _ _
theorem tw_enter (e : S p = Γ.u) (x d₁ ch coin) : TwO g g' (enter pid S p x d₁ ch coin) (enter (Γ := Γ.beside j) pid S p x d₁ ch coin) Eq := by
  have own : Γ.u ∈ S.group (groupOf p) := e ▸ mem_group (holds_own p)
  cases ch <;> cases coin
  · exact TwO.fail
  · exact TwO.next (TwO.up (tw_coinOf a pid own d₁)) fun _ => TwO.test Iff.rfl fun _ => TwO.up (Tw.next (a.onH (.opened d₁ _)) fun d =>
      Tw.next (a.onStream pid S _ own (.mate d _)) fun _ => Tw.next (tw_taken a pid e x) fun _ => Tw.next (a.onH (.start _ d)) fun _ =>
      Tw.next (tw_begin a pid own d) fun _ => Tw.pure rfl)
  · exact TwO.pure rfl
  · exact TwO.fail
theorem tw_filled (e : S p = Γ.u) (x d n w) : Tw g g' (filled pid S p x d n w) (filled (Γ := Γ.beside j) pid S p x d n w) Eq :=
  Tw.ite Iff.rfl (fun _ => Tw.pure rfl) fun _ => Tw.onto (a.onStream pid S _ (e ▸ mem_group (holds_own p)) (.fill d _ x)) fun _ => rfl

omit a in
theorem link_cases {P : Pool slots Γ} {P'} (e : PoolRel (j := j) (fun _ _ => Eq) pid P P') : P' = poolTo j P P.more := e.1.trans (congrArg _ e.2.2.2.symm)
variable {k : Keeper slots Γ} {k' : Keeper slots (Γ.beside j)} (h : Alike j k k')
include h
theorem tw_commit (b K) : Tw g g' (commit pid A Γ.u k b K) (commit (Γ := Γ.beside j) pid A Γ.u k' b K) fun r r' => r.1 = r'.1 ∧ Alike j r.2 r'.2 := by
  refine Tw.bind (Ogive.Adaptive.tw_commit a A pid h b K) ?_
  rintro ⟨r, k₁⟩ ⟨_, k₁'⟩ ⟨rfl, h₁⟩
  dsimp only at h₁ ⊢
  have := h₁.pools pid
  generalize k₁.pools pid = x, k₁'.pools pid = x' at this
  cases this with
  | none => cases r <;> exact Tw.pure ⟨rfl, h₁⟩
  | some e =>
    rename_i P P'
    cases link_cases pid e
    rcases r with _ | r
    · exact Tw.pure ⟨rfl, h₁⟩
    exact Tw.next (tw_link a pid (mate_group P.p) (e.own (holds_own _))) fun _ =>
      Tw.next (a.onF (.link Γ.u _ pid) (.inl rfl)) fun _ => Tw.pure ⟨rfl, h₁⟩
theorem tw_open (b K cm sum x) :
    Tw g g' («open» pid Γ.u k b K cm sum x) («open» (Γ := Γ.beside j) pid Γ.u k' b K cm sum x) fun r r' => r.1 = r'.1 ∧ Alike j r.2 r'.2 := by
  refine Tw.elim (rel_filter (h.pools pid) fun P P' e => by rw [link_cases pid e]; rfl) (Tw.pure ⟨rfl, h.setBlock _ none⟩) fun P P' e => ?_
  cases link_cases pid e
  refine Tw.map (Ogive.Adaptive.tw_open a pid h b K cm sum) ?_
  rintro ⟨r, k₁⟩ ⟨_, k₁'⟩ ⟨rfl, h₁⟩
  refine ⟨rfl, ?_⟩
  dsimp only at h₁ ⊢
  split_ifs
  · exact h₁.setPool (P := { P with more.string := some x }) (P' := poolTo j P ⟨some x⟩) ⟨rfl, e.2.1, e.2.2.1, rfl⟩
  · exact h₁
theorem tw_list (pk) (r : Ask (.pairs slots) Γ) :
    TwO g g' (list k pk r) (list k' pk (r.recast j)) fun y y' => y.1 = y'.1 ∧ y.2.1 = y'.2.1 ∧ Alike j y.2.2 y'.2.2 := by
  refine TwO.bind (Ogive.Adaptive.tw_list a h pk r (fun _ _ _ _ e => e ▸ Iff.rfl) fun d => rfl) ?_
  rintro ⟨d₁, P, k₁⟩ ⟨_, P', k₁'⟩ ⟨rfl, e, h₁⟩
  cases link_cases _ e
  exact TwO.up (Tw.next (tw_halfOf a _ (e.own (holds_own _)) d₁ _) fun _ => Tw.next (tw_taken a _ e.2.1 _) fun _ =>
    Tw.next (a.onH (.across _ d₁)) fun _ => Tw.pure ⟨rfl, rfl, h₁⟩)
theorem tw_flags (hs : ∀ c ≠ hidden Γ, s c = s' c) (d₁ start n coin) :
    Tw g g' (flags A t s k d₁ start n coin) (flags A t s' k' d₁ start n coin) fun y y' => y.1 = y'.1 ∧ Alike j y.2 y'.2 := by
  refine Tw.orElse (h.close _) (TwO.bind (TwO.need (h.lists d₁)) fun l l' el => ?_)
  obtain ⟨_, rfl, rfl⟩ := el.cases
  refine TwO.bind (TwO.need (h.pools l.pid)) fun P P' e => ?_
  cases link_cases _ e
  refine TwO.test Iff.rfl fun _ => TwO.next (tw_enter a _ e.2.1 _ _ _ _) ?_
  rintro ⟨first, ch⟩
  refine TwO.up (Tw.next (tw_picks a A t d₁ l _ _ start n) fun places => Tw.next (tw_filled a _ e.2.1 _ _ _ _) fun _ =>
    Tw.next (tw_bodies a _ e.2.1 _ _ (fun _ => tw_tested a A (e.own (holds_own _)) (hs _ (group_ne e.2.2.1 e.2.1)) _ _) _ _ _ _ _) ?_)
  rintro ⟨out, ch'⟩
  exact Tw.pure ⟨rfl, h.setList d₁ (l := some { l with more.chain := some { ch' with done := start + n } })
    (l' := some { l with more.chain := some { ch' with done := start + n } }) (.some ⟨rfl, rfl⟩)⟩
theorem tw_call (hs : ∀ c ≠ hidden Γ, s c = s' c) (d₁ n value) :
    Tw g g' («call» A s k d₁ n value) («call» A s' k' d₁ n value) fun y y' => y.1 = y'.1 ∧ Alike j y.2 y'.2 := by
  refine Tw.orElse (h.close _) (TwO.bind (TwO.need (h.lists d₁)) fun l l' el => ?_)
  obtain ⟨_, rfl, rfl⟩ := el.cases
  refine TwO.bind (TwO.need (h.pools l.pid)) fun P P' e => ?_
  cases link_cases _ e
  exact TwO.next (TwO.need (rel_eq.2 rfl)) fun y => TwO.test Iff.rfl fun _ =>
    TwO.next (TwO.up (tw_tested a A (e.own (holds_own _)) (hs _ (group_ne e.2.2.1 e.2.1)) _ _)) fun _ => TwO.pure ⟨rfl, (h.close _).release _⟩
end Ogive.Pairs.Adaptive
