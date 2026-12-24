import SeedEngine.Proof.Game.SwapKeeps
/-! Calls of the adversary, other than a pass or fail. -/
noncomputable section
namespace SeedEngine.Proof.Game.Swap
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}
variable {s : Vault G} {rid : G.Dg} {B : G.Record} {ω ω' : Omega G} {P : G.Program} {N : G.Matching}

theorem plug_tables (hs : Inv X M s) (ω : Omega G) : Tables (plug s ω).F :=
  ⟨hs.tables.salt, hs.tables.store, hs.tables.made, hs.tables.went⟩

theorem follows_self (hs : Inv X M s) (ω : Omega G) : Follows M s (plug s ω).F :=
  Follows.of_records hs (plug_tables hs ω) (fun _ => rfl) rfl

/-- The answer and the new state read nothing hidden beyond the tests. -/
def Calm (M : G.Program → G.Matching) (s : Vault G) (ω ω' : Omega G) (c : G.Adv) : Prop :=
  blank <$> adversary M c (plug s ω).F = blank <$> adversary M c (plug s ω').F ∧
    Common.Leaves (fun r => Follows M s r.2) (adversary M c (plug s ω).F)

/-- In a program with a bare place or a sum that is not fixed, no place is covered. -/
theorem open_runs (hP : P.Good N X) (ns : ¬ P.Sealed) {h h' : G.Hand} (hh : P.Values h) (al : N.Alike h h')
    (las : h.las = h'.las) (x : G.H → G.Priv) (named : G.Replies) (r : ℕ) {p : G.Place} (hp : P.round p ≤ r + 1) :
    (P.Opens p .bare → P.truth h x (P.run h x named r) p = P.truth h' x (P.run h' x named r) p) ∧
      P.summed h (P.run h x named r) p = P.summed h' (P.run h' x named r) p :=
  (hP.cancels h h' x named r hh al las fun p c _ => absurd (hP.unread.2 p c) ns).1 p hp

theorem summed_eq (hP : P.Good N X) {h h' : G.Hand} (hh : P.Values h) (al : N.Alike h h') (las : h.las = h'.las)
    (x : G.H → G.Priv) (named : G.Replies) (r : ℕ) {p : G.Place} (hp : P.round p ≤ r + 1) :
    P.summed h (P.run h x named r) p = P.summed h' (P.run h' x named r) p := by
  by_cases ns : P.Sealed
  · cases e : P.role p with
    | sum S term ws cut b =>
      cases b with
      | true => exact (hP.unread.1 h h' hh al).2.1 _ _ p S term ws cut e
      | false => have := ns p; rw [e] at this; exact this.elim
    | _ => simp only [Program.summed, e]
  · exact (open_runs hP ns hh al las x named r hp).2

theorem enter_eq (hP : B.req.prog.Good N X) {t t' : G.Sets → G.Stream} (hh : B.req.prog.Values (B.hand t))
    (al : N.Alike (B.hand t) (B.hand t')) (x : G.Priv) (i : G.H) {r : ℕ} (hr : r ≤ B.stage + 1) (e : G.Replies) (y : G.Entry)
    (offset u : G.Replies) : B.enter t x i r e y offset u = B.enter t' x i r e y offset u := by
  have U := hP.unread.1 _ _ hh al
  have hs (a : G.Replies) : B.shownTerms t x i r a offset u = B.shownTerms t' x i r a offset u := funext fun p => by
    simp only [Record.shownTerms]
    split_ifs with k k'
    · rw [Record.run, Record.run, summed_eq hP hh al rfl _ _ _ (k.1 ▸ hr)]
    · rfl
    · rfl
  unfold Record.enter
  extract_lets P o a d lists o' a' d' lists'
  have ha : a = a' := funext fun p => U.2.2.1 i x e y p
  have hd : d = d' := by simp only [d, d', ha, hs]
  have hl : lists = lists' := funext fun p => by
    simp only [lists, lists']
    split_ifs
    · cases k : P.role p with
      | input j value =>
        simp only
        split_ifs with c
        · rw [truth_plus al.1 al.2.2.2 k (c.1 ▸ c.2)]
        · rfl
      | note j value =>
        simp only
        split_ifs with c
        · subst c
          rw [hd]
          exact congrArg some (U.2.2.2.1 p j value x _ _ k)
        · rfl
      | _ => rfl
    · rfl
  simp only [ha, hd, hl]

theorem enter_grows (h : Kept X M s rid B) (t : G.Sets → G.Stream) (x : G.Priv) (i : G.H) (r : ℕ) (e : G.Replies) (y : G.Entry)
    (offset u : G.Replies) : Grows M s rid B (B.enter t x i r e y offset u).2 where
  x := rfl
  req := rfl
  car := rfl
  las := rfl
  priv _ := rfl
  stage := le_rfl
  named _ _ := rfl
  spoiled := id
  spoiled' := h.spoiled
  first := h.late
  own p hp := by
    by_cases k : (B.own p).isSome
    · exact h.own p k
    · simp only [Record.enter, Option.isSome_or, Bool.or_eq_true, k, or_false, Bool.false_eq_true] at hp
      unfold Program.Formed
      split_ifs at hp
      · cases e : B.req.prog.role p with
        | input j value =>
          simp only [e] at hp ⊢
          split_ifs at hp with c
          · exact not_not.2 (c.1 ▸ c.2)
          · simp at hp
        | kept => simp [e] at hp
        | opened => simp [e] at hp
        | _ => exact id
      · simp at hp

theorem calm_go (hs : Inv X M s) (i n) : Calm M s ω ω' (.go i n) := by
  have self := follows_self hs ω
  simp only [Calm, adversary, plug, hidF] at self ⊢
  cases k : s.F.stand i n with
  | joined rid =>
    simp only
    cases e : s.F.records rid with
    | none => exact ⟨rfl, self⟩
    | some B =>
      simp only
      split_ifs
      · refine ⟨rfl, Follows.of_records hs ⟨hs.tables.salt, hs.tables.store, hs.tables.made, fun j m y hy => ?_⟩ (fun _ => rfl) rfl⟩
        by_cases c : j = i ∧ m = n
        · obtain ⟨rfl, rfl⟩ := c
          simp only [put, update_self, Option.some.injEq] at hy
          subst hy
          exact ⟨B, e, rfl⟩
        · refine hs.tables.went j m y ?_
          by_cases c' : j = i
          · subst c'
            simpa only [put, update_self, update_of_ne fun a : m = n => c ⟨rfl, a⟩] using hy
          · simpa only [put, update_of_ne c'] using hy
      · exact ⟨rfl, self⟩
  | _ => exact ⟨rfl, self⟩

theorem calm_name (hs : Inv X M s) (rid e) : Calm M s ω ω' (.name rid e) := by
  have self := follows_self hs ω
  simp only [Calm, adversary, plug, hidF] at self ⊢
  cases k : s.F.records rid with
  | none => exact ⟨rfl, self⟩
  | some B =>
    simp only
    split_ifs
    · have h := hs.kept rid B k
      exact ⟨rfl, Follows.of_note hs (hs.tables.of_note k (by rfl) rfl (fun _ => id) rfl rfl rfl hs.tables.made) rfl k rfl
        ⟨rfl, rfl, rfl, rfl, fun _ => rfl, Nat.le_succ _, fun p hp => if_neg fun c => by omega, h.own, id, h.spoiled, h.late⟩⟩
    · exact ⟨rfl, self⟩

theorem calm_show (hX : X.Ok M) (hs : Inv X M s) (hl : Left M (plug s ω)) (hr : Right M (plug s ω')) (rid places)
    (hf : Fair M (plug s ω) (.inl (.inr (.show rid places)))) : Calm M s ω ω' (.show rid places) := by
  refine ⟨congrArg (fun a => (pure (a, hidF s.F blankΩ.1) : Prog G.Hash (Hash.Ans G) _)) (funext fun p => ?_), follows_self hs ω⟩
  show (match s.F.records rid with | some B => _ | none => _) = match s.F.records rid with | some B => _ | none => _
  cases k : s.F.records rid with
  | none => rfl
  | some B =>
    simp only
    split_ifs with c
    · have h := hs.kept rid B k
      have al := h.alike (hl rid B k).1 (hr rid B k).1
      rcases hf B k p c.2.1 with a | a
      · exact ((h.good hX).unread.1 _ _ (h.values _) al).1 _ _ _ _ p a
      · refine (open_runs (h.good hX) (fun z => ?_) (h.values _) al rfl _ _ _ c.2.2.1).1 a
        obtain ⟨S, φ, e⟩ := a
        have := z p
        rw [e] at this
        exact this
    · rfl

theorem calm_spoil (hs : Inv X M s) (hl : Left M (plug s ω)) (hr : Right M (plug s ω')) (rid) : Calm M s ω ω' (.spoil rid) := by
  have self := follows_self hs ω
  cases k : s.F.records rid with
  | none =>
    simp only [Calm, adversary, plug, hidF, k] at self ⊢
    exact ⟨rfl, self⟩
  | some B =>
    have e := Option.some.inj ((hl rid B k).1.trans (hr rid B k).1.symm)
    simp only [Calm, adversary, plug, hidF, k] at self e ⊢
    split_ifs with c
    · have h := hs.kept rid B k
      rw [e]
      exact ⟨rfl, Follows.of_note hs (hs.tables.of_note k (by rfl) rfl (fun _ => id) rfl rfl rfl hs.tables.made) rfl k rfl
        ⟨rfl, rfl, rfl, rfl, fun _ => rfl, le_rfl, fun _ _ => rfl, h.own, fun _ => trivial, fun _ => ⟨c.1, c.2.1⟩, h.late⟩⟩
    · exact ⟨rfl, self⟩

theorem calm_enter (hX : X.Ok M) (hs : Inv X M s) (hl : Left M (plug s ω)) (hr : Right M (plug s ω')) (i n e offset) :
    Calm M s ω ω' (.enter i n e offset) := by
  have self := follows_self hs ω
  cases k₁ : s.F.stand i n with
  | going rid r =>
    cases k₂ : s.F.entry i n with
    | none => simp only [Calm, adversary, plug, hidF, k₁, k₂] at self ⊢; exact ⟨rfl, self⟩
    | some y =>
      cases k : s.F.records rid with
      | none => simp only [Calm, adversary, plug, hidF, k₁, k₂, k] at self ⊢; exact ⟨rfl, self⟩
      | some B =>
        cases k₃ : B.priv i with
        | none => simp only [Calm, adversary, plug, hidF, k₁, k₂, k, k₃] at self ⊢; exact ⟨rfl, self⟩
        | some x =>
          have h := hs.kept rid B k
          have al := h.alike (hl rid B k).1 (hr rid B k).1
          have early := ((h.good hX).unread.1 _ _ (h.values _) al).2.2.2.2 i
          have en := fun c => enter_eq (h.good hX) (h.values _) al x i (r := r) c
          simp only [Record.hand] at early
          simp only [Calm, adversary, plug, hidF, k₁, k₂, k, k₃] at self early en ⊢
          split_ifs with c
          · refine ⟨?_, fun u => Follows.of_note hs (hs.tables.of_note k (by rfl) rfl (fun _ => id) rfl rfl rfl hs.tables.made) rfl k rfl
              (enter_grows h ..)⟩
            simp only [early, en c.2.2]
            rfl
          · exact ⟨rfl, self⟩
  | _ => simp only [Calm, adversary, plug, hidF, k₁] at self ⊢; exact ⟨rfl, self⟩

theorem step_plain (ok : G.Ok) (hX : X.Ok M) (c : G.Adv) (hc : ∀ i n o, c ≠ .judge i n o) : Step X M (.inl (.inr c)) := by
  refine step_adv c fun s hs ω ω' hl hf hr => ?_
  cases c with
  | hash z => exact ⟨rfl, fun _ => follows_self hs ω⟩
  | fix k =>
    refine ⟨rfl, Follows.of_records hs ⟨fun i h => ⟨(hs.tables.salt i h).1, rfl⟩, hs.tables.store, hs.tables.made,
      hs.tables.went⟩ (fun h => ?_) rfl⟩
    obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 h
    show some (s.F.known.getD k) = _
    rw [e]; rfl
  | points => exact ⟨rfl, follows_self hs ω⟩
  | go i n => exact calm_go hs i n
  | name rid e => exact calm_name hs rid e
  | «show» rid places => exact calm_show hX hs hl hr rid places hf
  | enter i n e offset => exact calm_enter hX hs hl hr i n e offset
  | spoil rid => exact calm_spoil hs hl hr rid
  | judge i n o => exact absurd rfl (hc i n o)

end SeedEngine.Proof.Game.Swap
