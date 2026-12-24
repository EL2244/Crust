import SeedEngine.Specified.Proof.RealFitCalls
/-! The honest parties in query form are fit for the step to the plain world. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Finset Function Classical Common Setting Streaming Keyed.Proof
set_option linter.unusedSectionVars false

variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {X : G.Profile} {α β : Type} {short : Finset G.Tail}

variable (S) in
/-- A call of the hash, as a call of code in query form. -/
abbrev realLift (z : G.Hash) : HopsProg S (Hash.Ans G z) := call (R := HopsAns S) (.inl z)

theorem realHashOnly_route (p : Prog G.Hash (Hash.Ans G) α) : (hashOnly p).via (realRoute S) = p.via (realLift S) := by
  rw [hashOnly, via_via]; rfl

/-! ## The tuple is not read -/

/-- Calls whose answers hold a tuple. -/
def realTupled : G.Hash → Bool
  | .chain .. | .coin .. => true
  | _ => false

theorem realBlind_of_calls {p : G.Asking α} (h : p.Calls (Sum.elim realTupled fun _ => false) 0) :
    HopsBlind short (p.via (realRoute S)) := by
  refine .of_calls (realRoute_calls (fun z h => ?_) (fun _ _ _ h => ?_) h)
  · cases z <;> first | rfl | cases h
  · cases h

theorem realBlind_hash {p : Prog G.Hash (Hash.Ans G) α} (h : p.Calls realTupled 0) : HopsBlind short (p.via (realLift S)) :=
  realHashOnly_route (S := S) p ▸ realBlind_of_calls (realHashOnly_calls h)

theorem realBlind_call {z : G.Hash} {f : Hash.Ans G z → Prog G.Hash (Hash.Ans G) α} (e : ∀ a, f (hopsDrop (· ∈ short) z a) = f a)
    (h : ∀ a, HopsBlind short ((f a).via (realLift S))) : HopsBlind short ((call z >>= f).via (realLift S)) :=
  fun a => ⟨congrArg (Prog.via (realLift S)) (e a), h a⟩

theorem realAdvance_blind {P : G.Program} (hc : ∀ t ∉ short, ∀ r u, P.coins r (u, t) = P.coins r (0, t))
    (he : ∀ t ∉ short, ∀ b u, P.expand b (u, t) = P.expand b (0, t)) (j : G.H) (v : G.View) (sent : G.Msg) (e : G.Str) :
    HopsBlind short ((advance call X P j v sent e).via (realLift S)) := by
  have coin (rid b o) {f : G.Expansion → Prog G.Hash (Hash.Ans G) (Option G.View)} (hf : ∀ x, (f x).Calls realTupled 0) :
      HopsBlind short ((P.expand b <$> call (Hash.coin rid b o) >>= f).via (realLift S)) := by
    rw [bind_map_left]
    refine realBlind_call (fun ⟨u, t⟩ => ?_) fun a => realBlind_hash (hf _)
    by_cases h : t ∈ short
    · simp only [hopsDrop, h, if_true]
    · simp only [hopsDrop, h, if_false, he t h b u]
  have tr {β : Type} (f : (G.H → ℕ → G.K.Λ) → β) (g m l) : (trees call P g m l >>= fun z => pure (f z)).Calls realTupled 0 :=
    .bind (a := 0) (b := 0) (realTrees_zero (fun _ _ _ _ _ => rfl) ..) fun _ => trivial
  unfold advance
  dsimp only
  split
  · trivial
  split
  · trivial
  refine realBlind_call (fun ⟨d, u, t⟩ => ?_) fun a => ?_
  · by_cases h : t ∈ short
    · simp only [hopsDrop, h, if_true]
    · simp only [hopsDrop, h, if_false, hc t h _ u]
  · split
    · exact coin _ _ _ fun _ => .ite (tr ..) trivial
    split
    · exact coin _ _ _ fun _ => .ite (tr ..) trivial
    · exact realBlind_hash (.ite (tr ..) trivial)

theorem realCode_blind (suff : ∀ x y, X.parse x = some y → ∀ t ∉ short,
      (∀ r u, y.prog.coins r (u, t) = y.prog.coins r (0, t)) ∧ ∀ b u, y.prog.expand b (u, t) = y.prog.expand b (0, t))
    {s : G.Real} (hs : Inv X s) {c : G.Call} (hc : ∀ z, c ≠ .hash z) : HopsBlind short (realCode S X c s) := by
  have base := realAsks_calls (X := X) (o := realTupled) (a := 0) (fun _ _ _ _ _ => rfl) (fun _ => le_rfl) c s
  cases c with
  | hash z => exact absurd rfl (hc z)
  | reply i n e entry =>
    simp only [realCode, asks]
    split
    · next L hL =>
      obtain ⟨-, -, x, hx⟩ := hs.runs i n L (.inr hL)
      split
      · rw [via_bind, realHashOnly_route]
        refine (realAdvance_blind (fun t h => (suff x _ hx t h).1) (fun t h => (suff x _ hx t h).2) ..).bind fun r => ?_
        cases r
        · trivial
        · exact realBlind_of_calls (.bind (a := 0) (b := 0) (reading_zero fun _ _ _ => rfl) fun _ =>
            .bind (a := 0) (b := 0) (realHashOnly_calls (realSend_zero (fun _ _ _ _ _ => rfl) ..)) fun _ => trivial)
      · trivial
    · trivial
  | _ => exact realBlind_of_calls base

/-! ## Seeds are read under names that were given -/

/-- A program that reads seeds under names in D only. -/
theorem realNamed_within {p : HopsProg S α} {D : Set G.Dg} {E : α → Prop}
    (h : p.Calls (Sum.elim (fun _ => false) fun u => ∃ n U, u = .seed n U ∧ n ∉ D) 0) (l : Common.Leaves E p) {D' : Set G.Dg}
    (sub : D ⊆ D') : HopsNamed p D' fun a D'' => E a ∧ D' ⊆ D'' := by
  induction p generalizing D' with
  | ret a => exact ⟨l, Set.Subset.rfl⟩
  | draw d k ih => exact fun b => ih b (h b) (l b) sub
  | ask x k ih =>
    have h₂ (a) := (h.2 a).mono (Nat.sub_le ..)
    cases x with
    | inl z =>
      exact fun a => (ih a (h₂ a) (l a) (sub.trans (subset_hopsAdd D' z a))).mono
        fun _ _ _ e => ⟨e.1, (subset_hopsAdd D' z a).trans e.2⟩
    | inr u =>
      refine ⟨fun n U e => sub (by_contra fun k => ?_), fun a => ih a (h₂ a) (l a) sub⟩
      have := h.1
      simp only [Sum.elim_inr, decide_eq_true (show ∃ n U, u = .seed n U ∧ n ∉ D from ⟨n, U, e, k⟩)] at this
      cases this

/-- The names of all runs and joins lie in D. -/
def RealKnown (D : Set G.Dg) (s : G.Real) : Prop :=
  (∀ i n L, Going (s.runs i n) L → L.view.rid ∈ D) ∧ ∀ i n y, s.joined i n = some y → y.2 ∈ D

theorem RealKnown.mono {D D' : Set G.Dg} {s : G.Real} (h : RealKnown D s) (e : D ⊆ D') : RealKnown D' s :=
  ⟨fun i n L k => e (h.1 i n L k), fun i n y k => e (h.2 i n y k)⟩

theorem RealKnown.step {D : Set G.Dg} {s : G.Real} (hs : RealKnown D s) {c : G.Call} (hc : c.starts = false) {r : β × G.Real}
    (h : Stepped X c s r) : RealKnown D r.2 := by
  obtain ⟨ρ, h⟩ := h
  refine ⟨fun i n L e => ?_, fun i n y e => ?_⟩
  · rcases h.runs i n L e with ⟨L₀, k, -, e₂⟩ | ⟨x, priv, rfl, -⟩
    · exact e₂ ▸ hs.1 i n L₀ k
    · cases hc
  · rcases h.joined i n y e with k | ⟨L, k, rfl⟩
    exacts [hs.2 i n y k, hs.1 i n L k]

theorem realStart_named {D : Set G.Dg} {s : G.Real} (hs : RealKnown D s) (i : G.H) (x : G.Name) (priv : G.Priv) :
    HopsNamed ((engine X (.start i x priv) s).via (realLift S)) D fun r D' => RealKnown D' r.2 := by
  simp only [engine]
  split
  · exact hs
  split
  · intro rid
    refine ⟨fun l m L h => ?_, fun l m y h => Set.subset_insert _ _ (hs.2 l m y h)⟩
    dsimp only at h
    rw [put_apply] at h
    split_ifs at h
    · obtain rfl := going_joining h
      exact Set.mem_insert _ _
    · exact Set.subset_insert _ _ (hs.1 l m L h)
  · exact hs

theorem realCode_known {D : Set G.Dg} {s : G.Real} (hs : RealKnown D s) (c : G.Call) :
    HopsNamed (realCode S X c s) D fun r D' => RealKnown D' r.2 := by
  by_cases hc : c.starts = false
  · have few := asks_named (X := X) (B := univ.filter (· ∈ D)) (s := s)
      ⟨fun i n L e => mem_filter.2 ⟨mem_univ _, hs.1 i n L e⟩, fun i n y e => mem_filter.2 ⟨mem_univ _, hs.2 i n y e⟩⟩ c
    refine (realNamed_within (D := D) (realRoute_calls (fun _ h => h) (fun _ _ u h => ?_) few)
      (Ends.via (Ends.mono (stepped_asks c s) fun _ => hs.step hc) _) Set.Subset.rfl).mono fun _ _ _ e => e.1.mono e.2
    simpa using h
  cases c with
  | start i x priv =>
    simp only [realCode, asks]
    rw [via_bind, realHashOnly_route]
    refine (realStart_named hs i x priv).bind fun o D' _ ho => ?_
    split
    · refine (HopsNamed.of_leaves (E := fun r => r.2 = o.2) (realRoute_calls (o := Sum.elim (fun _ => false) fun y => hopsSeeds (.inr y.2.2))
        (fun z h => by cases h) (fun _ _ _ h => h) (.bind (a := 0) (b := 0) (reading_zero ?_) fun _ => .pure _ _))
        (Ends.via (Ends.seq _ fun _ => Ends.pure (by rfl)) _) D').mono fun _ _ _ e => e.1 ▸ ho.mono e.2
      rintro u - ⟨v, rfl⟩
      rfl
    · exact ho
  | _ => exact absurd rfl hc

theorem HopsNamed.and_leaves {p : HopsProg S α} {D : Set G.Dg} {P : α → Set G.Dg → Prop} {E : α → Prop} (h : HopsNamed p D P)
    (l : Common.Leaves E p) : HopsNamed p D fun a D' => E a ∧ P a D' := by
  induction p generalizing D with
  | ret a => exact ⟨l, h⟩
  | draw d k ih => exact fun b => ih b (h b) (l b)
  | ask x k ih =>
    cases x with
    | inl z => exact fun a => ih a (h a) (l a)
    | inr u => exact ⟨h.1, fun a => ih a (h.2 a) (l a)⟩

theorem realFit : RealFit := fun G _ Y S X short suff => by
  refine ⟨fun D s => Inv X s ∧ RealKnown D s, ⟨fun _ _ => rfl, realCode_tails, realCode_seeds, fun _ _ _ e h => ⟨h.1, h.2.mono e⟩,
    fun _ s h => ⟨h.1.dressed s.hid fun _ => rfl, h.2⟩, fun _ _ _ hc h => realCode_blind suff h.1 hc,
    fun _ _ c h => (realCode_known h.2 c).and_leaves (Ends.via (inv_asks h.1 c) _), fun _ _ i n t h e => ?_⟩, Inv.first _, fun _ _ _ h => ?_, fun _ _ _ h => ?_⟩
  · obtain ⟨L, a, rfl⟩ := realStage_some e
    exact h.2.1 i n L a
  · rcases h with h | h <;> cases h
  · cases h

end SeedEngine.Specified.Proof
