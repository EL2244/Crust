import Nunatak.Engine.Keygen.Proof.Wire.Mid
import Nunatak.Engine.Proof.Wire.Bytes
/-! # The ends of a delivery, and what the tables of pads and tags hold -/
noncomputable section
namespace Nunatak.Engine.Keygen.Wire
open Classical Function Common Common.Channels Nunatak.Protocol Hybrids Honest
open scoped ENNReal
variable {G : FieldQ} {κ : Kem} {Yb α : Type} {L : ℕ}

theorem third_facts : ∀ i c : Party, i ≠ c → third i c ≠ c ∧ third i c ≠ i ∧ third (third i c) c = i := by decide
theorem peer_of : ∀ i w c : Party, i ≠ c → w ≠ c → w ≠ i → w = third i c := by decide
theorem place_inj {ρ ρ' : ℕ} {w w' : Party} (h : ρ ≤ 8) (h' : ρ' ≤ 8) (e : place ρ w = place ρ' w') : ρ = ρ' ∧ w = w' := by
  have := congrArg (·.1.val) e
  simp only [place, Fin.val_ofNat] at this
  exact ⟨by omega, congrArg (·.2) e⟩
theorem Due.round {ρ : Roles} {r : ℕ} {i j : Party} {b : Body G} (h : Due ρ r i j b) : 2 ≤ r ∧ r ≤ 8 := by
  have : dueAt r (ρ.symm i) (ρ.symm j) := by rw [← due_isSome, h.1]; rfl
  simp only [dueAt, decide_eq_true_eq] at this
  omega
theorem puts_of_peek {N Y : Type} [Fintype Y] [Nonempty Y] {W : N → Option Y} {x : N} {y} (h : y ∈ (peek W x).support) :
    Puts W x y.1 y.2 := by
  obtain ⟨e, u⟩ := mem_peek h
  exact ⟨by rw [e, update_self], fun z hz => by rw [e, update_of_ne hz], u⟩
theorem puts_keeps {N Y : Type} {W W' : N → Option Y} {x z : N} {v y : Y} (h : Puts W x v W') (e : W z = some y) : W' z = some y := by
  by_cases a : z = x
  · subst a; rw [h.1, h.2.2 y e]
  · rw [h.2.1 z a, e]
/-- The tables grow, at the handle `hd` alone. -/
def At (hd : Handle) (W W' : Tabs₂ L) : Prop := (∀ z v, W.1 z = some v → W'.1 z = some v) ∧
  (∀ z v, W.2 z = some v → W'.2 z = some v) ∧ (∀ z, z.1 ≠ hd → W'.1 z = W.1 z) ∧ ∀ z, z.1 ≠ hd → W'.2 z = W.2 z
theorem At.refl (hd : Handle) (W : Tabs₂ L) : At hd W W := ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ => rfl, fun _ _ => rfl⟩
theorem mem_tag {z : Handle × Bytes} {W : Tabs₂ L} {y} (h : y ∈ (zHost L (.inr z) W).support) : y.2.1 = W.1 ∧ Puts W.2 z y.1 y.2.2 := by
  obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  exact ⟨rfl, puts_of_peek hv⟩
theorem mem_pad {z : Handle × Str64} {W : Tabs₂ L} {y} (h : y ∈ (zHost L (.inl z) W).support) : y.2.2 = W.2 ∧ Puts W.1 z y.1 y.2.1 := by
  obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  exact ⟨rfl, puts_of_peek hv⟩

variable [Fintype Yb] [Nonempty Yb] (C : Code G L) (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Tag)
  (F : Str32 → Name → (Yb × Link L) × KRec G) (c : Party) (expandA : Rho → Mat) (T : (x : Call G κ) → x.Reply)
  (U : PrfCall (ℕ × Str64) → Rec G Yb L) (k : ℕ)
omit [Fintype Yb] [Nonempty Yb] in
theorem at_pair (st : PState G κ) (ρ : ℕ) (j w : Party) (q : LProg G L α) (W : Tabs₂ L) :
    ∀ y ∈ (lawWith (zHost L) (q.via (pairAns F c T U k st ρ j w)) W).support, At (k, st.sid, place ρ w) W y.2 := by
  rw [lawWith_via]
  refine lawWith_inv (Inv := At (k, st.sid, place ρ w) W) ?_ q (.refl ..)
  rintro (y | y | b) W₁ ⟨a₁, a₂, a₃, a₄⟩ z hz <;> simp only [pairAns, lawWith_call] at hz
  · obtain ⟨e, p⟩ := mem_tag hz
    exact ⟨e ▸ a₁, fun _ _ h => puts_keeps p (a₂ _ _ h), e ▸ a₃, fun x h => (p.2.1 x fun e => h (congrArg Prod.fst e)).trans (a₄ x h)⟩
  · obtain ⟨e, p⟩ := mem_pad hz
    exact ⟨fun _ _ h => puts_keeps p (a₁ _ _ h), e ▸ a₂, fun x h => (p.2.1 x fun e => h (congrArg Prod.fst e)).trans (a₃ x h), e ▸ a₄⟩
  · cases mem_lawWith_pure.1 hz; exact ⟨a₁, a₂, a₃, a₄⟩
omit [Fintype Yb] [Nonempty Yb] in
/-- The message `m` went out as `o` at the handle `hd`: a broadcast as it is, and a body under the tag and the pad that the
tables now hold. -/
def Wrapped (hd : Handle) (m : Option (Msg G κ)) (o : Option Bytes) (W W' : Tabs₂ L) : Prop :=
  (bodyOf m = none ∧ o = none ∧ W' = W) ∨ ∃ h b t P, m = some (.body h b) ∧ o = some (addPad (C.enc b) P ++ List.ofFn t) ∧
    Puts W.2 (hd, C.heads h ++ C.enc b) t W'.2 ∧ Puts W.1 (hd, nm hd.2.1 (List.ofFn t)) P W'.1
/-- Each party's state holds its number and the roles of the run. -/
def Placed (r : Run G κ (Yb × Link L)) : Prop := ∀ i, (r.party i).me = i ∧ (r.party i).roles = r.roles
variable {C nm Mac F c expandA T U k}
theorem mem_rest {r : Run G κ (Yb × Link L)} {S : Wires} {i : Party} (hn : Placed r) (hi : i ≠ c) {ib : Option (Outbox G κ)}
    {W : Tabs₂ L} {y} (hy : y ∈ (lawWith (zHost L) (rest C nm Mac F c expandA T U k r S i ib) W).support) : ∃ Tb,
    y = ((none, Run.after { r with tables := Tb } i (r.party i).stage none, S), W) ∨
    ∃ ib' x o, ib = some ib' ∧ StepOk F c T U k (r.party i) ib' x ∧
      y.1.2 = (Run.after { r with tables := Tb } i (r.party i).stage (some x),
        update S (r.party i).stage (update (S (r.party i).stage) i o)) ∧
      Wrapped C nm (k, x.2.sid, place (r.party i).stage i) (x.1 (third i c)) o W y.2 := by
  rcases ib with _ | ib
  · exact ⟨r.tables, .inl (mem_lawWith_pure.1 hy)⟩
  obtain ⟨⟨⟨o, r'⟩, W₁⟩, h₁, hy⟩ := mem_lawWith_seq.1 hy
  obtain ⟨h₁, e₀⟩ := mem_lawWith_sample.1 h₁
  obtain rfl : W = W₁ := e₀.symm
  obtain ⟨e, ok⟩ := step_ok F c expandA T U k r i (hn i).1 hi ib _ h₁
  dsimp only at e ok hy
  refine ⟨r'.tables, ?_⟩
  rw [← e]
  rcases o with _ | x
  · exact .inl (mem_lawWith_pure.1 hy)
  obtain ⟨⟨a, W₂⟩, h₂, hy⟩ := mem_lawWith_seq.1 hy
  obtain rfl : W = W₂ := (mem_lawWith_sample.1 h₂).2.symm
  obtain ⟨⟨b, W₃⟩, h₃, hy⟩ := mem_lawWith_seq.1 hy
  cases mem_lawWith_pure.1 hy
  refine .inr ⟨ib, x, _, rfl, ok x rfl, rfl, ?_⟩
  simp only [Run.after, update_self] at h₃
  unfold travel at h₃
  split at h₃
  · rename_i hd b' e'
    simp only [wrap, map_bind, map_pure, via_bind, via_call, via_pure, pairAns] at h₃
    obtain ⟨t, ht, h₃⟩ := mem_lawWith_seq.1 h₃
    obtain ⟨P, hP, h₃⟩ := mem_lawWith_seq.1 h₃
    cases mem_lawWith_pure.1 h₃
    rw [lawWith_call] at ht hP
    obtain ⟨e₁, p₁⟩ := mem_tag ht
    obtain ⟨e₂, p₂⟩ := mem_pad hP
    exact .inr ⟨hd, b', t.1, P.1, e', rfl, e₂ ▸ p₁, e₁ ▸ p₂⟩
  · rename_i m no
    cases mem_lawWith_pure.1 h₃
    refine .inl ⟨?_, by cases x.1 (third i c) <;> rfl, rfl⟩
    unfold bodyOf
    split
    exacts [absurd ‹_› (no _ _), rfl]
theorem Wrapped.at {hd : Handle} {m : Option (Msg G κ)} {o : Option Bytes} {W W' : Tabs₂ L} (h : Wrapped C nm hd m o W W') :
    At hd W W' := by
  rcases h with ⟨-, -, rfl⟩ | ⟨_, _, _, _, -, -, p₁, p₂⟩
  · exact .refl ..
  · exact ⟨fun _ _ => puts_keeps p₂, fun _ _ => puts_keeps p₁, fun z h => p₂.2.1 z fun e => h (congrArg Prod.fst e),
      fun z h => p₁.2.1 z fun e => h (congrArg Prod.fst e)⟩
theorem Placed.stop {r : Run G κ (Yb × Link L)} (h : Placed r) (i : Party) (s : ℕ) (Tb : Tables G (Yb × Link L)) :
    Placed (Run.after { r with tables := Tb } i s none) := fun j => by
  simp only [Run.after]
  by_cases e : j = i
  · rw [e, update_self]; exact h i
  · rw [update_of_ne e]; exact h j
theorem Placed.step {r : Run G κ (Yb × Link L)} (h : Placed r) {i : Party} (s : ℕ) (Tb : Tables G (Yb × Link L)) {ib x}
    (ok : StepOk F c T U k (r.party i) ib x) : Placed (Run.after { r with tables := Tb } i s (some x)) := fun j => by
  simp only [Run.after]
  by_cases e : j = i
  · rw [e, update_self]; exact ⟨ok.base.1.trans (h i).1, ok.base.2.1.trans (h i).2⟩
  · rw [update_of_ne e]; exact h j
/-- A step from round 3 on whose input no result explains stops the party. -/
theorem rest_fails {r : Run G κ (Yb × Link L)} {S : Wires} {i : Party} (hn : Placed r) (hi : i ≠ c) (h3 : 3 ≤ (r.party i).stage)
    {ib : Outbox G κ} (no : ∀ st', ¬ Took (Fix F c T U k) (r.party i) ((r.party i).stage - 1) ib st') :
    stepLaw F c expandA T U k r i ib = .pure (none, r) := by
  refine ext_mean fun φ => (mean_congr _ fun y hy => ?_).trans ((mean_const _ _).trans (mean_pure _ _).symm)
  obtain ⟨e, ok⟩ := step_ok F c expandA T U k r i (hn i).1 hi ib _ hy
  simp only [stepLaw, runStep, lawWith_map, PMF.map_comp, PMF.mem_support_map_iff] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  rw [step_late₀ (h := h3)] at hz
  obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hz
  have := ((fixes_plain T U k).late r i _ _ _ _ _ v hv).1
  refine congrArg φ (Prod.ext ?_ ?_)
  · exact Option.eq_none_iff_forall_ne_some.2 fun x hx => no _ ((ok x hx).late h3).2.2.1
  · show ({ r with tables := v.1.2 } : Run G κ (Yb × Link L)) = r
    rw [this]

end Nunatak.Engine.Keygen.Wire
