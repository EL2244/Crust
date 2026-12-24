import ExactSeeds.SlotBatch.Proof.Joined.WholeBackGround
/-! # The whole protocol: the run over worlds apart is the run over one table -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Whole.Back
open Classical Finset Function Common Suite Label
open SlotRuns (Engine)
open SeedEngine.Setting (Call)
open SeedEngine.Setup.Setting (Serves Wire)

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Y : S.Keyring} {P : SeedEngine.Setup.Setting} {T : Serves S.E Y.keying P}
  {F : P.Dg → Y.keying.Fn} {W : P.Wiring} {H : Bytes → Out}
  {C : Finset G.H} {cap : ℕ} {strong : Bool} {ε : Type} {E : Stand S ε} {Salted : ε → S.E.H → Prop}
  {Sound : (kid : S.Kid) → Y.keying.Named → Cell Y kid → Prop}

/-- The party has run key generation. -/
def Active (m : S.Memory) (i : G.H) : Prop := m.runs i ≠ [] ∨ ∃ kid, m.keys i kid ≠ none
variable (T F Salted Sound) in
structure Settled (m : S.Memory) (u : Front Y W × ε × Cells Y) : Prop where
  firm : Firm T F u.1
  salted : ∀ j, Salted u.2.1 j → (u.1.gate.runs j).isSome
  active : ∀ i, Active m i → (u.1.gate.runs (S.holder i)).isSome
  sound : ∀ kid, Sound kid u.1.step.2 ((u.2.2 kid).getD (Cell.start Y kid))
  named : ∀ kid, ((u.2.2 kid).getD (Cell.start Y kid)).1.1.known ≠ none → u.1.gate.name ≠ none
/-- The call goes to set-up or engine and reads no stream. -/
def Plainly : Below Y W → Prop
  | .inl c => isStream c = false
  | .inr _ => False

section Steps
variable (hs : E.Salts Salted) (moves : ∀ kid named named' c, Sound kid named c → c.1.1.known = none → Sound kid named' c)
include hs moves
theorem settled_above {m : S.Memory} (c : Below Y W) (u) (hc : Plainly c) (i : Settled T F Salted Sound m u) :
    ∀ r ∈ (lowA T F H C cap strong E c u).support, Settled T F Salted Sound m r.2 := by
  rcases c with c | _
  swap
  · exact hc.elim
  obtain ⟨f, e, w⟩ := u
  intro r hr
  rw [low_above] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  obtain ⟨firm, up, keep⟩ := lawWith_leaves (through_firm T F call c hc f i.firm) e y hy
  have salt := only_inv (Inv := fun e' => ∀ j, Salted e' j → (f.gate.runs j).isSome) (fun x s hx a r hr j h =>
    (hs.engine x s j r hr h).elim (a j) (hx j)) (through_draws T F c hc f) i.salted y hy
  refine ⟨firm, fun j h => up j (salt j h), fun j h => up _ (i.active j h), fun kid => ?_, fun kid h => (keep (i.named kid h)).1⟩
  by_cases k : ((w kid).getD (Cell.start Y kid)).1.1.known = none
  · exact moves kid _ _ _ (i.sound kid) k
  · exact (keep (i.named kid k)).2 ▸ i.sound kid
omit hs moves in
theorem only_atop (c : Acts S P W) (hc : ∀ kid x, c ≠ .inr (.inr (.under kid x))) (m) : Only Plainly (atop Y C W c m) := by
  obtain ⟨m, ⟨⟩⟩ := m
  rcases c with (c | ⟨i, n⟩) | z | x
  · exact only_map (only_call rfl)
  · exact only_map (only_call rfl)
  · exact only_map (only_call rfl)
  cases x
  case under kid x => exact absurd rfl (hc kid x)
  case fix | draw | start => exact only_map (only_call rfl)
  case join | round =>
    simp only [atop, parties, host]
    split
    · exact only_map (only_call rfl)
    · trivial
  case verdict =>
    simp only [atop, parties, host]
    split
    · exact only_seq (only_call rfl) fun _ => only_seq (only_call rfl) fun a => by cases a <;> trivial
    · trivial
omit hs moves in
theorem active_atop (c : Acts S P W) (hc : ∀ i x, c ≠ .inr (.inr (.start i x))) (m : S.Memory) :
    Leaves (fun r => ∀ i, Active r.2.1 i → Active m i) (atop Y C W c (m, ())) := by
  have shut (i) (n : ℕ) (y) (e : (m.runs i)[n]? = some y) {m' : S.Memory} (g) (r : m'.runs = update m.runs i g)
      (k : ∀ j, j ≠ i → m'.keys j = m.keys j) (j) (h : Active m' j) : Active m j := by
    by_cases c : j = i
    · exact c ▸ .inl fun z => by simp [z] at e
    · simpa only [Active, r, update_of_ne c, k j c] using h
  rcases c with (c | ⟨i, n⟩) | z | x
  · exact fun _ _ h => h
  · exact fun _ _ h => h
  · exact fun _ _ h => h
  cases x
  case start i x => exact absurd rfl (hc i x)
  case fix => exact fun _ _ h => h
  case draw => exact fun a => by cases a <;> exact fun _ h => h
  case join | round =>
    simp only [atop, parties, host]
    split
    · rename_i e
      exact fun a => by cases a <;> first | exact fun _ h => h | exact shut _ _ _ e _ rfl fun _ _ => rfl
    · exact fun _ h => h
  case verdict =>
    simp only [atop, parties, host]
    split
    · rename_i e
      exact fun _ a => by
        cases a
        · exact shut _ _ _ e _ rfl fun _ _ => rfl
        · exact shut _ _ _ e _ rfl fun _ c => update_of_ne c _ _
    · exact fun _ h => h
  case under =>
    simp only [atop, parties, host]
    split
    · exact fun _ _ h => h
    · exact fun _ h => h
end Steps

variable (T F H C cap strong E) in
abbrev topA := under (lowA T F H C cap strong E) (atop Y C W)
theorem atop_under (kid : S.Kid) (x) (m : S.Memory) : atop Y C W (.inr (.inr (.under kid x))) (m, ()) = if m.Takes C kid x then
    (fun a => (some a, m, ())) <$> call (R := Below.Ans Y W) (.inr ⟨kid, fun i => (m.keys i kid).getD 0, x⟩) else pure (none, m, ()) := by
  simp only [atop, parties, host]
  split <;> rfl
theorem admitted {m : S.Memory} {u : Front Y W × ε × Cells Y} (i : Settled T F Salted Sound m u) {kid : S.Kid} {x}
    (t : m.Takes C kid x) : ∀ y, x = .inr y → u.1.gate.name ≠ none ∧ ∀ j ∈ y.party, (u.1.gate.runs (S.holder j)).isSome := by
  rintro y rfl
  have a (j) (h : m.keys j kid ≠ none) := i.active j (.inr ⟨kid, h⟩)
  simp only [Memory.Takes] at t
  cases e : y.party with
  | none => rw [e] at t; obtain ⟨j, -, h⟩ := t; exact ⟨i.firm.1 _ (a j h), nofun⟩
  | some j => rw [e] at t; exact ⟨i.firm.1 _ (a j t), fun _ h => Option.some.inj h ▸ a j t⟩
end ExactSeeds.SlotBatch.Joined.Proof.Whole.Back

namespace ExactSeeds.SlotBatch.Joined.Proof.Whole
open Classical Finset Function Common Suite Label Back

theorem grounded_of (hS : StoreStep) : Grounded := by
  intro Γ G S Y H C P T F W k δ apart cap strong B ε E e g Salted hs fresh
  obtain ⟨Sound, first, moves, step⟩ := hS Γ G S Y H C P T F W k δ apart cap strong g
  let Inv (u : (S.Memory × Unit) × Front Y W × ε × Cells Y) := Settled T F Salted Sound u.1.1 u.2
  have keeps (c : Acts S P W) (u) (_ : True) (i : Inv u) : ∀ r ∈ (topA T F H C cap strong E c u).support, Inv r.2 := by
    obtain ⟨⟨m, ⟨⟩⟩, f, e, w⟩ := u
    intro r hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    by_cases h₁ : ∃ kid x, c = .inr (.inr (.under kid x))
    · obtain ⟨kid, x, rfl⟩ := h₁
      rw [atop_under] at hy
      split at hy
      swap
      · obtain rfl := mem_lawWith_pure.1 hy; exact i
      rename_i t
      obtain ⟨a, ha, rfl⟩ := mem_lawWith_map.1 hy
      rw [lawWith_call] at ha
      by_cases q : E.Takes kid e
      · rw [low_taken _ _ _ _ _ _ _ _ _ _ _ q] at ha
        obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha
        refine ⟨i.firm, fun j h => i.salted j ?_, i.active, i.sound, i.named⟩
        obtain ⟨_, _, _, rfl⟩ | d := retold_cases x
        · exact hs.takes kid _ (.inr (.fix (told Y f.step.2 kid).1 (told Y f.step.2 kid).2 _)) e j z
            (lawWith_call E.alone _ _ ▸ hz) h
        · rw [d] at hz; exact hs.takes _ _ _ _ j z (lawWith_call E.alone _ _ ▸ hz) h
      · rw [low_apart _ _ _ _ _ _ _ _ _ _ _ q] at ha
        obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha
        obtain ⟨others, same⟩ := apart_keeps H C cap strong _ x _ w z hz
        have now := (step ε E.engine kid _ x f w e (i.sound kid) fun y e => (admitted i t y e).2).1 z hz
        refine ⟨i.firm, i.salted, i.active, fun kid' => ?_, fun kid' h => ?_⟩
        · by_cases c : kid' = kid
          · exact c ▸ now
          · exact (congrArg (fun o => Sound kid' f.step.2 (Option.getD o _)) (others kid' c)).mpr (i.sound kid')
        · by_cases c : kid' = kid
          · subst c
            rcases x with z' | y
            · exact i.named kid' (same ⟨z', rfl⟩ ▸ h)
            · exact (admitted i t y rfl).1
          · exact i.named kid' ((congrArg (fun o => (Option.getD o (Cell.start Y kid')).1.1.known ≠ none) (others kid' c)).mp h)
    have low := only_inv (settled_above (H := H) (C := C) (cap := cap) (strong := strong) hs moves (m := m))
      (only_atop c (fun kid x e => h₁ ⟨kid, x, e⟩) (m, ())) i y hy
    refine ⟨low.firm, low.salted, fun j h => ?_, low.sound, low.named⟩
    by_cases h₂ : ∃ i x, c = .inr (.inr (.start i x))
    swap
    · exact low.active j (lawWith_leaves (active_atop c (fun i x e => h₂ ⟨i, x, e⟩) m) _ y hy j h)
    obtain ⟨j', x, rfl⟩ := h₂
    obtain ⟨a, ha, rfl⟩ := mem_lawWith_map.1 hy
    rw [lawWith_call, low_above, through_start, lawWith_map, lawWith_call, PMF.map_comp] at ha
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha
    rcases z with ⟨_ | ⟨rid, macs⟩, e'⟩
    · exact i.active j h
    · by_cases c : j = j'
      · subst c
        exact i.salted _ (hs.start _ x e _ hz (Option.some_ne_none _))
      · exact i.active j (by simpa only [Active, Function.comp, update_of_ne c] using h)
  have same (c : Acts S P W) (u) (_ : True) (i : Inv u) : (topA T F H C cap strong E c u).map (fun r => (r.1, r.2.1, absL r.2.2)) =
      under (E.shared Y H C T F W) (atop Y C W) c (u.1, absL u.2) := by
    obtain ⟨⟨m, ⟨⟩⟩, f, e, w⟩ := u
    suffices h : (lawWith (lowA T F H C cap strong E) (atop Y C W c (m, ())) (f, e, w)).map (fun r => (r.1, absL r.2)) =
        lawWith (E.shared Y H C T F W) (atop Y C W c (m, ())) (absL (f, e, w)) by
      simp only [topA, under, ← h, PMF.map_comp]; rfl
    by_cases h₁ : ∃ kid x, c = .inr (.inr (.under kid x))
    swap
    · refine only_abs absL (Inv := fun _ => True) (fun x s hx _ => ?_) (fun _ _ _ _ _ _ => trivial)
        (only_atop c (fun kid x e => h₁ ⟨kid, x, e⟩) (m, ())) trivial
      rcases x with x | _
      exacts [abs_above T F H C cap strong E x hx s, hx.elim]
    obtain ⟨kid, x, rfl⟩ := h₁
    rw [atop_under]
    split
    swap
    · exact PMF.pure_map _ _
    rename_i t
    simp only [lawWith_map, lawWith_call, PMF.map_comp]
    by_cases q : E.Takes kid e
    · simp only [low_taken _ _ _ _ _ _ _ _ _ _ _ q, Stand.shared, absL, PMF.map_comp]
      erw [if_pos q, PMF.map_comp]
      rfl
    · have now := (step ε E.engine kid (fun i => (m.keys i kid).getD 0) x f w e (i.sound kid) fun y e => (admitted i t y e).2).2
      simp only [low_apart _ _ _ _ _ _ _ _ _ _ _ q, Stand.shared, absL, PMF.map_comp]
      erw [if_neg q, ← now, PMF.map_comp, PMF.map_comp]
      rfl
  simp only [outer, lawWith_sample_seq, PMF.map_bind]
  refine bind_congr_support _ fun f hf => ?_
  have start : Firm T F f := by
    obtain ⟨s, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hf
    exact ⟨fun _ h => absurd h Bool.false_ne_true, fun _ h => by cases h⟩
  have a := only_abs (fun u : (S.Memory × Unit) × Front Y W × ε × Cells Y => (u.1, absL u.2)) same keeps (only_true B)
    (s := (Keys.memory₀ S, f, e, fun _ => none)) ⟨start,
      fun j h => absurd h (fresh j),
      fun i h => h.elim (absurd rfl) fun ⟨_, h⟩ => absurd rfl h, fun kid => first kid _, fun kid h => absurd rfl h⟩
  have z : hidOf Y (fun _ => none) = fun _ => none := funext fun y => ite_self _
  simp only [absL, z] at a
  simp only [lawWith_map, lawWith_serve, PMF.map_comp]
  refine Eq.trans ?_ (congrArg _ a)
  simp only [PMF.map_comp]
  rfl
end ExactSeeds.SlotBatch.Joined.Proof.Whole
