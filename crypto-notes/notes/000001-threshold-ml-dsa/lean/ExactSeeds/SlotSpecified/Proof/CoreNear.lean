import ExactSeeds.SlotSpecified.Proof.Plan
import ExactSeeds.SlotBatch.Proof.Joined.KeysNear
/-! # Many keys: calls of the engine, with all keys true and with one key planted -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified.Proof.Many
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Call User Hash)
open Joined.Proof.Keys (Desk Tape Upper Twin Lost Grows IsPlanted base layers namedOn order_step base_grows twin_step reads
  layers_unread layers_result resultOf coupled_quiet coupled_support)

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Z : Paging S} {P : SeedEngine.Setup.Setting} {B : Type} {RB : B → Type}

section Shape
variable {γ φ : Type} (g : (c : Low Z) → γ → PMF (Low.Ans Z c × γ)) (Φ : Filter Z P RB φ)
/-- A call of the engine over a host for the calls below the simulators. -/
theorem under_upper (c : S.E.Call) (u : Upper S) (z : γ) : under g upper (.inl c) (u, z) =
    (lawWith (fun x => g (.inl x)) (layers c u) z).map fun r => (r.1.1.1, (r.1.1.2, r.1.2), r.2) := by
  simp only [under, upper, lawWith_map, lawWith_via, lawWith_call, PMF.map_comp]
  rfl
theorem under_upper_key (y : Lodged Z) (u : Upper S) (z : γ) :
    under g upper (.inr y) (u, z) = (g (.inr y) z).map fun r => (r.1, u, r.2) := by
  simp only [under, upper, lawWith_map, lawWith_call, PMF.map_comp]
  rfl
/-- The host below the parties. -/
abbrev mid := under (under g upper) (routed Φ)
/-- The host for calls of the engine. -/
abbrev eng (c : S.E.Call) := under g upper (.inl c)
theorem mid_up (c : Above Z P B) (f : φ) (u : Upper S × γ) :
    mid g Φ (.inl c) (f, u) = (lawWith (eng g) (Φ.go c f) u).map fun r => (r.1.1, r.1.2, r.2) := by
  simp only [mid, under.eq_1 (under g upper), routed, lawWith_via, lawWith_call]
theorem mid_key (kid key x) (f : φ) (u : Upper S) (z : γ) : mid g Φ (.inr ⟨kid, key, x⟩) (f, u, z) =
    (g (.inr ⟨kid, Φ.told f kid, key, x⟩) z).map fun r => (r.1, f, u, r.2) := by
  simp only [mid, under.eq_1 (under g upper), routed, lawWith_map, lawWith_call, under_upper_key, PMF.map_comp]
  rfl
theorem mid_result (j n) (f : φ) (u : Upper S × γ) :
    mid g Φ (.inl (.inr (.run (.result j n)))) (f, u) = (eng g (.result j n) u).map fun r => (r.1, f, r.2) := by
  rw [mid_up, Φ.result, lawWith_map, lawWith_call, PMF.map_comp]
  rfl
/-- The call reads a result. -/
def isResult : S.E.Call → Bool
  | .result .. => true
  | _ => false
/-- The calls of the parties that read no result. -/
def Unread (c : Above Z P B) : Prop := Above.loud c = false ∨ (∃ j z, c = .inr (.draw j z)) ∨ ∃ j x, c = .inr (.run (.start j x ()))
theorem go_unread {c : Above Z P B} (h : Unread c) (f : φ) : (Φ.go c f).Calls isResult 0 := by
  obtain h | ⟨j, z, rfl⟩ | ⟨j, x, rfl⟩ := h
  · exact (Φ.quiet c f h).of_le fun x => by cases x <;> simp [isResult, loud]
  · obtain e | ⟨_, e⟩ := Φ.draw j z f <;> rw [e]
    exacts [trivial, (Prog.Calls.call_zero rfl 0).map]
  · obtain ⟨_, e⟩ := Φ.start j x f
    rw [e]; exact (Prog.Calls.call_zero rfl 0).map
end Shape

variable {F : Family Z} {rho : Rho} {O : Single Z rho} {s₀ : Pair} (M : Mirrors F O s₀) (k : ℕ)
variable (rho s₀) in
abbrev kidOf (rid : S.E.Dg) : S.Kid := (rid, rho, image (S.K.expandA rho) s₀)
/-- Below the simulators, the two games stand side by side, where D holds the parties that have stored a key. -/
structure Near (D : S.E.Dg → G.H → Prop) (z : Ground F) (z' : Field F O) : Prop where
  tape : z'.1.2 = z.1.2
  twin : Twin rho s₀ k z.1.1 z'.1.1
  worlds : ∀ kid, ¬ IsPlanted rho s₀ k z.1.1 kid → z'.2.1 kid = z.2.1 kid
  seat : (z.1.1.2[k]? = none ∧ z'.2.2 = O.first) ∨
    ∃ rid, z.1.1.2[k]? = some rid ∧ M.Match rid (namedOn z.1.1 rid) (D rid) (z.2.1 (kidOf rho s₀ rid)) z'.2.2
def Spoilt (z : Ground F) : Prop := z.2.2 ∨ Lost k z.1.1
variable {M k}

theorem low_stays (o) (c : Low Z) (z : Ground F) (b : Spoilt k z) : ∀ r ∈ (low F o k c z).support, Spoilt k r.2 := by
  intro r hr
  rcases c with c | y <;> obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exacts [b.imp .inl (Lost.grows (base_grows c _ y hy)), b]

theorem near_step {D} {z : Ground F} {z' : Field F O} (n : Near M k D z z') (c : Joined.Proof.Keys.Ask S)
    (hc : ∀ i n, c ≠ .inl (.result i n)) :
    Coupled (fun r r' => Spoilt k r.2 ∨ (r.1 = r'.1 ∧ Near M k D r.2 r'.2)) 1 0 (low F (some (rho, s₀)) k (.inl c) z)
      (lowOn F O (image (S.K.expandA rho) s₀) k (.inl c) z') := by
  obtain ⟨⟨d, T⟩, w, hit⟩ := z
  obtain ⟨⟨d', T'⟩, w', u⟩ := z'
  obtain rfl : T' = T := n.tape
  have c₁ : Coupled (fun r r' => (Lost k r.2.1 ∨ (r.1 = r'.1 ∧ Twin rho s₀ k r.2.1 r'.2.1)) ∧ r.2.2 = r'.2.2) 1 0
      (base (some (rho, s₀)) k c (d, T')) (base (some (rho, standIn (image (S.K.expandA rho) s₀))) k c (d', T')) :=
    Coupled.map ((twin_step n.twin c hc).coupled _ T')
  refine Coupled.map ((coupled_support c₁ fun r hr => And.intro (base_grows c _ r hr) (order_step c _ r hr)).mono ?_ le_rfl le_rfl)
  rintro r r' ⟨⟨g, ord⟩, lost | ⟨e, t⟩, tape⟩
  · exact .inl (.inr lost)
  by_cases h : Hit F w d.1.2 r.2.1.1.2
  · exact .inl (.inl (.inr h))
  refine .inr ⟨e, tape.symm, t, fun kid hk => n.worlds kid fun p => hk ⟨p.1, p.2.1, g.planted p.2.2⟩, ?_⟩
  obtain ⟨no, first⟩ | ⟨rid, p, m⟩ := n.seat
  · cases e : r.2.1.2[k]? with
    | none => exact .inl ⟨rfl, first⟩
    | some rid =>
      refine .inr ⟨rid, rfl, ?_⟩
      obtain o | ⟨rid', o, fresh⟩ := ord
      · rw [o] at e; exact absurd (no.symm.trans e) (by simp)
      obtain rfl : rid' = rid := by
        rw [o, List.getElem?_append_right (List.getElem?_eq_none_iff.1 no)] at e
        exact (List.mem_singleton.1 (List.mem_of_getElem? e)).symm
      have : w (kidOf rho s₀ rid') = none := by
        by_contra c
        exact h ⟨_, _, c, fresh, (t.plant _ e).1, rfl⟩
      dsimp only at first ⊢
      rw [this, first]
      exact M.more _ _ _ _ _ _ _ (M.first _) (.inl rfl) fun _ => False.elim
  · refine .inr ⟨rid, g.planted p, M.more _ _ _ _ _ _ _ m ?_ fun _ => id⟩
    cases e : namedOn d rid with
    | none => exact .inl rfl
    | some y => exact .inr (g.named e)

theorem down_grows (o) (c : Down Z) (u : Upper S × Ground F) : ∀ r ∈ (under (low F o k) upper c u).support, Grows u.2.1 r.2.2.1 := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  refine lawWith_inv (Inv := fun z : Ground F => Grows u.2.1 z.1) (fun c z g r hr => ?_) _ (.refl _) y hy
  rcases c with c | y <;> obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exacts [g.trans (base_grows c _ y hy), g]
theorem down_stays (o) (c : Down Z) (u : Upper S × Ground F) (b : Spoilt k u.2) :
    ∀ r ∈ (under (low F o k) upper c u).support, Spoilt k r.2.2 := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact lawWith_inv (low_stays o) _ b y hy
/-- A call of the engine that reads no result. -/
theorem near_engine {D} {z : Ground F} {z' : Field F O} (n : Near M k D z z') (u : Upper S) (c : S.E.Call)
    (hc : ∀ i n, c ≠ .result i n) :
    Coupled (fun r r' => Spoilt k r.2.2 ∨ (r.1 = r'.1 ∧ r.2.1 = r'.2.1 ∧ Near M k D r.2.2 r'.2.2)) 1 0
      (eng (low F (some (rho, s₀)) k) c (u, z)) (eng (lowOn F O (image (S.K.expandA rho) s₀) k) c (u, z')) := by
  rw [eng, eng, under_upper, under_upper]
  refine Coupled.map ((coupled_quiet (o := reads) (Rel := Near M k D) (Bad := Spoilt k) (fun x s t e n _ => near_step n x ?_)
    (fun x => low_stays _ (.inl x)) (layers_unread c u hc) n).mono ?_ le_rfl le_rfl)
  · rintro i m rfl; cases e
  · rintro r r' (b | ⟨e, n⟩)
    exacts [.inl b, .inr ⟨by rw [e], by rw [e], n⟩]

variable {φ : Type} (Φ : Filter Z P RB φ)
variable (F rho s₀ k) in
abbrev midL := mid (low F (some (rho, s₀)) k) Φ
variable (F O s₀ k) in
abbrev midR := mid (lowOn F O (image (S.K.expandA rho) s₀) k) Φ
theorem mid_grows (o) (c : Below Z P B) (u : φ × Upper S × Ground F) :
    ∀ r ∈ (mid (low F o k) Φ c u).support, Grows u.2.2.1 r.2.2.2.1 := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact lawWith_inv (Inv := fun z : Upper S × Ground F => Grows u.2.2.1 z.2.1) (fun c z g r hr => g.trans (down_grows o c z r hr)) _
    (.refl _) y hy
theorem mid_stays (o) (c : Below Z P B) (u : φ × Upper S × Ground F) (b : Spoilt k u.2.2) :
    ∀ r ∈ (mid (low F o k) Φ c u).support, Spoilt k r.2.2.2 := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact lawWith_inv (Inv := fun z : Upper S × Ground F => Spoilt k z.2) (down_stays o) _ b y hy
/-- A call of set-up or engine that reads no result. -/
theorem near_mid {D} {z : Ground F} {z' : Field F O} (n : Near M k D z z') (f : φ) (u : Upper S) {c : Above Z P B} (hc : Unread c) :
    Coupled (fun r r' => Grows z.1 r.2.2.2.1 ∧
      (Spoilt k r.2.2.2 ∨ (r.1 = r'.1 ∧ r.2.1 = r'.2.1 ∧ r.2.2.1 = r'.2.2.1 ∧ Near M k D r.2.2.2 r'.2.2.2))) 1 0
      (midL F rho s₀ k Φ (.inl c) (f, u, z)) (midR F O s₀ k Φ (.inl c) (f, u, z')) := by
  refine coupled_support ?_ (mid_grows Φ _ _ (f, u, z))
  rw [midL, midR, mid_up, mid_up]
  refine Coupled.map ((coupled_quiet (o := isResult) (Rel := fun s t => s.1 = t.1 ∧ Near M k D s.2 t.2)
    (Bad := fun s : Upper S × Ground F => Spoilt k s.2) ?_ (fun x => down_stays _ (.inl x)) (go_unread Φ hc f)
    (s := (u, z)) (t := (u, z')) ⟨rfl, n⟩).mono ?_ le_rfl le_rfl)
  · rintro x ⟨a, s⟩ ⟨b, t⟩ e ⟨rfl, n⟩ -
    exact near_engine n a x (by rintro i m rfl; cases e)
  · rintro r r' (b | ⟨e, e', n⟩)
    exacts [.inl b, .inr ⟨by rw [e], by rw [e], e', n⟩]
theorem left_result (o i n) (f : φ) (u : Upper S) (z : Ground F) : mid (low F o k) Φ (.inl (.inr (.run (.result i n)))) (f, u, z) =
    .pure (resultOf z.1.1 i n, f, u, z.1, z.2.1, z.2.2 ∨ Hit F z.2.1 z.1.1.1.2 z.1.1.1.2) := by
  rw [mid_result, eng, under_upper, layers_result, lawWith_map, lawWith_call, low, Joined.Proof.Keys.Acts.base_result]
  simp only [PMF.pure_map]; rfl
theorem right_result (t i n) (f : φ) (u : Upper S) (z : Field F O) :
    mid (lowOn F O t k) Φ (.inl (.inr (.run (.result i n)))) (f, u, z) = .pure (resultOf z.1.1 i n, f, u, z) := by
  rw [mid_result, eng, under_upper, layers_result, lawWith_map, lawWith_call, lowOn, Joined.Proof.Keys.Acts.base_result]
  simp only [PMF.pure_map]; rfl
end ExactSeeds.SlotBatch.Joined.Specified.Proof.Many
