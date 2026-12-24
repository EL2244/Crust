import ExactSeeds.SlotBatch.Proof.Joined.KeysTwinAsk
import ExactSeeds.SlotBatch.Proof.Joined.KeysGoodGrows
/-! # Many keys: calls of the engine, with all keys true and with one key planted -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Keys
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Call User Hash)

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {F : Family S} {rho : Rho} {O : Single S rho} {s₀ : Pair}
  (M : Mirrors F O s₀) (k : ℕ)

theorem order_step {o k} (c : Ask S) (d : Desk S × Tape S) : ∀ r ∈ (base o k c d).support,
    r.2.1.2 = d.1.2 ∨ ∃ rid, r.2.1.2 = d.1.2 ++ [rid] ∧ d.1.1.2 rid = none := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := Acts.mem_base.1 hr
  obtain ⟨⟨⟨s, v⟩, l⟩, T⟩ := d
  rcases c with c | c
  · obtain ⟨_, _, rfl⟩ := mem_lawWith_map.1 hy; exact .inl rfl
  · simp only [stepWith] at hy
    split at hy <;> obtain ⟨_, _, rfl⟩ := mem_lawWith_map.1 hy
    · rename_i h _ _; exact .inr ⟨_, rfl, h.choose_spec.2.1⟩
    · exact .inl rfl

variable (rho s₀) in
abbrev kidOf (rid : S.E.Dg) : S.Kid := (rid, rho, image (S.K.expandA rho) s₀)
variable (rho s₀) in
abbrev IsPlanted (d : Desk S) (kid : S.Kid) : Prop :=
  kid.2.1 = rho ∧ kid.2.2 = image (S.K.expandA rho) s₀ ∧ d.2[k]? = some kid.1
/-- Below the simulators, the two games stand side by side, where `D` holds the parties that have stored a key. -/
structure Near (D : S.E.Dg → G.H → Prop) (z : Ground F) (z' : Field F O) : Prop where
  tape : z'.1.2 = z.1.2
  twin : Twin rho s₀ k z.1.1 z'.1.1
  worlds : ∀ kid, ¬ IsPlanted rho s₀ k z.1.1 kid → z'.2.1 kid = z.2.1 kid
  seat : (z.1.1.2[k]? = none ∧ z'.2.2 = O.first) ∨
    ∃ rid, z.1.1.2[k]? = some rid ∧ M.Match rid (namedOn z.1.1 rid) (D rid) (z.2.1 (kidOf rho s₀ rid)) z'.2.2
def Spoilt (z : Ground F) : Prop := z.2.2 ∨ Lost k z.1.1
variable {M k}

theorem Lost.grows {d d' : Desk S × Tape S} (g : Grows d d') : Lost k d.1 → Lost k d'.1 := fun ⟨rid, R, h, hR, sp⟩ =>
  let ⟨R', e, _, _, _, s⟩ := g.records rid R hR; ⟨rid, R', g.planted h, e, s sp⟩
theorem low_stays (o) (c : Low S) (z : Ground F) (b : Spoilt k z) : ∀ r ∈ (low F o k c z).support, Spoilt k r.2 := by
  intro r hr
  rcases c with c | ⟨kid, key, x⟩ <;> obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exacts [b.imp .inl (Lost.grows (base_grows c _ y hy)), b]

theorem near_step {D} {z : Ground F} {z' : Field F O} (n : Near M k D z z') (c : Ask S) (hc : ∀ i n, c ≠ .inl (.result i n)) :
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

/-- The call reads a result. -/
def reads : Ask S → Bool
  | .inl (.result ..) => true
  | _ => false
theorem layers_unread (c : S.E.Call) (u : Upper S) (h : ∀ i n, c ≠ .result i n) : (layers c u).Calls reads 0 := by
  have le {α : Type} {p : Prog (Ask S) (Told S) α} (hp : p.Calls loud 0) : p.Calls reads 0 :=
    hp.of_le fun x => by rcases x with x | x; cases x <;> simp [reads, loud]; simp [reads]
  by_cases h₁ : ∃ i, c = .draw i
  · obtain ⟨i, rfl⟩ := h₁; exact (Prog.Calls.call_zero rfl 0).map
  by_cases h₂ : ∃ i x p, c = .start i x p
  · obtain ⟨i, x, p, rfl⟩ := h₂
    rw [layers_start]
    exact Prog.Calls.bind_le (.call_zero rfl 0) (fun _ => le (started_quiet ..)) le_rfl
  exact le (layers_quiet c u (fun i e => h₁ ⟨i, e⟩) (fun i x p e => h₂ ⟨i, x, p, e⟩) h)

variable (F rho s₀ k) in
abbrev downL := under (low F (some (rho, s₀)) k) upper
variable (F O s₀ k) in
abbrev downR := under (lowOn F O (image (S.K.expandA rho) s₀) k) upper
theorem down_grows (o) (c : S.Down) (u : Upper S × Ground F) : ∀ r ∈ (under (low F o k) upper c u).support, Grows u.2.1 r.2.2.1 := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  refine lawWith_inv (Inv := fun z : Ground F => Grows u.2.1 z.1) (fun c z g r hr => ?_) _ (.refl _) y hy
  rcases c with c | ⟨kid, key, x⟩ <;> obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exacts [g.trans (base_grows c _ y hy), g]
theorem down_stays (o) (c : S.Down) (u : Upper S × Ground F) (b : Spoilt k u.2) :
    ∀ r ∈ (under (low F o k) upper c u).support, Spoilt k r.2.2 := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact lawWith_inv (low_stays o) _ b y hy
/-- A call of the engine that reads no result. -/
theorem near_engine {D} {z : Ground F} {z' : Field F O} (n : Near M k D z z') (u : Upper S) (c : S.E.Call)
    (hc : ∀ i n, c ≠ .result i n) :
    Coupled (fun r r' => Grows z.1 r.2.2.1 ∧ (Spoilt k r.2.2 ∨ (r.1 = r'.1 ∧ r.2.1 = r'.2.1 ∧ Near M k D r.2.2 r'.2.2))) 1 0
      (downL F rho s₀ k (.inl c) (u, z)) (downR F O s₀ k (.inl c) (u, z')) := by
  refine coupled_support ?_ (down_grows _ _ (u, z))
  rw [downL, downR, under_upper, under_upper]
  refine Coupled.map ((coupled_quiet (o := reads) (Rel := Near M k D) (Bad := Spoilt k) (fun x s t e n _ => near_step n x ?_)
    (fun x => low_stays _ (.inl x)) (layers_unread c u hc) n).mono ?_ le_rfl le_rfl)
  · rintro i m rfl; cases e
  · rintro r r' (b | ⟨e, n⟩)
    exacts [.inl b, .inr ⟨by rw [e], by rw [e], n⟩]
/-- The result of a run. -/
def resultOf (d : Desk S) (i : S.E.H) (n : ℕ) : Option S.E.Result :=
  match d.1.1.stand i n with | .passed out => some out | _ => none
theorem left_result (o i n) (u : Upper S) (z : Ground F) : under (low F o k) upper (.inl (.result i n)) (u, z) =
    .pure (resultOf z.1.1 i n, u, z.1, z.2.1, z.2.2 ∨ Hit F z.2.1 z.1.1.1.2 z.1.1.1.2) := by
  rw [under_upper, layers_result, lawWith_map, lawWith_call, low, Acts.base_result]
  simp only [PMF.pure_map]; rfl
theorem right_result (t i n) (u : Upper S) (z : Field F O) : under (lowOn F O t k) upper (.inl (.result i n)) (u, z) =
    .pure (resultOf z.1.1 i n, u, z) := by
  rw [under_upper, layers_result, lawWith_map, lawWith_call, lowOn, Acts.base_result]
  simp only [PMF.pure_map]; rfl
end ExactSeeds.SlotBatch.Joined.Proof.Keys
