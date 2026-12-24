import Model.Lighter.StLowA
/-! The steps of the simulation. -/
namespace Lighter.Layer
open Skel Skel.Dist Skel.Prog Sig E2E Classical
attribute [local irreducible] unifNat draws prodF sumTo unif
variable {K : Layer} {sb : Ball} {A : Mat} {k : Key}
namespace Low
theorem play_look (μ : Y) (x : Bytes) : ∀ (l : List (Pos × Got)) (live : Bool) (j : Nat) (τ : Table Bytes Y) {r : Played},
    (K.play sb A μ live j l τ).Supp r → look r.tbl x = look τ x ∨ (look τ x = none ∧ ∃ z, x = bytesOf μ ++ z)
  | [], _, _, _, _, h => by rw [play] at h; rw [supp_pure h]; exact Or.inl rfl
  | (p, g) :: l, live, j, τ, r, h => by
    rw [play] at h
    obtain ⟨d, _, h⟩ := supp_bind h
    simp only at h
    split at h
    · obtain ⟨w, hw, _⟩ := h; cases hw
    · obtain ⟨u, _, h⟩ := supp_bind h
      obtain ⟨r', h, e⟩ := supp_map h
      have a := play_look μ x l _ _ _ h
      have b := plant_look x (K.pointsAt A μ (fun i => g.w i + p.2.2 i) d) u.1 τ
      rw [e]
      show look r'.tbl x = _ ∨ _
      rcases b with b | b
      · rw [b] at a; exact a
      · exact Or.inr ⟨b.1, points_pre b.2⟩
def Keep (σ σ' : PS Got Ph) : Prop := σ'.low.blocks = σ.low.blocks ∧ σ'.low.stage = σ.low.stage ∧ σ'.blocks = σ.blocks ∧
  (∀ μ ∈ σ.low.used, μ ∈ σ'.low.used) ∧ ∀ x, look σ'.low.tbl x = look σ.low.tbl x ∨ (look σ.low.tbl x = none ∧ ∃ μ ∈ σ'.low.used, ∃ z, x = bytesOf μ ++ z)
theorem keep_same {σ σ' : PS Got Ph} (h1 : σ'.low = σ.low) (h2 : σ'.blocks = σ.blocks) : Keep σ σ' :=
  ⟨by rw [h1], by rw [h1], h2, fun _ h => h1 ▸ h, fun _ => Or.inl (by rw [h1])⟩
theorem inner_keep {σ : PS Got Ph} {q : CallS} {r : AnsS × PS Got Ph} (h : (K.inner sb A σ q).Supp r) : Keep σ r.2 := by
  cases q with
  | base c => simp only [inner] at h; rw [supp_pure h]; exact keep_same rfl rfl
  | test p => simp only [inner] at h; rw [supp_pure h]; split <;> exact keep_same rfl rfl
  | release p => simp only [inner] at h; rw [supp_pure h]; split <;> exact keep_same rfl rfl
  | phase μ l =>
    simp only [inner] at h
    split at h
    · split at h
      · obtain ⟨u, hu, e⟩ := supp_map h
        rw [e]
        refine ⟨rfl, rfl, rfl, fun _ m => List.mem_cons_of_mem _ m, fun x => ?_⟩
        rcases play_look μ x _ _ _ _ hu with a | a
        · exact Or.inl a
        · exact Or.inr ⟨a.1, μ, List.mem_cons_self, a.2⟩
      · rw [supp_pure h]; exact keep_same rfl rfl
    · rw [supp_pure h]; exact keep_same rfl rfl
structure Rel (y : Y) (σ : PS Got Ph) (t : PS Got Ph × St) : Prop where
  same : t.1 = σ
  nil : σ.low.blocks = []
  stage : t.2.stage = max 1 σ.low.stage
  len : t.2.blocks.length = σ.blocks
  tbl : ∀ x, ¬ Pre55 y x → look t.2.tbl x = look σ.low.tbl x ∨ (look t.2.tbl x = none ∧ ∃ μ ∈ σ.low.used, ∃ z, x = bytesOf μ ++ z)
  new : ∀ n, 32 * σ.blocks ≤ n → n < 2 ^ 72 → ∀ z, look t.2.tbl (bytesOf (muAt y n) ++ z) = none
  used : ∀ μ ∈ t.2.used, ∃ n, μ = muAt y n
theorem Rel.keep {y : Y} {σ σ' : PS Got Ph} {L : St} (h : Rel y σ (σ, L)) (hk : Keep σ σ') : Rel y σ' (σ', L) := by
  obtain ⟨k1, k2, k3, k4, k5⟩ := hk
  refine ⟨rfl, k1.trans h.nil, k2 ▸ h.stage, k3 ▸ h.len, fun x hx => ?_, k3 ▸ h.new, h.used⟩
  rcases h.tbl x hx with a | ⟨a, μ, m, z⟩
  · rcases k5 x with b | b
    · exact Or.inl (a.trans b.symm)
    · exact Or.inr ⟨a.trans b.1, b.2⟩
  · exact Or.inr ⟨a, μ, k4 μ m, z⟩
abbrev StepLe (K : Layer) (sb : Ball) (A : Mat) (k : Key) (y : Y) (σ : PS Got Ph) (L : St) (q : CallS) : Prop :=
  ∀ (f : AnsS × PS Got Ph → Rat) (f' : AnsS × (PS Got Ph × St) → Rat), (∀ a u u', Rel y u u' → f (a, u) ≤ f' (a, u')) → (∀ r, 0 ≤ f' r) →
    (K.stepK sb A k (some y) σ q).E f ≤ (wrap (K.serveS sb A (K.keyAns' A k) y) (K.step sb A k) (σ, L) q).E f'
variable {y : Y} {σ : PS Got Ph} {L : St}
theorem s_inner (h : Rel y σ (σ, L)) {q : CallS} (e1 : K.stepK sb A k (some y) σ q = K.inner sb A σ q)
    (e2 : K.serveS sb A (K.keyAns' A k) y σ q = .coin (K.inner sb A σ q) .ret) : StepLe K sb A k y σ L q := fun f f' hf _ => by
  simp only [e1, wrap, e2, run, E_map, E_bind, E_pure]
  exact E_mono_supp fun r hr => hf r.1 r.2 (r.2, L) (h.keep (inner_keep hr))
theorem get_nil (hb : σ.low.blocks = []) (i a : Nat) : St.get σ.low i a = .done := by
  unfold St.get; rw [hb]; split <;> rfl
theorem s_no (h : Rel y σ (σ, L)) {c : Call} (e0 : K.step sb A k σ.low c = .pure (.no, σ.low))
    (e1 : K.stepK sb A k (some y) σ (.base c) = if ∃ y' x, some y = some y' ∧ c = .hash x ∧ Pre55 y' x then .zero else
      (K.step sb A k σ.low c).map fun r => (.base r.1, { σ with low := r.2 }))
    (e2 : K.serveS sb A (K.keyAns' A k) y σ (.base c) = .coin (K.inner sb A σ (.base c)) .ret) : StepLe K sb A k y σ L (.base c) := fun f f' hf h0 => by
  simp only [e1, wrap, e2, run, E_map, E_bind, E_pure, inner]
  split
  · rw [E_zero_dist]; exact h0 _
  · rw [e0, E_map, E_pure]; exact hf _ _ _ h
theorem s_hash (h : Rel y σ (σ, L)) (x : Bytes) : StepLe K sb A k y σ L (.base (.hash x)) := fun f f' hf h0 => by
  by_cases hp : Pre55 y x
  · have : ∃ y' x', some y = some y' ∧ Call.hash x = .hash x' ∧ Pre55 y' x' := ⟨y, x, rfl, rfl, hp⟩
    simp only [stepK, this, if_true, E_zero_dist]
    exact E_nonneg _ h0
  · have : ¬ ∃ y' x', some y = some y' ∧ Call.hash x = .hash x' ∧ Pre55 y' x' := fun ⟨_, _, a, b, c⟩ => by
      cases a; cases b; exact hp c
    simp only [stepK, this, if_false, step, wrap, serveS, E_map]
    cases hx : look σ.low.tbl x with
    | some v =>
      rw [E_lazy_some hx]
      simp only [run, E_pure]
      exact hf _ _ _ h
    | none =>
      have hx' : look L.tbl x = none := by
        rcases h.tbl x hp with a | a
        · exact a.trans hx
        · exact a.1
      rw [E_lazy_none hx]
      simp only [E_run_map, E_hashC']
      rw [E_lazy_none hx']
      refine E_mono _ fun v => hf _ _ _ ⟨rfl, h.nil, h.stage, h.len, fun z hz => ?_, fun n a b z => ?_, h.used⟩
      · by_cases e : x = z
        · left; simp only [look, e, if_true]
        · simp only [look, e, if_false]; exact h.tbl z hz
      · have e : ¬ x = bytesOf (muAt y n) ++ z := fun e => hp (e ▸ pre_mu y n z)
        simp only [look, e, if_false]; exact h.new n a b z
theorem s_key (h : Rel y σ (σ, L)) : StepLe K sb A k y σ L (.base .key) := fun f f' hf _ => by
  have : ¬ ∃ y' x', some y = some y' ∧ Call.key = .hash x' ∧ Pre55 y' x' := fun ⟨_, _, _, b, _⟩ => by cases b
  simp only [stepK, this, if_false, step, wrap, serveS, E_map, run, E_pure]
  by_cases e : σ.low.stage = 0
  · simp only [e, if_true]
    exact hf _ _ _ ⟨rfl, h.nil, by have := h.stage; rw [e] at this; exact this, h.len, h.tbl, h.new, h.used⟩
  · simp only [e, if_false]
    exact hf _ _ _ h
theorem s_conv (h : Rel y σ (σ, L)) (V) : StepLe K sb A k y σ L (.base (.convert V)) := fun f f' hf _ => by
  have : ¬ ∃ y' x', some y = some y' ∧ Call.convert V = .hash x' ∧ Pre55 y' x' := fun ⟨_, _, _, b, _⟩ => by cases b
  simp only [stepK, this, if_false, step, wrap, serveS, E_map, E_pure]
  by_cases e : σ.low.stage = 1
  · have e' : L.stage = 1 := by have := h.stage; rw [e] at this; exact this
    simp only [e, if_true, run, step, e', E_bind, E_pure]
    exact hf _ _ _ ⟨rfl, h.nil, rfl, h.len, h.tbl, h.new, h.used⟩
  · simp only [e, if_false, run, E_pure]
    exact hf _ _ _ h
theorem s_sample (hK : K.Fit) (hF : K.Full) (hL : K.toLevel.Ok) (hA : K.Apart A) (h : Rel y σ (σ, L)) (row f xa void) :
    StepLe K sb A k y σ L (.base (.sample row f xa void)) := fun g g' hg h0 => by
  by_cases hb : 2 ^ 61 ≤ σ.blocks ∧ (∃ R, K.rows[row]? = some R) ∧ 1 ≤ f ∧ f ≤ 63
  · obtain ⟨a, ⟨R, b⟩, c⟩ := hb
    simp only [stepK, b, c, a, and_self, if_true, E_zero_dist]
    exact E_nonneg _ h0
  simp only [stepK, wrap, serveS, run, E_map, E_bind, step]
  cases hR : K.rows[row]? with
  | none => simp only [E_pure, run]; exact hg _ _ _ h
  | some R =>
    by_cases hf : 1 ≤ f ∧ f ≤ 63
    · have hb' : ¬ 2 ^ 61 ≤ σ.blocks := fun a => hb ⟨a, ⟨R, hR⟩, hf⟩
      simp only [hf, and_self, if_true, hb', if_false, E_map, smpS, E_bind, E_run_map]
      refine E_mono _ fun x => ?_
      have hl : L.blocks.length = σ.blocks := h.len
      refine turn_le hK hF hL hA y (by omega) (R.nonce x) xa _ _ _ _ List.nodup_range (fun a ha => ?_) fun u L' P => hg _ _ _ ?_
      · have ha := List.mem_range.1 ha
        refine ⟨ha, ?_, h.new _ (by omega) (by omega)⟩
        simp [St.get, ha, ← hl]
      · obtain ⟨p1, p2, p3, p4⟩ := P
        refine ⟨rfl, h.nil, p1.trans h.stage, ?_, fun z hz => ?_, fun n a b z => ?_, fun μ m => (p3 μ m).elim (h.used μ) id⟩
        · show L'.blocks.length = σ.blocks + 1
          rw [p2]; simp [hl]
        · have := p4 z fun a _ w e => hz (e ▸ pre_mu y _ w)
          show look L'.tbl z = _ ∨ look L'.tbl z = none ∧ _
          rw [this]; exact h.tbl z hz
        · have a : 32 * (σ.blocks + 1) ≤ n := a
          refine (p4 _ fun c hc w e => ?_).trans (h.new n (by omega) b z)
          have := mu_inj b (by omega) e
          omega
    · simp only [hf, if_false, E_pure, run]; exact hg _ _ _ h
theorem step_le (hK : K.Fit) (hF : K.Full) (hL : K.toLevel.Ok) (hA : K.Apart A) (h : Rel y σ (σ, L)) (q : CallS) : StepLe K sb A k y σ L q := by
  cases q with
  | base c =>
    cases c with
    | hash x => exact s_hash h x
    | key => exact s_key h
    | convert V => exact s_conv h V
    | sample row f xa void => exact s_sample hK hF hL hA h row f xa void
    | opn i a μ wa => exact s_no h (by simp only [step, get_nil h.nil]) rfl rfl
    | test i a c => exact s_no h (by simp only [step, get_nil h.nil]) rfl rfl
    | release i a => exact s_no h (by simp only [step, get_nil h.nil]) rfl rfl
  | _ => exact s_inner h rfl rfl
theorem fin_le (ζ : Int) (x : Sol) {u : PS Got Ph} {u' : PS Got Ph × St} (h : Rel y u u') :
    (if ∃ y', some y = some y' ∧ Pre55 y' (bytesOf x.μ) then 0 else K.finS sb A k ζ x u.low) ≤ K.finS sb A k ζ x u'.2 := by
  have h0 : 0 ≤ K.finS sb A k ζ x u'.2 := (K.fin_test sb A ζ _ x _ _).1
  split
  · exact h0
  · rename_i hp
    have hp : ¬ Pre55 y (bytesOf x.μ) := fun a => hp ⟨y, rfl, a⟩
    by_cases hμ : x.μ ∈ u.low.used
    · unfold finS fin at *; rw [if_pos hμ]; exact h0
    · have hν : x.μ ∉ u'.2.used := fun m => by
        obtain ⟨n, e⟩ := h.used _ m
        exact hp (e ▸ take_mu y n)
      have e : look u.low.tbl (bytesOf x.μ ++ K.enc x.w1) = look u'.2.tbl (bytesOf x.μ ++ K.enc x.w1) := by
        rcases h.tbl _ (fun a => hp ((pre_app y x.μ (K.enc x.w1)).1 a)) with a | ⟨_, μ, m, z, e⟩
        · exact a.symm
        · have := (List.append_inj e (by rw [PF.bytesOf_length, PF.bytesOf_length])).1
          exact absurd (PF.bytesOf_inj this ▸ m) hμ
      unfold finS fin Pr Level.check
      rw [if_neg hμ, if_neg hν]
      simp only [E_run_map, PF.E_askH]
      exact le_of_eq' (E_lazy_fst_congr _ e fun v => ind (decide (K.Solves ζ A (fun i => K.abar A k.s i + x.sh i) (K.chal sb v) x)))
end Low
end Lighter.Layer
