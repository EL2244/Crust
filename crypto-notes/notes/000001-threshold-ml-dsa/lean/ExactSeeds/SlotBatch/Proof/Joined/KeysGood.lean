import ExactSeeds.SlotBatch.Proof.Joined.KeysGoodSane
import ExactSeeds.SlotBatch.Proof.Joined.PointsFill
/-! # Many keys: the facts on the world with true keys last -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Keys
open Classical Finset Function Common Suite
open SlotRuns (Engine Rg Wire)
open SeedEngine.Setting (Call)
open Prep.Key.Design (flat program)

namespace Acts
variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {N : Finset S.E.Name}

theorem getD_left {α : Type} [Zero α] {n m : ℕ} (a : Fin n → α) (b : Fin m → α) (i : Fin n) :
    (List.ofFn a ++ List.ofFn b).getD i 0 = a i := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left]
theorem getD_right {α : Type} [Zero α] {n m : ℕ} (a : Fin n → α) (b : Fin m → α) (k : Fin m) :
    (List.ofFn a ++ List.ofFn b).getD (n + k) 0 = b k := by
  simp [List.getD_eq_getElem?_getD]

/-- A pass gives the points that the key and the named points fix. -/
theorem points_true {E C k'} (f : S.Fits E C k') {d : Desk S × Tape S} (h : Sane N d) {i rid} {o : S.E.Result}
    (p : Passed d.1 (S.holder i) rid o) : ∃ y κ, namedOn d.1 rid = some y ∧ d.1.1.2 rid = some κ ∧
      ((S.K.decode o.shown).rho, (S.K.decode o.shown).t.getD 0) = (κ.1, image (S.K.expandA κ.1) κ.2) ∧
      (S.spread fun s x => (o.held s x).elim 0 (·.point)) = truePoints (S.J (S.K.expandA κ.1)) (S.K.expandA κ.1) κ.2 y i := by
  obtain ⟨R, y, κ, hR, hf, hv, sh, pts⟩ := p
  refine ⟨_, κ, by rw [namedOn, hR, Option.bind_some, hf]; rfl, hv, sh, ?_⟩
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 (f.programs _ _ (h.records rid R hR).2.2.1).2.1
  have e := (S.π.ok _ _ hz).1
  have point (s x) (hw : R.req.prog.out s x ≠ none) : (o.held s x).elim 0 (·.point) =
      (S.E.kind s).pts.fill ((S.E.kind s).slot x.2) (G.plus.1.map S.holder.toEmbedding)
        (S.K.reading.wire R.req.prog (KeyBatch.sharings κ.2) s x) (y s x) (S.holder i) := by
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 hw
    have sl : u.wire.slot = x.2 := by
      rw [← e] at hu
      obtain ⟨u', -, rfl⟩ := Option.map_eq_some_iff.1 (show ((flat z).out s x).map _ = some u from hu)
      rfl
    have := pts s x
    rw [hu] at this
    obtain ⟨b, hb, eb⟩ := Option.map_eq_some_iff.1 this
    rw [hb, ← f.sets.2.2, ← sl]; exact eb
  have q (n v y) := (equiv_fill S.K.toQ.symm S.holder _ _ (fun j => S.K.toQ.symm_apply_eq.2 (f.points j).2) G.plus.1 _ v y i).trans
    (congrArg (G.ptsQ.fill · _ _ _ i) (S.K.toQ.symm_apply_eq.2 (f.stands n).2))
  have p (n v y) := (equiv_fill S.K.toP.symm S.holder _ _ (fun j => S.K.toP.symm_apply_eq.2 (f.points j).1) G.plus.1 _ v y i).trans
    (congrArg (G.ptsP.fill · _ _ _ i) (S.K.toP.symm_apply_eq.2 (f.stands n).1))
  funext c w n
  unfold truePoints
  rw [f.keyed.1]
  by_cases hk : S.keyed c w n
  swap
  · rw [if_neg fun h => hk h.2]; exact if_neg hk
  have out := f.keyed.2 _ _ (h.records rid R hR).2.2.1 c w n hk
  have named (l) : (S.spread fun s x => y s x (S.holder l)) c w n = _ := if_pos hk
  refine (if_pos hk).trans ?_
  cases c <;> cases w <;> try exact (if_neg fun h => nomatch h.1).symm
  all_goals rw [if_pos ⟨rfl, hk⟩]
  all_goals simp only [SlotRuns.Engine.wires, named]
  case short.key₁ j =>
    exact ((congrArg S.K.toP.symm (point .small _ (out _ rfl))).trans (p _ _ _)).trans (congrArg (G.ptsP.fill _ _ · _ i)
      ((S.K.toP.symm_apply_apply _).trans (getD_left _ _ j)))
  case short.key₂ j =>
    exact ((congrArg S.K.toP.symm (point .small _ (out _ rfl))).trans (p _ _ _)).trans (congrArg (G.ptsP.fill _ _ · _ i)
      ((S.K.toP.symm_apply_apply _).trans (getD_right _ _ j)))
  case long.key₁ j =>
    exact ((congrArg S.K.toQ.symm (point .large _ (out _ rfl))).trans (q _ _ _)).trans (congrArg (G.ptsQ.fill _ _ · _ i)
      ((S.K.toQ.symm_apply_apply _).trans (getD_left _ _ j)))
  case long.key₂ j =>
    exact ((congrArg S.K.toQ.symm (point .large _ (out _ rfl))).trans (q _ _ _)).trans (congrArg (G.ptsQ.fill _ _ · _ i)
      ((S.K.toQ.symm_apply_apply _).trans (getD_right _ _ j)))

variable {F : Family S} {o : Option (Rho × Pair)} {k : ℕ}
/-- A call of the engine, read on the ideal step alone. -/
theorem mem_engine {c : S.E.Call} {z : Upper S × Ground F} {r}
    (hr : r ∈ (lawWith (under (low F o k) upper) (call (R := Down.Ans) (.inl c)) z).support) :
    ∃ y ∈ (lawWith (base o k) (layers c z.1) z.2.1).support, r.1 = y.1.1.1 ∧ r.2.2.1 = y.2 := by
  rw [lawWith_call, under_upper, PMF.mem_support_map_iff] at hr
  obtain ⟨y, hy, rfl⟩ := hr
  refine ⟨(y.1, y.2.1), ?_, rfl, rfl⟩
  rw [← lawWith_abs (h := fun x => low F o k (.inl x)) (fun γ : Ground F => γ.1) (fun x γ => ?_), PMF.mem_support_map_iff]
  · exact ⟨y, hy, rfl⟩
  · exact (PMF.map_comp _ _ _).trans (PMF.map_id _)
theorem engine_quiet {c : S.E.Call} (h₁ : ∀ i, c ≠ .draw i) (h₂ : ∀ i x p, c ≠ .start i x p) (h₃ : ∀ i n, c ≠ .result i n)
    {z : Upper S × Ground F} {m : S.Memory} (h : Sane N z.2.1 ∧ Kept m z.2.1.1) :
    ∀ r ∈ (lawWith (under (low F o k) upper) (call (R := Down.Ans) (.inl c)) z).support, Sane N r.2.2.1 ∧ Kept m r.2.2.1.1 := by
  intro r hr
  obtain ⟨y, hy, -, e⟩ := mem_engine hr
  exact e ▸ quiet_run (layers_quiet c _ h₁ h₂ h₃) h y hy
theorem kept_shut {m : S.Memory} {d : Desk S} (h : Kept m d) (i n) :
    Kept { m with runs := update m.runs i ((m.runs i).modify n fun y => (y.1, y.2.1, false)) } d := by
  refine ⟨h.salts, fun j y hy => ?_, h.keys⟩
  by_cases c : j = i
  · subst c
    dsimp only at hy
    rw [update_self] at hy
    obtain ⟨a, ha⟩ := List.mem_iff_getElem?.1 hy
    rw [List.getElem?_modify] at ha
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 ha
    have := h.runs j b (List.mem_of_getElem? hb)
    split <;> exact this
  · exact h.runs j y (by simpa only [update_of_ne c] using hy)
end Acts
open Acts

theorem goodStays : GoodStays := by
  intro Γ G S E C k' f _ F o k
  refine ⟨⟨⟨fun _ _ e => (by cases e), fun _ _ _ _ _ _ _ e => (by cases e), List.nodup_nil, fun _ e => (by cases e),
    fun _ e => absurd rfl e⟩, fun _ => rfl, fun _ _ e => (by cases e), fun _ _ _ e => (by cases e)⟩, ?_⟩
  rintro x ⟨⟨m, ⟨⟩⟩, z⟩ N h r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  have done {N' : Finset S.E.Name} {u : Left F} (g : Good F N u) : Good F (N ∪ N') u := ⟨sane_more g.1 subset_union_left, g.2⟩
  have sends (c : S.E.Call) (h₁ : ∀ i, c ≠ .draw i) (h₂ : ∀ i x p, c ≠ .start i x p) (h₃ : ∀ i n, c ≠ .result i n) (i n)
      {g : Call.Ans S.E c → S.Answer × S.Memory × Unit}
      (hg : ∀ a, (g a).2.1 = m ∨ (g a).2.1 = { m with runs := update m.runs i ((m.runs i).modify n fun y => (y.1, y.2.1, false)) }) :
      ∀ y ∈ (lawWith (under (low F o k) upper) (g <$> call (R := Down.Ans) (.inl c)) z).support, Good F N (y.1.2, y.2) := by
    intro y hy
    obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
    have t := engine_quiet h₁ h₂ h₃ h w hw
    refine ⟨t.1, ?_⟩
    obtain e | e := hg w.1 <;> simp only [e]
    exacts [t.2, kept_shut t.2 i n]
  rcases x with x | x
  · obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
    exact done (engine_quiet (c := .hash x) (by simp) (by simp) (by simp) h w hw)
  cases x with
  | fix t =>
    obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
    exact done (engine_quiet (c := .fix t) (by simp) (by simp) (by simp) h w hw)
  | draw i =>
    obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
    obtain ⟨v, hv, a, e⟩ := mem_engine hw
    rw [layers_draw] at hv
    obtain ⟨b, hb, rfl⟩ := mem_lawWith_map.1 hv
    rw [lawWith_call] at hb
    have t := after_draw h b hb
    obtain ⟨a', w⟩ := w
    dsimp only at a e
    subst a
    refine done ?_
    rcases c : b.1 with _ | g <;> rw [c] at t <;> exact ⟨e ▸ t.1, e ▸ t.2⟩
  | start i x =>
    obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
    obtain ⟨v, hv, a, e⟩ := mem_engine hw
    rw [layers_start] at hv
    obtain ⟨b, hb, hv⟩ := mem_lawWith_seq.1 hv
    rw [lawWith_call] at hb
    have t := after_start h b hb
    obtain ⟨a', w⟩ := w
    dsimp only at a e
    subst a
    obtain ⟨_ | ⟨rid, n⟩, b⟩ := b
    · obtain rfl := mem_lawWith_pure.1 hv
      exact done ⟨e ▸ t.1, e ▸ t.2⟩
    · have t' := quiet_run (started_quiet _ x z.1 (some (rid, n))) t v hv
      obtain ⟨b', -, rfl⟩ := mem_lawWith_map.1 hv
      exact ⟨e ▸ t'.1, e ▸ t'.2⟩
  | join i n a =>
    refine done ?_
    simp only [parties, host] at hy
    split at hy
    · exact sends _ (by simp) (by simp) (by simp) i n (fun a => by cases a <;> simp) y hy
    · obtain rfl := mem_lawWith_pure.1 hy; exact h
  | round i n a =>
    refine done ?_
    simp only [parties, host] at hy
    split at hy
    · exact sends _ (by simp) (by simp) (by simp) i n (fun a => by cases a <;> simp) y hy
    · obtain rfl := mem_lawWith_pure.1 hy; exact h
  | verdict i n a =>
    refine done ?_
    simp only [parties, host] at hy
    split at hy
    swap
    · obtain rfl := mem_lawWith_pure.1 hy; exact h
    rename_i run rid hn
    obtain ⟨w, hw, hy⟩ := mem_lawWith_seq.1 hy
    have t := engine_quiet (c := .verdict (S.holder i) run a) (by simp) (by simp) (by simp) h w hw
    obtain ⟨w', hw', hy⟩ := mem_lawWith_seq.1 hy
    obtain ⟨v, hv, a, e⟩ := mem_engine hw'
    rw [layers_result] at hv
    obtain ⟨b, hb, rfl⟩ := mem_lawWith_map.1 hv
    rw [lawWith_call, base_result, PMF.mem_support_pure_iff] at hb
    subst hb
    have along := (t.2.runs i _ (List.mem_of_getElem? hn)).1
    dsimp only at a e along
    split at hy
    · rename_i out ho
      obtain rfl := mem_lawWith_pure.1 hy
      have p : Passed w.2.2.1.1 (S.holder i) rid out := by
        rw [ho] at a
        unfold On at along
        split at a <;> cases a
        rename_i hs
        simpa only [hs] using along
      have s := kept_shut t.2 i n
      refine ⟨e ▸ t.1, e ▸ s.salts, e ▸ s.runs, fun j kid q hq => e ▸ ?_⟩
      dsimp only at hq
      by_cases c : j = i
      · subst c
        rw [update_self] at hq
        by_cases c' : kid = (rid, (S.K.decode out.shown).rho, (S.K.decode out.shown).t.getD 0)
        · subst c'
          rw [update_self] at hq
          obtain rfl := Option.some.inj hq
          exact points_true f t.1 p
        · rw [update_of_ne c'] at hq; exact t.2.keys _ _ _ hq
      · rw [update_of_ne c] at hq; exact t.2.keys _ _ _ hq
    · obtain rfl := mem_lawWith_pure.1 hy
      exact ⟨e ▸ t.1, e ▸ kept_shut t.2 i n⟩
  | under kid a =>
    refine done ?_
    simp only [parties, host] at hy
    split at hy
    · obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
      obtain ⟨w', hw', rfl⟩ := mem_lawWith_map.1 hw
      rw [lawWith_call, under_upper_key, PMF.mem_support_map_iff] at hw'
      obtain ⟨b, hb, rfl⟩ := hw'
      obtain ⟨b', -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hb
      exact h
    · obtain rfl := mem_lawWith_pure.1 hy; exact h
end ExactSeeds.SlotBatch.Joined.Proof.Keys
