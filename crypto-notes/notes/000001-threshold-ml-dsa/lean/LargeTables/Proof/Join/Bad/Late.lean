import LargeTables.Proof.Join.Bad.LatePass
import LargeTables.Proof.Join.Keeps.Facts

/-! # The masks of dealers outside C' may be drawn again before each turn, until the first pass reads them -/
noncomputable section
namespace LargeTables.Run.Over.Bad
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame
open MoulinTables (Shares KeyTest)
open scoped ENNReal
variable {p : Profile} {F : Frame p} {C C' : Finset p.Party} {N : ℕ} {X : F.Rules} {ν : Shares → PMF Pair} {key : KeyOnly.Key}

theorem stable_mid (x : Move' F) (s : Mid F) : Stable C' fun c => mid C C' N X ν key x (fill C' c s) := by
  have map {A : Type} {Φ : Cells F → O F (A × Mid F)} {g : O F (A × Mid F)} (h : ∀ c, Φ c = (fun r => (r.1, fill C' c r.2)) <$> g) : Stable C' Φ := .of_map g h
  cases x with
  | start j x => exact stable_start j x s
  | engine z =>
    by_cases hz : ∀ i n e a y, z ≠ .pass i n e a y
    · refine map (g := mid C C' N X ν key (.engine z) s) fun c => ?_
      simp only [mid_engine, fill, engine_adv c _ _ z hz, Functor.map_map]
    · push Not at hz; obtain ⟨i, n, e, a, y, rfl⟩ := hz; exact stable_pass i n e a y s
  | key => exact map (g := mid C C' N X ν key .key s) fun _ => rfl
  | share y r => exact map (g := mid C C' N X ν key (.share y r) s) fun _ => rfl
  | matrix => exact map (g := mid C C' N X ν key .matrix s) fun _ => rfl
  | weights g => exact map (g := mid C C' N X ν key (.weights g) s) fun _ => by simp only [mid_weights, Functor.map_map]
  | draw j => exact map (g := mid C C' N X ν key (.draw j) s) fun c => by simp only [mid_draw, fill, engine_draw, Functor.map_map]
  | move x =>
    refine map (g := mid C C' N X ν key (.move x) s) fun c => ?_
    by_cases h : ∀ κ l i, x ≠ .late (.plus κ l i)
    · simp only [mid_move _ _ _ _ _ _ _ x h, Functor.map_map]; rfl
    · push Not at h; obtain ⟨κ, l, i, rfl⟩ := h; simp only [mid_plus, Functor.map_map]; rfl
  | take j a y =>
    refine map (g := mid C C' N X ν key (.take j a y) s) fun c => ?_
    simp only [mid_take, fill]
    cases s.1.stage j <;> first | rfl | simp only [map_bind, Functor.map_map]
  | collect j n =>
    refine map (g := mid C C' N X ν key (.collect j n) s) fun c => ?_
    simp only [mid_collect, fill, engine_result]
    cases s.1.runs j n with
    | none => rfl
    | some o => simp only [Option.elim, bind_map_left, map_bind, Functor.map_map]

/-- The code for calls of H and for moves. -/
def hostOf {σ : Type} (k : (x : Move' F) → σ → O F (x.Ans × σ)) :
    (x : Bytes ⊕ Move' F) → σ → O F (Two (fun _ => Out) (Turn.Reply ℕ (Adv.Ans F.setting)) x × σ)
  | .inl z, s => (·, s) <$> onHash z
  | .inr x, s => k x s
theorem whole_host {σ α : Type} (P : Acts F α) (k : (x : Move' F) → σ → O F (x.Ans × σ)) (s : σ) : whole P k s = P.serve (hostOf k) s := by
  unfold whole; congr 1
theorem late_same {α : Type} (P : Acts F α) : (runM C C' N X ν false key P).Same
    (whole P (late C C' N X ν key) ({}, {}, fun _ => none) >>= fun r => sample (unif (Cells F)) >>= fun c => pure (r.1, fill C' c r.2)) := by
  rw [runM, whole_host, whole_host]
  refine .trans (Prog.Same.sample_const (unif (Cells F)) _).symm (@MoulinTables.Run.Kernel.serve_fill MoulinTables.Run.exactDraws _ _ _ _ _ _ _ _
    (hostOf (mid C C' N X ν key)) (hostOf (late C C' N X ν key)) (unif (Cells F)) (fill C') (fun _ => True)
    (fun _ _ _ => @MoulinTables.Run.Kernel.leaves_true MoulinTables.Run.exactDraws _ _ _ _) ?_ P ({}, {}, fun _ => none) trivial)
  rintro (z | x) u -
  · have h := same_of_map (C' := C') ((·, u) <$> onHash z)
    simp only [Functor.map_map] at h; exact h
  · exact stable_mid x u

theorem fillF_some {c : Cells F} {f : F.setting.Func} {rid B'} (h : (fillF C' c f).records rid = some B') : ∃ R, f.records rid = some R ∧ hide C' c rid R = B' :=
  Option.map_eq_some_iff.1 h
theorem some_fillF (c : Cells F) {f : F.setting.Func} {rid R} (h : f.records rid = some R) : (fillF C' c f).records rid = some (hide C' c rid R) := by
  rw [fillF_records, h]; rfl
theorem passed_fill (c : Cells F) {f : F.setting.Func} {o g} : Passed (fillF C' c f) o g ↔ Passed f o g :=
  ⟨fun ⟨rid, _, x, h, a, b⟩ => by obtain ⟨R, e, rfl⟩ := fillF_some h; exact ⟨rid, R, x, e, by simpa using a, by simpa using b⟩,
    fun ⟨rid, R, x, h, a, b⟩ => ⟨rid, _, x, some_fillF c h, by simpa using a, by simpa using b⟩⟩
theorem sound_fill (c : Cells F) {s : F.Home} {f : F.setting.Func} : Sound key false (fillF C' c f) s ↔ Sound key false f s := by
  simp only [Sound, passed_fill]
  refine or_congr Iff.rfl (and_congr ⟨fun h rid R g o x e a => h rid _ g o x (some_fillF c e) (by simpa using a), fun h rid B' g o x e a => ?_⟩ Iff.rfl)
  obtain ⟨R, e', rfl⟩ := fillF_some e
  exact h rid R g o x e' (by simpa using a)
theorem tidy_fill {M : Mode F} (c : Cells F) {f : F.setting.Func} (h : Tidy C C' X M f) : Tidy C C' X M (fillF C' c f) where
  fresh := h.fresh
  honest := h.honest
  joined i n rid e := let ⟨a, R, b, d⟩ := h.joined i n rid e; ⟨a, _, some_fillF c b, (hide_some ..).trans d⟩
  once := h.once
  record rid B' e := by
    obtain ⟨R, e', rfl⟩ := fillF_some e
    obtain ⟨a, ⟨i, b⟩, d⟩ := h.record rid R e'
    rw [hide_x, hide_prog]
    exact ⟨a, ⟨i, (hide_some ..).trans b⟩, fun j hj => d j ((hide_some c rid R j).symm.trans hj)⟩
  passed i n g e := let ⟨rid, R, a, b, d⟩ := h.passed i n g e; ⟨rid, _, a, some_fillF c b, (hide_first ..).trans d⟩
  first rid B' g e a := by
    obtain ⟨R, e', rfl⟩ := fillF_some e
    rw [hide_first] at a
    rw [hide_of_not _ _ _ fun k => by simp [k.1] at a]
    exact h.first rid R g e' a
  alone rid rid' R₁ R₂ g e e' a a' := by
    obtain ⟨_, b, rfl⟩ := fillF_some e; obtain ⟨_, b', rfl⟩ := fillF_some e'
    exact h.alone rid rid' _ _ g b b' ((hide_first ..).symm.trans a) ((hide_first ..).symm.trans a')
  made g e := let ⟨rid, R, a, b⟩ := h.made g e; ⟨rid, _, some_fillF c a, (hide_first ..).trans b⟩
theorem kept_fill {M : Mode F} {k₀} (c : Cells F) {s : F.Home} {f : F.setting.Func} (h : Kept C' M k₀ s f) : Kept C' M k₀ s (fillF C' c f) := by
  have eO : orderOf (fillF C' c f) = orderOf f := by funext i n; exact orderOf_fillF ..
  have eH : Holds (fillF C' c f) = Holds f := by funext j o g; simp only [Holds, eO]; rfl
  have eS (j x) : StageOk M s (fillF C' c f) j x = StageOk M s f j x := by cases x <;> simp only [StageOk, eO, eH] <;> rfl
  cases h
  constructor <;> first | assumption | (simp only [eO, eH, eS]; assumption)
theorem Inv.fill {n : ℕ} {s : F.Home} {f : F.setting.Func} {T : Tb F} (h : Inv C C' X key n s f T) (c : Cells F) : Inv C C' X key n s (fillF C' c f) T where
  reach := ⟨tidy_fill c h.reach.1, kept_fill c h.reach.2⟩
  named rid B' e := by obtain ⟨R, e', rfl⟩ := fillF_some e; rw [hide_x]; exact h.named rid R e'
  leads rid B' g e a := by obtain ⟨R, e', rfl⟩ := fillF_some e; exact h.leads rid R g e' ((hide_first ..).symm.trans a)
  macs := h.macs
  own := h.own
  shown := h.shown
  below := h.below
  top rid B' g o x e a := by obtain ⟨R, e', rfl⟩ := fillF_some e; exact h.top rid R g o x e' ((hide_x ..).symm.trans a)
  clear g e := let ⟨Old, a, b⟩ := h.clear g ((passed_fill c).1 e); ⟨Old, a, b.name, b.chain, b.weights⟩
  sound := (sound_fill c).2 h.sound

end LargeTables.Run.Over.Bad
