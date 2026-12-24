import LargeTables.Proof.Join.Keeps.Tidy
import LargeTables.Proof.Join.Keeps.Kept.Start
import LargeTables.Proof.Join.Keeps.Kept.Share

/-! # Moves keep the memory true -/
noncomputable section
namespace LargeTables.Run.Over
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame
open LargeTables.Wire (keyPoints still)
open MoulinTables (Shares KeyTest)
variable {p : Profile} {F : Frame p} {C C' : Finset p.Party} {N : ℕ} {X : F.Rules} {M : Mode F} {k₀ : Option Public}

theorem order_first {f : F.setting.Func} {rid} {B : F.setting.Record} (b : f.records rid = some B) (i n g o j m) :
    orderOf (firstAt f i n rid g B o) j m = orderOf f j m := by
  simp only [orderOf, firstAt]
  cases f.joined j m with
  | none => rfl
  | some r =>
    by_cases e : r = rid
    · subst e; simp [b]
    · simp [update_of_ne e]

theorem order_congr {f f' : F.setting.Func} (a : f'.joined = f.joined) (b : f'.records = f.records) (j m) : orderOf f' j m = orderOf f j m := by
  simp only [orderOf, a, b]

theorem Reach.kept_step (ok : Setup F X C C') (hw : Rewrites C' M.change) {s s'} (h : Reach C C' X M k₀ s) (m : Moves C C' N X M k₀ s s') :
    Kept C' M k₀ s'.1 s'.2 := by
  have gr := h.grows ok hw m
  obtain ⟨t, h⟩ := h
  have same {f : F.setting.Func} (j : p.Party) : Later j f f := .refl j f
  cases m with
  | same => exact h
  | key s f hd => exact h.func hw t same rfl h.salts (fun _ _ _ e => e) rfl rfl rfl (.inr ⟨hd, rfl⟩) fun _ => rfl
  | share s f key y ring f' hd _ old e =>
    have := ok.frame.engine.holders
    obtain ⟨i₀⟩ : Nonempty p.Party := Fintype.card_pos_iff.1 (show 0 < Fintype.card F.setting.H by omega)
    subst e; exact h.share ok.sets.2 i₀ y ring hd old
  | draw s f j a =>
    refine h.func hw t (fun i => ⟨fun _ => rfl, fun _ => rfl, fun _ _ e => e, fun _ _ e => e⟩) rfl (fun i => ?_) (fun _ _ _ e => e) rfl rfl rfl (.inl rfl) fun _ => rfl
    have : ∀ i, s.salts i = f.salts.count i := h.salts
    by_cases e : i = j
    · subst e; simp [Salts.draw, this i]
    · simp [Salts.draw, update_of_ne e, this i]
  | spend s f j | ready s f =>
    exact h.func hw t (fun i => ⟨fun _ => rfl, fun _ => rfl, fun _ _ e => e, fun _ _ e => e⟩) rfl h.salts (fun _ _ _ e => e) rfl rfl rfl (.inl rfl) fun _ => rfl
  | start s f j x next y rid priv B hn hd _ _ ha _ hB hx _ => exact h.start hw t hn hd ha hB hx
  | first s f j n g a b c =>
    have sj := h.stage j
    rw [b] at sj
    exact h.restage (b := s.seeded) hw t sj.1 (by simp [b]) (by simp) id h.seeded
      ⟨sj.1, ⟨n, h.runs j n _ a, c⟩, rfl, rfl, by simp, by simpa using sj.2⟩
  | second s f j n g g₁ o l o₁ c a b e =>
    have sj := h.stage j
    rw [b] at sj
    obtain ⟨r₁, r₂, r₃, r₄, r₅, ⟨v, r₆, n', r₇⟩, r₈⟩ := sj
    obtain rfl := h.seconds j n n' _ _ _ _ (h.runs j n _ a) r₇
    refine h.restage (b := s.seeded) hw t r₁ (by simp [b]) (by simp) id h.seeded ⟨r₁, r₂, r₃, by simp [r₆], by simp, ?_⟩
    rw [if_neg (by simp)]
    exact ⟨g, v, rfl, by simp [r₆], ⟨n, r₇, e⟩, rfl, r₈, fun _ => ⟨c, rfl⟩, by simp, by simp, by simp⟩
  | collect s f j n o g kid out =>
    refine h.func hw t same rfl h.salts (fun i n' x e => ?_) rfl rfl rfl (.inl (holds_key ..)) fun i => ?_
    · simp only [collected, Setting.put] at e
      by_cases c : i = j
      · subst c; rw [update_self] at e
        by_cases c' : n' = n
        · subst c'; simp at e
        · rwa [update_of_ne c'] at e
      · rwa [update_of_ne c] at e
    · simp only [collected]
      by_cases c : i = j
      · subst c; rw [update_self, learned_key]
      · rw [update_of_ne c]
  | stop s f j l o₁ o₂ own a =>
    have sj := h.stage j
    rw [a] at sj
    refine h.restage (b := s.seeded) hw t sj.1 (by simp [a]) (by simp) id h.seeded ⟨sj.1, fun n o e => ?_⟩
    have r := sj.2.2.2.2.2
    split_ifs at r
    · rw [r.2.2 n o e]; rfl
    · obtain ⟨_, _, -, -, -, -, r, -⟩ := r; exact r n o e
  | opens s f j l o₁ o₂ own y a b =>
    have sj := h.stage j
    rw [a] at sj
    obtain ⟨r₁, r₂, r₃, r₄, -, r⟩ := sj
    rw [if_pos b] at r
    have : l.shown = [] := List.length_eq_zero_iff.1 (by omega)
    exact h.restage (b := s.seeded) hw t r₁ (by simp [a]) (by simp) id h.seeded
      ⟨r₁, r₂, r₃, by simp [nextLabel, b], r.1, ⟨_, by simp [nextLabel, this], rfl⟩, r.2.2⟩
  | seeds s f j l o₁ o₂ own y a b =>
    have sj := h.stage j
    rw [a] at sj
    obtain ⟨r₁, r₂, r₃, r₄, -, r⟩ := sj
    rw [if_neg (by omega)] at r
    obtain ⟨g, v, u₁, u₂, u₃, u₄, u₅, -⟩ := r
    refine h.restage (b := True) hw t r₁ (by simp [a]) (by simp) (fun _ => trivial) (fun _ => ⟨j, _, _, g, u₃⟩)
      ⟨r₁, r₂, r₃, by simp [nextLabel, r₄], by simp [nextLabel, b], ?_⟩
    rw [if_neg (by simp [nextLabel, b])]
    exact ⟨g, v, u₁, by simp [nextLabel, List.head?_append, u₂], u₃, u₄, u₅, by simp [nextLabel, b], fun _ => rfl, fun _ => trivial, by simp [nextLabel, b]⟩
  | images s f j l o₁ o₂ own y a b =>
    have sj := h.stage j
    rw [a] at sj
    obtain ⟨r₁, r₂, r₃, r₄, -, r⟩ := sj
    rw [if_neg (by omega)] at r
    obtain ⟨g, v, u₁, u₂, u₃, u₄, u₅, -, -, u₆, -⟩ := r
    refine h.restage (b := s.seeded) hw t r₁ (by simp [a]) (by simp) id h.seeded ⟨r₁, r₂, r₃, by simp [nextLabel, r₄], by simp [nextLabel, b], ?_⟩
    rw [if_neg (by simp [nextLabel, b])]
    exact ⟨g, v, u₁, by simp [nextLabel, List.head?_append, u₂], u₃, u₄, u₅, by simp [nextLabel, b], by simp [nextLabel, b], fun _ => u₆ (by omega),
      fun _ => ⟨(s, f), rfl, rfl, l, own, a, u₁⟩⟩
  | stores s f j l o₁ o₂ own y a n₁ n₂ => exact h.stores hw t a n₁ n₂ _
  | desk s f W a b => exact h.func hw t same rfl h.salts (fun _ _ _ e => e) rfl rfl rfl (.inl b) fun j => by rw [show _ = W.mine from rfl, a]
  | again s f i n rid g B =>
    exact h.func hw t (fun j => ⟨fun _ => rfl, fun _ => rfl, gr.passed j, gr.made⟩) rfl h.salts (fun _ _ _ e => e) rfl rfl rfl (.inl rfl) fun _ => rfl
  | pass s f i n rid g shift y piece B a b =>
    have e : ∀ f' : F.setting.Func, let f'' := if orderOf f i n = some .first then M.change f' g else f'
        f''.joined = f'.joined ∧ f''.records = f'.records ∧ f''.store = f'.store ∧ f''.salts = f'.salts := fun f' => by
      obtain ⟨new, e | e⟩ := hw f' g <;> split_ifs <;> simp [e]
    obtain ⟨e₁, e₂, e₃, e₄⟩ := e (firstAt f i n rid g B (B.prog.outs C' (valuesOf C' f B piece shift) y))
    refine h.func hw t (fun j => ⟨fun m => congrFun (congrFun e₁ j) m, fun m => ?_, gr.passed j, gr.made⟩) e₃ (fun j => (h.salts j).trans (by rw [e₄]; rfl))
      (fun _ _ _ e => e) rfl rfl rfl (.inl rfl) fun _ => rfl
    exact (order_congr e₁ e₂ j m).trans (order_first b i n g _ j m)

end LargeTables.Run.Over
