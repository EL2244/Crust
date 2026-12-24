import LargeTables.Proof.Wire.Ends.Real.Hold
import LargeTables.Proof.Wire.Ends.Always.Quiet

/-! # Each move keeps the relation between the game on cells and the caller beside the real board -/
noncomputable section
namespace LargeTables.Wire.Ends.Real
open Common Common.KeyOnly Finset Function Classical Book
open MoulinTables (Name Item Shares)
open MoulinCores (coupled_maps coupled_binds coupled_seq)
open MoulinCores.Wire.Pads (coupled_and)
variable {p : Profile} {R : Rings p} {g : Bytes → Out} {C C' : Finset p.Party} {Q : ℕ} {ν : Shares → PMF Pair} {key : Key}
variable {s : State R} {B : Rec R} {M : Mem R} {T : Cells R} {m : p.Party → Mine R} {w : Item → Option (p.Party → Mine R → Mine R)} {TX : Tab (XVal R)}
attribute [-instance] instDecidableEqSum

/-- The outcome of a move on both sides. -/
abbrev Ends (g : Bytes → Out) (C C' : Finset p.Party) (key : Key) {α : Type} (r : (α × Stock R) × Tab (XVal R))
    (r' : (α × State R × Rec R × Mem R) × Cells R) : Prop := r.1.1 = r'.1.1 ∧ Rel g C C' key (r.1.2, r.2) (r'.1.2, r'.2)
theorem through {α β : Type} {Φ : α × Cells R → β → Prop} {Ψ : α × Tab (XVal R) → β → Prop} {c : OnCells R α} {μ : PMF β} {TX : Tab (XVal R)} {T : Cells R}
    (h : ∀ c, TX (.inl c) = T c) (k : Coupled Φ 1 0 (lawWith (ro Cell.law) c T) μ)
    (e : ∀ a U U' b, (∀ c, U (.inl c) = U' c) → (∀ y, U (.inr y) = TX (.inr y)) → Φ (a, U') b → Ψ (a, U) b) :
    Coupled Ψ 1 0 (lawWith (ro (xlaw ν)) (up c) TX) μ :=
  ((lift_up ν c h).trans k).mono (fun r b ⟨u, ⟨x, y, z⟩, v⟩ => e r.1 r.2 u.2 b y z (x ▸ v)) (by simp) (by simp)
variable (F : Messages (R := R) g C C' key) (r : Rel g C C' key (stock s m w, TX) ((s, B, M), T))
include r
theorem of_calm {x : Turn R} (c : Calms g C C' Q ν key s B M T m w x) (W : Always C (outerTurn g C C' Q ν key x s) B fun r B' => Inv g C C' key r.2 B') :
    Coupled (Ends g C C' key) 1 0 (lawWith (ro (xlaw ν)) (up (toCells g (turn C Q C' ν key x (stock s m w)))) TX)
      (lawWith (ro Cell.law) (served C C' (outerTurn g C C' Q ν key x s) B M) T) :=
  through r.cells (c W) fun _ _ _ _ a b ⟨c, d, e, f⟩ => ⟨c, by dsimp only at d e ⊢; rw [← d]; exact e.rel r f a b⟩
theorem noise_same {t' : Stock R} {s' : State R} (h₁ : t'.desk.book.committed = s.desk.book.committed) (h₂ : s'.noise = s.noise)
    (h₃ : ∀ a ∈ s.desk.book.committed, t'.wires (.attempt a) = w (.attempt a)) {U : Tab (XVal R)} (h₄ : ∀ y, U (.inr y) = TX (.inr y)) (a l) :
    (a ∈ t'.desk.book.committed → l ∉ C → U (.inr (a, l, sharesAt t' a l)) = some (s'.noise a l)) ∧ (a ∉ t'.desk.book.committed → ∀ h, U (.inr (a, l, h)) = none) := by
  rw [h₁, h₂]
  refine ⟨fun x y => ?_, fun x y => (h₄ _).trans ((r.noise a l).2 x y)⟩
  rw [h₄, show sharesAt t' a l = sharesAt (stock s m w) a l by simp only [sharesAt, h₃ a x]]
  exact (r.noise a l).1 x y

theorem step_hold (j y) (W : Always C (outerTurn g C C' Q ν key (.hold j y) s) B fun r B' => Inv g C C' key r.2 B') : Coupled (Ends g C C' key) 1 0
    (lawWith (ro (xlaw ν)) (onX g C C' Q ν key true (.inr (.hold j y)) (stock s m w)) TX)
    (lawWith (ro Cell.law) (besideReal g C C' Q ν key true (.inr (.hold j y)) (s, B, M)) T) := by
  simp only [onX, besideReal, outerHost, outerTurn] at W ⊢
  generalize y.fixed = y at W ⊢
  have f : (w y.item = none) = (s.named y.item = none) := propext (r.points.first y.item)
  simp only [f, true_and, serve_pure, runOps_pure, map_pure] at W ⊢
  by_cases ps : Tested C s.desk.book s.shared (s.named y.item = none) j y
  swap
  · simp only [ps, if_false, false_and, lawWith_pure]; exact .pure ⟨rfl, r⟩
  simp only [ps, if_true, true_and] at W ⊢
  have old (a) (ha : a ∈ s.desk.book.committed) : s.named (.attempt a) ≠ none := by
    obtain ⟨l, e⟩ := r.inv.1.committed.2 a ha
    exact r.inv.1.marks l _ (r.inv.1.committed.1 l a e).2
  by_cases n : s.named y.item = none
  · rw [if_pos n, show w y.item = none from f ▸ n, Option.elim, bind_map_left, bind_map_left, lawWith_seq, lawWith_seq]
    refine coupled_seq (coupled_and (lift_up ν (drawnAt y.item) r.cells) (drawn_at y.item T)) fun u u' ⟨⟨a, b, c⟩, d₁, d₂, d₃⟩ => .pure ⟨rfl, ?_⟩
    obtain ⟨i₁, i₂, i₃⟩ := Always.inv_name r.inv ps
    have pt := (r.points.name r.inv.1 n d₁ d₂ d₃).mark (Q := Q) i₁.1 (j := j) (y := y.item) (w := y.learn C' key.2 s.vault u'.1) (by simp)
      (b := still C Q s.desk.book (.hold j y.item))
    rw [i₃, ← a] at pt
    have z : ∀ {β} (φ : State R → β), (∀ s' N D, φ { s' with named := N, desk := { s'.desk with mine := D } } = φ s') → φ (s.name C' y) = φ s := fun φ h => by
      rw [State.name, if_pos n]; exact h ..
    refine ⟨W, r.set, rfl, (z (·.desk.committed) fun _ _ _ => rfl).symm, (z (·.desk.shifts) fun _ _ _ => rfl).symm, (z (·.vault) fun _ _ _ => rfl).symm,
      (z (·.shared) fun _ _ _ => rfl).symm, b, pt, noise_same r (still_hold ..).1 (z (·.noise) fun _ _ _ => rfl) (fun a ha => ?_) c⟩
    dsimp only
    rw [update_of_ne fun e : Item.attempt a = y.item => old a ha (e ▸ n)]
  · obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 (mt (r.points.first y.item).1 n)
    replace hu : w y.item = some u := hu
    have e : s.name C' y = s := by rw [State.name, if_neg n]
    rw [e] at W
    rw [if_neg n, hu, e]
    simp only [Option.elim, pure_bind]
    rw [show update w y.item (some u) = w by rw [← hu, update_eq_self]]
    exact .pure ⟨rfl, W, r.set, rfl, rfl, rfl, rfl, rfl, r.cells, r.points.mark r.inv.1 hu, noise_same r (still_hold ..).1 rfl (fun _ _ => rfl) fun _ => rfl⟩

include F in
theorem step_commit (j a) (W : Always C (outerTurn g C C' Q ν key (.move (.commit j a)) s) B fun r B' => Inv g C C' key r.2 B') : Coupled (Ends g C C' key) 1 0
    (lawWith (ro (xlaw ν)) (onX g C C' Q ν key true (.inr (.move (.commit j a))) (stock s m w)) TX)
    (lawWith (ro Cell.law) (served C C' (outerTurn g C C' Q ν key (.move (.commit j a)) s) B M) T) := by
  simp only [onX, outerTurn, outerMove, true_and] at W ⊢
  rw [show Desk.Waits Q { s.desk with mine := m } j a = s.desk.Waits Q j a from rfl]
  by_cases wt : s.desk.Waits Q j a
  swap
  · rw [if_neg wt, if_neg wt]; exact .pure ⟨rfl, r⟩
  rw [if_pos wt] at W
  rw [if_pos wt, if_pos wt]
  have mk : s.desk.book.mark j (.attempt a) ≠ none := by rw [wt.1]; nofun
  have jc := (r.inv.1.loc.honest j _ mk).1
  obtain ⟨⟨nm, seen⟩, hn⟩ := Option.ne_none_iff_exists'.1 (r.inv.1.marks j _ mk)
  obtain ⟨u, u₁, u₂, u₃⟩ := F.shares (stock s m w) s T r.inv.1 r.points rfl a nm seen hn
  replace u₃ : (m j).shares j a = sharesAt (stock s m w) a j := u₃ j mk
  have fin (y : Name → p.Party → Pair) (U : Tab (XVal R)) (c₁ : ∀ c, U (.inl c) = T c) (c₂ : ∀ l ∉ C, U (.inr (a, l, sharesAt (stock s m w) a l)) = some (y a l))
      (c₃ : ∀ b ≠ a, y b = s.noise b ∧ ∀ l h, U (.inr (b, l, h)) = TX (.inr (b, l, h)))
      (W : Always C ((fun u => (some (⟨.commit a, u⟩ : Message R), { s with desk := s.desk.commits j a, noise := y })) <$>
        post (.send j (.commit a) (s.commitJob (y a) a) [])) B fun r B' => Inv g C C' key r.2 B') : Coupled (Ends g C C' key) 1 0
      (lawWith (ro (xlaw ν)) (noiseCell a j ((m j).shares j a) >>= fun y => (fun u => (some u, { stock s m w with desk := Desk.commits { s.desk with mine := m } j a })) <$>
        up (toCells g ((m j).send C j [] s.desk.matrix y (.commit a)))) U)
      (lawWith (ro Cell.law) (served C C' ((fun u => (some (⟨.commit a, u⟩ : Message R), { s with desk := s.desk.commits j a, noise := y })) <$>
        post (.send j (.commit a) (s.commitJob (y a) a) [])) B M) T) := by
    obtain ⟨al, W⟩ := Wp.post_iff.1 (Wp.map_iff.1 W)
    rw [u₃, noiseCell, lawWith_call_seq, ro_some _ (c₂ j jc), PMF.pure_bind]
    have same := F.commit (stock s m w) s T (y a) B M j a r.inv.1 r.points mk
    dsimp only at same ⊢
    rw [up, ← via_map, ← toCells_map]
    refine through c₁ (sends (l := .commit a) (q := (m j).send C j [] s.desk.matrix (y a j) (.commit a)) (Φ := fun r r' => r.1.1 = r'.1.1 ∧ r.2 = r'.2 ∧
      r.1.2 = { stock s m w with desk := Desk.commits { s.desk with mine := m } j a } ∧ r'.1.2 = ({ s with desk := s.desk.commits j a, noise := y },
        B.sent C j (.commit a) (s.commitJob (y a) a) [], M) ∧ Off T r.2) al (.refl T) same fun _ _ o => ⟨rfl, rfl, rfl, rfl, o⟩)
      fun x V V' b d₁ d₂ ⟨e₁, e₂, e₃, e₄, e₅⟩ => ⟨e₁, ?_⟩
    dsimp only at e₂ e₃ e₅ ⊢
    rw [e₃, e₄, ← e₂]
    have mk' : (s.desk.commits j a).book.mark = s.desk.book.mark := by unfold Desk.commits; dsimp only; split <;> rfl
    have cm (b) : b ∈ (s.desk.commits j a).book.committed ↔ b = a ∨ b ∈ s.desk.book.committed := by
      unfold Desk.commits; dsimp only; split
      · exact ⟨.inr, fun e => e.elim (· ▸ ‹_›) id⟩
      · exact Iff.rfl
    have af : After g C C' key (stock s m w) { s with noise := y } T { stock s m w with desk := Desk.commits { s.desk with mine := m } j a }
        ({ s with desk := s.desk.commits j a, noise := y }, B.sent C j (.commit a) (s.commitJob (y a) a) [], M) V' :=
      ⟨W 0 trivial, r.set, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun l z e => mk' ▸ e, .refl .., e₅⟩
    refine ⟨af.inv, af.set, rfl, rfl, rfl, rfl, rfl, d₁, af.points { r.inv.1 with } { r.points with }, fun b l => ⟨fun x z => ?_, fun x h => ?_⟩⟩
    · show V (.inr (b, l, sharesAt (stock s m w) b l)) = some (y b l)
      by_cases e : b = a
      · subst e; rw [d₂, c₂ l z]
      · rw [d₂, (c₃ b e).2, (c₃ b e).1]; exact (r.noise b l).1 (((cm b).1 x).resolve_left e) z
    · have x := mt (cm b).2 x
      rw [not_or] at x
      exact (d₂ _).trans (((c₃ b x.1).2 l h).trans ((r.noise b l).2 x.2 h))
  by_cases cm : a ∈ s.desk.book.committed
  · rw [if_pos cm] at W
    rw [if_neg (not_not.2 cm), if_pos cm]
    exact fin s.noise TX r.cells (fun l hl => (r.noise a l).1 cm hl) (fun _ _ => ⟨rfl, fun _ _ => rfl⟩) W
  · rw [if_neg cm, bind_map_left] at W
    rw [if_pos cm, if_neg cm, bind_map_left, served_sample, lawWith_sample_seq, lawWith_seq, State.noises, hn, Option.bind_some, u₁, Option.map_some,
      Option.getD_some, ← funext u₂]
    rw [State.noises, hn, Option.bind_some, u₁, Option.map_some, Option.getD_some, ← funext u₂] at W
    refine coupled_seq (coupled_and (fresh_noise a id injective_id (· ∈ C) (sharesAt (stock s m w) a) TX fun l h => (r.noise a l).2 cm h) fun _ e => e)
      fun x y ⟨⟨_, b, c⟩, d⟩ => ?_
    have W := Wp.sample_iff.1 (Wp.bind_iff.1 W) y d
    have c₃ (b) (e : b ≠ a) : update s.noise a y b = s.noise b ∧ ∀ l h, x.2 (.inr (b, l, h)) = TX (.inr (b, l, h)) :=
      ⟨by rw [update_of_ne e], fun l h => c _ fun _ _ k => e (by injection k with k; injection k)⟩
    have := fin (update s.noise a y) x.2 (fun z => (c _ (by simp)).trans (r.cells z)) (fun l hl => by rw [update_self]; exact b l hl) c₃ W
    dsimp only at this ⊢
    exact this

end LargeTables.Wire.Ends.Real
