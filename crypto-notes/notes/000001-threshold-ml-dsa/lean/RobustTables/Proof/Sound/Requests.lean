import RobustTables.Proof.Sound.RequestsMoves

/-! # Progress: List, later requests, showings and closes at all honest signers -/
noncomputable section
namespace RobustTables.Sound
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Requests
open MoulinCores (Chal bits Valid)
namespace Requests
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {key : Key} {g : X.Fixed} {W W' : Desk X.R} {V V' : Vault p}
theorem paddedAt_congr (h : ∀ c, W'.setting c = W.setting c) (hv : (values key V' : Values X.R) = values key V) {s chals j l} :
    paddedAt C C' key g W' V' s chals j l = paddedAt C C' key g W V s chals j l := by simp only [paddedAt, h, hv]
theorem stepped_congr (h : ∀ c, W'.setting c = W.setting c) (hv : (values key V' : Values X.R) = values key V) {v chals j m}
    (s : Stepped C C' key g W V v chals j m) : Stepped C C' key g W' V' v chals j m := by
  obtain ⟨a, b, c⟩ := s
  refine ⟨?_, ?_, ?_⟩
  · simpa only [paddedAt_congr h hv] using a
  · unfold seedOf paddedAt at b ⊢
    rw [h [], h chals, hv]; exact b
  · simpa only [h] using c
end Requests

theorem lists : Lists := by
  intro p X C C' Q ε key g Z fine l u a u' s f pre h
  obtain ⟨b, t, h, e, q⟩ := runs_round (by simp) h
  obtain ⟨⟨i₁, -, i₂, -⟩, r⟩ := plays_round (S := l.signers \ C) (f := fun j => (Round.list l).honest j)
    (I := fun D t => Beside Z l u (u.1, t) ∧ t.2.1.answered = u.2.2.1.answered ∧ (∀ i ∈ D, At { list := l } [] t.2.1 i) ∧
      ∀ i ∈ l.signers \ C, i ∉ D → t.2.1.desk.book.mark i = u.2.2.1.desk.book.mark i)
    (P := fun j a => a = some (paddedAt C C' key g u.2.2.1.desk u.2.2.2 0 [] j (.list l)))
    (fun D j ⟨F, W, V⟩ a t _ hj hD ⟨b, v, d, m⟩ h => by
      obtain ⟨W', rfl, tc, at', rfl⟩ := list_move (b.key.trans s.key) fine.ok.holders.2.2 f (mem_sdiff.1 hj).1
        (fun y hy => (congrFun (m j hj hD) y).trans ((pre j hj).1 y hy)) (fun x hx => (congrFun₂ b.took j _).trans ((pre j hj).2.1 x hx))
        ((congrFun₂ v j _).trans (pre j hj).2.2) h
      refine ⟨⟨b.trans (tc.beside (mem_sdiff.1 hj).1 _), tc.answered.trans v, fun i hi => ?_, fun i hi hi' => ?_⟩, congrArg some (paddedAt_congr b.setting b.values)⟩
      · rcases mem_insert.1 hi with rfl | hi
        exacts [at', tc.at (fun e => hD (e ▸ hi)) (d i hi)]
      · rw [mem_insert, not_or] at hi'
        exact (tc.mark i hi'.1).trans (m i hi hi'.2)) h ⟨.refl .., rfl, by simp, fun _ _ _ => rfl⟩
  have bs := i₁.trans (q.beside l)
  have hw : u'.2.2.1 = t.2.1 := q.held
  refine ⟨bs, fun j hj => hw ▸ (i₂ j hj).1, fun j hj => hw ▸ (i₂ j hj).2, fun j hj => ?_⟩
  rw [e j (mem_sdiff.1 hj).2, r j hj, paddedAt_congr bs.setting bs.values]
theorem steps : Steps := by
  intro p X C C' Q ε key g Z fine v chals more toss D u a u' s f hold open' ht hD len pos pk h v'
  obtain ⟨b, t, h, e, q⟩ := runs_round (by simp) h
  obtain ⟨⟨i₁, -, i₂, -⟩, r⟩ := plays_round (S := v.list.signers \ C) (f := fun j => (Round.step v.list.coin toss D more.length).honest j)
    (I := fun E t => Beside Z v.list u (u.1, t) ∧ t.2.2 = u.2.2.2 ∧ (∀ i ∈ E, At v' (chals ++ more) t.2.1 i) ∧
      ∀ i ∈ v.list.signers \ C, i ∉ E → At v chals t.2.1 i)
    (P := fun j a => ∃ m, a = some m ∧ Stepped C C' key g u.2.2.1.desk u.2.2.2 v' (chals ++ more) j m)
    (fun E j ⟨F, W, V⟩ a t _ hj hE ⟨b, w, d, m⟩ h => by
      obtain rfl : V = u.2.2.2 := w
      obtain ⟨W', rfl, tc, at', x, rfl, st⟩ := step_move (b.key.trans s.key) f (m j hj hE) ht hD (s.sane.seen j _ _ (hold j hj).1).2.2.2.1 len pos pk h
      refine ⟨⟨b.trans (tc.beside (mem_sdiff.1 hj).1 _), rfl, fun i hi => ?_, fun i hi hi' => ?_⟩, x, rfl,
        stepped_congr (fun c => (b.setting c).symm) rfl st⟩
      · rcases mem_insert.1 hi with rfl | hi
        exacts [at', tc.at (fun e => hE (e ▸ hi)) (d i hi)]
      · rw [mem_insert, not_or] at hi'
        exact tc.at hi'.1 (m i hi hi'.2)) h ⟨.refl .., rfl, by simp, fun i hi _ => ⟨hold i hi, open' i hi⟩⟩
  have bs := i₁.trans (q.beside v.list)
  have hw : u'.2.2.1 = t.2.1 := q.held
  refine ⟨bs, fun j hj => hw ▸ (i₂ j hj).1, fun j hj => hw ▸ (i₂ j hj).2, fun j hj => ?_⟩
  obtain ⟨m, em, st⟩ := r j hj
  exact ⟨m, (e j (mem_sdiff.1 hj).2).trans em, stepped_congr bs.setting bs.values st⟩

theorem closes : Closes := by
  intro p X C C' Q ε key g Z fine
  refine ⟨fun v chals i k u u' s f open' hi hd hk h => ?_, fun l u u' h => ?_⟩
  · obtain ⟨t, h, q⟩ := runs_notice h
    obtain ⟨i₁, i₂, -⟩ := plays_notice (S := v.list.signers \ C) (f := fun j => (Notice.show v.list.coin i k).honest j)
      (I := fun E t => Beside Z v.list u (u.1, t) ∧ (∀ j ∈ E, FreeAt v.list i chals.length t.2.1 j) ∧
        ∀ j ∈ v.list.signers \ C, j ∉ E → t.2.1.desk.book.mark j = u.2.2.1.desk.book.mark j ∧ t.2.1.desk.book.lists j = u.2.2.1.desk.book.lists j)
      (fun E j ⟨F, W, V⟩ t _ hj hE ⟨b, d, m⟩ h => by
        obtain ⟨o₁, o₂, o₃⟩ := open' j hj
        obtain ⟨m₁, m₂⟩ := m j hj hE
        obtain ⟨W', rfl, tc, fr⟩ := show_move (chals := chals) (by rw [show W.desk.book.key = _ from b.key.trans s.key]; simp) ((congrFun m₂ _).trans o₁)
          (fun x hx => (congrFun m₁ _).trans (o₂ x hx)) (fun x hx => (congrFun m₁ _).trans (o₃ x hx)) hi hd
          ((hk j hj).trans (by simp only [seedOf, ← b.setting []])) h
        refine ⟨b.trans (tc.beside (mem_sdiff.1 hj).1 _), fun l hl => ?_, fun l hl hl' => ?_⟩
        · rcases mem_insert.1 hl with rfl | hl
          · exact fr
          · have := d l hl
            simp only [FreeAt, tc.mark l fun e => hE (e ▸ hl)] at this ⊢
            exact this
        · rw [mem_insert, not_or] at hl'
          exact ⟨(tc.mark l hl'.1).trans (m l hl hl'.2).1, (tc.lists l hl'.1).trans (m l hl hl'.2).2⟩) h ⟨.refl .., by simp, fun _ _ _ => ⟨rfl, rfl⟩⟩
    have hw : u'.2.2.1 = t.2.1 := q.held
    exact ⟨i₁.trans (q.beside _), fun j hj => hw ▸ i₂ j hj⟩
  · obtain ⟨t, h, q⟩ := runs_notice h
    obtain ⟨i₁, i₂⟩ := plays_notice (S := l.signers \ C) (f := fun j => (Notice.close l.coin).honest j)
      (I := fun _ t => Beside Z l u (u.1, t) ∧ ∀ j y, u.2.2.1.desk.book.mark j y = some .free → t.2.1.desk.book.mark j y = some .free)
      (fun E j ⟨F, W, V⟩ t _ hj _ ⟨b, d⟩ h => by
        obtain ⟨W', rfl, tc, fr⟩ := close_move h
        refine ⟨b.trans (tc.beside (mem_sdiff.1 hj).1 _), fun i y e => ?_⟩
        by_cases c : i = j
        · subst c; exact fr y (d i y e)
        · exact (congrFun (tc.mark i c) y).trans (d i y e)) h ⟨.refl .., fun _ _ h => h⟩
    have hw : u'.2.2.1 = t.2.1 := q.held
    exact ⟨i₁.trans (q.beside _), fun j y e => hw ▸ i₂ j y e⟩
end RobustTables.Sound
