import LargeTables.Proof.Join.Sim.Collect

/-! # Each turn keeps the relation -/
noncomputable section
namespace LargeTables.Run.Sim
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame Over
open LargeTables.Wire (Mine Desk Stock Named Move With keyPoints still)
open MoulinTables (Name Item Shares KeyTest)
variable {p : Profile} {F : Frame p} {C C' : Finset p.Party} {N : ℕ} {X : F.Rules} {ν : Shares → PMF Pair} {key : KeyOnly.Key} {dealer : Bool}
variable {s s₂ : F.Home} {f f₂ : F.setting.Func} {d : F.Dg → Option (Items F)} {D : Desk F.rings} {w w' : Stock F.rings}

variable (C N) in
/-- The rest of a collect, after the result. -/
def afterResult (s : F.Home) (j : p.Party) (n : ℕ) (o : F.Order) (r : Option (F.Dg × F.setting.Outs)) :
    F.Code F.setting.Both (Both.Ans _) (Option F.Sent × F.Home) := match r, o, s.stage j with
  | some r, .first, .joined => s.list C j { number := 1, first := r.1 } r.2 (fun _ _ => none) (firstList r.2)
  | some r, .second .., .second l o₁ => do s.list C j { l with number := 2, second := some r.1 } o₁ r.2 (secondList o₁ r.2 (← look (.weights r.1)))
  | some r, _, .stored _ => pure (none, collected C N s j n o r.1 r.2)
  | _, _, _ => pure (none, s)
theorem code_collect {j n o} (rn : s.runs j n = some o) : code C C' N ν key dealer (.collect j n) s =
    port (call (Sum.inl (User.result j n))) >>= afterResult C N s j n o := by
  simp only [code, turn, rn]; rfl
theorem copy_result (j n) : copyBy C C' X (setKey C' key) (.inl (.result j n)) f = pure ((f.passed j n).map fun g => (g, f.outs j g), f) := rfl
theorem right_collect (M : Mode F) (j n) (r : Right F) : right C C' N X ν key dealer M (.collect j n) r =
    wiredAll C C' N ν key (holds r.1 j n) r.2 >>= fun w => (fun o => (o.1, o.2, w)) <$> playedO C C' N X M (.collect j n) r.1 := by simp only [Over.right]

variable (ok : Setup F X C C') (hK : KeyTest key.2) (h : Link C C' X key dealer s f d D w)
include ok h
theorem Link.collect (j n) : Goal C C' N X ν key dealer (.collect j n) (s, f, d)
    (right C C' N X ν key dealer (star C' dealer key) (.collect j n) (({ s with desk := D }, f), w)) := by
  rw [right_collect]; dsimp only
  rcases rn : s.runs j n with _ | o
  · have e (ν D) : code C C' N ν key dealer (.collect j n) { s with desk := D } = pure (none, { s with desk := D }) := by simp only [code, turn, rn]; rfl
    rw [show holds ({ s with desk := D }, f) j n = [] by simp only [holds, rn]]
    exact h.even ok (by rw [show code C C' N ν key dealer (.collect j n) s = _ from e ν s.desk]; trivial)
      (by rw [show code C C' N ν key dealer (.collect j n) s = _ from e ν s.desk, e]; exact Paired.pure (.inl (even_same _)))
  have od : orderOf f j n = some o := h.reach.2.runs j n o rn
  refine of_moves h ?_
  rw [middle_eq, played_eq, code_collect rn, code_collect (s := { s with desk := D }) rn, served_bind, served_bind, served_port, served_port, copy_result, pure_bind]
  rcases hm : size? o with _ | m
  · have e : engineM C C' X key (.inl (.result j n)) (f, d) = pure ((f.passed j n).map fun g => (g, f.outs j g), f, d) := by
      simp only [engineM, od, Option.bind_some, hm]; split
      · rename_i e; cases e
      · rfl
    have nil (g) : o.items g = [] := by cases o <;> first | rfl | cases hm
    have e' : holds ({ s with desk := D }, f) j n = [] := by
      simp only [holds, rn]; split <;> simp_all
    rw [e, e', pure_bind]
    generalize (f.passed j n).map (fun g => (g, f.outs j g)) = r
    have col (s : F.Home) (g out) : (collected C N s j n o g out).desk = s.desk := by
      have : learn (s.desk.mine j) g out o = s.desk.mine j := by cases o <;> first | rfl | cases hm
      simp only [collected, nil, List.foldl_nil, this, update_eq_self]
    have q : (afterResult C N s j n o r).Calls loud 0 := by
      unfold afterResult; split
      exacts [list_quiet .., quiet_bind (look_quiet _) fun _ => list_quiet .., trivial, trivial]
    have P : Paired (Even s D) (fun _ => False) (afterResult C N s j n o r) (afterResult C N { s with desk := D } j n o r) := by
      unfold afterResult; dsimp only; split
      · exact list_even rfl rfl _ _ _ _ _
      · exact Paired.after _ fun _ => list_even rfl rfl _ _ _ _ _
      · refine Paired.pure (.inl ⟨rfl, ?_, col .., fun _ _ e => e⟩)
        have := col { s with desk := D }; simp only [collected] at this ⊢; rw [this]
      · exact Paired.pure (.inl (even_same _))
    rw [wiredAll, pure_bind, Functor.map_map]
    refine Paired.map ((lift q P f d).mono ?_ fun _ e => e)
    rintro ⟨⟨a, s₂⟩, _⟩ ⟨⟨b, s₂'⟩, f₂⟩ ⟨⟨e₁, e₂, e₃, e₄⟩, rfl⟩
    exact .inl ⟨e₁, fun mv => .inl ⟨D, Prod.ext e₂ rfl, h.quiet ok mv e₃ e₄⟩⟩
  obtain ⟨kid, hs⟩ : ∃ kid, s.stage j = .stored kid := by
    cases o <;> first | cases hm | skip
    exacts [⟨_, h.reach.2.items j n _ _ (.inl od)⟩, ⟨_, h.reach.2.items j n _ _ (.inr od)⟩]
  rcases ps : f.passed j n with _ | g
  · have e : engineM C C' X key (.inl (.result j n)) (f, d) = pure (none, f, d) := by
      simp only [engineM, ps]; change (_ <$> copyBy C C' X (setKey C' key) (.inl (.result j n)) f) = _; rw [copy_result, ps]; rfl
    rw [e, show holds ({ s with desk := D }, f) j n = [] by simp only [holds, rn, ps]]
    exact Paired.pure (.inl ⟨rfl, fun _ => .inl ⟨D, rfl, h⟩⟩)
  have e : engineM C C' X key (.inl (.result j n)) (f, d) = (fun e => (some (g, refill C' f g (itemSlots key.2 f g m e) j), f, update d g (some e))) <$>
      sample ((d g).elim (itemsLaw F) .pure) := by simp only [engineM, ps, od, Option.bind_some, hm]
  have e' : holds ({ s with desk := D }, f) j n = turnsOf f g o m j := by simp only [holds, rn, ps, hs, hm, Option.getD_some, turnsOf]
  have a (s' : F.Home) (e : s'.stage j = .stored kid) (r) : afterResult C N s' j n o (some r) = pure (none, collected C N s' j n o r.1 r.2) := by
    cases o <;> first | cases hm | skip
    all_goals simp only [afterResult, e]
  obtain ⟨rid, B, jn, rc, fi⟩ := h.reach.1.passed j n g ps
  have hj : j ∉ C := (h.reach.1.joined j n rid jn).1
  have po : Passed f o g := Holds.passed h.reach.1 ⟨n, od, ps⟩
  have new (z) (u : Under F g z) : s.desk.book.mark j z = none := by_contra fun b => by
    obtain ⟨-, -, g', n', u', ps', rn'⟩ := h.marks j z b
    obtain rfl := under_unique u u'
    obtain ⟨rid', B', jn', rc', fi'⟩ := h.reach.1.passed j n' g ps'
    obtain rfl := h.reach.1.alone rid rid' B B' g rc rc' fi fi'
    obtain rfl := h.reach.1.once j n n' rid jn jn'
    rw [rn] at rn'; cases rn'
  have mk (z) : w.desk.book.mark j z = s.desk.book.mark j z := by rw [h.desk]; rfl
  have wk : w.desk.book.key ≠ none := by simp [h.wireKey]
  have sh := h.shared.2 ⟨j, kid, hs⟩
  have P : Paired (fun e w' => (d g = none ∨ d g = some e) ∧ Held j (o.items g) (target C' key f g o m e) w w') (fun _ => False)
      (sample ((d g).elim (itemsLaw F) .pure)) (wiredAll C C' N ν key (turnsOf f g o m j) w) := by
    rcases hd : d g with _ | e
    · exact (held_first ok.frame ok.sets.2 (outputs_of ok h.reach po) hm hj wk sh fun z hz =>
        ⟨(mk z).trans (new z (under_items hz)), (h.drawn g).1 hd z (under_items hz)⟩).mono (fun _ _ e => .inl ⟨.inl rfl, e⟩) fun _ e => e
    · obtain ⟨o', m', po', hm', all⟩ := (h.drawn g).2 e hd
      obtain rfl := po.order h.reach.1 po'
      obtain rfl : m = m' := Option.some.inj (hm.symm.trans hm')
      have := held_again (f := f) (m := m) (N := N) (ν := ν) (key := key) (C' := C') hj wk sh fun z hz => ⟨(mk z).trans (new z (under_items hz)), all z hz⟩
      have := Paired.map (f := fun _ => e) (f' := id) (Rel₂ := fun e' w' => (some e = none ∨ some e = some e') ∧ Held j (o.items g) (target C' key f g o m e') w w')
        (Lost₂ := fun _ => False) (this.mono (fun _ _ e => .inl ⟨.inr rfl, e⟩) fun _ e => e)
      rw [id_map] at this
      exact this.same (fun _ _ _ => by rw [lawWith_sample]; exact PMF.pure_map ..) (.refl _)
  rw [e, e', bind_map_left, map_bind]
  refine P.bind' fun e w' hw => ?_
  simp only [Option.map_some, a s hs, a { s with desk := D } hs, served_pure, map_pure]
  exact Paired.pure (.inl ⟨rfl, fun mv => .inl ⟨_, rfl, h.held ok rn ps hs hm hw.1 hw.2 mv hj new⟩⟩)

include hK in
theorem Link.step (x : Move' F) : Goal C C' N X ν key dealer x (s, f, d) (right C C' N X ν key dealer (star C' dealer key) x (({ s with desk := D }, f), w)) := by
  cases x with
  | key => exact h.shows ok hK
  | share y r => exact h.share ok y r
  | draw j => exact h.draw ok j
  | start j x => exact h.start ok j x
  | collect j n => exact h.collect ok j n
  | take j a y => exact h.take ok j a y
  | weights g => exact h.weights ok g
  | matrix => exact h.matrix ok
  | move x => exact h.move ok x
  | engine z => exact h.engine ok z

end LargeTables.Run.Sim
