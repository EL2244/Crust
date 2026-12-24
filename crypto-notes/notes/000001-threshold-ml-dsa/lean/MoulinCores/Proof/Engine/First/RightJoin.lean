import MoulinCores.Proof.Engine.First.Right

/-! # The right side of the first kind, from the claims on moves -/
noncomputable section
namespace MoulinCores.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Frame Over Core Client
open scoped ENNReal
variable [D : Draws] [E : FirstDraws]
namespace Client
variable {p : Profile} {F : Frame p} {panel : p.Crew → Finset p.Party} {C : Finset p.Party} {C' : Sets p.Party p.f} {N : Counts} {X : F.Rules C C'}
  {k₀ : p.Party → F.Weights} {α : Type}
omit D E in
theorem upd {ι : Type} {β : ι → Type} {d : DecidableEq ι} {f : ∀ i, β i} {a b : ι} {v : β b} (h : a ≠ b) : @update ι β d f b v a = f a :=
  update_of_ne h _ _
omit D E in
/-- Calls of `H` keep the tables related. -/
theorem Tables.hash {k s T T'} (h : Tables (C' := C') (C := C) k₀ k s T T') (z : Bytes) :
    Coupled (fun a b => a.1 = b.1 ∧ Tables k₀ k s a.2 b.2) 1 0 (ro law (.inl (.inl (.inr z))) T) (ro law (.inl (.inl (.inr z))) T') := by
  have e := h.other (.inl (.inl (.inr z))) nofun
  rcases v : T (.inl (.inl (.inr z))) with _ | v'
  · rw [ro_none law v, ro_none law (e.trans v)]
    refine coupled_maps _ fun y _ => ⟨rfl, ?_, fun x hx => ?_, fun l => ?_⟩
    · dsimp only; rw [upd Sum.inr_ne_inl]; exact h.keys
    · by_cases q : x = .inl (.inl (.inr z))
      · subst q; simp only [update_self]
      · dsimp only; rw [upd q, upd q]; exact h.other x hx
    · dsimp only; rw [upd Sum.inr_ne_inl, upd Sum.inr_ne_inl]; exact h.pads l
  · rw [ro_some law v, ro_some law (e.trans v)]; exact Coupled.pure ⟨rfl, h⟩
omit D E in
theorem Tables.hashes {k s T T'} (h : Tables (C' := C') (C := C) k₀ k s T T') (x : P α) :
    Coupled (fun a b => a.1 = b.1 ∧ Tables k₀ k s a.2 b.2) 1 0 (lawWith (ro law) (x.via hashY) T) (lawWith (ro law) (x.via hashY) T') := by
  rw [lawWith_via, lawWith_via]
  exact Sim.run (Rel := Tables k₀ k s) (fun z T T' h => by simp only [hashY, lawWith_call]; exact h.hash z) x h
omit E in
theorem act_lost (key : Key) (s x) (m : Mem F) : Leaves (fun r => r.2.lost = m.lost) (act (C := C) (C' := C') panel N key s x m) := by
  have map {β γ : Type} {P : γ → Prop} (g : β → γ) (c : Code F C C' β) (h : ∀ b, P (g b)) : Leaves P (g <$> c) := by
    induction c with
    | ret a => exact h a
    | draw _ _ ih => exact ih
    | ask _ _ ih => exact ih
  have bind {β γ : Type} {P : γ → Prop} (c : Code F C C' β) (g : β → Code F C C' γ) (h : ∀ b, Leaves P (g b)) : Leaves P (c >>= g) := by
    induction c with
    | ret a => exact h a
    | draw _ _ ih => exact ih
    | ask _ _ ih => exact ih
  cases x <;> simp only [act]
  case hash | draw | fail | engine => exact map _ _ fun _ => rfl
  case key => split_ifs; exacts [rfl, bind _ _ fun _ => bind _ _ fun _ => bind _ _ fun _ => rfl]
  case start => split_ifs; exacts [map _ _ fun _ => by split_ifs <;> rfl, rfl]
  case collect =>
    split
    · exact bind _ _ fun _ => by split <;> rfl
    · exact map _ _ fun _ => by split_ifs <;> rfl
  case deposit => split_ifs; exacts [map _ _ fun _ => rfl, rfl]
  case answer =>
    split
    · split_ifs; exacts [rfl, map _ _ fun _ => rfl]
    · rfl
  case late =>
    split_ifs
    · refine bind _ _ fun _ => ?_
      split
      exacts [bind _ _ fun _ => rfl, bind _ _ fun _ => bind _ _ fun _ => rfl, rfl]
    · rfl
omit E in
theorem codeC_move (key : Key) (x) (m : Mem F) (u : Core.Right F C C') : codeC panel N X key (.inr x) (m, u) =
    (fun r => (r.1.1, r.1.2, r.2)) <$> (act panel N key u.1.1.toFront x { m with lost := m.lost ∨ ¬ Fine u.1.1 u.1.2.1 }).serve (serviceT N X key) u := by
  obtain ⟨⟨c, w⟩, k⟩ := u
  simp only [upon, client, serve_seq, extra, core, serve_call]; rfl
omit E in
theorem codeC_hash (key : Key) (z) (s : Mem F × Core.Right F C C') : codeC panel N X key (.inl z) s = (·, s) <$> hashY z := by
  simp only [upon, client, serve_map, hashC, core, serve_call, serviceT, service, Functor.map_map]
omit D E in
theorem rel_start : Rel (C := C) (C' := C') k₀ (({}, startR.1), tables k₀) (startG, tables k₀) where
  base := rfl
  more := rfl
  vault := rfl
  noise := rfl
  boards := ⟨rfl, rfl, rfl, rfl, rfl, rfl, nofun, ⟨nofun, fun _ h => (h rfl).elim⟩, fun _ => ⟨rfl, fun h => (h rfl).elim⟩, nofun⟩
  tables := ⟨by simp only [tables, update_self], fun _ _ => rfl, fun l => by
    dsimp only; rw [tables, update_of_ne (by simp)]; exact ⟨rfl, nofun⟩⟩
  unkeyed _ := ⟨rfl, rfl, rfl, rfl⟩
  keyed h := (h rfl).elim
  helps := nofun
  taken := nofun
  kept := nofun
  owned := ⟨⟨rfl, fun _ _ _ => rfl⟩, fun _ _ h => (h rfl).elim, nofun, nofun, nofun, fun _ _ h => (h rfl).elim⟩
end Client

theorem clientRight (a : FirstSmall) (b : FirstPass) (c : FirstSends) : ClientRight := fun p F panel C C' X N key P k₀ ε g tg pn ok => by
  let Lost (s : (Mem F × Core.Right F C C') × Tab (YV F C C')) : Prop := s.1.1.lost ∨ ¬ Fine s.1.2.1.1 s.1.2.1.2.1
  have := doomed (h := under (ro law) (codeC panel N X key)) (h' := under (ro law) (codeE panel N X key)) (Lost := Lost)
    (Rel := fun l r => ¬ Lost l ∧ Client.Rel k₀ l r)
    (φ := fun r => mean (lawWith (ro law) ((accepts call 55 key.pub.pk r.1.1 r.1.2).via hashY) r.2.2) fun y =>
      ind (y.1 ∧ (Won r.2.1.2.1.2.1.book r.1.1 ∧ ¬ r.2.1.1.lost) ∧ Fine r.2.1.2.1.1 r.2.1.2.1.2.1))
    (φ' := fun r => mean (lawWith (ro law) ((accepts call 55 key.pub.pk r.1.1 r.1.2).via hashY) r.2.2) fun y => ind (y.1 ∧ Won r.2.1.2.desk.book r.1.1))
    ?stay ?step (fun _ => (mean_mono _ fun _ _ => ind_le_one _).trans (mean_const _ _).le)
    (fun r l => (mean_congr _ fun y _ => ind_neg fun h => l.elim h.2.1.2 (· h.2.2)).trans (mean_const _ _)) ?last P
    (s := (({}, startR.1), tables k₀)) (t := (startG, tables k₀)) ((Classical.em _).imp_right fun h => ⟨h, rel_start⟩)
  · simpa only [wins, mean_lawWith_serve] using this
  case stay =>
    rintro (z | x) ⟨⟨m, u⟩, T⟩ l r hr
    · rw [under, codeC_hash, lawWith_map, PMF.map_comp] at hr
      obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact l
    · rw [under, codeC_move, lawWith_map, PMF.map_comp, lawWith_serve] at hr
      simp only [PMF.map_comp] at hr
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact .inl ((lawWith_leaves (act_lost key _ x _) _ y hy).symm ▸ l)
  case step =>
    rintro (z | x) ⟨⟨m, u⟩, T⟩ ⟨r, T'⟩ ⟨l, R⟩ φ φ' one le
    · rw [under, under, codeC_hash, codeE, lawWith_map, lawWith_map, PMF.map_comp, PMF.map_comp, hashY, lawWith_call, lawWith_call, mean_map, mean_map]
      exact R.tables.hash z _ _ (fun _ => one _) fun y y' e => le _ _ (.inr ⟨e.1, l, { R with tables := e.2 }⟩)
    · have ag : Client.Agree panel N X key k₀ x := by
        cases x <;> first | exact a p F panel C C' X N key k₀ ε _ g tg pn ok trivial | exact b p F panel C C' X N key k₀ ε _ g tg pn ok trivial |
          exact c p F panel C C' X N key k₀ ε _ g tg pn ok trivial
      have fine : Fine u.1.1 u.1.2.1 := by_contra fun e => l (.inr e)
      have e : ({ m with lost := m.lost ∨ ¬ Fine u.1.1 u.1.2.1 } : Mem F) = m := by simp only [fine, not_true_eq_false, or_false]
      rw [under, under, codeC_move, e, lawWith_map, PMF.map_comp, mean_map, mean_map]
      refine ag m u T (r, T') R fine _ _ (fun _ => one _) fun y y' h => le _ _ ?_
      by_cases f : Fine y.1.2.1.1 y.1.2.1.2.1
      exacts [.inr ⟨(h.2 f).1, fun w => w.elim (fun w => l (.inl (h.1 ▸ w))) (· f), (h.2 f).2⟩, .inl (.inr f)]
  case last =>
    rintro ⟨msg, σ⟩ l r ⟨-, R⟩
    have := R.tables.hashes (accepts call 55 key.pub.pk msg σ) (fun y => ind (y.1 ∧ (Won l.1.2.1.2.1.book msg ∧ ¬ l.1.1.lost) ∧ Fine l.1.2.1.1 l.1.2.1.2.1))
      (fun y => ind (y.1 ∧ Won r.1.2.desk.book msg)) (fun _ => ind_le_one _) fun y y' e => ind_mono fun w => ⟨e.1 ▸ w.1, R.boards.book ▸ w.2.1.1⟩
    rwa [one_mul, add_zero] at this

end MoulinCores.Run
