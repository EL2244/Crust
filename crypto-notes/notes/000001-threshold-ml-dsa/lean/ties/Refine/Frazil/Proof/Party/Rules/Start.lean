import Refine.Frazil.Proof.Party.Rules.Entry
import Refine.Frazil.Proof.List.Keeps
/-! # List and Step -/
noncomputable section
namespace Refine.Frazil.Holder
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine Classical Shelf
open frazil.profile (Profile)
open frazil.stock (Held Ready Mark)
open seed_engine (Abort)
open Common (Bytes)
variable {p : Profile} {j : ℕ} {m : Memory}

theorem then_ok {α β : Type} {a : Except Abort α} {f : α → Except Abort β} {x : β} : (a >>= f) = .ok x ↔ ∃ y, a = .ok y ∧ f y = .ok x := by
  cases a <;> simp [Bind.bind, Except.bind]
theorem need_ok {c : Prop} {e u} : need c e = .ok u ↔ c := by unfold need; split <;> simp_all
theorem orElse_ok {α : Type} {o : Option α} {e x} : orElse e o = .ok x ↔ o = some x := by cases o <;> simp [orElse]
theorem mapM_ok {α β : Type} {f : α → Except Abort β} {l : List α} {r : List β} (e : l.mapM f = .ok r) :
    r.length = l.length ∧ ∀ y ∈ r, ∃ a ∈ l, f a = .ok y := by
  induction l generalizing r with
  | nil => cases e; simp
  | cons a l ih =>
    rw [List.mapM_cons, then_ok] at e
    obtain ⟨y, e1, e⟩ := e
    obtain ⟨ys, e2, e⟩ := then_ok.1 e
    cases e
    refine ⟨by simp [(ih e2).1], fun z hz => ?_⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · exact ⟨a, .head _, e1⟩
    · obtain ⟨b, hb, eb⟩ := (ih e2).2 z hz; exact ⟨b, .tail _ hb, eb⟩
theorem names_ok {b l} (e : m.names p b = .ok l) : (∃ n, 1 ≤ n ∧ n ≤ 16 ∧ l.length = 1 + Memory.each p * n) ∧ ∀ y ∈ l, y.1.length = 64 := by
  unfold Memory.names at e
  obtain ⟨_, e1, e⟩ := then_ok.1 e
  obtain ⟨a, b⟩ := mapM_ok e
  have n := need_ok.1 e1
  refine ⟨⟨_, n.1, n.2.1, by simpa using a⟩, fun y hy => ?_⟩
  obtain ⟨i, -, e⟩ := b y hy
  obtain ⟨_, -, e⟩ := then_ok.1 e
  obtain ⟨h, -, e⟩ := then_ok.1 e
  cases e; simp
theorem pairs_mem {l : List Ident} {n : ℕ} (hl : l.length = 1 + Memory.each p * n) : ∀ x ∈ Memory.pairs p l, x.1 ∈ l ∧ x.2 ∈ l := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  have he : Memory.each p = 1 ∨ Memory.each p = 2 := by unfold Memory.each; split <;> simp
  rw [List.mem_range, hl] at hi
  have a : 1 + Memory.each p * i < l.length ∧ Memory.each p * (i + 1) < l.length := by rcases he with he | he <;> rw [he] at hi hl ⊢ <;> omega
  exact ⟨by dsimp only; rw [getElem!_pos l _ a.1]; exact List.getElem_mem _, by dsimp only; rw [getElem!_pos l _ a.2]; exact List.getElem_mem _⟩
/-- What a List that passes has tested, and what it leaves. -/
theorem start_ok {aes s A b w i x} (e : m.start aes s A b w i = .ok x) : ∃ (coin : Ident) (L : List (Ident × Ident)) (o : Opened),
    let p := s.share.group.profile
    m.lists.length < 64 ∧ coin.1.length = 64 ∧ (∀ y ∈ L, y.1.1.length = 64 ∧ y.2.1.length = 64) ∧ m.store.FreeCoin coin ∧ m.Offers p L ∧
    o.coin = coin ∧ o.positions = L ∧ o.picks = [] ∧
    x.2 = ⟨(L.foldl (Memory.listed p) (m.store.change coin.1 (coinSpent coin.2))).sweep, m.lists ++ [o]⟩ := by
  unfold Memory.start at e
  obtain ⟨_, -, e⟩ := then_ok.1 e
  obtain ⟨_, e1, e⟩ := then_ok.1 e
  obtain ⟨l, e2, e⟩ := then_ok.1 e
  obtain ⟨_, -, e⟩ := then_ok.1 e
  obtain ⟨h, -, e⟩ := then_ok.1 e
  obtain ⟨_, e3, e⟩ := then_ok.1 e
  obtain ⟨⟨n, -, -, hn⟩, hl⟩ := names_ok e2
  cases e
  refine ⟨l[0]!, _, _, (need_ok.1 e1).2.2.2, hl _ ?_, fun y hy => ⟨hl _ (pairs_mem hn y hy).1, hl _ (pairs_mem hn y hy).2⟩,
    (need_ok.1 e3).1, (need_ok.1 e3).2, rfl, rfl, rfl, rfl⟩
  rw [getElem!_pos l _ (by omega)]; exact List.getElem_mem _

theorem attemptMark_listed (s : Store) {x : Ident × Ident} {y : Ident} (hx : x.1.1.length = 64) (hy : y.1.length = 64) :
    (Memory.listed p s x).attemptMark y = if y = x.1 then (s.attemptMark y).bind fun _ => some .Listed else s.attemptMark y := by
  unfold Memory.listed
  by_cases t : Three p <;> simp only [t, if_true, if_false, attemptMark_markKit, attemptMark_markAttempt s hx hy] <;> split <;> simp_all
theorem kitMark_listed (t : Three p) (s : Store) {x : Ident × Ident} {y : Ident} (hx : x.2.1.length = 64) (hy : y.1.length = 64) :
    (Memory.listed p s x).kitMark y = if y = x.2 then (s.kitMark y).bind fun _ => some .Listed else s.kitMark y := by
  unfold Memory.listed
  simp only [if_pos t, kitMark_markKit _ hx hy, kitMark_markAttempt]
  split <;> simp_all
theorem listed_fol (L : List (Ident × Ident)) (s : Store) (n : ∀ y ∈ L, y.1.1.length = 64 ∧ y.2.1.length = 64) (f : Memory.Offers p ⟨s, []⟩ L) :
    Fol (move True .Free .Listed) (move True .Free .Listed) s (L.foldl (Memory.listed p) s) := by
  have cm : Comp (move True .Free .Listed) (move True .Free .Listed) (move True .Free .Listed) := comp_move (by simp)
  refine fol_fold cm cm _ (fun s L => (∀ y ∈ L, y.1.1.length = 64 ∧ y.2.1.length = 64) ∧ Memory.Offers p ⟨s, []⟩ L) ?_ L s ⟨n, f⟩
  rintro s a l ⟨n, h1, h2, h3⟩
  simp only [List.map_cons, List.nodup_cons] at h2 h3
  have fa : Fol (move True .Free .Listed) (move True .Free .Listed) s (s.markAttempt a.1 (some .Listed)) :=
    fol_markAttempt _ _ _ fun b hb d hd => .inr ⟨trivial, Option.some.inj (hb.symm.trans (h1 a (.head _))), (Option.some.inj hd).symm⟩
  refine ⟨?_, fun y hy => n y (.tail _ hy), fun x hx => ?_, h2.2, fun t => ⟨fun x hx => ?_, (h3 t).2.2⟩⟩
  · unfold Memory.listed
    by_cases t : Three p <;> simp only [t, if_true, if_false]
    · refine fa.trans cm cm (fol_markKit _ _ _ fun b hb d hd => ?_)
      rw [kitMark_markAttempt] at hb
      exact .inr ⟨trivial, Option.some.inj (hb.symm.trans ((h3 t).1 a (.head _))), (Option.some.inj hd).symm⟩
    · exact fa
  · show (Memory.listed p s a).attemptMark _ = _
    rw [attemptMark_listed _ (n a (.head _)).1 (n x (.tail _ hx)).1, if_neg fun e : x.1 = a.1 => h2.1 (e ▸ List.mem_map_of_mem hx)]
    exact h1 x (.tail _ hx)
  · show (Memory.listed p s a).kitMark _ = _
    rw [kitMark_listed t _ (n a (.head _)).2 (n x (.tail _ hx)).2, if_neg fun e : x.2 = a.2 => (h3 t).2.1 (e ▸ List.mem_map_of_mem hx)]
    exact (h3 t).1 x (.tail _ hx)
theorem start_step {aes s A b w i x} (h : Owned s.share.group.profile m) (e : m.start aes s A b w i = .ok x) :
    Fol (move True .Free .Listed) (move True .Free .Listed) m.store x.2.store ∧ Owned s.share.group.profile x.2 := by
  obtain ⟨coin, L, o, -, -, n, -, f, -, rfl, hp, e⟩ := start_ok e
  have cm : Comp (move True .Free .Listed) (move True .Free .Listed) (move True .Free .Listed) := comp_move (by simp)
  rw [e]
  have oa : ∀ o' ∈ m.lists, ∀ y ∈ o'.positions, y.1 ∉ o.positions.map (·.1) := fun o' ho y hy c => by
    obtain ⟨z, hz, ez⟩ := List.mem_map.1 c
    have := (ez ▸ f.1 z hz).symm.trans (h.attempts.2 o' ho y hy)
    cases this
  have ok : Three s.share.group.profile → ∀ o' ∈ m.lists, ∀ y ∈ o'.positions, y.2 ∉ o.positions.map (·.2) := fun t o' ho y hy c => by
    obtain ⟨z, hz, ez⟩ := List.mem_map.1 c
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hy
    have := (ez ▸ (f.2.2 t).1 z hz).symm.trans ((h.kits t).2 o' ho (y, i) (List.mem_zipIdx_iff_getElem?.2 hi))
    split at this <;> cases this
  refine ⟨((fol_coin _ _ _).trans cm cm (listed_fol _ _ n ⟨fun y hy => (attemptMark_coin ..).trans (f.1 y hy), f.2.1,
      fun t => ⟨fun y hy => (kitMark_coin ..).trans ((f.2.2 t).1 y hy), (f.2.2 t).2⟩⟩)).trans cm cm (fol_sweep _),
    fun o' ho => ?_, ⟨?_, fun o' ho y hy => attemptMark_sweep ?_⟩, fun t => ⟨?_, fun o' ho y hy => kitMark_sweep ?_⟩⟩
  · rcases List.mem_append.1 ho with ho | ho
    · exact h.names o' ho
    · rw [List.mem_singleton.1 ho]; exact n
  · simp only [List.flatMap_append, List.flatMap_singleton, List.nodup_append]
    refine ⟨h.attempts.1, f.2.1, fun a ha c hc d => ?_⟩
    obtain ⟨o', ho, ha⟩ := List.mem_flatMap.1 ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
    exact oa o' ho y hy (d ▸ hc)
  · rcases List.mem_append.1 ho with ho | ho
    · rw [fold_out Store.attemptMark _ (·.1) (fun _ v => v.bind fun _ => some .Listed) (fun s _ _ hx hy => attemptMark_listed s hx hy) _
        (fun a ha => (n a ha).1) _ (h.names o' ho y hy).1 (oa o' ho y hy), attemptMark_coin]
      exact h.attempts.2 o' ho y hy
    · obtain rfl := List.mem_singleton.1 ho
      rw [fold_in Store.attemptMark _ (·.1) (fun _ v => v.bind fun _ => some .Listed) (fun s _ _ hx hy => attemptMark_listed s hx hy) _
        (fun a ha => (n a ha).1) f.2.1 _ hy, attemptMark_coin, f.1 y hy]
      rfl
  · simp only [List.flatMap_append, List.flatMap_singleton, List.nodup_append]
    refine ⟨(h.kits t).1, (f.2.2 t).2, fun a ha c hc d => ?_⟩
    obtain ⟨o', ho, ha⟩ := List.mem_flatMap.1 ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
    exact ok t o' ho y hy (d ▸ hc)
  · rcases List.mem_append.1 ho with ho | ho
    · rw [fold_out Store.kitMark _ (·.2) (fun _ v => v.bind fun _ => some .Listed) (fun s _ _ hx hy => kitMark_listed t s hx hy) _
        (fun a ha => (n a ha).2) _ (h.names o' ho _ (mem_zip hy).1).2 (ok t o' ho _ (mem_zip hy).1), kitMark_coin]
      exact (h.kits t).2 o' ho y hy
    · obtain rfl := List.mem_singleton.1 ho
      rw [fold_in Store.kitMark _ (·.2) (fun _ v => v.bind fun _ => some .Listed) (fun s _ _ hx hy => kitMark_listed t s hx hy) _
        (fun a ha => (n a ha).2) (f.2.2 t).2 _ (mem_zip hy).1, kitMark_coin, (f.2.2 t).1 _ (mem_zip hy).1, hp]
      rfl

theorem mem_window {α : Type} {l : List α} {i c : ℕ} {a : α} : a ∈ (l.drop i).take c ↔ ∃ k, i ≤ k ∧ k < i + c ∧ l[k]? = some a := by
  rw [List.mem_iff_getElem?]
  refine ⟨fun ⟨k, e⟩ => ?_, fun ⟨k, h1, h2, e⟩ => ⟨k - i, ?_⟩⟩
  · rw [List.getElem?_take] at e
    split at e
    · exact ⟨i + k, by omega, by omega, by simpa using e⟩
    · cases e
  · rw [List.getElem?_take, if_pos (by omega), List.getElem?_drop, Nat.add_sub_cancel' h1, e]
/-- The kits of the next c positions are masked. -/
theorem masked_step {s : Store} {o o' : Opened} {L : List Opened} (h : Owned p ⟨s, o :: L⟩) (t : Three p) (c : ℕ)
    (e1 : o'.positions = o.positions) (e2 : o'.picks.length = o.picks.length + c) :
    Fol Never (move True .Listed .Masked) s (o.marked s o.picks.length c) ∧ Owned p ⟨o.marked s o.picks.length c, o' :: L⟩ := by
  have sub : ((o.positions.drop o.picks.length).take c).Sublist o.positions := (List.take_sublist ..).trans (List.drop_sublist ..)
  have n : ∀ a ∈ (o.positions.drop o.picks.length).take c, a.2.1.length = 64 := fun a ha => (h.names o (.head _) a (sub.subset ha)).2
  have nd : (((o.positions.drop o.picks.length).take c).map (·.2)).Nodup := (h.second t).1.sublist (sub.map _)
  have hT : ∀ (s : Store) (a : Ident × Ident) (y : Ident), a.2.1.length = 64 → y.1.length = 64 → (s.markKit a.2 (some .Masked)).kitMark y =
      if y = a.2 then (s.kitMark y).bind fun _ => some .Masked else s.kitMark y := fun s a y ha hy => by
    rw [kitMark_markKit s ha hy]; split <;> simp_all
  have was : ∀ a ∈ (o.positions.drop o.picks.length).take c, s.kitMark a.2 = some .Listed := fun a ha => by
    obtain ⟨k, h1, -, e⟩ := mem_window.1 ha
    rw [(h.kits t).2 o (.head _) (a, k) (List.mem_zipIdx_iff_getElem?.2 e), if_neg (by simpa using h1)]
  have keep : ∀ y, (o.marked s o.picks.length c).attemptMark y = s.attemptMark y := fun y =>
    fold_keep (·.attemptMark y) _ (fun s a => attemptMark_markKit s _ y _) _ s
  refine ⟨fol_fold comp_never (comp_move (by simp)) _ (fun s (l : List (Ident × Ident)) => (∀ a ∈ l, a.2.1.length = 64 ∧ s.kitMark a.2 = some .Listed) ∧
    (l.map (·.2)).Nodup) ?_ _ s ⟨fun a ha => ⟨n a ha, was a ha⟩, nd⟩, fun x hx => ?_, ⟨?_, fun x hx y hy => (keep _).trans ?_⟩, fun _ => ⟨?_, fun x hx y hy => ?_⟩⟩
  · rintro s a l ⟨h1, h2⟩
    simp only [List.map_cons, List.nodup_cons] at h2
    refine ⟨fol_markKit _ _ _ fun b hb d hd => .inr ⟨trivial, Option.some.inj (hb.symm.trans (h1 a (.head _)).2), (Option.some.inj hd).symm⟩,
      fun x hx => ⟨(h1 x (.tail _ hx)).1, ?_⟩, h2.2⟩
    rw [hT _ _ _ (h1 a (.head _)).1 (h1 x (.tail _ hx)).1, if_neg fun e : x.2 = a.2 => h2.1 (e ▸ List.mem_map_of_mem hx)]
    exact (h1 x (.tail _ hx)).2
  · rcases List.mem_cons.1 hx with rfl | hx
    · exact e1 ▸ h.names o (.head _)
    · exact h.names x (.tail _ hx)
  · simpa [e1] using h.attempts.1
  · rcases List.mem_cons.1 hx with rfl | hx
    · exact h.attempts.2 o (.head _) y (e1 ▸ hy)
    · exact h.attempts.2 x (.tail _ hx) y hy
  · simpa [e1] using (h.kits t).1
  · show (o.marked s o.picks.length c).kitMark _ = _
    unfold Opened.marked
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [e1] at hy
      have ey := List.mem_zipIdx_iff_getElem?.1 hy
      by_cases w : o.picks.length ≤ y.2 ∧ y.2 < o.picks.length + c
      · have hw := mem_window.2 ⟨y.2, w.1, w.2, ey⟩
        rw [fold_in Store.kitMark _ (·.2) (fun _ v => v.bind fun _ => some .Masked) hT _ n nd s hw, was _ hw, if_pos (by omega)]
        rfl
      · rw [fold_out Store.kitMark _ (·.2) (fun _ v => v.bind fun _ => some .Masked) hT _ n s (h.names o (.head _) _ (mem_zip hy).1).2 ?_,
          (h.kits t).2 o (.head _) y hy]
        · by_cases d : y.2 < o.picks.length
          · rw [if_pos d, if_pos (by omega)]
          · rw [if_neg d, if_neg (by omega)]
        · intro d
          obtain ⟨a, ha, ea⟩ := List.mem_map.1 d
          obtain ⟨k, h1, h2, e⟩ := mem_window.1 ha
          have : k = y.2 := by
            have u := (h.second t).1
            have lk := (List.getElem?_eq_some_iff.1 e).1
            have ly := (mem_zip hy).2
            refine (List.Nodup.getElem_inj_iff u (hi := by simpa using lk) (hj := by simpa using ly)).1 ?_
            simp only [List.getElem_map, (List.getElem?_eq_some_iff.1 e).2, (List.getElem?_eq_some_iff.1 ey).2, ea]
          omega
    · rw [fold_out Store.kitMark _ (·.2) (fun _ v => v.bind fun _ => some .Masked) hT _ n s (h.names x (.tail _ hx) _ (mem_zip hy).1).2
        fun d => (h.second t).2.2 x hx _ (mem_zip hy).1 ((sub.map _).subset d)]
      exact (h.kits t).2 x (.tail _ hx) y hy
theorem pass_step {aes s i o c reply y} (h : FitMemory s.share.group.profile s.share.me.val m) (ho : m.lists[i]? = some o)
    (e : o.step aes s m.store c reply = some (.ok y)) :
    Fol Never (move True .Listed .Masked) m.store y.2.2 ∧ Owned s.share.group.profile ⟨y.2.2, m.lists.set i y.2.1⟩ := by
  obtain ⟨-, k2, -, k4, -, -, k7, -⟩ := Proof.Lists.keeps_holds aes s m.store o c reply y (h.lists.2 o (List.mem_of_getElem? ho)) e
  have ow : Owned s.share.group.profile ⟨m.store, o :: m.lists.eraseIdx i⟩ := h.owned.perm (perm_at ho)
  have pm : (m.lists.set i y.2.1).Perm (y.2.1 :: m.lists.eraseIdx i) := by
    have := (perm_at (l := m.lists.set i y.2.1) (i := i) (List.getElem?_set_self (List.getElem?_eq_some_iff.1 ho).1)).symm
    rwa [List.eraseIdx_set_eq] at this
  by_cases t : Three s.share.group.profile
  · rw [if_pos t] at k7
    rw [k7.1]
    exact ⟨(masked_step ow t c k2 k4).1, (masked_step ow t c k2 k4).2.perm pm⟩
  · rw [if_neg t] at k7
    rw [k7.1]
    refine ⟨.refl _, Owned.perm ⟨fun x hx => ?_, ⟨by simpa [k2] using ow.attempts.1, fun x hx z hz => ?_⟩, fun t' => absurd t' t⟩ pm⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact k2 ▸ ow.names o (.head _)
      · exact ow.names x (.tail _ hx)
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ow.attempts.2 o (.head _) z (k2 ▸ hz)
      · exact ow.attempts.2 x (.tail _ hx) z hz

end Refine.Frazil.Holder
