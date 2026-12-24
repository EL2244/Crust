import Rime.Mldsa87.Proof.Stamped.BoxSignRight
import Rime.Mldsa87.Proof.Stamped.InvFacts
noncomputable section
namespace Rime.Mldsa87.Share.Over
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Mldsa87.Stamped (Req Batch)
variable {ρ : Row} {W : World ρ.n} {g : Table ρ W} {G : Group (Gs ρ W)} {s : State ρ W} {a : Above ρ W} {t : BS ρ W}
abbrev Signs (ρ : Row) (W : World ρ.n) := List (Fin ρ.n × Tok ρ W × Batch ρ × Content ρ)
structure Facts (g : Table ρ W) (b : Book ρ W) (L : Signs ρ W) : Prop where
  content : ∀ {i x c e i' x' c' e'}, (i, x, c, e) ∈ L → (i', x', c', e') ∈ L → (e.ct = e'.ct ↔ e.D = e'.D ∧ e.mu = e'.mu)
  set : ∀ {i x c e i' x' c' e'}, (i, x, c, e) ∈ L → (i', x', c', e') ∈ L → e.D = e'.D → x.S = x'.S
  once : ∀ {i x c e x' c' e'}, (i, x, c, e) ∈ L → (i, x', c', e') ∈ L → e.D = e'.D → x = x'
  number : (L.map (·.2.1.n)).Nodup
  plans : (b.plans.map (·.n)).Nodup
  own : ∀ {i x c e}, (i, x, c, e) ∈ L → Box.Leads i x.S → (b.under e.D).isSome
  mate : ∀ {i x c e P}, (i, x, c, e) ∈ L → b.under e.D = some P → x.S = P.S ∧ P.slot i = .inl x.n ∧ c.total = P.batch.total ∧
    Box.Named P.n e.mu (g (.gm (Box.head e.mu)))
  clear : ∀ {i x c e}, (i, x, c, e) ∈ L → ∀ y, b.over (e.mu.bytes ++ y) = none
theorem facts (l : Live g true true s) (hG : G ∈ s.base.group) : Facts g s.kept.book s.kept.signed :=
  have U := (l.tidy.named G hG).2.2.2.2
  { content := fun x y => (l.content hG x y).1
    set := fun x y h => (l.stamp hG x y h).1
    once := fun x y h => (l.once hG x y h).1
    number := U.signedOnce
    plans := U.plansOnce
    own := fun x h => by
      obtain ⟨P, hP, n⟩ := List.mem_map.1 ((l.sound G hG).led _ _ _ (U.signed _ _ _ _ x).1 h)
      rw [l.own hG x hP n, l.under hG hP]; rfl
    mate := fun x h => have ⟨m, d⟩ := under_mem h; have ⟨p, q, r⟩ := l.mate hG x m d; ⟨p, q, r, Live.names hG l x m d⟩
    clear := fun x => l.over hG x }
theorem Facts.name {b : Book ρ W} {L : Signs ρ W} (F : Facts g b L) {i x c e i' x' c' e'} (m : (i, x, c, e) ∈ L)
    (m' : (i', x', c', e') ∈ L) : nameOf b e = nameOf b e' ↔ e.ct = e'.ct := by
  refine ⟨fun h => ?_, fun h => by obtain ⟨p, q⟩ := (F.content m m').1 h; unfold nameOf; rw [p, q, h]⟩
  unfold nameOf at h
  cases p : b.under e.D <;> cases q : b.under e'.D <;> simp only [p, q, Option.elim, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq,
    reduceCtorEq] at h
  · exact h
  · obtain rfl := List.inj_on_of_nodup_map F.plans (under_mem p).1 (under_mem q).1 h.1
    exact (F.content m m').2 ⟨(under_mem p).2.symm.trans (under_mem q).2, h.2⟩
structure Fits (g : Table ρ W) (G : Group (Gs ρ W)) (s : State ρ W) (a : Above ρ W) (t : BS ρ W) (J : Job ρ W) (x : Tok ρ W)
    (c : Batch ρ) (e : Content ρ) : Prop where
  (books : Books g s a t) (under : Under G s) (facts : Facts g s.kept.book ((J.i, x, c, e) :: s.kept.signed))
  (S : J.S = x.S) (ct : J.ct = e.ct) (toks : t.book.toks x.n = some (J.i, x.S)) (mem : J.i ∈ Box.honest x.S)
variable {J : Job ρ W} {x : Tok ρ W} {c : Batch ρ} {e : Content ρ} (r : Fits g G s a t J x c e)
include r
theorem Fits.fresh {h y b e'} (m : (h, y, b, e') ∈ s.kept.signed) : y.n ≠ x.n := fun q =>
  (List.nodup_cons.1 r.facts.number).1 (List.mem_map.2 ⟨_, m, q⟩)
theorem Fits.seat {h y b e'} (m : (h, y, b, e') ∈ s.kept.signed) : t.book.toks y.n = some (h, y.S) :=
  r.books.opened _ _ _ (r.under.signed _ _ _ _ m).1
theorem Fits.other {h y b e'} (m : (h, y, b, e') ∈ s.kept.signed) (q : e'.ct = e.ct) : h ≠ J.i ∧ y.S = x.S ∧ e'.D = e.D ∧ e'.mu = e.mu := by
  have m' := List.mem_cons_of_mem (J.i, x, c, e) m
  obtain ⟨d, mu⟩ := (r.facts.content m' List.mem_cons_self).1 q
  refine ⟨fun w => ?_, r.facts.set m' List.mem_cons_self d, d, mu⟩
  subst w; exact r.fresh m (congrArg _ (r.facts.once m' List.mem_cons_self d))
theorem Fits.unasked : x.n ∉ t.book.asked := fun h => by
  obtain ⟨⟨_, _, _, _⟩, m, q⟩ := List.mem_map.1 (r.books.asked _ h); exact r.fresh m q
theorem Fits.unsent (k) : s.kept.sent (e.ct, k) J.i = none := Option.not_isSome_iff_eq_none.1 fun h => by
  obtain ⟨y, b, e', m, q, -⟩ := r.books.sent _ _ _ h; exact (r.other m q).1 rfl
theorem Fits.said {h y b e'} (m : (h, y, b, e') ∈ s.kept.signed) (w : (t.book.said y.n).isSome) :
    ∃ f, t.book.said y.n = some (nameOf s.kept.book e', f) ∧ Said g s a t h y e' f := by
  obtain ⟨⟨n, f⟩, w⟩ := Option.isSome_iff_exists.1 w
  obtain ⟨h', y', b', e'', m', p, rfl, q⟩ := r.books.said _ _ _ w
  cases List.inj_on_of_nodup_map (List.nodup_cons.1 r.facts.number).2 m' m p
  exact ⟨f, w, q⟩
theorem Fits.room (gid : Dig) (free : Bool) (h : (roomOf s.base gid free).bind e.ct) : t.book.Room (nameOf s.kept.book e) := by
  have u : Mldsa87.under (s.base.log.map (gid, ·)) gid = s.base.log := by simp [Mldsa87.under, List.filter_map, comp_def]
  have mem {ct} : ct ∈ sessionIds s.base.log ↔ ∃ i S msg, (i, .bind S ct msg) ∈ s.base.log := by
    simp only [sessionIds, List.mem_toFinset, List.mem_filterMap]
    refine ⟨fun ⟨⟨i, y⟩, m, q⟩ => ?_, fun ⟨i, S, msg, m⟩ => ⟨_, m, rfl⟩⟩
    cases y <;> cases q; exact ⟨i, _, _, m⟩
  have inb {n} : n ∈ t.book.contents ↔ ∃ m f, t.book.said m = some (n, f) := by simp [Box.Book.contents]
  simp only [roomOf, Mldsa87.room, u, decide_eq_true_eq] at h
  refine h.imp (fun h => ?_) fun h => lt_of_le_of_lt ?_ h
  · obtain ⟨i, S, msg, m⟩ := mem.1 h
    obtain ⟨y, b, e', m, q, w⟩ := r.books.heard _ _ _ _ m
    obtain ⟨f, w, -⟩ := r.said m w
    exact inb.2 ⟨_, f, (r.facts.name (List.mem_cons_of_mem _ m) List.mem_cons_self).2 q ▸ w⟩
  · have all (n) (hn : n ∈ t.book.contents) : ∃ y ∈ s.kept.signed, n = nameOf s.kept.book y.2.2.2 ∧ y.2.2.2.ct ∈ sessionIds s.base.log := by
      obtain ⟨m, f, w⟩ := inb.1 hn
      obtain ⟨i, y, b, e', m, -, q, z⟩ := r.books.said _ _ _ w
      exact ⟨_, m, q, mem.2 ⟨_, _, _, z.bind⟩⟩
    choose φ h₁ h₂ h₃ using all
    refine card_le_card_of_forall_subsingleton (fun n ct => ∃ hn, (φ n hn).2.2.2.ct = ct) (fun n hn => ⟨_, h₃ n hn, hn, rfl⟩) ?_
    rintro ct - n ⟨-, hn, p⟩ n' ⟨-, hn', p'⟩
    rw [h₂ n hn, h₂ n' hn']
    exact (r.facts.name (List.mem_cons_of_mem _ (h₁ n hn)) (List.mem_cons_of_mem _ (h₁ n' hn'))).2 (p.trans p'.symm)

theorem Fits.mayOff (off : s.kept.book.under e.D = none) (room : t.book.Room (nameOf s.kept.book e)) :
    t.book.mayOff x.n J.ct = some (J.i, J.S) := by
  have n : nameOf s.kept.book e = .inr J.ct := by rw [nameOf, off, r.ct]; rfl
  rw [Box.Book.mayOff, r.toks, r.S, Option.filter_some, if_pos]
  refine decide_eq_true ⟨fun h => by simpa [off] using r.facts.own List.mem_cons_self h, r.unasked, n ▸ room, fun m w y hy => ?_⟩
  obtain ⟨⟨n', f⟩, w, rfl⟩ := Option.map_eq_some_iff.1 w
  obtain ⟨h, z, b, e', m', rfl, q, -⟩ := r.books.said _ _ _ w
  obtain ⟨p, p', -⟩ := r.other m' ((r.facts.name (List.mem_cons_of_mem _ m') List.mem_cons_self).1 (q.symm.trans n.symm))
  cases (r.seat m').symm.trans hy
  exact ⟨p', p⟩
theorem Fits.lawOff (off : s.kept.book.under e.D = none) (u : Coins ρ) : J.law g s.kept.sent u = J.other g a (fun _ => none) u := by
  funext k
  unfold Job.law Job.other Job.share
  rw [if_neg (c := ∀ h ∈ J.rest, _) fun all => ?_]
  · rfl
  have ne : (Box.honest x.S).Nonempty := ⟨_, r.mem⟩
  have lead : Box.Leads ((Box.honest x.S).min' ne) x.S := ⟨min'_mem .., fun _ => min'_le _ _⟩
  have not : (Box.honest x.S).min' ne ≠ J.i := fun q => by simpa [off] using r.facts.own List.mem_cons_self (by rw [← q]; exact lead)
  obtain ⟨y, b, e', m, q, -⟩ := r.books.sent _ _ _ (all _ (mem_erase.2 ⟨not, by rw [r.S]; exact lead.1⟩))
  obtain ⟨-, p, d, -⟩ := r.other m (q.trans r.ct)
  simpa [d, off] using r.facts.own (List.mem_cons_of_mem _ m) (by rw [p]; exact lead)

variable {P : Plan ρ W} {sl : Box.Slot ρ W} (hP₀ : s.kept.book.under e.D = some P) (hS : sl.S = P.S)
  (mates : ∀ h ∈ P.S.1, sl.mates h = (P.slot h).getLeft?.filter (t.book.toks · = some (h, P.S)))
include hP₀
theorem Fits.named : nameOf s.kept.book e = .inl (P.n, e.mu) := by rw [nameOf, hP₀]; rfl
include mates
theorem Fits.mine : sl.mates J.i = some x.n := by
  obtain ⟨p, q, -⟩ := r.facts.mate List.mem_cons_self hP₀
  rw [mates _ (p ▸ (mem_sdiff.1 r.mem).1), q, ← p]; simp [Option.filter, r.toks]
theorem Fits.theirs {h y b e'} (m : (h, y, b, e') ∈ s.kept.signed) (q : e'.ct = e.ct) : sl.mates h = some y.n := by
  obtain ⟨p, w, -⟩ := r.facts.mate (List.mem_cons_of_mem _ m) ((r.other m q).2.2.1 ▸ hP₀)
  rw [mates _ (p ▸ (r.under.opened _ _ _ (r.under.signed _ _ _ _ m).1).2.1), w, ← p]; simp [Option.filter, r.seat m]
theorem Fits.may (slot : t.book.slots P.n = some sl) (room : t.book.Room (nameOf s.kept.book e)) :
    t.book.may x.n P.n e.mu = some (J.i, sl) := by
  simp only [Box.Book.may, r.toks, slot, Option.bind_eq_bind, Option.bind_some]
  exact if_pos ⟨r.mine hP₀ mates, r.unasked, r.named hP₀ ▸ room⟩
include hS
theorem Fits.rest : J.rest = (Box.honest sl.S).erase J.i := by
  rw [hS, ← (r.facts.mate List.mem_cons_self hP₀).1, ← r.S]; rfl
theorem Fits.released (f : Fin ρ.K → Bool) (k) : (t.book.note x.n (.inl (P.n, e.mu)) f).Released sl (.inl (P.n, e.mu)) k ↔
    f k ∧ ∀ h ∈ J.rest, (s.kept.sent (e.ct, k) h).isSome := by
  have S : sl.S = x.S := hS.trans (r.facts.mate List.mem_cons_self hP₀).1.symm
  rw [r.rest hP₀ hS mates]
  refine ⟨fun all => ⟨?_, fun h m => ?_⟩, fun ⟨fk, all⟩ h m => ?_⟩
  · obtain ⟨n, p, f', q, w⟩ := all _ (S ▸ r.mem)
    cases (r.mine hP₀ mates).symm.trans p
    simp only [Box.Book.note, update_self, Option.some.injEq, Prod.mk.injEq, true_and] at q
    exact q ▸ w
  · obtain ⟨n, p, f', q, w⟩ := all h (mem_of_mem_erase m)
    have tk : t.book.toks n = some (h, P.S) := by
      rw [Option.mem_def, mates h (hS ▸ (mem_sdiff.1 (mem_of_mem_erase m)).1), Option.filter_eq_some_iff] at p
      simpa using p.2
    have ne : n ≠ x.n := fun v => ne_of_mem_erase m (congrArg Prod.fst (Option.some.inj (tk.symm.trans (v ▸ r.toks))))
    simp only [Box.Book.note, update_of_ne ne] at q
    obtain ⟨h', y, b, e', m', rfl, v, z⟩ := r.books.said _ _ _ q
    obtain rfl : h' = h := congrArg Prod.fst (Option.some.inj ((r.seat m').symm.trans tk))
    rw [← (r.facts.name (List.mem_cons_of_mem _ m') List.mem_cons_self).1 (v.symm.trans (r.named hP₀).symm)]
    exact (z.sent k).2 w
  · by_cases q : h = J.i
    · exact ⟨x.n, q ▸ r.mine hP₀ mates, f, update_self .., fk⟩
    obtain ⟨y, b, e', m', v, w⟩ := r.books.sent _ _ _ (all h (mem_erase.2 ⟨q, m⟩))
    obtain ⟨f', w, z⟩ := r.said m' w
    refine ⟨y.n, r.theirs hP₀ mates m' v, f', (update_of_ne (r.fresh m') ..).trans ?_, (z.sent k).1 (v ▸ all h (mem_erase.2 ⟨q, m⟩))⟩
    rw [w, (r.facts.name (List.mem_cons_of_mem _ m') List.mem_cons_self).2 v, r.named hP₀]
theorem Fits.lawOn (u : Coins ρ) : J.law g s.kept.sent u = J.other g a (J.sumOn t x.n sl (.inl (P.n, e.mu)) u) u := by
  funext k
  unfold Job.law Job.other
  split_ifs with f
  swap
  · rfl
  congr 1
  unfold Job.share Job.sumOn
  rw [r.ct]
  by_cases all : ∀ h ∈ J.rest, (s.kept.sent (e.ct, k) h).isSome
  swap
  · rw [if_neg all, if_neg fun y => all ((r.released hP₀ hS mates _ k).1 y).2]; rfl
  rw [if_pos all, if_pos ((r.released hP₀ hS mates _ k).2 ⟨f, all⟩), Option.elim_some]
  have each : ∀ h ∈ J.rest, (s.kept.sent (e.ct, k) h).elim 0 (fun y => y.1 - y.2) =
      -((sl.mates h).elim 0 (update t.bares x.n J.plain · k) + ((a.sent (e.ct, k) h).2 - (a.sent (e.ct, k) h).1)) := fun h m => by
    obtain ⟨y, b, e', m', v, w⟩ := r.books.sent _ _ _ (all h m)
    obtain ⟨f', -, z⟩ := r.said m' w
    obtain ⟨⟨z₀, v₀⟩, w⟩ := Option.isSome_iff_exists.1 (all h m)
    obtain ⟨h1, h2⟩ := z.value (by rw [(r.other m' v).2.2.1, hP₀]; rfl) k z₀ v₀ (v ▸ w)
    rw [v] at h1 h2
    rw [w, Option.elim_some, r.theirs hP₀ mates m' v, Option.elim_some, update_of_ne (r.fresh m'), h1, h2]
    generalize t.bares y.n k = p; generalize (a.sent (e.ct, k) h).2 = o
    show z₀ - (p + o) = _
    abel
  have mem : J.i ∈ Box.honest sl.S := by rw [hS, ← (r.facts.mate List.mem_cons_self hP₀).1]; exact r.mem
  rw [sum_congr rfl each, Box.Slot.sum, ← add_sum_erase _ _ mem, ← r.rest hP₀ hS mates, r.mine hP₀ mates, Option.elim_some,
    update_self, sum_neg_distrib, sum_add_distrib, Job.v]
  congr 1; abel
end Rime.Mldsa87.Share.Over
