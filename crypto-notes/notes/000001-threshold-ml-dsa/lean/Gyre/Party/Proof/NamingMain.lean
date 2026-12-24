import Gyre.Party.Proof.NamingReplay
/-! # Naming: the claim -/
noncomputable section
namespace Gyre.Party.Naming
open Common Classical Polynomial
open Gyre.Engine (Plan)
variable {w : World} {c d : Lead} {M : Plan Two} {a : Answers}

theorem meets_fair {xs} (hw : Whole w.O) (hC : w.C.length ≤ w.x.who.f) (hl : Connects w.O w.C w.x w.link)
    (hd : ∀ f n l, (l.map (·.1)).Nodup → (∀ a ∈ l, a.1 < 256 ∧ a.2.length = n) → f ≤ 64 → n < 2 ^ 31 → Decodes f n l (w.dec f n l))
    (h : w.Meets c xs) : c.book.Fair w.C w.x := by
  induction h with
  | start held P book hellos c xs h1 h2 h3 h4 h5 => exact (start_shape (w := { w with P }) ⟨hw, hC, hl, h3, hd⟩ h1 h2 h4 h5).1 ▸ h2
  | deliver _ _ _ _ _ _ ih => exact ih
  | @collect c xs r xs' m h1 h3 h4 h5 ih =>
    obtain ⟨P, f, o | ⟨M, A, q⟩⟩ := meets_live hw hC hl hd m
    · rw [show c.incoming _ _ _ _ _ _ r = w.incoming c r from rfl, over_stays o r]; exact ih
    have hr : World.Round { w with P } c xs r xs' := ⟨h1, h3⟩
    by_cases s : c.mode = .seeds
    · exact replay_fair (w := { w with P }) f m q hr s (h5 s)
    · exact (collect_inv (w := { w with P }) f q hr h4).1 s
  | @sign c xs m parties approvals _ ih => unfold Lead.sign; split; exacts [by dsimp only; split <;> exact ih, ih]
  | approve _ _ _ _ ih => exact ih
  | rebook _ _ hb _ => exact hb
theorem naming (O H E Ends dec assemble) : Naming O H E Ends dec assemble := fun C x me link fresh _ _ hw hC hl hd h =>
  meets_fair (w := ⟨O, H, E, Ends, dec, assemble, C, x, me, link, fresh, 0⟩) hw hC hl hd h
/-- Rising objections, each with a corrupt end, hold at most as many of an honest party as there are corrupt parties. -/
theorem made_few {C : List ℕ} {l : List Bytes} {i : ℕ} (hl : ∀ r ∈ l, r.length = 2 + sigBytes)
    (rise : l.Pairwise fun x y => x.take 2 < y.take 2) (hC : ∀ r ∈ l, (r.getD 0 0).val ∈ C ∨ (r.getD 1 0).val ∈ C) (hi : i ∉ C) :
    (l.countP fun r => (r.getD 0 0).val = i) ≤ C.length := by
  rw [List.countP_eq_length_filter, ← List.length_map (as := l.filter _) fun r : Bytes => (r.getD 1 0).val]
  refine (List.Nodup.subperm (List.pairwise_map.2 (List.Pairwise.imp_of_mem (fun {x y} hx hy q e => q.ne ?apart)
    (rise.sublist List.filter_sublist))) fun x hx => ?within).length_le
  case apart =>
    have lx := hl x (List.mem_of_mem_filter hx); have ly := hl y (List.mem_of_mem_filter hy)
    have ex := of_decide_eq_true (List.mem_filter.1 hx).2; have ey := of_decide_eq_true (List.mem_filter.1 hy).2
    obtain _ | ⟨a, _ | ⟨b, x⟩⟩ := x <;> try (simp only [List.length_nil, List.length_cons] at lx; omega)
    obtain _ | ⟨c, _ | ⟨d, y⟩⟩ := y <;> try (simp only [List.length_nil, List.length_cons] at ly; omega)
    have : a = c := Fin.ext (ex.trans ey.symm)
    have : b = d := Fin.ext e
    simp [*]
  case within =>
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    exact (hC r (List.mem_of_mem_filter hr)).resolve_left fun m => hi (of_decide_eq_true (List.mem_filter.1 hr).2 ▸ m)
theorem merges : Merges := fun C x b c few ⟨⟨a1, a2, a3, a4, a5⟩, a6, a7⟩ ⟨⟨c1, c2, c3, c4, c5⟩, c6, c7⟩ => by
  have mem {r} (h : r ∈ (b.merge c x.who.f).objections) : r ∈ b.objections ∨ r ∈ c.objections :=
    (List.mem_merge.1 h).imp_right List.mem_of_mem_filter
  have rise : (b.merge c x.who.f).objections.Pairwise fun x y => x.take 2 < y.take 2 := by
    have le := List.pairwise_merge (le := fun x y : Bytes => ¬ y.take 2 < x.take 2)
      (fun _ _ _ p q => by simp only [decide_eq_true_eq, not_lt] at *; exact p.trans q)
      (fun x y => by simpa using le_total (x.take 2) (y.take 2)) _ _ (a5.imp fun p => decide_eq_true p.not_gt)
      ((c5.imp fun p => decide_eq_true p.not_gt).sublist (List.filter_sublist (p := fun r => r.take 2 ∉ b.objections.map (·.take 2))))
    have ne : (b.merge c x.who.f).objections.Pairwise fun x y => x.take 2 ≠ y.take 2 :=
      ((List.merge_perm_append _).pairwise_iff Ne.symm).2 (List.pairwise_append.2 ⟨a5.imp ne_of_lt, (c5.imp ne_of_lt).sublist List.filter_sublist,
        fun x hx y hy e => of_decide_eq_true (List.mem_filter.1 hy).2 (e ▸ List.mem_map_of_mem hx)⟩)
    exact (le.and ne).imp fun p => lt_of_le_of_ne (not_lt.1 (of_decide_eq_true p.1)) p.2
  have long (r) (hr : r ∈ (b.merge c x.who.f).objections) := (mem hr).elim (a4 r) (c4 r)
  have ends (r) (hr : r ∈ (b.merge c x.who.f).objections) := (mem hr).elim (a7 r) (c7 r)
  refine ⟨⟨⟨by simp [Book.merge, *], by simp [Book.merge, *], by simp [Book.merge, *], long, rise⟩, fun i hi hC => ?_, ends⟩,
    fun i hi many => ?_⟩
  swap
  · have one : i - 1 + 1 = i := Nat.sub_add_cancel (mem_upTo.1 hi).1
    have := mem_upTo.1 hi
    simp only [Book.merge, List.getD_eq_getElem?_getD (l := List.mapIdx _ _), List.getElem?_mapIdx, one] at many ⊢
    rw [List.getElem?_eq_getElem (by rw [List.length_zipWith]; omega), decide_eq_true many]
    simp
  have p := a6 i hi hC; have q := c6 i hi hC
  have s := (made_few long rise ends hC).trans few
  have one : i - 1 + 1 = i := Nat.sub_add_cancel (mem_upTo.1 hi).1
  simp only [Book.merge, List.getD_eq_getElem?_getD (l := List.mapIdx _ _), List.getElem?_mapIdx, List.getElem?_zipWith, one] at s ⊢
  rw [List.getD_eq_getElem?_getD] at p q
  rw [decide_eq_false (Nat.not_lt.2 s)]
  cases e : b.lied[i - 1]? <;> cases e' : c.lied[i - 1]? <;> simp_all
end Gyre.Party.Naming
