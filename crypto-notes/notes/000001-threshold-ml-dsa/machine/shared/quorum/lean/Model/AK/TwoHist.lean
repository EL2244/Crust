import Model.AK.TwoBase
namespace E2E.AK
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SB
variable {K : Kem1} {cd : Codec} {g y : BH K} {q q' : BQ K} {a : BA K}

theorem mk_no (h : D.isH a = false) : makers ((q, a) :: g) = makers g := by rw [D.makers_cons, h]; exact List.append_nil _
theorem mk_yes (h : D.isH a = true) : makers ((q, a) :: g) = makers g ++ [q] := by rw [D.makers_cons, h]; rfl
theorem snoc_get {β : Type} {m : List β} {z v : β} {i : Nat} (h : (m ++ [z])[i]? = some v) : m[i]? = some v ∨ (i = m.length ∧ v = z) := by
  by_cases c : i < m.length
  · exact .inl (by rwa [List.getElem?_append_left c] at h)
  · rw [List.getElem?_append_right (by omega), List.getElem?_singleton] at h
    split at h <;> cases h
    exact .inr ⟨by omega, rfl⟩
theorem kind_no (h : D.isH a = false) (i) : kindAt ((q, a) :: g) i = kindAt g i := by unfold kindAt; rw [mk_no h]
theorem kind_yes (h : D.isH a = true) (i) : kindAt ((q, a) :: g) i = if i = (makers g).length then q.hk else kindAt g i := by
  unfold kindAt; rw [mk_yes h]; split
  · rename_i e; rw [e, List.getElem?_concat_length]; rfl
  · by_cases c : i < (makers g).length
    · rw [List.getElem?_append_left c]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
theorem kind_lt {i kd} (h : kindAt g i = some kd) : i < (makers g).length :=
  let ⟨_, e, _⟩ := Option.bind_eq_some_iff.1 h; (List.getElem?_eq_some_iff.1 e).1
theorem kind_mono {i kd} (h : kindAt g i = some kd) : kindAt ((q, a) :: g) i = some kd := by
  cases e : D.isH a
  · rwa [kind_no e]
  · rwa [kind_yes e, if_neg (Nat.ne_of_lt (kind_lt h))]
theorem Hs.kind (H : Hs g y) {i kd} (h : kindAt g i = some kd) : kindAt y i = some kd := by
  obtain ⟨z, e, f⟩ := Option.bind_eq_some_iff.1 h
  have := H.mkr i z e (by rw [f]; nofun)
  split at this
  · rename_i c; rw [this, ← c, f]
  · unfold kindAt; rw [this]; exact f
theorem Hs.chain (H : Hs g y) (f : Nat) : ∀ i kd, kindAt g i = some kd → D.treeK kd = true → chain (makers y) f i = chain (makers g) f i := by
  induction f with
  | zero => exact fun _ _ _ _ => rfl
  | succ f ih =>
    intro i kd h ht
    obtain ⟨z, e, p⟩ := Option.bind_eq_some_iff.1 h
    have := H.mkr i z e (by rw [p]; nofun)
    rw [if_neg (by rw [p]; intro c; cases c; cases ht)] at this
    unfold RO.chain; rw [this, e]
    cases z <;> first | rfl | skip
    obtain ⟨v, v', m1, m2⟩ := H.par i _ _ e
    simp only [BQ.hk, m1, Option.map_some, Option.some.injEq] at p
    subst p
    dsimp only; rw [ih _ v m2 (by rcases D.makes_kind m1 with ⟨_, rfl | rfl⟩ | c | ⟨_, rfl, _⟩ <;> first | exact c.1 | cases ht)]
theorem Hs.fair (H : Hs g y) (h : Fair cd g q) : Fair cd y q := by
  have ch : ∀ {i}, kindAt g i = some .sv → RO.chain (makers y) 4 i = RO.chain (makers g) 4 i := fun z => H.chain 4 _ _ z rfl
  cases q <;> first | exact trivial | skip
  · exact let ⟨v, v', p, r⟩ := h; ⟨v, v', p, H.kind r⟩
  · refine ⟨H.kind h.1, fun sv e z m => ?_, fun sv p z m => ?_⟩
    · have m := (H.mem _ (by exact trivial)).2 m
      rw [ch h.1, ch ((H.sv _ _ _ _ _).2 _ m)]; exact h.2.1 _ _ _ m
    · have m := (H.mem _ (by exact trivial)).2 m
      rw [ch h.1, ch ((H.sv _ _ _ _ _).1 _ m)]; exact h.2.2 _ _ _ m
  · refine ⟨H.kind h.1, h.2.1, fun sv p z m => ?_⟩
    have m := (H.mem _ (by exact trivial)).2 m
    rw [ch h.1, ch ((H.sv _ _ _ _ _).1 _ m)]; exact h.2.2 _ _ _ m
  · obtain ⟨h1, h2, h3, ⟨z, h4⟩, p, h5⟩ := h
    exact ⟨h1, H.kind h2, H.kind h3, ⟨z, (H.mem _ (H.ct _ _ _ h4)).1 h4⟩, p, (H.mem _ (by exact trivial)).1 h5⟩
  · obtain ⟨kd, e⟩ := Option.ne_none_iff_exists'.1 h.2
    exact ⟨(H.kind (h.1.trans e)).trans e.symm, h.2⟩
  · rename_i c _ _; cases c <;> first | exact h.elim | exact ⟨H.kind h.1, h.2⟩
  · exact ⟨h.1, fun z m => H.kind (h.2 z m)⟩
  · obtain ⟨⟨m, e⟩, h2, h3⟩ := h
    exact ⟨⟨m, by simpa [BQ.hk] using H.mkr _ _ e nofun⟩, fun z m => (h2 z m).imp H.kind H.kind, h3⟩
  · exact H.kind h
  · exact H.kind h
/-- One handle more on both sides, or on none. -/
theorem Hs.gen (H : Hs g y) {y'} (hm : if D.isH a then makers y' = makers y ++ [q'] else makers y' = makers y)
    (hq : q.hk ≠ none → if q.hk = some .pair then q'.hk = some .pair else q' = q) (mem : ∀ e : BQ K × BA K, kemE e.1 → (e ∈ (q, a) :: g ↔ e ∈ y'))
    (hc : ∀ c n, a = .ct c n → kemE q) (h : (kemE q ∨ ∃ p c, q = .derive p c) → D.isH a = true ∨ kemE q → Fair cd g q) : Hs ((q, a) :: g) y' := by
  have sv : ∀ sv tk i j z, (∀ p, (.enc sv tk i j p, z) ∈ (q, a) :: g → kindAt ((q, a) :: g) sv = some .sv) ∧
      ∀ e, (.encTo sv tk i j e, z) ∈ (q, a) :: g → kindAt ((q, a) :: g) sv = some .sv := fun sv tk i j z =>
    ⟨fun p m => kind_mono ((List.mem_cons.1 m).elim (fun e => by cases e; exact (h (.inl trivial) (.inr trivial)).1) ((H.sv ..).1 p)),
     fun p m => kind_mono ((List.mem_cons.1 m).elim (fun e => by cases e; exact (h (.inl trivial) (.inr trivial)).1) ((H.sv ..).2 p))⟩
  have ct : ∀ z c n, (z, .ct c n) ∈ (q, a) :: g → kemE z := fun z c n m => (List.mem_cons.1 m).elim (fun e => by cases e; exact hc _ _ rfl) (H.ct z c n)
  cases e : D.isH a
  · rw [e, if_neg nofun] at hm
    exact ⟨by rw [hm, mk_no e]; exact H.len, by unfold kindAt; rw [hm, mk_no e]; exact H.mkr, mem, ct,
      by unfold kindAt; rw [mk_no e]; exact H.par, sv⟩
  · rw [e, if_pos rfl] at hm
    refine ⟨by rw [hm, mk_yes e]; simp [H.len], fun i z m p => ?_, mem, ct, fun i p c m => ?_, sv⟩ <;> rw [mk_yes e] at m
    · unfold kindAt; rw [hm]
      rcases snoc_get m with m | ⟨rfl, rfl⟩
      · rw [List.getElem?_append_left (H.len ▸ (List.getElem?_eq_some_iff.1 m).1)]; exact H.mkr i z m p
      · rw [← H.len, List.getElem?_concat_length]
        have := hq p; split at this
        · rename_i c; rw [if_pos c]; exact this
        · rename_i c; rw [if_neg c, this]
    · rcases snoc_get m with m | ⟨_, rfl⟩
      · exact let ⟨v, v', m1, m2⟩ := H.par i p c m; ⟨v, v', m1, kind_mono m2⟩
      · exact let ⟨v, v', m1, m2⟩ := h (.inr ⟨_, _, rfl⟩) (.inl e); ⟨v, v', m1, kind_mono m2⟩
theorem mem_skip {e : BQ K × BA K} (hq : ¬ kemE q) (he : kemE e.1) : e ∈ (q, a) :: g ↔ e ∈ g :=
  ⟨fun m => (List.mem_cons.1 m).resolve_left fun z => hq (by rwa [z] at he), List.mem_cons_of_mem _⟩
/-- One entry in both histories. -/
theorem Hs.both (H : Hs g y) (h : Fair cd g q) (hc : ∀ c n, a = .ct c n → kemE q) : Hs ((q, a) :: g) ((q, a) :: y) :=
  H.gen (q' := q) (by rw [D.makers_cons]; split <;> simp) (fun _ => by split <;> first | assumption | rfl)
    (fun e z => by rw [List.mem_cons, List.mem_cons, H.mem e z]) hc fun _ _ => h
theorem Hs.low (H : Hs g y) (h : D.isH a = false) (hq : ¬ kemE q) : Hs g ((q, a) :: y) :=
  { H with len := by rw [mk_no h]; exact H.len, mkr := by unfold kindAt; rw [mk_no h]; exact H.mkr
           mem := fun e z => (H.mem e z).trans (mem_skip hq z).symm }
theorem Hs.up (H : Hs g y) (h : D.isH a = false) (hq : ¬ kemE q) : Hs ((q, a) :: g) y :=
  ⟨by rw [mk_no h]; exact H.len, by rw [mk_no h]; exact H.mkr, fun e z => (mem_skip hq z).trans (H.mem e z),
   fun z c n m => (List.mem_cons.1 m).elim (fun e => by cases e; cases h) (H.ct z c n), by unfold kindAt; rw [mk_no h]; exact H.par,
   fun _ _ _ _ _ => ⟨fun p m => kind_mono ((H.sv ..).1 p ((mem_skip hq (by exact trivial)).1 m)), fun p m => kind_mono ((H.sv ..).2 p ((mem_skip hq (by exact trivial)).1 m))⟩⟩
theorem Hs.pad (H : Hs g y) (cd : Codec) (hq : ¬ kemE q) (z n) : Hs ((.mention z, .h n) :: g) ((q, .h n) :: y) :=
  H.gen (cd := cd) (q' := q) rfl (fun c => absurd rfl c) (fun e z => (mem_skip (q := .mention _) id z).trans ((H.mem e z).trans (mem_skip hq z).symm))
    nofun fun _ _ => trivial
theorem mem_makers (h : (q, a) ∈ g) (ha : D.isH a = true) : q ∈ makers g := by
  induction g with
  | nil => cases h
  | cons e g ih =>
    rw [D.makers_cons]
    exact (List.mem_cons.1 h).elim (fun z => by subst z; simp [ha]) fun z => List.mem_append_left _ (ih z)
/-- give and dup stand for a pair call. -/
theorem Hs.ghost {x : XH K} (H : Hs g (baseX x)) {p p' i j cx lo hi} (h : Fair cd g (.pair p p' i j cx lo hi)) (n) {z : BQX K}
    (hz : (∃ v, z = .give v) ∨ ∃ m, z = .dup m) : Hs ((.pair p p' i j cx lo hi, .h n) :: g) (baseX ((z, .a (.h n)) :: x)) := by
  obtain ⟨c, e⟩ : ∃ c, baseX ((z, .a (.h n)) :: x) = (.pair 0 0 0 0 (.inl 0) c c, .h n) :: baseX x := by
    obtain ⟨r, m⟩ := h.2.2.2.2
    have m := mem_makers ((H.mem _ (by exact trivial)).1 m) rfl
    rcases hz with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [baseX] <;> split <;> first
      | exact ⟨_, rfl⟩
      | (rename_i f; exact absurd (List.findSome?_eq_none_iff.1 f _ m) nofun)
  rw [e]
  exact H.gen (q' := .pair 0 0 0 0 (.inl 0) c c) rfl (fun _ => (if_pos rfl).mpr rfl)
    (fun e z => (mem_skip (q := .pair ..) id z).trans ((H.mem e z).trans (mem_skip (q := .pair ..) id z).symm)) nofun fun _ _ => h

end E2E.AK
