import Twins.SimulatorGame
/-! The game yields the marks: off the hidden-leaf event and the other events they have the shape that extraction needs. -/
open Classical
namespace LazyTwins.Sys
variable {T : Ty} {S : Sys T} {Sl : Type} {N : ℕ} {ω : Fin N → Sl} {B B' : T.C → Option T.V} {G : SG T Sl N}
  {s : St T N} {D0 F E : L T}
theorem adv_adv (h : ∀ c v, B c = some v → B' c = some v) :
    S.adv ω B' (S.adv ω B G s).1 (S.adv ω B G s).2 = S.adv ω B' G s := by
  induction G generalizing s with
  | stop => rfl
  | call c k ih => cases e : B c <;> simp only [adv, e]; simp only [h _ _ e, ih]
  | ask r k ih => exact ih
  | hide f k ih =>
    by_cases n : s.pb.n < N
    · cases e : B (f (ω ⟨_, n⟩)) <;> simp only [adv, n, dite_true, e]; simp only [h _ _ e, ih]
    · simp only [adv, n, dite_false]
  | shw i k ih => by_cases n : s.pb.lo ≤ i ∧ i < s.pb.n <;> simp only [adv, n, and_self, ite_true, ite_false, ih]
theorem put_suf {C V} (D : Log C V) (c v) : D <:+ put D c v := by
  unfold put; split_ifs; exacts [List.suffix_cons _ _, List.suffix_rfl]
theorem put_none {C V} {D : Log C V} {c v x} : get (put D c v) x = none ↔ get D x = none ∧ c ≠ x := by
  unfold put; split_ifs with h
  · by_cases e : c = x <;> simp [get, e]
  · exact ⟨fun a => ⟨a, fun e => h (e ▸ a)⟩, And.left⟩
/-- what every state satisfies -/
structure Inv (S : Sys T) (X : L T) (s : St T N) : Prop where
  lo : s.pb.lo ≤ s.pb.n
  idx : ∀ e ∈ s.hs, e.1 < s.pb.n ∧ ∃ d i, S.cls e.2 = .node d i
  sub : s.pb.Hs ⊆ X
  seen : ∀ p ∈ s.pb.Hs, get s.D p.1 ≠ none ∧ (¬ s.bad → ∀ i, (i, p.1) ∉ s.hs)
/-- how states move -/
structure Le (s s' : St T N) : Prop where
  rq : s.pb.rq ⊆ s'.pb.rq
  lo : s.pb.lo ≤ s'.pb.lo
  bad : s.bad → s'.bad
  log : ∀ c, get s'.D c = none → get s.D c = none
  keep : ∀ e ∈ s.hs, e.1 < s.pb.lo → e ∈ s'.hs
  new : ¬ s'.bad → ∀ e ∈ s'.hs, e ∈ s.hs ∨ get s.D e.2 = none
theorem Le.trans {a b c : St T N} (x : Le a b) (y : Le b c) : Le a c :=
  ⟨fun _ h => y.rq (x.rq h), x.lo.trans y.lo, y.bad ∘ x.bad, fun c h => x.log c (y.log c h),
    fun e m h => y.keep e (x.keep e m h) (h.trans_le x.lo),
    fun n e m => (y.new n e m).elim (x.new (n ∘ y.bad) e) fun h => .inr (x.log _ h)⟩
theorem Le.rfl : Le s s := ⟨fun _ => id, le_rfl, id, fun _ => id, fun _ m _ => m, fun _ _ => .inl⟩
theorem Le.pre {A C : Prop} {t : St T N} (s') (h : A ∧ Le s' t ∧ C) (a : Le s s') : A ∧ Le s t ∧ C :=
  ⟨h.1, a.trans h.2.1, h.2.2⟩
theorem Inv.call {X} (i : S.Inv X s) {c v} (m : (c, v) ∈ X) : S.Inv X (S.scall s c v) ∧ Le s (S.scall s c v) := by
  have := i.lo
  refine ⟨⟨by simp only [scall, pcall]; split_ifs <;> omega, i.idx, List.cons_subset.2 ⟨m, i.sub⟩, fun p x => ?_⟩,
    fun _ => id, by simp only [scall, pcall]; split_ifs <;> omega, .inl, fun _ h => (put_none.1 h).1,
    fun _ m _ => m, fun _ _ => .inl⟩
  rcases List.mem_cons.1 x with rfl | x
  · exact ⟨fun h => (put_none.1 h).2 rfl, fun n j y => n (.inr ⟨j, y⟩)⟩
  · exact ⟨fun h => (i.seen p x).1 (put_none.1 h).1, fun n => (i.seen p x).2 (n ∘ .inl)⟩
variable [Fintype Sl] {η : ℝ} {l : List T.C} {q : ℕ}
theorem adv_inv {X} (hB : ∀ c v, B c = some v → (c, v) ∈ X) (w : S.Salted η G l q) (i : S.Inv X s) :
    S.Inv X (S.adv ω B G s).2 ∧ Le s (S.adv ω B G s).2 ∧ ∃ l q, S.Salted η (S.adv ω B G s).1 l q := by
  induction G generalizing s l q with
  | stop => exact ⟨i, .rfl, l, q, w⟩
  | call c k ih =>
    cases e : B c <;> simp only [adv, e]
    · exact ⟨i, .rfl, l, q, w⟩
    obtain ⟨a, b⟩ := i.call (hB _ _ e)
    unfold Salted at w; split_ifs at w
    exacts [(ih _ (w _) a).imp_right (.imp_left b.trans), (ih _ (w.2 _) a).imp_right (.imp_left b.trans)]
  | ask r k ih =>
    exact Le.pre (sask s r) (ih w ⟨i.lo, i.idx, i.sub, i.seen⟩)
      ⟨List.subset_cons_self _ _, le_rfl, id, fun _ => id, fun _ m _ => m, fun _ _ => .inl⟩
  | hide f k ih =>
    by_cases n : s.pb.n < N
    swap
    · simp only [adv, n, dite_false]; exact ⟨i, .rfl, l, q, trivial⟩
    cases e : B (f (ω ⟨_, n⟩)) <;> simp only [adv, n, dite_true, e]
    · exact ⟨i, .rfl, l, q, w⟩
    rename_i v
    refine Le.pre (shide s ⟨_, n⟩ (f (ω ⟨_, n⟩)) v) (ih _ (w.2.2.2 _) ⟨i.lo.trans (Nat.le_succ _), fun e x => ?_, i.sub, fun p x =>
      ⟨fun h => (i.seen p x).1 (put_none.1 h).1, fun b j y => ?_⟩⟩) ⟨fun _ => id, le_rfl,
      .inl, fun _ h => (put_none.1 h).1, fun _ m _ => List.mem_cons_of_mem _ m, fun b e x => ?_⟩
    · rcases List.mem_cons.1 x with rfl | x
      exacts [⟨Nat.lt_succ_self _, w.1 _⟩, ⟨(i.idx e x).1.trans (Nat.lt_succ_self _), (i.idx e x).2⟩]
    · rcases List.mem_cons.1 y with y | y
      exacts [b (.inr ((Prod.mk.inj y).2 ▸ (i.seen p x).1)), (i.seen p x).2 (b ∘ .inl) j y]
    · rcases List.mem_cons.1 x with rfl | x
      exacts [.inr (by_contra fun h => b (.inr h)), .inl x]
  | shw j k ih =>
    by_cases n : s.pb.lo ≤ j ∧ j < s.pb.n <;> simp only [adv, n, and_self, ite_true, ite_false]
    swap
    · exact ⟨i, .rfl, l, q, trivial⟩
    refine Le.pre (sshw s j) (ih _ (w _) ⟨i.lo, fun e x => i.idx e (List.mem_of_mem_filter x), i.sub, fun p x =>
      ⟨(i.seen p x).1, fun b j y => (i.seen p x).2 b j (List.mem_of_mem_filter y)⟩⟩)
      ⟨fun _ => id, le_rfl, id, fun _ => id, fun e m h => List.mem_filter.2 ⟨m, ?_⟩,
        fun _ _ x => .inl (List.mem_of_mem_filter x)⟩
    simp only [ne_eq, decide_eq_true_eq]; rintro rfl; omega
omit [Fintype Sl] in
theorem ends_put {α c} {k : T.V → P T α} {D r ev} (x : Ends (.call c k) D r E) (h : Free ev E) (a : D <:+ F)
    (b : F <:+ E) : (D = F ∧ get F c = none ∧ ∀ z v, (z, v) :: F <:+ E → z = c) ∨
      ∃ v, get F c = some v ∧ put D c v <:+ F ∧ Ends (k v) (put D c v) r E := by
  cases x with
  | old g x => exact .inr ⟨_, (h.suffix b).get_mono a _ _ g, by simpa [put, g] using a, by simpa [put, g] using x⟩
  | @new _ _ v _ _ _ g x =>
    rcases List.suffix_or_suffix_of_suffix b x.suffix with y | y
    · rcases List.suffix_cons_iff.1 y with rfl | y
      · exact .inr ⟨v, by simp [get], by simp [put, g], by simpa [put, g] using x⟩
      · cases a.eq_of_length_le y.length_le
        refine .inl ⟨rfl, g, fun z w u => ?_⟩
        cases (List.suffix_of_suffix_length_le u x.suffix (by simp)).eq_of_length (by simp); rfl
    · exact .inr ⟨v, (h.suffix b).get (y.subset List.mem_cons_self), by simpa [put, g] using y, by simpa [put, g] using x⟩
omit [Fintype Sl] in
/-- the replay on a moment F of a run stops at F, before the next new call -/
theorem adv_run {r ev} (x : Ends (S.play ω G s) s.D r E) (h : Free ev E) (a : s.D <:+ F) (b : F <:+ E) :
    (S.adv ω (get F) G s).2.D = F ∧ ∀ z v, (z, v) :: F <:+ E →
      (∃ k, (S.adv ω (get F) G s).1 = .call z k) ∨ ∃ f k y, (S.adv ω (get F) G s).1 = .hide f k ∧ z = f y := by
  have fin : ∀ {s : St T N} {P : T.C → Prop}, Ends (.ret s : Sys.P T _) s.D r E → s.D <:+ F →
      s.D = F ∧ ∀ z v, (z, v) :: F <:+ E → P z := fun x a => by
    cases x
    exact ⟨a.eq_of_length_le b.length_le, fun z v u => by have := (u.trans a).length_le; simp at this⟩
  induction G generalizing s with
  | stop => exact fin x a
  | call c k ih =>
    rcases ends_put x h a b with ⟨e, g, u⟩ | ⟨v, g, y, x⟩ <;> simp only [adv, g]
    · exact ⟨e, fun z v w => .inl ⟨k, by rw [u z v w]⟩⟩
    · exact ih v x y
  | ask r k ih => exact ih (s := sask s r) x a
  | hide f k ih =>
    by_cases n : s.pb.n < N <;> simp only [play, adv, n, dite_true, dite_false] at x ⊢
    · rcases ends_put x h a b with ⟨e, g, u⟩ | ⟨v, g, y, x⟩ <;> simp only [g]
      · exact ⟨e, fun z v w => .inr ⟨f, k, _, rfl, u z v w⟩⟩
      · exact ih v x y
    · exact fin x a
  | shw j k ih =>
    by_cases n : s.pb.lo ≤ j ∧ j < s.pb.n <;> simp only [play, adv, n, and_self, ite_true, ite_false] at x ⊢
    exacts [ih _ (s := sshw s j) x a, fin x a]
omit [Fintype Sl] in
theorem inv0 {X} (h : D0 ⊆ X) : S.Inv X (st0 D0 : St T N) :=
  ⟨le_rfl, by simp [st0], h, fun p x => ⟨fun e => get_none e p.2 x, by simp [st0]⟩⟩
theorem now_le {ev F'} (w : S.Salted η G l q) (h : Free ev F') (a : D0 <:+ F') (b : F <:+ F') :
    S.Inv F' (S.now ω G D0 F) ∧ Le (st0 D0) (S.now ω G D0 F) ∧ Le (S.now ω G D0 F) (S.now ω G D0 F') := by
  obtain ⟨x, y, l, q, z⟩ := adv_inv (ω := ω) (B := get F) (fun c v e => b.subset (get_mem e)) w (inv0 a.subset)
  refine ⟨x, y, ?_⟩
  have := (adv_inv (ω := ω) (B := get F') (fun c v e => get_mem e) z x).2.1
  rwa [adv_adv (h.get_mono b)] at this
theorem now_rq {ev F'} (w : S.Salted η G l q) (h : Free ev F') (b : F <:+ F') :
    (S.now ω G D0 F).pb.rq ⊆ (S.now ω G D0 F').pb.rq := by
  obtain ⟨x, -, l, q, z⟩ := adv_inv (ω := ω) (B := get F) (X := D0 ++ F') (fun c v e =>
    List.mem_append_right _ (b.subset (get_mem e))) w (inv0 (List.subset_append_left _ _))
  have := (adv_inv (ω := ω) (B := get F') (fun c v e => List.mem_append_right _ (get_mem e)) z x).2.1
  rw [adv_adv (h.get_mono b)] at this
  exact this.rq
/-- Off the events, the hidden-leaf event among them, the marks have the shape, and all open calls are public. -/
theorem shape {r brn} (w : S.Salted η G l q) (x : Ends (S.play ω G (st0 D0)) D0 r E) (h : Free S.Clash E)
    (nb : ¬ (S.now ω G D0 E).bad) (a : D0 <:+ F) (b : F <:+ E) : S.Shape (S.marks ω G D0 brn) D0 F ∧
      (S.now ω G D0 F).pb.Hs ⊆ (S.marks ω G D0 brn).pub F := by
  have hF := h.suffix b
  have nF : ¬ (S.now ω G D0 F).bad := nb ∘ (now_le w h x.suffix b).2.2.bad
  have su : ∀ F', F' <:+ F → ∀ p ∈ D0, ¬ ∃ i, (i, p.1) ∈ (S.now ω G D0 F').hs := fun F' y p m ⟨i, z⟩ => by
    obtain ⟨-, u, v⟩ := now_le (ω := ω) w hF a y
    rcases u.new (nF ∘ v.bad) _ z with u | u
    exacts [(by cases u), get_none u p.2 m]
  refine ⟨⟨su F List.suffix_rfl, fun F' y c ⟨i, z⟩ => ((now_le w hF a y).1.idx _ z).2, fun F' y p m ⟨i, z⟩ => ?_,
    fun z m d n c o p m' ⟨i, u⟩ => ?_, fun z m d n c o => ?_⟩, fun p m => ?_⟩
  · rcases List.suffix_or_suffix_of_suffix y a with v | v
    · exact (su F List.suffix_rfl p (v.subset m) ⟨i, z⟩).elim
    · refine ((now_le w hF a y).2.2.new nF _ z).elim (fun u => ⟨i, u⟩) fun u => ?_
      rw [now, (adv_run x h v (y.trans b)).1] at u
      exact (get_none u p.2 m).elim
  · have y := older_suffix F z.1
    have y' := older_cons (hF.get (c := z.1) (v := z.2) m)
    rcases List.suffix_or_suffix_of_suffix y a with v | v
    · exact (su _ y p (v.subset m') ⟨i, u⟩).elim
    obtain ⟨j, -, l, q, sa⟩ := adv_inv (ω := ω) (B := get (older F z.1)) (fun c v e => y.subset (get_mem e)) w
      (inv0 a.subset)
    have e := adv_adv (S := S) (ω := ω) (G := G) (s := st0 D0) (hF.get_mono y)
    rcases (adv_run x h v (y.trans b)).2 _ _ (y'.trans b) with ⟨k, g⟩ | ⟨f, k, t, g, g'⟩ <;> rw [g] at sa e
    · simp only [adv, hF.get (c := z.1) (v := z.2) m] at e
      obtain ⟨l, q, sa⟩ : ∃ l q, S.Salted η (k z.2) l q := by
        unfold Salted at sa; split_ifs at sa; exacts [⟨_, _, sa _⟩, ⟨_, _, sa.2 _⟩]
      have := (adv_inv (ω := ω) (B := get F) (fun c v e => get_mem e) sa (j.call (c := z.1) (v := z.2) m).1).2.1
      rw [e] at this
      refine ⟨i, this.keep _ u ?_⟩
      simp only [scall, pcall]
      rw [if_pos ⟨⟨d, n, c⟩, o⟩]
      exact (j.idx _ u).1
    · obtain ⟨_, _, u⟩ := sa.1 t
      rw [← g', c] at u; cases u
  · obtain ⟨j, -⟩ := now_le (ω := ω) w hF a (older_suffix F z.1)
    have le : older F z.1 <:+ F.tail := (suffix_tail (older_suffix F z.1)).resolve_left fun e => by
      have := (older_cons (hF.get (c := z.1) (v := z.2) m)).length_le
      rw [e] at this; simp at this
    obtain ⟨d', t, p, y, c1, c2, x', c3, c7⟩ := o
    rw [cls_parse c2] at c; cases c
    have := ((c1.unit j.sub).cons (m := y) (v := z.2) ⟨z.1, m, by rwa [List.length_map]⟩).chn hF
    rw [List.length_cons, List.length_map] at this
    have u : (((y, (), z.2) :: t.map fun r => (r.1, (), r.2.2)).map (·.1)).getLast? = some x' := by
      simpa [Function.comp_def] using c3
    rw [List.getLast?_map, Option.map_eq_some_iff] at u
    obtain ⟨ρ, u, rfl⟩ := u
    exact ⟨_, this, ρ, u, now_rq w (hF.suffix (List.tail_suffix F)) le c7⟩
  · obtain ⟨j, -⟩ := now_le (ω := ω) w hF a List.suffix_rfl
    exact List.mem_filter.2 ⟨j.sub m, by simpa [marks] using (j.seen p m).2 nF⟩
end LazyTwins.Sys
