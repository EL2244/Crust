import Gyre.Party.Many.Witness.Stage
import Gyre.Party.Many.Witness.Came
/-! # In a world with a plot, the given key is made and moves to the second record -/
noncomputable section
namespace Gyre.Party.Many.Witness
open Common Classical Polynomial
variable {w : Cast} {wide : Bool} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop}
  {assemble : Bytes → Bytes → Vec 5 Fq → Vec 6 (ZMod 16) → Option Bytes}
  {k : Circuit.KeyDraw} {old new : Sharing} {P Q : Fin 1280 → Fq[X]} {M b : Bytes} {σ : Sig}

theorem Cast.Seated.apart {c here a} (h : w.Seated c here a) (o : ℕ) : ∀ i ∈ here, ∀ j ∈ here, o + here.idxOf i = o + here.idxOf j ∨ a i = a j → i = j :=
  fun _ hi _ hj e => e.elim (fun e => (List.idxOf_inj hi).1 (Nat.add_left_cancel e)) (h.inj hi hj)
theorem Plain.dry {O x₀ x} (h : Plain False O x₀ x) : x.stored = none := by
  cases e : x.stored with
  | none => rfl
  | some a => exact h.elim (fun z => e ▸ z.2.2.2) fun z => (z.stored a e).1.elim
theorem Cast.Plot.carried (h : w.Plot wide H E Ends assemble k old new P Q M σ b) : ∃ l seeds procs disk,
    l.length ≤ 34 * w.here₁.length + 2 * w.here₂.length ∧ w.Opening wide H E Ends old new P l ∧ Reach w wide H E Ends l (w.st seeds procs disk) ∧
    Carried w wide H E Ends l (w.st seeds procs disk) k old new P Q ∧ procs.length = 2 * w.here₁.length ∧
    ∀ j ∈ w.here₂, seeds.idxOf? (w.a₂ j, (w.c₂ old).purpose w.O) = some (w.slot₂ j) := by
  obtain ⟨c, xs, n, hn, st, stored⟩ := h.makes
  obtain ⟨k₁, k₂, ends, k₃⟩ := h.key
  obtain ⟨slots, procs, -⟩ := h.room
  have second := h.second
  have inj : ∀ i ∈ w.here₁, ∀ j ∈ w.here₁, w.slot₁ i = w.slot₁ j ∨ w.a₁ i = w.a₁ j → i = j := by simpa only [zero_add, Cast.slot₁] using h.first.apart 0
  have p₁ := reach_links (wide := wide) (H := H) (E := E) (Ends := Ends) h.first (old := none) h.parents.1 nofun (seeds := []) nofun .start w.here₁
    h.first.nodup (fun _ => id) (by simp; omega)
  have slot (post) (i) (hi : i ∈ w.here₁) := (slot_eq h.first (seeds := []) (u := w.c₁.purpose w.O) nofun post hi).trans (congrArg some (zero_add _))
  have p₂ := reach_joins h.first (job := .keygen 0) (fun _ => rfl) st (fun i hi => List.append_nil (_ ++ _) ▸ slot [] i hi) (fun _ _ => ⟨rfl, rfl, rfl⟩)
    nofun p₁ w.here₁ (fun _ => id) (by simp; omega)
  obtain ⟨_, p₃, got, disk, rfl, -, hd, all⟩ := (Stage.first (xs := xs) (I := Plain True w.O (w.x₁ wide)) (st := True) fun i hi =>
      ⟨let ⟨_, a, e⟩ := Party.Witness.start_member st hi; e ▸ plain_join a, start_dry st hi⟩).drive (assemble := fun _ _ _ _ => none) (me := w.me)
    h.first.nodup inj (fun _ => rfl) (fun _ _ _ short z => z.clear.step long (fun _ _ τ => tame_keygen E τ) _ short) (fun _ _ _ => trivial) (fun _ => rfl) n p₂ c
  have held (i) (hi : i ∈ w.here₁) : got i = some (w.share wide old P i) := by
    obtain ⟨y, hy, e⟩ := Option.map_eq_some_iff.1 (stored i hi)
    obtain ⟨-, own⟩ := all i hi
    cases g : got i <;> rw [g] at own
    · rw [show _ = none from own] at hy; cases hy
    · rw [← own.2.2 y hy, e]
  replace hd (e) : e ∈ disk ↔ ∃ i ∈ w.here₁, e = entry w i (w.share wide old P i) := by
    rw [hd, or_iff_right List.not_mem_nil]
    exact exists_congr fun i => and_congr_right fun hi => by simp [held i hi, entry]
  have fresh : ∀ x ∈ [] ++ w.here₁.map (w.a₁ ·, w.c₁.purpose w.O), x.2 ≠ (w.c₂ old).purpose w.O := fun x hx => by
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx; exact h.apart.1
  have p₄ := reach_links second (old := some w.c₁) h.parents.2 (by rintro _ ⟨⟩; exact ⟨h.first.formed, h.first.valid⟩) fresh p₃ w.here₂ second.nodup
    (fun _ => id) (by simpa using slots)
  obtain ⟨c', xs', st', gifts, each⟩ := h.moves
  have p₅ := reach_joins h.first (job := .reshare old.name (w.c₂ old) 0) (fun _ => rfl) st' (slot _) (fun i hi => ⟨congrArg (Option.map _)
      (find_unique ((hd _).2 ⟨i, hi, rfl⟩) (by simp [entry]) fun e he x => by
        obtain ⟨j, hj, rfl⟩ := (hd e).1 he
        rw [(List.idxOf_inj hj).1 (of_decide_eq_true x)]), rfl, rfl⟩)
    (by rintro _ ⟨⟩; exact ⟨second.formed, second.fit⟩) p₄ w.here₁ (fun _ => id) (by simp; omega)
  obtain ⟨_, p₆, _, _, rfl, same, -, all'⟩ := (Stage.first (xs := xs') (I := Plain False w.O (w.x₂ wide old)) (st := False) fun i hi =>
      ⟨let ⟨_, a, e⟩ := Party.Witness.start_member st' hi; e ▸ plain_join a, start_dry st' hi⟩).drive (assemble := fun _ _ _ _ => none) (me := w.me)
    h.first.nodup inj (fun _ => rfl) (fun _ _ _ short z => z.clear.step (x₀ := w.x₂ wide old) (st := False) long (fun _ _ _ => trivial) _ short) (fun _ z e => by simp [z.dry] at e) False.elim 4 p₅ c'
  obtain rfl := same id
  choose! u sent hb using each
  have slot₂ (j) (hj : j ∈ w.here₂) : ([] ++ w.here₁.map (w.a₁ ·, w.c₁.purpose w.O) ++ w.here₂.map (w.a₂ ·, (w.c₂ old).purpose w.O)).idxOf?
      (w.a₂ j, (w.c₂ old).purpose w.O) = some (w.slot₂ j) := by simpa [Cast.slot₂] using slot_eq second fresh [] hj
  obtain ⟨more, p₇, news⟩ := play_receives h.first second ends h.apart.2.2 slot₂ (fun e he => by
    obtain ⟨i, hi, rfl⟩ := (hd e).1 he
    exact ⟨List.idxOf_lt_length_of_mem hi, rfl, rfl, h.first.fit⟩) hb p₆ w.here₂ second.nodup fun _ => id
  obtain ⟨j₀, hj₀⟩ := List.exists_mem_of_ne_nil _ second.some
  have logs {y : Job × Bytes × Bytes × ℕ} (hy : y ∈ (([] ++ w.here₁.map (seat w.c₁ w.a₁ w.slot₁ (.keygen 0) (w.run H E Ends n c xs).2.2) ++
      w.here₁.map (seat w.c₁ w.a₁ w.slot₁ (.reshare old.name (w.c₂ old) 0) (w.run H E Ends 4 c' xs').2.2)).flatMap
      fun x : Proc w.p Member => (logOf x.member).map (x.job, ·))) : y.2.2.2 = 0 ∧ (∀ n, y.1 = .keygen n → y.2.1 = w.sid) := by
    obtain ⟨x, hx, h₁⟩ := List.mem_flatMap.1 hy
    obtain ⟨_, h₂, rfl⟩ := List.mem_map.1 h₁
    obtain ⟨v, hv, rfl⟩ := mem_logOf.1 h₂
    have key {st x₀} (z : Plain st w.O x₀ x.member) : v.2 = 0 ∧ Listed st w.O x₀ x.member := by
      rcases hv with hv | hv
      · obtain ⟨r, ph, -, rfl⟩ := mem_gifted.1 hv
        exact ⟨rfl, z.resolve_left fun ⟨_, ⟨_, c⟩, _⟩ => by cases ph.symm.trans c⟩
      · exact z.elim (fun z => absurd (z.2.2.1 ▸ hv : v ∈ []) List.not_mem_nil) fun z => ⟨z.zero v hv, z⟩
    rcases List.mem_append.1 hx with hx | hx <;> obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    · refine ⟨(key (all i hi).1.clear).1, fun _ _ => ?_⟩
      obtain ⟨m, short, e⟩ := (key (all i hi).1.clear).2.batch; exact h.one m _ short e
    · exact ⟨(key (all' i hi).1.clear).1, nofun⟩
  refine ⟨_, _, _, _, ?_, ⟨c, xs, n, c', xs', u, st, stored, st', fun j hj => ⟨sent j hj, (hb j hj).2.2.1⟩, ?_⟩, p₇,
    ⟨⟨k₁, k₂, (hb j₀ hj₀).2.2.1 ▸ rfl, (hb j₀ hj₀).2.2.1 ▸ rfl, h.apart.2.2⟩,
    k₃, h.first, second, h.outside, fun i hi => List.mem_append_left _ ((hd _).2 ⟨i, hi, rfl⟩),
    fun j hj => ?_, fun e he => (List.mem_append.1 he).imp (hd e).1 fun he => ?_, ⟨c', xs', st', gifts, fun i hi => List.mem_append_right _
      (List.mem_map.2 ⟨i, hi, by rw [seat, proc, ← (all' i hi).1.dry]⟩), fun j hj => ⟨_, sent j hj, List.mem_append_right _ (List.mem_map_of_mem hj)⟩⟩,
    ⟨rfl, rfl, rfl⟩, (List.nodup_dedup _).length_le_of_subset (l₂ := [w.sid]) fun y hy => ?_, List.sum_eq_zero fun y hy => ?_⟩, by simp; omega, slot₂⟩
  · have := Nat.mul_le_mul_right w.here₁.length hn
    have l₁ := length_sends (w := w) (H := H) (E := E) (Ends := Ends) (assemble := fun _ _ _ _ => none) (me := w.me) (here := w.here₁) (base := 0) n c xs
    have l₂ := length_sends (w := w) (H := H) (E := E) (Ends := Ends) (assemble := fun _ _ _ _ => none) (me := w.me) (here := w.here₁)
      (base := w.here₁.length) 4 c' xs'
    simp only [List.nil_append, List.length_append, List.length_map, List.length_nil]; omega
  · simp only [List.nil_append, List.length_map, List.length_nil]
  · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hj
    exact ⟨_, List.mem_append_right _ (List.getElem_mem _), List.Forall₂.get news hm (news.length_eq ▸ hm)⟩
  · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem he
    exact ⟨_, List.getElem_mem _, List.Forall₂.get news (news.length_eq ▸ hm) hm⟩
  · obtain ⟨x, hx, e⟩ := List.mem_filterMap.1 (List.mem_dedup.1 hy)
    split at e <;> cases e
    exact List.mem_singleton.2 ((logs (List.mem_dedup.1 hx)).2 _ ‹_›)
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact (logs (List.mem_dedup.1 hx)).1
theorem receive_form {O dec me x j link held u y} (e : receive O dec me x j link held u = .ok y) : y.1.wide = x.wide ∧ y.1.link = link := by
  unfold receive at e
  simp only [bind, Except.bind] at e
  repeat' split at e
  all_goals cases e
  exact ⟨rfl, rfl⟩
/-- Under its link seed, each honest member of the second record holds the share that it took. -/
theorem Carried.taken {l s} (h : Carried w wide H E Ends l s k old new P Q) (r : Reach w wide H E Ends l s) {j} (hj : j ∈ w.here₂) :
    ∃ e, s.disk.find? (·.slot = w.slot₂ j) = some e ∧ New w old new Q j e ∧ e.held = w.taken wide old new Q j := by
  obtain ⟨e₀, m₀, n₀⟩ := h.newcomers j hj
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (xs := s.disk) (p := fun x => decide (x.slot = w.slot₂ j))).2 ⟨e₀, m₀, by simp [n₀.2.1]⟩)
  have at' : e.slot = w.slot₂ j := by simpa using List.find?_some he
  obtain ⟨i, hi, nw⟩ := (h.only e (List.mem_of_find?_eq_some he)).resolve_left fun ⟨i, hi, x⟩ => by
    have := List.idxOf_lt_length_of_mem hi
    rw [x] at at'
    simp only [entry, Cast.slot₁, Cast.slot₂] at at'
    omega
  obtain rfl : i = j := (List.idxOf_inj hi).1 (Nat.add_left_cancel (nw.2.1.symm.trans at'))
  obtain ⟨v, c, o, n, held, u, τ, got⟩ := (r.came e (List.mem_of_find?_eq_some he)).resolve_left fun x =>
    h.key.2.2.2.2 (nw.2.2.1 ▸ x.symm.trans nw.2.2.2.2.2.2.2.1)
  obtain ⟨f₁, f₂⟩ := receive_form got
  refine ⟨e, he, nw, ?_⟩
  obtain ⟨-, a, a₁, a₂, a₃, a₄, -⟩ := nw
  rw [Cast.taken, Cast.link₂, ← a, ← a₁, ← a₂, ← a₄, ← a₃, ← show e.held.wide = wide from f₁, ← show e.held.link = w.link e.slot from f₂]
end Gyre.Party.Many.Witness
