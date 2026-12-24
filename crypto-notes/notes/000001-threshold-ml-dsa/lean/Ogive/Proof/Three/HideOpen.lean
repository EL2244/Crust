import Ogive.Proof.Three.HideFrame
/-! # Three signers on the box of terms: Open -/
noncomputable section
namespace Ogive.Three.Proof.Hide
open Classical Finset Function Common Common.Hop Three.Front Terms
namespace OpenStep
variable {Γ : Setting} {G : Tb Γ} {β β' : Books Γ} {e e' : Extra Γ} {s : St Γ} {a : Rho × Mat}
  {i : Γ.Party} {pid ct : Hash} {b K : ℕ} {P : Pool Γ} {cm : Fin 3 → Hash} {sum : Fin 64 → Γ.ρ.Wrap}

theorem run_notes {n : ℕ} (d : Fin n → Hash) (c : Core G β e s) :
    Run G (each n fun l => put' (.note (.inl (d l)))) s fun _ s' => Core G β e s' ∧ Still s s' ∧ ∀ l, Sum.inl (d l) ∈ s'.noted := by
  induction n generalizing s with
  | zero => exact run_pure fun _ _ => ⟨c, .refl, fun l => l.elim0⟩
  | succ n ih =>
    exact run_bind (run_note c) fun _ _ _ _ ⟨m, c', k⟩ => run_bind (ih (fun l => d l.succ) c') fun _ _ _ _ ⟨c'', k', m'⟩ =>
      run_pure fun _ _ => ⟨c'', k.trans k', fun l => Fin.cases (k'.later.noted _ m) m' l⟩
/-- Equal digests of contents have equal inputs. -/
theorem same_content (bs : Base G s) (n : ¬ s.hit) (w : WiredBlocks G β e s) (bl : Blocks β e) (h : Has G s (atH (.content pid P.S b K cm sum)) ct)
    (y : Γ.Party × Hash × ℕ) (o : Opened Γ) (m : β.opens y = some o) (c : o.ct = ct) : y.2 = (pid, b) ∧ o = ⟨K, cm, sum, ct⟩ := by
  obtain ⟨i', pid', b'⟩ := y
  obtain ⟨P', hP, -⟩ := bl.opens _ _ _ _ m
  have := Has.apart bs n (w.opens _ _ _ _ _ m hP).1 h (d := .inl ct) (congrArg (some ∘ Sum.inl) c) rfl
  simp only [Cell.ora.injEq, Sum.inr.injEq, Sum.inl.injEq, Point.content.injEq] at this
  obtain ⟨rfl, -, rfl, rfl, rfl, rfl⟩ := this
  exact ⟨rfl, by cases o; cases c; rfl⟩
/-- The look gated and the own gates. -/
theorem run_gated (g : Guard G β e s) (m : More β e β' e) (hu : i ≠ Γ.u) (o : Opened Γ) (ho : β'.opens (i, pid, b) = some o) (hK : o.K = K) (hc : o.ct = ct)
    (hP : β'.seat i pid = some P) : Run G (tr (.gated i P pid b K ct)) s fun _ s' => Guard G β' e s' ∧ Mild s s' := by
  have two (l : Fin 3) (n : l ≠ P.p) : l = P.p + 1 ∨ l = P.p + 2 := (by decide : ∀ p q : Fin 3, q ≠ p → q = p + 1 ∨ q = p + 2) _ l n
  refine run_bind (run_light g (by simp [good_tok, good_sd hu, good_gate, Hd.Light, Hid]) (by simp [Ordered, Hd.needs])) fun _ s₁ _ _ ⟨g₁, k₁, x⟩ => ?_
  have g₁' := g₁.more m
  refine run_bind (run_look g₁'.core (fun h r => (x.made h).2 (.inr ?_)) ⟨o, P, ho, hP, hK, hc, rfl, rfl⟩) fun _ s₂ _ _ ⟨_, c₂, k₂⟩ => ?_
  · simp only [Gated.reads, List.mem_cons, List.not_mem_nil, or_false] at r
    rcases r with rfl | rfl | rfl <;> simp
  refine run_bind (run_each (I := fun s' => Core G β' e s' ∧ Still s₁ s') (P := fun _ _ => True) (fun l s' ⟨c, k⟩ => ?_) ⟨c₂, k₂⟩) fun _ s₃ _ _ ⟨_, c₃, k₃⟩ =>
    run_pure fun _ _ => ⟨g₁'.still c₃ k₃, k₁.trans k₃.mild⟩
  refine run_ite (fun _ => run_pure fun _ _ => ⟨trivial, c, k⟩) fun n => (run_fetch (h := .gate i (P.S l) ct) c ?_ (.inr ⟨pid, b, o, ho, hc⟩)).mono
    fun _ _ _ _ ⟨_, c', k'⟩ => ⟨trivial, c', k.trans k'⟩
  rw [k.made, x.made]
  rcases two l n with rfl | rfl <;> simp
/-- The records after the note of the Open. -/
theorem wired_note (t : TidyBlocks β e) (pre : Pre β e (.open i pid b K cm sum)) (hP : β.seat i pid = some P) (w : WiredBlocks G β e s)
    (h : Has G s (atH (.content pid P.S b K cm sum)) ct) (nt : ∀ l, Sum.inl (cm l) ∈ s.noted) : WiredBlocks G (noteOpen β i pid b ⟨K, cm, sum, ct⟩) e s where
  sent := w.sent
  opens i' pid' b' o P' m m' := by
    rcases update_some m with ⟨c, rfl⟩ | ⟨-, m⟩
    · cases c; exact ⟨(seat_eq hP m').1 ▸ h, nt⟩
    · exact w.opens _ _ _ _ _ m m'
  unlocked := w.unlocked
  reads := w.reads
  read := w.read
  plan pid' b' K' x P' cm' sum' m m' c := by
    rcases complete_note pre t hP m' c with c | ⟨c, -⟩
    · exact w.plan _ _ _ _ _ _ _ m m' c
    · cases c
      obtain ⟨⟨y, hy⟩, no, -⟩ := pre
      rw [plan_none t hy no] at m; cases m
theorem mem_honest {S : Seats Γ} {l : Fin 3} : l ∈ honest S ↔ S l ≠ Γ.u := by simp [honest]
/-- A preimage that was called is the one that the books find. -/
theorem strings_found (bs : Base G s) (n : ¬ s.hit) (rs : ∀ y ∈ β.asked, Has G s (atH (.commit y.pid y.a y.K y.i y.sd)) y.x)
    (rd : ∀ pid a K i sd, atH (.commit pid a K i sd) ∈ s.asked → (⟨pid, a, K, i, sd, G.pub (atH (.commit pid a K i sd))⟩ : Read Γ) ∈ β.asked) {S : Seats Γ} {l : Fin 3} (hl : S l = Γ.u) (sd x)
    (h : Has G s (atH (.commit pid b K Γ.u sd)) x) (c : x.1 = cm l) : β.strings S pid b K cm l = (padsOf K x.2).getD 0 := by
  have mem := rd _ _ _ _ _ h.1
  obtain ⟨y, hy⟩ : ∃ y, β.found S pid b K cm l = some y := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨_, mem, by
    simp only [decide_eq_true_eq, true_and]; exact ⟨hl.symm, h.2 ▸ c⟩⟩)
  have p := List.find?_some hy
  have q := rs y (List.mem_of_find?_eq_some hy)
  simp only [decide_eq_true_eq] at p
  obtain ⟨pid', b', K', i', sd', x'⟩ := y
  obtain ⟨rfl, rfl, rfl, rfl, p⟩ := p
  have := Has.apart bs n q h (d := .inl (cm l)) (congrArg (some ∘ Sum.inl) p) (congrArg (some ∘ Sum.inl) c)
  simp only [Cell.ora.injEq, Sum.inr.injEq, Sum.inl.injEq, Point.commit.injEq, true_and] at this
  obtain ⟨-, rfl⟩ := this
  obtain rfl : x' = x := by rw [← h.2, ← hl]; exact q.2.symm
  simp only [Books.strings, if_pos hl, hy, Option.map_some, Option.bind_some]
/-- The completion of a content. -/
theorem run_reveal (v : Inv G β e s a) {P₀ : Pool Γ} (h₀ : β.pools pid = some P₀) (eS : P.S = P₀.S) (st : Seated .three P.S) (none' : e.plan (pid, b) = none)
    (c : β.Complete P.S pid b K cm sum) (snt : ∀ j o, β.opens (j, pid, b) = some o → ∃ x, β.sent (j, pid, b) = some (o.K, x)) :
    ∀ w, (below K fun t => Γ.ρ.opened (sum t - Form.three.add fun l => β.strings P.S pid b K cm l t)) = w → e'.plan = update e.plan (pid, b) (some (K, w)) →
      e'.digs = e.digs → e'.lbs = e.lbs → Run G (tr (.reveal pid P.S b K)) s fun _ s' => Inv G β e' s' a := by
  intro w hw hp hd hb
  have m : More β e β e' := ⟨.rfl, .rfl, .rfl, .rfl, fun _ => id, hp ▸ Ext.update none' _, hb ▸ .rfl⟩
  have here : e'.plan (pid, b) = some (K, w) := by rw [hp, update_self]
  refine run_bind (run_light v.guard (fun h r => ?_) ?_) fun _ s₁ _ _ ⟨g₁, k₁, x⟩ => ?_
  · simp only [List.mem_flatMap, mem_honest, List.mem_cons, List.not_mem_nil, or_false] at r
    obtain ⟨l, hl, rfl | rfl⟩ := r
    exacts [⟨good_tok .., trivial, trivial⟩, ⟨good_sd hl, trivial, trivial⟩]
  · generalize honest P.S = L
    generalize s.made = M
    induction L generalizing M with
    | nil => trivial
    | cons l L ih => exact ⟨nofun, by simp [Hd.needs], ih _⟩
  have v₁ := v.mild g₁ k₁
  have old (h : Hd Γ) (r : h ∈ (honest P.S).map fun l => Hd.cmt pid b K (P.S l)) : h ∈ s₁.made := by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 r
    obtain ⟨o, ho, rfl, -⟩ := c l (mem_honest.1 hl)
    obtain ⟨y, hy⟩ := snt _ o ho
    exact (v₁.blocks.sent _ _ _ _ _ hy).1
  refine (run_opens g₁.core (fun h r => .inl (old h r)) (ordered_of fun h r => ?_) (lean_named g₁.lean fun h r => ?_) m.open m.seen fun h r => ?_).mono
    fun _ s₂ bs n ⟨c₂, u⟩ => ?_
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 r
    exact List.forall_mem_singleton.2 ((x.made _).2 (.inr (List.mem_flatMap.2 ⟨l, hl, by simp⟩)))
  · obtain ⟨l, -, rfl⟩ := List.mem_map.1 r; trivial
  · obtain ⟨l, -, rfl⟩ := List.mem_map.1 r
    exact ⟨trivial, List.forall_mem_singleton.2 ⟨w, here⟩⟩
  have made (h : Hd Γ) (r : h ∈ s₂.made) : h ∈ s₁.made := ((u.made h).1 r).elim id (old h)
  have back {z y} (h : Has G s₂ z y) : Has G s₁ z y := ⟨u.asked ▸ h.1, h.2⟩
  have wb := v₁.blocks
  refine ⟨c₂.guard fun h r => ?_, fun h r => m.filed (v₁.filed h (made h r)), ⟨fun j p a' K' y r => ⟨u.later.made _ (wb.sent j p a' K' y r).1, (wb.sent j p a' K' y r).2⟩,
    fun j p a' o P' r r' => ⟨(wb.opens j p a' o P' r r').1.later u.later, fun l => u.later.noted _ ((wb.opens j p a' o P' r r').2 l)⟩, fun p a' K' j r r' => ?_,
    fun y r => (wb.reads y r).later u.later, fun p a' K' j sd r => wb.read p a' K' j sd (u.asked ▸ r), fun p a' K' y P' cm' sum' r r' c' => ?_⟩,
    (v₁.lists.later u.later).congr (h₆ := hd) (h₇ := hb)⟩
  · obtain ⟨r, out⟩ := (u.shut h).1 r
    have hid := (g₁.shut h r).2
    cases h <;> try exact hid
    swap
    · simp only [Hid, Sent, hb]; exact hid
    rename_i p a' K' j
    rintro ⟨y, hy⟩
    rw [hp] at hy
    rcases update_some hy with ⟨q, q'⟩ | ⟨-, hy⟩
    · cases q; cases q'
      obtain ⟨P', hP', hu, l, rfl⟩ := v₁.filed _ ((bs.paid.tidy.sub.subset ((u.shut _).2 ⟨r, out⟩)) |> made _)
      obtain rfl : P' = P₀ := Option.mem_unique hP' h₀
      exact out (List.mem_map.2 ⟨l, mem_honest.2 (eS ▸ hu), by rw [eS]⟩)
    · exact hid ⟨y, hy⟩
  · by_cases q : Hd.cmt p a' K' j ∈ (honest P.S).map fun l => Hd.cmt pid b K (P.S l)
    · obtain ⟨l, -, q⟩ := List.mem_map.1 q
      cases q; exact ⟨w, here⟩
    · obtain ⟨y, hy⟩ := wb.unlocked p a' K' j (made _ r) fun z => r' ((u.shut _).2 ⟨z, q⟩)
      exact ⟨y, m.plan _ _ hy⟩
  · rw [hp] at r
    rcases update_some r with ⟨q, q'⟩ | ⟨-, r⟩
    · cases q; cases q'
      obtain rfl : P' = P₀ := Option.some.inj (r'.symm.trans h₀)
      obtain ⟨l₀, hl₀⟩ := honest_place st
      obtain ⟨o, ho, -, rfl, rfl⟩ := c l₀ hl₀
      obtain ⟨o', ho', -, rfl, rfl⟩ := c' l₀ (eS ▸ hl₀)
      obtain rfl : o = o' := Option.mem_unique ho (eS ▸ ho')
      refine ⟨β.strings P.S pid b K o.cm, hw.symm, fun l => ⟨fun hl => ?_, fun hl sd y h q => ?_⟩⟩
      · rw [← eS] at hl ⊢; simp only [Books.strings, if_neg hl]
      · exact strings_found bs n (fun y r => (wb.reads y r).later u.later) (fun p a' K' j sd r => wb.read p a' K' j sd (u.asked ▸ r)) (eS ▸ hl) sd y h q
    · obtain ⟨pad, p₁, p₂⟩ := wb.plan p a' K' y P' cm' sum' r r' c'
      exact ⟨pad, p₁, fun l => ⟨(p₂ l).1, fun hl sd z h => (p₂ l).2 hl sd z (back h)⟩⟩
end OpenStep
open OpenStep
/-- **Open.** -/
theorem keeps_opening : Keeps opening := by
  intro Γ G a x₀ x β e s c fine t pre _ v
  cases x <;> try exact c.elim
  rename_i i pid b K cm sum
  have idle : ¬ e.odd ∧ (¬ e.lost → Inv G β e s a) := ⟨fine.1, fun _ => v⟩
  have bl := blocks_of t.blocks
  show Run G (((β.seat i pid).elim (pure (none, β, e)) fun P => Proof.open late a.2 β e i P pid b K cm sum).via tr) s _
  cases hP : β.seat i pid with
  | none => exact run_pure fun _ _ => idle
  | some P =>
    obtain ⟨⟨y, hy⟩, no, hs⟩ := id pre
    obtain ⟨P₀, h₀, sits, -⟩ := t.blocks.sent _ _ _ _ _ hy
    have eS := (seat_eq hP h₀).1
    simp only [Option.elim_some, Proof.open, Proof.complete, show late.strings = false from rfl, Bool.false_eq_true, if_false, via_ite, Common.via_bind]
    refine run_ite (fun _ => ?_) fun _ => run_pure fun _ _ => idle
    have notes : (discard (each 3 fun l => sec (Γ := Γ) (.note (cm l)))).via tr = (fun _ => ()) <$> each 3 fun l => put' (.note (.inl (cm l))) := by
      show (((fun _ => ()) <$> each 3 fun l => sec (Γ := Γ) (.note (cm l))).via tr) = _
      rw [Common.via_map, via_each]
      exact congrArg _ (congrArg _ (funext fun l => via_sec (.note (cm l))))
    rw [notes]
    refine run_bind (Q := fun _ s' => Core G β e s' ∧ Still s s' ∧ ∀ l, Sum.inl (cm l) ∈ s'.noted) (run_map (run_notes cm v.guard.core))
      fun _ s₁ _ _ ⟨c₁, k₁, nt⟩ => ?_
    have g₁ := v.guard.still c₁ k₁
    refine run_bind (run_H g₁ bl (.content pid P.S b K cm sum) nofun nofun) fun ct s₂ bs n ⟨h, g₂, k₂⟩ => ?_
    have v₂ := (v.mild g₁ k₁.mild).mild g₂ k₂
    refine run_ite (fun _ => ?_) fun q => (q (same_content bs n v₂.blocks bl h)).elim
    have m : More β e (noteOpen β i pid b ⟨K, cm, sum, ct⟩) e := ⟨.rfl, Ext.update no _, .rfl, .rfl, fun _ => id, .rfl, .rfl⟩
    have wb := wired_note t.blocks pre hP v₂.blocks h fun l => k₂.later.noted _ (nt l)
    rw [via_sec]
    refine run_bind (run_gated g₂ m sits.1 ⟨K, cm, sum, ct⟩ (update_self ..) rfl rfl hP) fun y s₃ _ _ ⟨g₃, k₃⟩ => ?_
    have v₃ : Inv G (noteOpen β i pid b ⟨K, cm, sum, ct⟩) e s₃ a :=
      ⟨g₃, fun h r => m.filed (filed_mild v₂.filed k₃ h r), wb.mild k₃, (v₂.lists.later k₃.later).congr⟩
    refine run_ite (fun cp => ?_) fun _ => run_pure fun _ _ => ⟨fine.1, fun _ => v₃⟩
    rw [Common.via_map, Common.via_bind, via_sec]
    refine run_map (run_bind (run_reveal v₃ h₀ eS (eS ▸ (t.blocks.pools _ _ h₀).1) (plan_none t.blocks hy no) cp (fun j o r => ?_) _ rfl
      (by dsimp only [noteOpen]) (by dsimp only) (by dsimp only)) fun _ _ _ _ r => run_pure fun _ _ => ⟨fine.1, fun _ => r⟩)
    rcases update_some r with ⟨q, rfl⟩ | ⟨-, r⟩
    · cases q; exact ⟨_, hy⟩
    · obtain ⟨z, -, r, -⟩ := t.blocks.opens _ _ _ _ r; exact ⟨z, r⟩
end Ogive.Three.Proof.Hide
