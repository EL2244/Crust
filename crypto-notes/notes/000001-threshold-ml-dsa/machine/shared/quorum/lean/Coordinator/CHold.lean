import Coordinator.CFair
/-! What holds after each move of a dispute. -/
namespace Threshold.Moulin.Out.C
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical DisputeCoord
variable {o : Ops} {c : Case} {ans : Nat → Bytes → Bytes} {m : Com} {d w : Nat} {F : Nat → Option File} {hon : Nat → Prop} {t : Hall}

theorem ite_nat (p : Prop) [Decidable p] : (if p then 1 else 0) = (decide p).toNat := by by_cases h : p <;> simp [h]
theorem fold_dial : ∀ (L : List Nat) (t : Hall), L.Nodup → ∃ g q, L.foldl (Hall.dial c) t = { t with D := { t.D with out := g }, queue := q } ∧
    (∀ l, g l = true → l ∉ L ∧ t.D.out l = true) ∧
    ∀ l, q l = t.queue l ++ if l ∈ L ∧ t.D.out l = true then [13 :: (bytesOf c.name ++ text c t.D l)] else []
  | [], t, _ => ⟨_, _, rfl, fun _ z => ⟨nofun, z⟩, fun l => by rw [if_neg (nomatch ·.1), List.append_nil]⟩
  | k :: L, t, nd => by
    obtain ⟨nk, nd⟩ := List.nodup_cons.1 nd
    obtain ⟨g, q, e, a, b⟩ := fold_dial L (t.dial c k) nd
    refine ⟨g, q, e, fun l z => ⟨fun y => (List.mem_cons.1 y).elim (upd_on (a l z).2).1 (a l z).1, (upd_on (a l z).2).2⟩, fun l => ?_⟩
    rw [b]
    show upd t.queue k _ l ++ (if l ∈ L ∧ upd t.D.out k false l = true then [13 :: (bytesOf c.name ++ text c t.D l)] else []) = _
    by_cases y : l = k
    · subst y
      rw [upd_at, if_neg (nk ·.1), List.append_nil]
      by_cases z : t.D.out l = true
      · rw [dial_text z, if_pos ⟨List.mem_cons_self, z⟩]; rfl
      · rw [show (t.D.dial c l).2 = [] from if_pos z, if_neg (z ·.2)]; rfl
    · simp only [upd_off _ _ y, List.mem_cons, y, false_or]
theorem move_cases {P : Hall → Prop} (m : Move) (h0 : ∀ G, G.Sublist t.good → P { t with good := G })
    (hand : ∀ k a, ¬ hon k → P { t with D := t.D.take o c k a })
    (take : ∀ k q a G, (t.queue k).head? = some q → G.Sublist t.good → (a = ans k q.tail ∨ a = [] ∧ k ∉ G) →
      P { t with D := t.D.take o c k a, queue := upd t.queue k (t.queue k).tail, good := G })
    (next : ∀ (late : Bool) Z g q G, Z = t.D.next c late → G.Sublist t.good → (late = true → ∀ k ∈ G, t.queue k = []) → (∀ l, g l = true → w ≤ l) →
      (∀ l, q l = t.queue l ++ if l < w ∧ Z.out l = true then [13 :: (bytesOf c.name ++ text c Z l)] else []) →
      P ⟨{ Z with out := g }, q, G, Z.report, t.lates + late.toNat⟩) : P (t.move o c ans w hon m) := by
  cases m with
  | xof _ => exact h0 _ (.refl _)
  | hand k a =>
    simp only [Hall.move]
    split
    · next z => exact hand k _ z.2
    · exact h0 _ (.refl _)
  | take k =>
    simp only [Hall.move]
    split
    · next q e =>
      split
      · exact take k q _ _ e (.refl _) (.inl rfl)
      · exact h0 _ (.refl _)
    · exact h0 _ (.refl _)
  | skip k =>
    simp only [Hall.move]
    split
    · next z => exact take k _ _ _ (List.head?_eq_some_head z) List.filter_sublist (.inr ⟨rfl, fun y => of_dec (List.mem_filter.1 y).2 rfl⟩)
    · exact h0 _ (.refl _)
  | drop k => exact h0 _ List.filter_sublist
  | next h =>
    simp only [Hall.move]
    obtain ⟨g, q, e, a, b⟩ := fold_dial (c := c) (List.range w) ⟨t.D.next c (h.nat.headD 0 = 1), t.queue,
      t.good.filter fun k => h.nat.headD 0 = 1 → t.queue k = [], (t.D.next c (h.nat.headD 0 = 1)).report,
      t.lates + if h.nat.headD 0 = 1 then 1 else 0⟩ List.nodup_range
    rw [e, ite_nat]
    exact next _ _ g q _ rfl List.filter_sublist (fun z k y => of_dec (List.mem_filter.1 y).2 (of_dec z))
      (fun l z => Nat.le_of_not_lt fun y => (a l z).1 (List.mem_range.2 y)) fun l => by simp only [b, List.mem_range]
/-- The last report and the state. -/
structure Told (o : Ops) (c : Case) (G : List Nat) (t : Hall) : Prop where
  form : Form o c t.D
  good : t.good.Sublist G
  lates : t.lates ≤ t.D.step ∨ t.D.step = 4
  told : t.told = [] ∧ t.lates = 0 ∨ ∃ Z : DisputeCoord, t.told = Z.report ∧ Z.step = t.D.step ∧ Z.late = t.D.late ∧ (∀ l, Z.named l = true → t.D.named l = true) ∧
    (Z.step = 4 → Z.named = t.D.named ∧ Z.notes = t.D.notes) ∧ (Z.step = 2 ∨ Z.step = 3 → Z.notes ≠ none)
  kept : t.told.headD 0 ≠ 0 → t.D.notes ≠ none
theorem report_made {Z : DisputeCoord} : Z.report.headD 0 ≠ 0 ↔ Z.notes ≠ none := by
  show Z.notes.isSome.toNat ≠ 0 ↔ _
  cases Z.notes <;> simp
theorem Told.move {G} (h : Told o c G t) (m : Move) : Told o c G (t.move o c ans w hon m) ∧
    (t.D.notes ≠ none → (t.move o c ans w hon m).D.notes = t.D.notes ∧ (t.move o c ans w hon m).D.dg = t.D.dg) := by
  have tk : ∀ k a q G', G'.Sublist t.good → Told o c G { t with D := t.D.take o c k a, queue := q, good := G' } := fun k a q G' s => by
    obtain ⟨a1, a2, -, a4, -, a6, -⟩ := take_keeps (l := k) (a := a) h.form
    refine ⟨h.form.take, s.trans h.good, a6 ▸ h.lates, h.told.imp_right fun ⟨Z, b1, b2, b3, b4, b5, b6⟩ =>
      ⟨Z, b1, b2.trans a6.symm, b3.trans a4.symm, fun l z => a1 l (b4 l z), fun z => ?_, b6⟩, fun z => (a2 (h.kept z)).1 ▸ h.kept z⟩
    show Z.named = (t.D.take o c k a).named ∧ Z.notes = (t.D.take o c k a).notes
    rw [take_shut (Bool.eq_false_iff.2 fun y => by have := h.form.calls k y; omega)]; exact b5 z
  refine move_cases (P := fun u => Told o c G u ∧ (t.D.notes ≠ none → u.D.notes = t.D.notes ∧ u.D.dg = t.D.dg)) m
    (fun _ s => ⟨⟨h.form, s.trans h.good, h.lates, h.told, h.kept⟩, fun _ => ⟨rfl, rfl⟩⟩) (fun k a _ => ⟨tk k a _ _ (.refl _), (take_keeps h.form).2.1⟩)
    (fun k _ a _ _ s _ => ⟨tk k a _ _ s, (take_keeps h.form).2.1⟩) fun late Z g q G' e s _ _ _ => ?_
  have f := e ▸ h.form.next late
  obtain ⟨a1, a2, a3⟩ := e ▸ next_keeps h.form late
  refine ⟨⟨⟨f.calls, f.early, f.notes, f.pass, f.said, f.few, f.fin⟩, s.trans h.good, ?_, .inr ⟨Z, rfl, rfl, rfl, fun _ => id, fun _ => ⟨rfl, rfl⟩, f.notes.1⟩,
    (report_made (Z := Z)).1⟩, fun _ => ⟨a1, a2⟩⟩
  show t.lates + late.toNat ≤ Z.step ∨ Z.step = 4
  have := h.lates; have := f.early.2.2.2; have := Bool.toNat_le late
  rcases a3 with ⟨z, y | y⟩ | a3
  · exact .inr (z ▸ y)
  · rw [z, y]; exact h.lates
  · omega
theorem Told.stays {G} (h : Told o c G t) (z : t.told.headD 0 ≠ 0) (m : Move) : (t.move o c ans w hon m).told.headD 0 ≠ 0 :=
  move_cases (P := fun u => u.told.headD 0 ≠ 0) m (fun _ _ => z) (fun _ _ _ => z) (fun _ _ _ _ _ _ _ => z) fun late _ _ _ _ e _ _ _ _ =>
    report_made.2 (by rw [e, (next_keeps h.form late).1]; exact h.kept z)
structure Held (o : Ops) (c : Case) (ans : Nat → Bytes → Bytes) (m : Com) (d : Nat) (F : Nat → Option File) (t : Hall) : Prop where
  safe : Safe o c m d F t.D
  fair : ∀ X, Many m F X → X ⊆ t.good → Fair o c ans F X t.D
  out : ∀ l, l < m.N → t.D.out l = false
  queue : ∀ l, l < m.N → l ∉ m.bad → (t.D.opn l = true → t.queue l = [13 :: (bytesOf c.name ++ text c t.D l)]) ∧
    (t.D.opn l = false → t.D.step ≤ 2 → t.queue l = [])
theorem Held.move (B : Bar o c ans m d F) (h : Form o c t.D) (H : Held o c ans m d F t) (v : Move) :
    Held o c ans m d F (t.move o c ans m.N (fun k => k < m.N ∧ k ∉ m.bad) v) := by
  have off : ∀ k a l, l ≠ k → l < m.N → l ∉ m.bad → ((t.D.take o c k a).opn l = true → t.queue l = [13 :: (bytesOf c.name ++ text c (t.D.take o c k a) l)]) ∧
      ((t.D.take o c k a).opn l = false → (t.D.take o c k a).step ≤ 2 → t.queue l = []) := fun k a l ne a1 a2 => by
    cases op : t.D.opn k with
    | false => rw [take_shut op]; exact H.queue l a1 a2
    | true =>
      obtain ⟨-, b2, -, -, -, b6, b7⟩ := take_keeps (l := k) (a := a) h
      rw [b7, b6, upd_off _ _ ne]
      refine ⟨fun z => ?_, (H.queue l a1 a2).2⟩
      have s : t.D.step = 2 := by have := h.calls k op; have := h.calls l z; omega
      obtain ⟨n1, n2⟩ := b2 (h.notes.1 (.inl s))
      rw [(H.queue l a1 a2).1 z, text, text, if_pos s, if_pos (b6.trans s), DisputeCoord.note, DisputeCoord.note, n1, n2]
  refine move_cases v (fun _ s => ⟨H.safe, fun X a b => H.fair X a fun _ z => s.subset (b z), H.out, H.queue⟩)
    (fun k a nk => ⟨H.safe.take B h fun _ u v => absurd ⟨u, v⟩ nk, fun X M s => (H.fair X M s).take B M h H.safe fun _ z =>
      absurd (M.hon B z).choose_spec.2 nk, (take_keeps h).2.2.2.2.1 ▸ H.out, fun l a1 a2 => off k a l (fun e => nk (e ▸ ⟨a1, a2⟩)) a1 a2⟩)
    (fun k q a G e s z => ?_) fun late Z g q G e s due gw eq => ?_
  · have ev : t.D.opn k = true → k < m.N → k ∉ m.bad → q.tail = bytesOf c.name ++ text c t.D k := fun op u v => by
      rw [(H.queue k u v).1 op] at e; cases e; rfl
    refine ⟨H.safe.take B h fun op u v => z.symm.imp (·.1) (ev op u v ▸ ·), fun X M b => (H.fair X M fun _ y => s.subset (b y)).take B M h H.safe
      fun op y => ev op (M.hon B y).choose_spec.2.1 (M.hon B y).choose_spec.2.2 ▸ z.resolve_right (·.2 (b y)), (take_keeps h).2.2.2.2.1 ▸ H.out,
      fun l a1 a2 => ?_⟩
    by_cases y : l = k
    case neg => dsimp only; rw [upd_off _ _ y]; exact off k a l y a1 a2
    subst y
    obtain ⟨-, -, -, -, -, b6, b7⟩ := take_keeps (l := l) (a := a) h
    dsimp only
    rw [b7, b6, upd_at, upd_at]
    refine ⟨nofun, fun _ s2 => ?_⟩
    cases op : t.D.opn l with
    | false => rw [(H.queue l a1 a2).2 op s2]; rfl
    | true => rw [(H.queue l a1 a2).1 op]; rfl
  have f := e ▸ h.next late
  have S := e ▸ H.safe.next B h late
  obtain ⟨a1, -, a3⟩ := e ▸ next_keeps h late
  refine ⟨⟨S.named, S.notes, S.said⟩, fun X M b => ?_, fun l a => Bool.eq_false_iff.2 fun z => Nat.not_le.2 a (gw l z), fun l u v => ?_⟩
  · have k := e ▸ (H.fair X M fun _ y => s.subset (b y)).next B M h H.safe fun z l y => Bool.eq_false_iff.2 fun op => by
      have := (H.queue l (M.hon B y).choose_spec.2.1 (M.hon B y).choose_spec.2.2).1 op
      rw [due z l (b y)] at this; cases this
    exact ⟨k.said, k.shown, k.late, k.made⟩
  show (Z.opn l = true → q l = [13 :: (bytesOf c.name ++ text c Z l)]) ∧ (Z.opn l = false → Z.step ≤ 2 → q l = [])
  rw [eq]
  rcases a3 with ⟨z, -⟩ | ⟨b1, b2, b3⟩
  · rw [z, if_neg fun y => Bool.eq_false_iff.1 (H.out l u) y.2, List.append_nil]; exact H.queue l u v
  rw [b2]
  refine ⟨fun z => ?_, fun z s2 => ?_⟩
  · rw [if_pos ⟨u, z⟩, (H.queue l u v).2 (b3 l z) (by have := f.calls l z; omega)]; rfl
  · rw [if_neg fun y => Bool.eq_false_iff.1 z y.2, List.append_nil]
    exact (H.queue l u v).2 (Bool.eq_false_iff.2 fun op => (h.calls l op).elim
      (fun y => f.notes.1 (.inl (by omega)) (a1.trans y.2.2)) fun y => by omega) (by omega)
theorem Told.init {G} : Told o c G { good := G } := ⟨.init, .refl _, .inl (Nat.le_refl _), .inl ⟨rfl, rfl⟩, (absurd rfl ·)⟩
theorem Held.init {G} : Held o c ans m d F { good := G } := ⟨.init, fun _ _ _ => .init, fun _ _ => rfl, fun _ _ _ => ⟨nofun, fun _ _ => rfl⟩⟩
end Threshold.Moulin.Out.C
