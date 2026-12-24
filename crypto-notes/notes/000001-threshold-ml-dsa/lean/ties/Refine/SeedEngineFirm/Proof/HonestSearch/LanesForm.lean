import Refine.SeedEngineFirm.Proof.HonestSearch.LanesParts
import Refine.SeedEngineFirm.Statement.HonestSearch
/-! # Sums of bits and wires of the link, as they were formed -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Bridge
open Aeneas Aeneas.Std Rust seed_engine Classical Function _root_.SeedEngine
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngine.Batch.Proof.Safe Refine.SeedEngineFirm.Proof.Safe
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Dispute (GivenOnce)
variable {P : Plan} {x y : Member} {aes : Cipher} {k : keys.Keys} {m m' m'' : Mem} {A : ℕ → Prop}
variable {w : ℕ}

/-- What is there does not change. -/
def Stays' (m m' : Mem) : Prop := (∀ w, (m.points w).There → m'.points w = m.points w) ∧ m'.publics = m.publics
theorem Stays'.trans (h : Stays' m m') (g : Stays' m' m'') : Stays' m m'' :=
  ⟨fun w t => (g.1 w (h.1 w t ▸ t)).trans (h.1 w t), g.2.trans h.2⟩
theorem Stays'.lasts (h : Stays' m m') : Lasts P m m' := ⟨fun w t => .inl (h.1 w t), fun _ _ => by rw [h.2]⟩
theorem Writes.stays (h : Writes A m m') (n : ∀ w, A w → ¬ (m.points w).There) : Stays' m m' := ⟨fun w t => h.1 w fun a => n w a t, h.2⟩
/-- A sum of bits that a search unfolds. -/
def Unfolds (P : Plan) (w : ℕ) : Prop := Local (node P w).op ∧ (∀ U, (node P w).op ≠ .OfSet U) ∧ ∀ c, (node P w).op ≠ .Low c
theorem Unfolds.unmasked (h : FirmOk P) (b : P.run = false) (u : Unfolds P w) : Dispute.maskOf P w = none := Bridge.unmasked fun p hp a ha e => by
  rcases mask_kind h b hp ha with ⟨G, i, t | t⟩ | ⟨c, t⟩ <;> rw [e] at t
  exacts [by simpa [t, Local] using u.1, by simpa [t, Local] using u.1, u.2.2 c t]
theorem linear_congr {n : Node} {a a' u u' : ℕ → Vec} (h : ∀ c ∈ operands n.op, a' c = a c) (g : ∀ p ∈ coefficients n.op, u' p = u p) :
    linear n a' u' = linear n a u := by
  unfold linear
  split <;> rename_i e <;> try (rw [e] at h g; simp only [operands, coefficients, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at h g)
  · rw [h.1, h.2]
  · rw [h]
  · rw [h, g]
  · rw [h, g]
  · exact List.foldl_ext _ _ _ fun _ c hc => by rw [h c hc]
  · rw [List.flatMap_congr fun c hc => by rw [h c hc]]
  · rw [h]
  · rw [g, List.flatMap_congr fun c hc => by rw [h c hc]]
  · rfl
/-- The wire holds its sum on this memory. -/
def Fitted (P : Plan) (m : Mem) (w : ℕ) : Prop := (∀ a ∈ operands (node P w).op, (m.points a).There) ∧
  (∀ p ∈ coefficients (node P w).op, (m.publics p).There) ∧ m.points w = linear (node P w) m.points m.publics
theorem Fitted.stays (h : Fitted P m w) (s : Stays' m m') (e : m'.points w = m.points w) : Fitted P m' w :=
  ⟨fun a ha => s.1 a (h.1 a ha) ▸ h.1 a ha, s.2 ▸ h.2.1, by rw [e, h.2.2, linear_congr (fun a ha => s.1 a (h.1 a ha)) fun _ _ => by rw [s.2]]⟩
theorem form_fold {me} (l : List ℕ) (nd : l.Nodup) (m : Mem) (acc : List ℕ) (ab : ∀ w ∈ l, ¬ (m.points w).There) :
    let a := l.foldl (fun a w => if Formable P a.1 w me then (formed P a.1 w me, a.2) else (a.1, a.2 ++ [w])) (m, acc)
    Stays' m a.1 ∧ (∀ w ∉ l, a.1.points w = m.points w) ∧ ∃ r, r.Sublist l ∧ a.2 = acc ++ r ∧ (∀ w ∈ r, a.1.points w = m.points w) ∧
      ∀ w ∈ l, w ∉ r → Unfolds P w → Fitted P a.1 w := by
  induction l generalizing m acc with
  | nil => exact ⟨⟨fun _ _ => rfl, rfl⟩, fun _ _ => rfl, [], .slnil, by simp, nofun, nofun⟩
  | cons w l ih =>
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 nd
    rw [List.foldl_cons]
    split
    · next f =>
      have o : (∀ u ≠ w, (formed P m w me).points u = m.points u) ∧ (formed P m w me).publics = m.publics := by
        unfold formed; dsimp only
        split <;> exact ⟨fun u n => update_of_ne n .., rfl⟩
      have s : Stays' m (formed P m w me) := ⟨fun u t => o.1 u fun e => ab w (.head _) (e ▸ t), o.2⟩
      obtain ⟨i1, i2, r, i3, i4, i5, i6⟩ := ih n2 (formed P m w me) acc fun u hu => o.1 u (fun e => n1 (e ▸ hu)) ▸ ab u (.tail _ hu)
      refine ⟨s.trans i1, fun u n => (i2 u fun t => n (.tail _ t)).trans (o.1 u fun e => n (e ▸ .head _)), r, i3.cons _, i4,
        fun u hu => (i5 u hu).trans (o.1 u fun e => n1 (e ▸ i3.subset hu)), fun u hu nr c => ?_⟩
      rcases List.mem_cons.1 hu with rfl | hu
      swap; · exact i6 u hu nr c
      have f' : (∀ a ∈ operands (node P u).op, (m.points a).There) ∧ ∀ p ∈ coefficients (node P u).op, (m.publics p).There := by
        unfold Formable at f
        split at f
        exacts [absurd ‹_› (c.2.1 _), ⟨fun a ha => (f.1 a ha).1, f.2⟩]
      refine Fitted.stays ⟨fun a ha => s.1 a (f'.1 a ha) ▸ f'.1 a ha, s.2 ▸ f'.2, ?_⟩ i1 (i2 u n1)
      rw [linear_congr (fun a ha => s.1 a (f'.1 a ha)) fun _ _ => by rw [s.2]]
      unfold formed; dsimp only
      split
      exacts [absurd ‹_› (c.2.1 _), update_self ..]
    · obtain ⟨i1, i2, r, i3, i4, i5, i6⟩ := ih n2 m (acc ++ [w]) fun u hu => ab u (.tail _ hu)
      refine ⟨i1, fun u n => i2 u fun t => n (.tail _ t), w :: r, i3.cons_cons _, by simp [i4], fun u hu => ?_, fun u hu nr => ?_⟩
      · rcases List.mem_cons.1 hu with rfl | hu; exacts [i2 u n1, i5 u hu]
      · exact i6 u ((List.mem_cons.1 hu).resolve_left fun e => nr (e ▸ .head _)) fun t => nr (.tail _ t)
/-- The sums that wait are not there. -/
def Absent (m : Mem) (wait : List (List ℕ)) : Prop := ∀ r : ℕ, (wait[r]!).Nodup ∧ ∀ w ∈ wait[r]!, ¬ (m.points w).There
theorem form_clean (y : Party) (q : Queued y.plan y.waiting) (a : Absent y.mem y.waiting) : Stays' y.mem y.form.mem ∧ Absent y.form.mem y.form.waiting ∧
    ∀ w, Unfolds y.plan w → (y.form.mem.points w).There → (y.mem.points w).There ∨ Fitted y.plan y.form.mem w := by
  obtain ⟨i1, i2, r, i3, i4, i5, i6⟩ := form_fold (P := y.plan) (me := y.me) _ (a y.done).1 y.mem [] (a y.done).2
  refine ⟨i1, fun s => ?_, fun w u t => ?_⟩
  · simp only [Party.form, bang_set, i4, List.nil_append]
    split
    · exact ⟨(a _).1.sublist i3, fun w hw => i5 w hw ▸ (a _).2 w (i3.subset hw)⟩
    next n =>
    refine ⟨(a s).1, fun w hw => ?_⟩
    by_cases e : s = y.done
    · have : y.waiting[s]! = [] := by rw [getElem!_neg y.waiting s fun c => n ⟨e, e ▸ c⟩]; rfl
      simp [this] at hw
    · exact i2 w (fun t => e ((q _ _ hw).1.symm.trans (q _ _ t).1)) ▸ (a s).2 w hw
  · by_cases c : w ∈ y.waiting[y.done]!
    · by_cases d : w ∈ r
      exacts [.inl (i5 w d ▸ t), .inr (i6 w c d u)]
    · exact .inl (i2 w c ▸ t)

/-! ## The wires of the link -/
theorem fold_update {α : Type} (l : List α) (f : (ℕ → Vec) → α → ℕ → Vec) (key : α → List ℕ) (val : α → ℕ → Vec)
    (hf : ∀ v a w, f v a w = if w ∈ key a then val a w else v w) (v : ℕ → Vec) : (∀ w, (∀ a ∈ l, w ∉ key a) → l.foldl f v w = v w) ∧
    (l.Pairwise (fun a b => ∀ w ∈ key a, w ∉ key b) → ∀ a ∈ l, ∀ w ∈ key a, l.foldl f v w = val a w) := by
  induction l generalizing v with
  | nil => exact ⟨fun _ _ => rfl, fun _ => nofun⟩
  | cons b l ih =>
    refine ⟨fun w n => ((ih _).1 w fun a ha => n a (.tail _ ha)).trans (by rw [hf, if_neg (n b (.head _))]), fun p a ha w hw => ?_⟩
    obtain ⟨p1, p2⟩ := List.pairwise_cons.1 p
    rcases List.mem_cons.1 ha with rfl | ha
    exacts [((ih _).1 w fun c hc => p1 c hc w hw).trans (by rw [hf, if_pos hw]), (ih _).2 p2 a ha w hw]
theorem late_at (o : Dispute.OwnLate P) (z : Linked) (g : Bytes) (χ : ℕ → Expo) (m : Mem) {d} (hd : d ∈ dealers P) :
    let v := (Batch.rowsOf P z g χ m).points; let row (f : ℕ → K) : Vec := .k ((List.range d.depth.val).map fun k => f (ending k))
    v d.left.val = row (fun i => (partOf P m d i).1) ∧ v d.right.val = row (fun i => (partOf P m d i).2) ∧
      v d.claims.val = row (fun i => (stage P g χ m d i).c) ∧ v d.last.val = .k ((List.range P.terms.slots.val).map (lastPart P z g χ m d)) := by
  obtain ⟨n1, n2⟩ := List.nodup_flatMap.1 o
  have a1 := fold_update (dealers P) (firstLine P g χ m) (fun d => nats [d.left, d.right, d.claims]) (firstLine P g χ m fun _ => .none)
    (fun v a w => by simp only [firstLine, update_apply, nats, List.map, List.mem_cons, List.not_mem_nil, or_false]; split_ifs <;> simp_all) m.points
  have a2 := fun v => fold_update (dealers P) (fun v d => update v d.last.val (.k ((List.range P.terms.slots.val).map (lastPart P z g χ m d))))
    (fun d => [d.last.val]) (fun d _ => .k ((List.range P.terms.slots.val).map (lastPart P z g χ m d))) (fun v a w => by simp [update_apply]) v
  have one := n1 d hd
  simp only [nats, List.map, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at one
  have first : ∀ w ∈ nats [d.left, d.right, d.claims], (Batch.rowsOf P z g χ m).points w = firstLine P g χ m (fun _ => .none) d w := fun w hw => by
    refine ((a2 _).1 w fun c hc t => ?_).trans (a1.2 (n2.imp fun h u hu t => h (by simp [nats] at hu ⊢; tauto) (by simp [nats] at t ⊢; tauto)) d hd w hw)
    obtain rfl := List.mem_singleton.1 t
    by_cases e : c = d
    · subst e; simp [nats] at hw; tauto
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      obtain ⟨j, hj, ej⟩ := List.getElem_of_mem hd
      have p := List.pairwise_iff_getElem (l := dealers P) |>.1 n2
      have m1 : (dealers P)[i].last.val ∈ nats [(dealers P)[i].left, (dealers P)[i].right, (dealers P)[i].claims, (dealers P)[i].last] := by simp [nats]
      have m2 : (dealers P)[i].last.val ∈ nats [(dealers P)[j].left, (dealers P)[j].right, (dealers P)[j].claims, (dealers P)[j].last] := by
        rw [ej]; simp [nats] at hw ⊢; tauto
      rcases lt_trichotomy i j with t | t | t
      exacts [p i j hi hj t m1 m2, e (by subst t; exact ej), p j i hj hi t m2 m1]
  refine ⟨(first _ (by simp [nats])).trans ?_, (first _ (by simp [nats])).trans ?_, (first _ (by simp [nats])).trans ?_,
    (a2 _).2 (n2.imp fun h u hu t => h (a := u) (by simp [nats] at hu ⊢; tauto) (by simp [nats] at t ⊢; tauto)) d hd _ (.head _)⟩ <;>
    simp [firstLine, update_apply, one.1.1, one.1.2.1, one.2.1.1]
theorem rows_there (o : Dispute.OwnLate P) (z : Linked) (g : Bytes) (χ : ℕ → Expo) (m : Mem) (l : Late P w) : ((Batch.rowsOf P z g χ m).points w).There := by
  obtain ⟨d, hd, e⟩ := l
  obtain ⟨a, b, c, e'⟩ := late_at o z g χ m hd
  rcases e with rfl | rfl | rfl | rfl
  exacts [a ▸ nofun, b ▸ nofun, c ▸ nofun, e' ▸ nofun]

end Refine.SeedEngineFirm.Proof.Bridge
