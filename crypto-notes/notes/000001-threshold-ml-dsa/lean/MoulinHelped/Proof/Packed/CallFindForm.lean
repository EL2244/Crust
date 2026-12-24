import MoulinHelped.Proof.LinkFindEmptyForm
import MoulinHelped.Proof.Packed.AlgCurves
import MoulinHelped.Proof.Packed.LinkBPlaced
import MoulinHelped.Proof.PostPut
open MoulinMajority MoulinMajority.Check MoulinHelped.Packed
noncomputable section
namespace MoulinHelped.ByteBlame.Road.Empty
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Core MoulinHelped.Linking.Keep
variable {G : Setup} {t : Task G} {i j : Party G} {γ : ℕ → Broadcast G} {o : PartyState G} {p : Parts G} {b : Message G} {n : ℕ}

theorem told_opened {d g} (h : j ∈ toldParties t d i g) : j ∈ openParties t d g := by
  unfold toldParties at h; dsimp only at h; split_ifs at h
  all_goals first | exact h | exact List.mem_of_mem_erase h | exact List.mem_of_mem_tail h
theorem mem_toldAt {x g} : (j, g) ∈ toldAt t i x ↔ g < ceilDiv x.2.2 (Packed.width t) ∧ j ∈ toldParties t x.1 i g := by
  simp only [toldAt, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq, Prod.mk.injEq]
  exact ⟨fun ⟨_, _, _, a, e, e'⟩ => e ▸ e' ▸ a, fun a =>
    ⟨j, List.mem_rotate.1 (List.mem_of_mem_take (told_opened a.2)), g, a, rfl, rfl⟩⟩
theorem find_packed (h : (p.map (·.1)).find? (· matches .packed _) = some (.packed n)) (sm : Same t i b p) :
    p.find? (·.1 matches .packed _) = some (.packed n, (packing t i n b).map fun y => pack [y.1] y.2) := by
  rw [List.find?_map, Option.map_eq_some_iff] at h
  obtain ⟨⟨f, x⟩, e, rfl⟩ := h
  exact e.trans (congrArg (fun x => some (_, x)) (sm _ (List.mem_of_find?_eq_some e)))
theorem body_two (h : (p.map (·.1)).find? (· matches .packed _) = some (.packed 2))
    (sm : Same t i ((sentAt t γ i 2).body o) p) : p.body t i = (sentAt t γ i 2).body o := by
  have zero : ceilDiv 0 (Packed.width t) = 0 := Nat.div_eq_zero_iff.2 (by omega)
  unfold Parts.body; erw [find_packed h sm]; rw [sentAt_two]
  simp only [packing, ne_eq, not_true, if_false, vectors, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.getD_cons_succ,
    List.getD_cons_zero, List.zipWith_cons_cons, List.zipWith_nil_left, List.sum_cons, List.sum_nil, add_zero, if_true]
  congr 1
  · rw [Byte.unpack_pack, span_one]; exact (van_cut _ _).cut.symm
  · funext d j g
    have read (q : Bool) (c : ℕ) (m : (j, g) ∈ toldAt t i (d, q, c)) :=
      Byte.read_at q (toldAt t i (d, q, c)) (fun y => entry t i o d y.1 y.2) m
    cases d <;> simp only [Pi.add_apply, Bool.true_eq_false, Bool.false_eq_true, false_and, if_false, true_and, add_zero, zero_add]
    · split_ifs with m
      · rw [read _ _ m]; simp [entry, cut, Packed.count, zero]
      · rw [mem_toldAt] at m; simp only [gives, if_true] at m
        refine Prod.ext ?_ ?_ <;> simp only [entry, cut] <;> split_ifs with a c
        exacts [(m ⟨a, c⟩).elim, rfl, rfl, by simp [Packed.count, zero] at a, rfl, rfl]
    · have off (q c) (m : (j, g) ∉ toldAt t i (true, q, c)) (lt : g < ceilDiv c (Packed.width t)) :
          entry t i o true j g = 0 := by
        simp only [entry, cut, if_neg fun u => m (mem_toldAt.2 ⟨lt, u⟩)]; simp
      have one (m : (j, g) ∉ toldAt t i (true, false, gives t true 2)) : (entry t i o true j g).1 = 0 := by
        by_cases lt : g < ceilDiv (Packed.count t true).1 (Packed.width t)
        exacts [by rw [off _ _ m lt]; rfl, if_neg lt]
      have two (m : (j, g) ∉ toldAt t i (true, true, (Packed.count t true).2)) : (entry t i o true j g).2 = 0 := by
        by_cases lt : g < ceilDiv (Packed.count t true).2 (Packed.width t)
        exacts [by rw [off _ _ m lt]; rfl, if_neg lt]
      split_ifs with m m' m'
      · rw [read _ _ m, read _ _ m']; exact Prod.ext (add_zero _) (zero_add _)
      · rw [read _ _ m]; exact Prod.ext (add_zero _) ((add_zero _).trans (two m').symm)
      · rw [read _ _ m']; exact Prod.ext ((add_zero _).trans (one m).symm) (zero_add _)
      · exact Prod.ext ((add_zero _).trans (one m).symm) ((add_zero _).trans (two m').symm)
theorem body_show (ne : n ≠ 2) (h : (p.map (·.1)).find? (· matches .packed _) = some (.packed n)) (sm : Same t i b p)
    (v : Van (openedIn t n, 0) b.covered) : p.body t i = { toCoordinator := p.toCoordinator, covered := b.covered } := by
  unfold Parts.body; erw [find_packed h sm]
  split
  · rename_i e; cases e; exact (ne rfl).elim
  · rename_i e; cases e
    simp only [packing, ne_eq, ne, not_false_eq_true, if_true, List.map_cons, List.map_nil, List.headD_cons]
    rw [Byte.unpack_pack, span_one]; exact congrArg (fun x => ({ toCoordinator := p.toCoordinator, covered := x } : Message G)) v.cut.symm
  · rename_i e; exact (e _ _ rfl).elim
theorem body_told (h : ∀ x ∈ p, x.1 ≠ .packed 2) : (p.body t i).toCoordinator = p.toCoordinator := by
  unfold Parts.body; split
  · rename_i e; exact (h _ (List.mem_of_find?_eq_some e) rfl).elim
  · rfl
  · rfl
theorem van_showing {r l} (h : l.length ≤ n) (m) : Van (n, 0) (covered t i r m l o) := fun e =>
  ⟨fun u => by simp only [covered, ofP]; rw [List.getElem?_eq_none (h.trans u)]; rfl, fun _ => rfl⟩
theorem van_said (ok : Packed.Ok t) (lo : 3 ≤ n) (hi : n ≤ 11) (go : 4 ≤ n → Test t γ 3) :
    Van (openedIn t n, 0) ((sentAt t γ i n).body o).covered ∧ ((sentAt t γ i n).body o).deal = 0 := by
  rcases lo.eq_or_lt with rfl | lo
  · exact ⟨van_showing (by simp [showsAt, roots]) _, rfl⟩
  have len := ((shapes G t ok γ (go lo)).lengths.1 n (mem_Icc.2 ⟨by omega, hi⟩)).le
  rcases hi.eq_or_lt with rfl | hi
  · exact ⟨van_showing len _, rfl⟩
  · rw [sentAt_show lo hi]; exact ⟨van_showing len _, by dsimp only; split_ifs <;> rfl⟩
theorem gives_off (ok : Packed.Ok t) (h : MoulinHelped.RoundLog G) (B : Party G → Message G) {d x c} (hj : j ∈ dealtTo t d) (q : Bool) (lt : x < c)
    (two : n = 2 → ∀ i ∈ t.parties, ∃ o, (B i).deal d = entry t i o d) (off : x ∉ gotAt t j n (d, q, c)) : h.gives t n B d j x = 0 := by
  simp only [gotAt, List.mem_filter, List.mem_range, lt, true_and, decide_eq_true_eq] at off
  simp only [RoundLog.gives]
  by_cases e : n = 2 <;> simp only [e, if_true, if_false] at off ⊢
  · refine sum_eq_zero fun i hi => ?_
    obtain ⟨o, u⟩ := two e i hi
    dsimp only; rw [u, entry]; simp only [cut, if_neg fun v => off (told_opened v)]; simp; exact mul_zero _
  · have z : j ∈ ((dealtTo t d).rotate x).take t.f := by
      have := (List.mem_rotate (n := x)).2 hj
      rw [← List.take_append_drop t.f ((dealtTo t d).rotate x), List.mem_append] at this
      exact this.resolve_right off
    have k1 := (sized ok).sizes.2.1
    simp only [ofP, give_eq]
    cases d <;> simp [givenAt_zero ok.setup ok _ _ _ _ z, show 1 ≤ t.slots by omega]
theorem packed_fields (hk : t.slots ≠ 0) (lo : 1 ≤ n) (hi : n ≤ 10) :
    (t.rounds.getD n []).find? (· matches .packed _) = some (.packed (n + 1)) := by
  obtain ⟨S, key, K, k, w, T, rfl⟩ := Task.packed hk
  interval_cases n <;> rfl

theorem padded_off {f m x} (h : j ∉ t.dealers) : o.padded t j f m x = 0 := by
  have : j ∉ t.dealers.toFinset := mt List.mem_toFinset.1 h
  funext e; simp [PartyState.padded, cut, weightIn, padOver, this]
theorem fits_packed (F : Facts) (ok : Packed.Ok t) (b : Batch t) (hj : j ∈ t.parties) {l s f} (e : (t.plan.party t j).after (heardOf l) = .send s f)
    (one : 1 ≤ l.length) (o) : (Fits t j (t.rounds.getD l.length []) (s.body o) ∧
      ((∀ f ∈ t.rounds.getD l.length [], ¬ Pure.Lists f) → (s.body o).entry j = 0)) ∧ (l.length = 6 → j ∉ t.dealers → (s.body o).sum = 0) := by
  have lists := F.listsFit G t j l s f ok.setup b hj e
  obtain ⟨lt, -, rfl⟩ := Call.stage_fly stages ok e
  generalize Call.replyOf l = γ, l.length = n at *
  refine ⟨?_, by rintro rfl h; exact padded_off h⟩
  have plain {X} {b : Message G} (s : (X.findSome? sumAt).elim (b.sum = 0) fun x => Van (Form.span x) b.sum) (z : b.entry j = 0) :
      Fits t j X b ∧ ((∀ f ∈ X, ¬ Pure.Lists f) → b.entry j = 0) :=
    ⟨⟨s, fun f _ _ _ => by rw [z]; split_ifs; exacts [van_zero _, rfl]⟩, fun _ => z⟩
  have listed {X : Field G} {s : Outgoing G (PartyState G)} {x u v} (q : s = Packed.listSent j u v x) (hu : j ∈ X.senders t ↔ j ∈ u) (hX : Pure.Lists X) (hs : sumAt X = none)
      (w : s.lists → ∃ Y ∈ [X], Pure.Lists Y ∧ j ∈ Y.senders t ∧ ∀ o, cut (Form.span (Y.entry t j)) ((s.body o).entry j) = (s.body o).entry j) :
      Fits t j [X] (s.body o) ∧ ((∀ f ∈ [X], ¬ Pure.Lists f) → (s.body o).entry j = 0) := by
    refine ⟨⟨by simp only [List.findSome?_cons, hs, List.findSome?_nil, q]; rfl, fun f' m _ _ => ?_⟩, fun u => absurd hX (u X (List.mem_singleton_self _))⟩
    cases List.mem_singleton.1 m
    split_ifs with c
    · obtain ⟨Y, m, -, -, w⟩ := w (by rw [q]; exact decide_eq_true (hu.1 c))
      cases List.mem_singleton.1 m; exact van_of_cut (w o)
    · rw [q]; exact if_neg (mt hu.2 c)
  obtain ⟨S, key, K, k, w, T, rfl⟩ := Task.packed ok.packed
  interval_cases n
  iterate 5 exact plain rfl rfl
  · exact plain (van_padded o _ _ _ _ le_rfl) rfl
  iterate 4 exact plain rfl rfl
  · exact listed rfl List.mem_toFinset.symm trivial rfl lists
  · exact plain ((van_cut _ _).mono (by show 16 * (_ : ℕ) - 16 ≤ 16 * _ - 16 + 0; exact le_rfl) le_rfl) rfl
  · exact listed rfl List.mem_toFinset.symm trivial rfl lists
  · exact plain ((van_cut _ _).mono (by show 16 * (Plan.k2 _ + 1) - 16 ≤ 16 * Plan.k2 _ + 0; omega) le_rfl) rfl
  · exact listed rfl List.mem_toFinset.symm trivial rfl lists
  · exact listed rfl mem_olds trivial rfl lists
  · exact plain rfl rfl

end MoulinHelped.ByteBlame.Road.Empty
