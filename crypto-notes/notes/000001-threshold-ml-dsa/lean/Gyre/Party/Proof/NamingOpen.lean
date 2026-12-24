import Gyre.Party.Proof.NamingEnter
import Gyre.Party.Proof.NamingVote
/-! # Naming: decoding and openings -/
noncomputable section
namespace Gyre.Party.Naming
open Common Classical Polynomial
open Gyre.Engine (Plan)
variable {w : World} {c d : Lead} {M : Plan Two} {a : Answers}

theorem honest_many {C : List ℕ} {α : Type} {l : List (ℕ × α)} (nd : (l.map (·.1)).Nodup) (p : ℕ × α → Bool) (h : ∀ x ∈ l, x.1 ∉ C → p x) :
    l.length ≤ (l.filter p).length + C.length := by
  have := (List.Nodup.subperm (nd.sublist ((List.filter_sublist (p := fun x => !p x)).map _)) fun j hj => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hj
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hx
    by_contra e
    simp [h x h1 e] at h2 : (List.map (·.1) _).Subperm C).length_le
  rw [List.length_map] at this
  rw [List.length_eq_length_filter_add p]; omega
/-- Curves through `f + 1` true vectors hold true vectors alone. -/
theorem curves_true {f : ℕ} {v : List Two} (low : ∀ x ∈ v, x.1.natDegree ≤ f) {l h : List (ℕ × List Fq)} (on : OnCurves f v.length l)
    (nd : (h.map (·.1)).Nodup) (many : f < h.length) (hh : ∀ x ∈ h, x ∈ l ∧ x.1 < 256 ∧ x.2 = v.map (pt x.1)) {x} (hx : x ∈ l)
    (len : x.2.length = v.length) : x.2 = v.map (pt x.1) := by
  obtain ⟨P, hP⟩ := on
  have pts : Points (h.map (·.1)) := points_of_le nd fun j hj => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hj; exact (hh y hy).2.1
  refine List.ext_getElem (by simpa using len) fun k k1 k2 => ?_
  have hk : k < v.length := len ▸ k1
  have e : P k = v[k].1 := by
    refine eq_of_degree_sub_lt_of_eval_index_eq _ pts.injOn ?_ fun j hj => ?_
    · rw [List.toFinset_card_of_nodup nd, List.length_map]
      exact degree_le_natDegree.trans_lt (by exact_mod_cast ((natDegree_sub_le ..).trans (max_le (hP k hk).1 (low _ (List.getElem_mem hk)))).trans_lt many)
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hj)
      rw [← (hP k hk).2 y (hh y hy).1, (hh y hy).2.2, getD_pt, List.getD_eq_getElem _ _ hk]
  rw [← List.getD_eq_getElem _ 0 k1, (hP k hk).2 x hx, e]; simp [pt]
/-- The answer of an honest member holds its vector. -/
theorem formed_true (ha : Ans d a) {v : List Two} (kind : Fin 256) {tags : ℕ}
    (good : ∀ y ∈ a, y.1 ∉ w.C → ∃ t : Bytes, y.2 = kind :: pack (v.map (pt y.1)) ++ t ∧ t.length = tags) :
    ∃ l, d.formed a kind.val v.length tags = d.name l ∧ ∀ j ∈ l, j ∈ d.members ∧ j ∈ w.C := by
  refine ⟨_, rfl, fun j hj => ?_⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hj
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hy
  refine ⟨ha.1.2 _ (List.mem_map_of_mem h1), by_contra fun hC => ?_⟩
  obtain ⟨t, e1, e2⟩ := good y h1 hC
  have u : unpack y.2 1 v.length = some (v.map (pt y.1)) := by simpa [e1] using unpack_pack [kind] t (v.map (pt y.1))
  rw [decide_eq_true_eq, Lead.vector, if_pos ⟨by rw [e1, byte_val]; rfl, by simp [e1, e2, pack_length]; omega⟩, u] at h2
  cases h2
/-- The decoder keeps true vectors alone, and all honest ones. -/
theorem decoded_true (hw : w.Fine) (hf : Firm w.O d) (ht : d.task = w.x) (ha : Ans d a) {v : List Two} (low : ∀ x ∈ v, x.1.natDegree ≤ d.batch.f)
    (hv : v.length < 2 ^ 31) (kind : Fin 256) {tags : ℕ}
    (good : ∀ y ∈ a, y.1 ∉ w.C → ∃ t : Bytes, y.2 = kind :: pack (v.map (pt y.1)) ++ t ∧ t.length = tags) {g d'}
    (h : d.decoded w.dec a kind.val v.length tags = some (g, d')) : (∃ l, d' = d.name l ∧ ∀ j ∈ l, j ∈ d.members ∧ j ∈ w.C) ∧
      2 * d.batch.f + 1 ≤ g.length ∧ (g.map (·.1)).Sublist (a.map (·.1)) ∧ ∀ x ∈ g, x.2 = v.map (pt x.1) ∧ ∀ y ∈ a, y.1 = x.1 →
        y.2.length = 1 + packedLen v.length + tags ∧ cut y.2 1 (packedLen v.length) = pack x.2 := by
  obtain ⟨l₀, e₀, h₀⟩ := formed_true ha kind good
  unfold Lead.decoded at h
  rw [e₀] at h
  unfold Lead.vector at h
  generalize hL : (a.filterMap fun x => _ : List (ℕ × List Fq)) = L at h
  obtain ⟨g', e, q⟩ := Option.map_eq_some_iff.1 h
  cases q
  have mem {x} : x ∈ L ↔ ∃ y ∈ a, y.1 = x.1 ∧ y.2.head? = some kind ∧ y.2.length = 1 + packedLen v.length + tags ∧
      unpack y.2 1 v.length = some x.2 := by
    rw [← hL, List.mem_filterMap, byte_val]
    refine exists_congr fun y => and_congr_right fun _ => ?_
    split <;> simp_all [Prod.ext_iff, and_comm]
  have sub : (L.map (·.1)).Sublist (a.map (·.1)) := by
    rw [← hL]; clear * -
    induction a with
    | nil => exact .slnil
    | cons y a ih =>
      rw [List.filterMap_cons]
      split
      · exact ih.cons _
      · rename_i b e
        split at e
        · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e; exact ih.cons₂ _
        · cases e
  have nd := ha.1.nodup.sublist sub
  have ent (j) (hj : j ∈ a.map (·.1)) := hf.entry (hf.members.2 j (ha.1.2 j hj))
  have fine (x) (hx : x ∈ L) : x.1 < 256 ∧ x.2.length = v.length := by
    obtain ⟨y, -, -, -, -, u⟩ := mem.1 hx
    exact ⟨by have := ent _ (sub.subset (List.mem_map_of_mem hx)); omega, (unpack_some u).1⟩
  have hon (y) (hy : y ∈ a) (hC : y.1 ∉ w.C) : (y.1, v.map (pt y.1)) ∈ L := by
    obtain ⟨t, e1, e2⟩ := good y hy hC
    refine mem.2 ⟨y, hy, rfl, by rw [e1]; rfl, by simp [e1, e2, pack_length]; omega, ?_⟩
    simpa [e1] using unpack_pack [kind] t (v.map (pt y.1))
  have tru (x) (hx : x ∈ L) (hC : x.1 ∉ w.C) : x.2 = v.map (pt x.1) := by
    obtain ⟨y, hy, e1, -⟩ := mem.1 hx
    exact congrArg Prod.snd (List.inj_on_of_nodup_map nd hx (hon y hy (e1 ▸ hC)) e1.symm) |>.trans (by rw [e1])
  obtain ⟨D1, D2⟩ := hw.dec _ _ L nd fine hf.big.2.2.1 hv
  obtain ⟨g1, g2, g3⟩ := D1 g e
  have few : w.C.length ≤ d.batch.f := by rw [hf.f, ht]; exact hw.few
  let T (x : ℕ × List Fq) : Bool := x.2 = v.map (pt x.1)
  have ng := nd.sublist (g1.map _)
  have all (x) (hx : x ∈ g) : x.2 = v.map (pt x.1) := curves_true low g3 (h := g.filter T) (ng.sublist (List.filter_sublist.map _))
    (by have := honest_many ng T fun y hy hC => decide_eq_true (tru y (g1.subset hy) hC); omega)
    (fun y hy => ⟨(List.mem_filter.1 hy).1, (fine y (g1.subset (List.mem_filter.1 hy).1)).1, of_decide_eq_true (List.mem_filter.1 hy).2⟩) hx
    (fine x (g1.subset hx)).2
  have many : 2 * d.batch.f + 1 ≤ (L.filter T).length := by
    have := (g1.filter T).length_le
    rw [List.filter_eq_self.2 fun x hx => decide_eq_true (all x hx)] at this; omega
  have eq : g = L.filter T := Option.some.inj (e.symm.trans (D2 _ List.filter_sublist many
    (by have := honest_many nd T fun y hy hC => decide_eq_true (tru y hy hC); omega)
    ⟨fun k => (v.getD k 0).1, fun k hk => ⟨by dsimp only; rw [List.getD_eq_getElem _ _ hk]; exact low _ (List.getElem_mem hk), fun x hx => by
      rw [of_decide_eq_true (List.mem_filter.1 hx).2, getD_pt]⟩⟩
    fun x hx on => List.mem_filter.2 ⟨hx, decide_eq_true (curves_true low on (h := L.filter T) (nd.sublist (List.filter_sublist.map _)) (by omega)
      (fun y hy => ⟨List.mem_cons_of_mem _ hy, (fine y (List.mem_filter.1 hy).1).1, of_decide_eq_true (List.mem_filter.1 hy).2⟩)
      (List.mem_cons_self ..) (fine x hx).2)⟩))
  refine ⟨⟨_, name_append .., fun j hj => (List.mem_append.1 hj).elim (h₀ j) fun hj => ?_⟩, g2, (g1.map _).trans sub, fun x hx => ⟨all x hx, fun y hy e1 => ?_⟩⟩
  · obtain ⟨h1, h2⟩ := List.mem_filter.1 hj
    refine ⟨ha.1.2 j h1, by_contra fun hC => ?_⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h1
    exact of_decide_eq_true h2 (List.mem_map.2 ⟨_, eq ▸ List.mem_filter.2 ⟨hon y hy hC, decide_eq_true rfl⟩, rfl⟩)
  · obtain ⟨y', hy', e2, -, e3, e4⟩ := mem.1 (g1.subset hx)
    obtain rfl := List.inj_on_of_nodup_map ha.1.nodup hy hy' (e1.trans e2.symm)
    exact ⟨e3, (unpack_some e4).2.1.symm⟩
/-- With `f` true vectors of others, a member opens the true values if enough members vouch for their points. -/
theorem opened_eq {y : Member} {r : Run} {v : List Two} {base : List ℕ} (hb : Among base r.members) (hr : ∀ j ∈ r.members, 1 ≤ j ∧ j ≤ 128)
    (hy : y.me < 256) (h2 : base.length = y.task.who.f) (h3 : y.me ∉ base) (low : ∀ x ∈ v, x.1.natDegree ≤ y.task.who.f) (kind tail) :
    let pre := putParties base ++ base.flatMap fun j => pack (v.map (pt j))
    y.opened w.O r kind (v.map (pt y.me)) (pre ++ tail) = (Member.proofs r (pre ++ tail) pre.length).bind fun l =>
      if 2 * y.task.who.f + 1 ≤ 1 + l.countP fun x => decide (y.Vouched w.O x.1 x.2 (y.statement w.O r kind (w.O.digest 19 (pack (v.map (pt x.1))))))
      then some (v.map (pt 0)) else none := by
  intro pre
  have s3 (j) (hj : j ∈ base) : 0 < j ∧ j < 256 ∧ j ∈ r.members := by have := hr j (hb.2 j hj); exact ⟨by omega, by omega, hb.2 j hj⟩
  have s1 : base.length ≤ 128 := by simpa [upTo] using (hb.nodup.subperm fun j hj => (mem_upTo.2 (hr j (hb.2 j hj)) : j ∈ upTo 128)).length_le
  have each : ∀ x ∈ base, (pack (v.map (pt x))).length = packedLen v.length := fun x _ => by simp [pack_length]
  have hlen : pre.length = 1 + base.length + base.length * packedLen v.length := by
    rw [List.length_append, length_putParties, length_flatMap_const _ _ _ each]; ring
  have hp := parties_putParties [] (base.flatMap (fun j => pack (v.map (pt j))) ++ tail) (by omega) hb.1 s3
  rw [List.nil_append, ← List.append_assoc, List.length_nil] at hp
  have hu := mapM_some (fun k => unpack (pre ++ tail) (1 + base.length + k * packedLen v.length) v.length)
      (fun k => v.map (pt (base.getD k 0))) (List.range base.length) fun k hk => by
    have hk := List.mem_range.1 hk
    have hc := cut_flatMap _ _ base each (putParties base) tail k hk
    rw [length_putParties, mul_comm] at hc
    have := unpack_pack_at _ _ (v.map (pt base[k])) (by rw [List.length_map]; exact hc) (by
      rw [List.length_append, hlen]; have := Nat.mul_le_mul_right (packedLen v.length) hk.le; omega)
    rw [List.getD_eq_getElem _ _ hk]
    simpa [pre] using this
  have hv : (List.range base.length).map (fun k => v.map (pt (base.getD k 0))) ++ [v.map (pt y.me)] =
      (base ++ [y.me]).map fun a => v.map (pt a) := by
    rw [List.map_append]; congr 1
    apply List.ext_getElem (by simp)
    intro k k1 _
    have : k < base.length := by simpa using k1
    simp [this]
  have pts : Points (base ++ [y.me]) := points_of_le (by
      rw [List.nodup_append]; exact ⟨hb.nodup, by simp, fun a ha b hb e => h3 (by simp at hb; exact hb ▸ e ▸ ha)⟩)
    fun a ha => (List.mem_append.1 ha).elim (fun ha => (s3 a ha).2.1) fun ha => List.mem_singleton.1 ha ▸ hy
  have ht := through_pt pts (v := v) fun a ha => by have := low a ha; simp [h2]; omega
  rw [hlen]
  simp only [Member.opened, ← h2, List.length_map, show parties (pre ++ tail) 0 r.members = some base from hp, hu, hv, ht, h3,
    Option.bind_eq_bind, Option.bind_some, ne_eq, not_true_eq_false, or_self, if_false]
/-- A message with tags brings each honest member from the node of `d` into the node `N` with the view `V`. -/
def World.Brings (w : World) (d : Lead) (M : Plan Two) (V : Bytes) (N : Plan Two) (i : ℕ) (m : Bytes) : Prop :=
  ∀ y coins z, w.At d M i (bare y) → w.take i coins y m = .ok z → w.Is d.batch i y ∧ ∃ r : Run, r.members = d.members ∧
    r.got.length = d.members.length ∧ r.vote = .none ∧ r.view = V ∧ r.locked = d.locked ∧ r.shown = d.shown ∧
    z = y.enter w.O w.E w.Ends (some { w.me i with fresh := coins }) ⟨[], []⟩ r (N.map (pt i))
theorem tagged_moves (hw : w.Fine) {X : Lead} (hX : w.Beside d X) {N : Plan Two} (hs : X.shown = d.shown) (h0 : d.locked = false → d.shown = 0)
    (h3 : d.locked = true → 3 ≤ d.log.length) (low : (N.map Prod.fst).Low d.batch.f) (gram : Gram w.x d.locked N) (tag : tagOf N ∈ [3, 4, 5, 7])
    {own : List Bytes} (hv : X.vouched.1 = d.log.length) (ho : own.length = d.members.length ∧ ∀ b ∈ own, X.vouched.2.2 ≤ b.length) (kind : Fin 256)
    (h : ∀ i ∈ d.members, i ∉ w.C → let m (tail : Bytes) := kind :: (own.getD (d.members.idxOf i) []).take X.vouched.2.2 ++ tail
      (∀ tail, w.Brings d M X.view N i (m tail)) ∧
      ∀ g : List (ℕ × Bytes), (g.map (·.1)).Sublist (X.vouched.2.1.map (·.1)) → w.x.who.T ≤ g.length →
        (∀ a ∈ g, a.2.length = sigBytes ∧ ∃ y, (a.1, y) ∈ X.vouched.2.1 ∧ w.x.who.signed w.O a.1 "gyre/statement" y a.2) →
        ∀ y coins err, w.At d M i (bare y) → w.take i coins y (m (putParties (g.map (·.1)) ++ g.flatMap (·.2))) = .error err →
          err ≠ .tooFew ∧ err ≠ .notApproved) :
    w.Moves d M ((X.enter w.H w.E (N.map Prod.snd)).send [kind] own .running).2 := by
  obtain ⟨set, e⟩ := lead_enter (w := w) (d := X) N (by rw [hX.locked, hs]; exact h0)
  rw [e, hX.locked, hs]
  generalize hY : ({ X with plan := _, locked := _, shown := _, set } : Lead) = Y
  have f : Firm w.O Y := hY ▸ { hX.form with }
  have l : Y.log = X.log ∧ Y.members = X.members ∧ Y.vouched = X.vouched ∧ Y.task = X.task ∧ Y.batch = X.batch := hY ▸ ⟨rfl, rfl, rfl, rfl, rfl⟩
  have ll : Y.log.length = d.log.length := l.1 ▸ hX.length
  have lm : Y.members = d.members := l.2.1.trans hX.same
  obtain ⟨-, -, m3, m4⟩ := msg_send (d := Y) [kind] own .running 0
  have lk : ∀ K, N = .lock K → tagOf K ∈ [2, 6, 8] ∧ (tagOf K = 2 → w.x.kind ≠ .sign) := by
    rintro K rfl
    have := gram.2.1
    split at this <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢ <;> exact ⟨by omega, fun _ => by first | assumption | omega⟩
  have na : ¬ Asked (Y.send [kind] own .running).2 := fun q => by
    have q4 : tagOf ((settle N).map Prod.snd) = 2 := by subst hY; exact q.2.2.2
    have q3 : w.x.kind = .sign := hX.task ▸ l.2.2.2.1 ▸ q.2.2.1
    rw [tagOf_map] at q4
    cases N <;> first | exact (lk _ rfl).2 q4 q3 | simp [tagOf, settle] at tag q4
  have step (i) (hi : i ∈ d.members) (hC : i ∉ w.C) (tail) : w.Step i (w.At d M i) (kind :: (own.getD (d.members.idxOf i) []).take X.vouched.2.2 ++ tail)
      (w.At (Y.send [kind] own .running).2 (settle N) i) (w.Good (Y.send [kind] own .running).2 (settle N) i)
      (w.Certifies (Y.send [kind] own .running).2 (settle N) i) := fun y coins rep z hy ht => by
    obtain ⟨hI, r, r1, r2, r3, r4, r5, r6, e⟩ := (h i hi hC).1 tail y coins _ hy ht
    have := entered (c := (Y.send [kind] own .running).2) (N := N) hw (hX.task ▸ hX.form.valid) (r := r) (l.2.2.2.2 ▸ hX.batch ▸ hI)
      (l.2.2.2.1.trans hX.task) rfl f.members.nodup (lm ▸ hi) (r1.trans lm.symm) (lm ▸ r2) r3
      ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false] at tag ⊢; omega, fun K e => (lk K e).1⟩ (hY ▸ r4) (hY ▸ r5 ▸ rfl) (hY ▸ r5 ▸ r6 ▸ rfl) coins ⟨[], []⟩
    rw [← e] at this
    exact ⟨this.1, fun _ => this.2.1, this.2.2⟩
  refine ⟨hY ▸ hX.fair, .inr ⟨settle N, ⟨l.2.2.2.2.trans hX.batch, lm ▸ .refl _, hY ▸ hX.seen, hY ▸ hX.sent, hY ▸ hX.away, hY ▸ hX.behind,
    hY ▸ hX.side, fun k hk i => ((msg_send ..).2.1 k (ll ▸ hk)).trans ((show msg Y k i = msg X k i by unfold msg; rw [l.1, l.2.1]).trans (hX.old k hk i))⟩,
    .inl ⟨ll ▸ m3, ⟨l.2.2.2.1.trans hX.task, f.sends (hY ▸ hX.side) (hY ▸ hX.noGifts) (hY ▸ hX.tested) nofun nofun (.inr (lm ▸ ho.1))
      (.inr ⟨by rw [l.2.2.1, ll, hv], lm ▸ ho.1, l.2.2.1 ▸ ho.2⟩) (fun q => absurd q na), nofun, fun _ => ⟨hY ▸ rfl, ?_, ?_, ?_, nofun, ?_⟩,
      fun q => absurd rfl q, nofun, l.2.2.1 ▸ hX.statements, fun _ _ _ i hi hC e he => ?_, fun q => absurd q na⟩, fun i hi hC => ?_⟩⟩⟩
  · rw [show (Y.send [kind] own .running).2.batch = d.batch from l.2.2.2.2.trans hX.batch]
    cases N <;> exact low
  · rw [← hY]
    cases N <;> first | (simp only [settle, tagOf, Lead.send]; simpa using gram) | skip
    simpa [settle, tagOf, Lead.send] using gram.2.2
  · intro v k q
    cases N <;> first | (simp [tagOf] at tag; done) | cases q
    simpa [tagOf] using (lk _ rfl).1
  · rw [← hY]
    intro q
    have q' : d.locked = false := by simp only [Lead.send, Bool.or_eq_false_iff] at q; exact q.1
    show shownOn N d.locked d.shown = 0
    cases N <;> simp [shownOn, q', h0 q']
  · rw [m4] at he
    cases he
    have hi : i ∈ d.members := lm ▸ hi
    rw [show (Y.send [kind] own .running).2.members = d.members from lm, show (Y.send [kind] own .running).2.vouched = X.vouched from l.2.2.1,
      show (Y.send [kind] own .running).2.task = w.x from l.2.2.2.1.trans hX.task]
    exact ⟨step i hi hC, (h i hi hC).2⟩
  · have := step i (lm ▸ hi) hC ((own.getD (d.members.idxOf i) []).drop X.vouched.2.2)
    rw [List.cons_append, List.take_append_drop] at this
    rwa [← ll, (msg_send ..).1, lm]
end Gyre.Party.Naming
