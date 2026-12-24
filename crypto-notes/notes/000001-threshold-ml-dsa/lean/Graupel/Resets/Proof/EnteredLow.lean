import Graupel.Resets.Proof.Boxes
import Graupel.Resets.Proof.MemoryGood
/-! # The record of the gate agrees with the rules' memory -/
noncomputable section
namespace Graupel.Resets.Wide.Entry
open Classical Finset Function Common Graupel.Proof Graupel.Falls
open Graupel.Falls.Gate (edgeOf edge_inj)
variable {E : Evaluator} (op : Party → Seed → Digest → Attempt → Opener) (P : Setting E)

/-- The invariant, where op gives the true openers of the commitments to w. -/
structure Low (m : Memory E) (γ : Gate.Record) : Prop where
  good : Good P m
  calm : ¬ γ.bad
  opener : ∀ {j B a u}, m.at' j B a = some u → ∀ o ∈ m.opener u.2.1, o = op j u.1.s (B.rid P) a
  sent : ∀ z ∈ γ.sent, ∃ W : Content E, W.view P = z.1 ∧ (m.sent (z.2, W)).isSome
  star : ∀ d i, ∀ y ∈ γ.star d i, ∃ W : Content E, ∃ b ∈ m.bound (i, W.toFixed), W.view P = d ∧ (m.sent (i, W)).isSome ∧
    y = (P.honest W.t.signers, fun a => if a ∈ W.I then some (op i b.1 (W.rid P) a) else none)
  read : ∀ e, γ.read e → ∃ k, e = edgeOf e.2.1 e.2.2 k ∧ (e.2.1, k) ∈ γ.sent
  free : ∀ d j a, (γ.freed d j a).isSome → ∃ W : Content E, W.view P = d ∧ m.settled (W.toFixed, a) = some W ∧
    ∃ u ∈ m.at' j W.toFixed a, m.opened u.2.1
  frees : ∀ {j} {W : Content E} {a u}, m.at' j W.toFixed a = some u → m.opened u.2.1 → m.settled (W.toFixed, a) = some W →
    γ.freed (W.view P) j a = some (op j u.1.s (W.rid P) a)
/-- The step learns true openers alone. -/
def Learns (m m' : Memory E) : Prop :=
  ∀ {j B a u}, m'.at' j B a = some u → ∀ o ∈ m'.opener u.2.1, o ∈ m.opener u.2.1 ∨ o = op j u.1.s (B.rid P) a
/-- The step opens no commitment to w. -/
def Shut (m m' : Memory E) : Prop := ∀ {j B a u}, m'.at' j B a = some u → m'.opened u.2.1 → m.opened u.2.1
variable {op P} {m m' : Memory E} {γ : Gate.Record}

theorem low_start : Low op P (.start : Memory E) .start := ⟨good_start, nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩
theorem stands {α β : Type} {f f' : α → Option β} (h : Stands f f') {z} (e : (f z).isSome) : (f' z).isSome :=
  let ⟨v, q⟩ := Option.isSome_iff_exists.1 e; Option.isSome_of_mem (h z v q)
theorem sent_view (G : Good P m) {j W} (e : (m.sent (j, W)).isSome) : W ∈ m.views := (G.chain.asked (G.chain.sent e)).1
theorem settled_view (G : Good P m) {B a W} (e : m.settled (B, a) = some W) : W ∈ m.views :=
  let ⟨_, _, _, ⟨k, u⟩, all, _⟩ := G.pads.settled e; (G.chain.asked (all k u)).1
/-- A commitment whose opener was known before a step was made before it. -/
theorem at'_back (G : Good P m) (s : Step P m m') {j B a u} (e : m'.at' j B a = some u) (o : (m.opener u.2.1).isSome) :
    m.at' j B a = some u := by
  rcases G.seals.owns _ o with ⟨_, _, -, q⟩ | ⟨j', B', a', u', q, q'⟩
  · exact absurd rfl (at'_kind e q)
  · obtain ⟨rfl, rfl, rfl⟩ := at'_inj (G.step s) ((G.grows s).at' q) e q'
    exact q.trans (((G.grows s).at' q).symm.trans e)
theorem Low.opener' (h : Low op P m γ) (s : Step P m m') (t : Learns op P m m') {j B a u} (e : m'.at' j B a = some u) :
    ∀ o ∈ m'.opener u.2.1, o = op j u.1.s (B.rid P) a := fun o q =>
  (t e o q).elim (fun q => h.opener (at'_back h.good s e (Option.isSome_of_mem q)) o q) id
theorem Low.frees' (h : Low op P m γ) (s : Step P m m') {j} {W : Content E} {a u} (e : m'.at' j W.toFixed a = some u)
    (o : m.opened u.2.1) (q : m'.settled (W.toFixed, a) = some W) : γ.freed (W.view P) j a = some (op j u.1.s (W.rid P) a) := by
  have e' := at'_back h.good s e (h.good.seals.opened _ o)
  obtain ⟨W', c⟩ := Option.isSome_iff_exists.1 (h.good.seals.w e' o)
  obtain rfl : W' = W := Option.some.inj (((h.good.grows s).settled _ _ c).symm.trans q)
  exact h.frees e' o c
/-- A step that the record of the gate does not see. -/
theorem Low.mild (h : Low op P m γ) (s : Step P m m') (t : Learns op P m m') (o : Shut m m') : Low op P m' γ :=
  have w := h.good.grows s
  ⟨h.good.step s, h.calm, h.opener' s t, fun z u => (h.sent z u).imp fun _ c => ⟨c.1, stands w.sent c.2⟩,
    fun d i y u => let ⟨W, b, e, c, c', q⟩ := h.star d i y u; ⟨W, b, w.bound _ _ e, c, stands w.sent c', q⟩, h.read,
    fun d j a u => let ⟨W, c, c', v, e, q⟩ := h.free d j a u; ⟨W, c, w.settled _ _ c', v, w.at' e, w.opened _ q⟩,
    fun e q c => h.frees' s e (o e q) c⟩
/-- The true opener of one commitment is noted. -/
theorem true_update (G : Good P m') {j B a u} (e : m'.at' j B a = some u)
    (q : m'.opener = update m.opener u.2.1 (some (op j u.1.s (B.rid P) a))) : Learns op P m m' := fun {j' B' a' u'} e' o c => by
  by_cases z : u'.2.1 = u.2.1
  · obtain ⟨rfl, rfl, rfl⟩ := at'_inj G e' e z
    obtain rfl : u' = u := Option.some.inj (e'.symm.trans e)
    rw [q, update_self] at c
    exact .inr (Option.some.inj c).symm
  · exact .inl (by rwa [q, update_of_ne z] at c)
/-- A commitment to w is opened, and its opener is freed. -/
theorem Low.unseal (h : Low op P m γ) {j} {W : Content E} {a u} (e : m.at' j W.toFixed a = some u) (n : ¬ m.opened u.2.1)
    (q : m.settled (W.toFixed, a) = some W) : Low op P (m.opens u.2.1 (op j u.1.s (W.rid P) a))
      (γ.release (W.view P) j a (op j u.1.s (W.rid P) a)) := by
  have s : Step P m (m.opens u.2.1 (op j u.1.s (W.rid P) a)) := .unseal _ e n q fun o c => (h.opener e o c).symm
  have w := h.good.grows s
  have at1 (d j' a') : (γ.release (W.view P) j a (op j u.1.s (W.rid P) a)).freed d j' a' =
      if d = W.view P ∧ j' = j ∧ a' = a then some (op j u.1.s (W.rid P) a) else γ.freed d j' a' := by
    simp only [Gate.Record.release]
    by_cases h1 : d = W.view P <;> by_cases h2 : j' = j <;> by_cases h3 : a' = a <;> simp [h1, h2, h3]
  have new : ¬ (γ.freed (W.view P) j a).isSome := fun c => by
    obtain ⟨W', c1, c2, u', c3, c4⟩ := h.free _ j a c
    obtain rfl := h.good.chain.views _ (settled_view h.good c2) _ (settled_view h.good q) c1
    exact n (Option.some.inj (c3.symm.trans e) ▸ c4)
  refine ⟨h.good.step s, by simp [Gate.Record.release, h.calm, new], h.opener' s (true_update (h.good.step s) e rfl), h.sent, h.star,
    h.read, fun d j' a' c => ?_, fun {j' W' a' u'} e' o c => ?_⟩
  · rw [at1] at c; split_ifs at c with z
    · obtain ⟨rfl, rfl, rfl⟩ := z; exact ⟨W, rfl, q, u, e, update_self ..⟩
    · obtain ⟨W', c1, c2, u', c3, c4⟩ := h.free d j' a' c; exact ⟨W', c1, c2, u', c3, w.opened _ c4⟩
  · rw [at1]; split_ifs with z
    · obtain ⟨z, rfl, rfl⟩ := z
      obtain rfl := h.good.chain.views _ (settled_view h.good c) _ (settled_view h.good q) z
      rw [Option.some.inj (e'.symm.trans e)]
    · refine h.frees e' (by_contra fun o' => z ?_) c
      have : u'.2.1 = u.2.1 := by_contra fun v => o' (by simpa only [Memory.opens, update_of_ne v] using o)
      obtain ⟨rfl, v, rfl⟩ := at'_inj h.good e' e this
      exact ⟨by rw [Option.some.inj (c.symm.trans (v ▸ q))], rfl, rfl⟩

/-! ## Messages -/
theorem Low.known (h : Low op P m γ) {d i k} (r : γ.read (edgeOf d i k)) : (d, k) ∈ γ.sent :=
  let ⟨_, e, q⟩ := h.read _ r; (edge_inj e).2.2 ▸ q
section
variable {W : Content E} (view : W ∈ m.views) (tidy : (∀ k ∈ P.honest W.t.signers, (m.sent (k, W)).isSome) → m.Shown P W)
include view tidy
/-- Once all honest signers have sent on W, their openers are freed. -/
theorem Low.all_freed (h : Low op P m γ) {i b} (e : m.bound (i, W.toFixed) = some b) (own : (m.sent (i, W)).isSome)
    (known : ∀ k ∈ (P.honest W.t.signers).erase i, (W.view P, k) ∈ γ.sent) :
    ∀ a ∈ W.I, γ.freed (W.view P) i a = some (op i b.1 (W.rid P) a) := fun a u => by
  obtain ⟨q, all⟩ := tidy (fun k c => by
    by_cases d : k = i
    · exact d ▸ own
    obtain ⟨W', r, r'⟩ := h.sent _ (known k (mem_erase.2 ⟨d, c⟩))
    exact h.good.chain.views _ (sent_view h.good r') _ view r ▸ r') a u
  obtain ⟨y, c, o⟩ := all i (h.good.signer e).1
  obtain ⟨n, v⟩ := (at'_data c).2.2.2.1
  rw [h.frees c o q, Option.some.inj (e.symm.trans v)]
/-- A signer that has sent may show its values. -/
theorem Low.show (h : Low op P m γ) {j} (s : (W.view P, j) ∈ γ.sent) (k) : Low op P m (γ.show (edgeOf (W.view P) k j)) := by
  unfold Gate.Record.show; split_ifs with r
  · exact h
  refine { h with calm := ?_, read := fun e u => ?_ }
  · simp only [h.calm, Bool.false_or, decide_eq_true_eq]
    rintro ⟨y, u, ⟨j', -, v, all⟩, a, a1, a2⟩
    obtain ⟨W', b, e, d, c, rfl⟩ := h.star _ _ y u
    obtain rfl := h.good.chain.views _ (sent_view h.good c) _ view d
    obtain rfl := (edge_inj v).2.2
    have := h.all_freed view tidy e c fun k' q => by
      by_cases z : k' = j
      · exact z ▸ s
      · exact h.known (all k' (mem_erase.2 ⟨z, q⟩))
    by_cases z : a ∈ W'.I
    · exact a2 ((this a z).trans (if_pos z).symm)
    · simp [z] at a1
  · by_cases z : e = edgeOf (W.view P) k j
    · subst z; exact ⟨j, rfl, s⟩
    · exact h.read e (by simpa [update_of_ne z] using u)
theorem Low.shows {j} : ∀ (L : List Party) {γ : Gate.Record}, Low op P m γ → (W.view P, j) ∈ γ.sent →
    Low op P m (L.foldl (fun s k => s.show (edgeOf (W.view P) k j)) γ)
  | [], _, h, _ => h
  | k :: L, _, h, u => Low.shows L (h.show view tidy u k) ((Gate.show_sent ..).symm ▸ u)
/-- The first message of j on W. -/
theorem Low.post (h : Low op P m γ) {j b} (e : m.bound (j, W.toFixed) = some b) (own : (m.sent (j, W)).isSome)
    (new : (W.view P, j) ∉ γ.sent) : Low op P m (γ.post (W.view P) j (P.honest W.t.signers) W.I
      fun a => if a ∈ W.I then op j b.1 (W.rid P) a else 0) := by
  have sent : ∀ z ∈ (W.view P, j) :: γ.sent, ∃ V : Content E, V.view P = z.1 ∧ (m.sent (z.2, V)).isSome :=
    List.forall_mem_cons.2 ⟨⟨W, rfl, own⟩, h.sent⟩
  have read (e) (r : γ.read e) : ∃ k, e = edgeOf e.2.1 e.2.2 k ∧ (e.2.1, k) ∈ (W.view P, j) :: γ.sent :=
    (h.read e r).imp fun _ c => ⟨c.1, List.mem_cons_of_mem _ c.2⟩
  unfold Gate.Record.post; dsimp only
  split_ifs with q
  · refine { h with calm := by simp [h.calm, new], sent := sent, read := read, star := fun d i y u => ?_ }
    by_cases z : d = W.view P
    · subst z
      by_cases z' : i = j
      · subst z'
        simp only [update_self, Option.mem_def, Option.some.injEq] at u
        exact ⟨W, b, e, rfl, own, u.symm.trans (Prod.ext rfl (funext fun a => by by_cases z : a ∈ W.I <;> simp [z]))⟩
      · exact h.star _ i y (by simpa [update_of_ne z'] using u)
    · exact h.star d i y (by simpa [update_of_ne z] using u)
  · refine { h with calm := ?_, sent := sent, read := read }
    simp only [h.calm, new, decide_false, Bool.false_or, decide_eq_true_eq]
    rintro ⟨a, u, n⟩
    refine n ((h.all_freed view tidy e own (fun k v => h.known (i := j) ?_) a u).trans (by rw [if_pos u]))
    exact by_contra fun n => q ⟨k, v, n⟩
end
end Graupel.Resets.Wide.Entry
