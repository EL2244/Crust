import Refine.Seed.Proof.BatchTop.RareCells
import Refine.Seed.Proof.BatchTop.TwinsRead

/-! # The cell of a head names the head -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.BatchTop.Proof.Cells

open Aeneas Aeneas.Std varve Classical Common Refine.Seed Refine.Seed.Batch Refine.Seed.BatchTop
open _root_.Seed.Phase (Plan Member Body Ctx Step Inbox Got Post Part Dealing Host Scene Ranks active nameOf runOf frameOf
  countedOf context view catchUp recorded seedsIn keyPair trueDeal trueSlices)
open _root_.Seed.Phase.Real (In)
open _root_.Refine.Seed.Session (parties present packF unpackF)
open _root_.Refine.Seed.SessionTop (Posts Vk Msg Head ofBlock toBlock tabled)
open _root_.Refine.Seed.SessionTop.Proof.Cells (Dec Hit withVals)

variable {st : setup.Setup} {G : Given st}

variable {h : In (frame G).toCore Dig → Dig} {T : Posts} {m m' : Member F (τ G)}
open _root_.Refine.Seed.SessionTop.Proof.Machine (ofBlock_toBlock)
open _root_.Refine.Seed.Batch.Proof (Many Formed)

theorem tabCell_inj {c c' : Dig} {j j' : ℕ} {u v : List ℕ} (hu : ∀ x ∈ u, x < 256) (hv : ∀ x ∈ v, x < 256) {a}
    (e : tabCell G c j u = some a) (e' : tabCell G c' j' v = some a) : c = c' ∧ j % 256 = j' % 256 ∧ u = v := by
  unfold tabCell at e e'
  split_ifs at e e'
  have k := Sum.inl.inj (Sum.inr.inj (Option.some.inj (e.trans e'.symm)))
  refine ⟨congrArg (·.1) k, congrArg (·.2.1.val) k, ?_⟩
  have := congrArg (fun y : Dig × Fin 256 × Head => ofBlock y.2.2.2) k
  dsimp only at this
  rwa [ofBlock_toBlock hu rfl, ofBlock_toBlock hv rfl] at this

/-- The dealing that 3f + 1 rows of values give under the digests ds. -/
def dealOf (h : In (frame G).toCore Dig → Dig) (M : Finset F) (i : F) (ds : List Dig) (l : List F) : Dealing F (τ G) :=
  (digestsOf (plain h) st ds, fun κ y c => if y ∈ shownAt st M i κ then
    l.getD (36 * ((if κ then st.f.val + 1 else 0) + (shownAt st M i κ).idxOf y) + c.val) 0 else 0)
theorem bodyOf_deal (r : Member F (types st)) (i : F) (x : Log.Message) :
    (bodyOf (plain h) st (proc G 0) r .deal i x).1 =
      ((if x.parts.length = st.n.val then unpackF x.body ((3 * st.f.val + 1) * 36) else none).map fun l =>
        .deal (dealOf h (activeOf st r) i x.parts l)).getD (.malformed .deal x.id) := by
  simp only [bodyOf]
  cases (if x.parts.length = st.n.val then unpackF x.body ((3 * st.f.val + 1) * 36) else none) <;> rfl
theorem postIn_eq (c j u) : postIn h m c j u = if 2 + 48 * u.getD 1 0 ≤ u.length ∧ u.getD 0 0 = 18 then
    (if u.getD 1 0 = st.n.val then unpackF (u.drop (2 + 48 * u.getD 1 0)) ((3 * st.f.val + 1) * 36) else none).map fun l =>
      .id (c, j, dealOf h (committee st \ m.out) j (Log.digestsIn u (u.getD 1 0)) l) else none := by
  unfold postIn
  dsimp only
  split
  swap
  · rfl
  have k := bodyOf_deal (h := h) (bare m) j ⟨0, Log.digestsIn u (u.getD 1 0), u.drop (2 + 48 * u.getD 1 0), [], none, false⟩
  unfold plain at k
  rw [k]
  dsimp only
  rw [Batch.Proof.digestsIn_length]
  cases (if u.getD 1 0 = st.n.val then unpackF (u.drop (2 + 48 * u.getD 1 0)) ((3 * st.f.val + 1) * 36) else none) <;> rfl
theorem postIn_some {c j u a} (e : postIn h m c j u = some a) : u.getD 0 0 = 18 ∧ ∃ d, a = .id (c, (j : F), d) := by
  rw [postIn_eq] at e
  obtain ⟨k, e⟩ := Option.ite_none_right_eq_some.1 e
  obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.1 e
  exact ⟨k.2, _, rfl⟩
theorem many (hs : SetupOk st) {X : Finset F} (hX : X.card ≤ st.f.val) : Many st (committee st \ X) := by
  refine ⟨Finset.sdiff_subset, ?_⟩
  have h1 := Finset.le_card_sdiff X (committee st)
  have h3 : (committee st).card = st.n.val := by
    rw [Batch.Proof.committee_eq hs.2.1, Session.Proof.card_committee hs.2.1]
  omega
/-- A head that holds a dealing is the head of that dealing. -/
theorem postIn_head (hs : SetupOk st) {c c' : Dig} {j i : F} {u : List ℕ} {d} (hu : ∀ x ∈ u, x < 256)
    (hX : m.out.card ≤ st.f.val) (hj : j ∈ committee st \ m.out) (e : postIn h m c j.val u = some (.id (c', i, d))) :
    u = dealHead m j d := by
  rw [postIn_eq] at e
  obtain ⟨k, e⟩ := Option.ite_none_right_eq_some.1 e
  obtain ⟨l, hl, e⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨kn, hl⟩ := Option.ite_none_right_eq_some.1 hl
  obtain ⟨-, u2, u3⟩ := Session.Proof.unpackF_some hl
  obtain rfl : _ = d := congrArg (·.2.2) (In.id.inj e)
  rw [ZMod.natCast_zmod_val]
  have hf : Formed st.n.val u := ⟨by omega, .inr kn, k.1⟩
  have ln : (Log.digestsIn u (u.getD 1 0)).length = st.n.val := (Batch.Proof.digestsIn_length ..).trans kn
  have e1 := Batch.Proof.flat_digestsOf (H := plain h) hs ln
  have e2 := Batch.Proof.responses_of hs (many hs hX) hj (digestsOf (plain h) st (Log.digestsIn u (u.getD 1 0))) u2
  refine (Batch.Proof.head_eq hu hf).trans ?_
  exact congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (by rw [k.2, kn]) e1.symm)
    ((u3 fun y hy => hu y (List.mem_of_mem_drop hy)).symm.trans (congrArg packF e2.symm))
theorem postCell_some (c j) {u : List ℕ} (e : u.length < 2 ^ 64) : ∃ a, postCell h m c j u = some a := by
  unfold postCell tabCell
  rw [dif_pos e]
  cases postIn h m c j u <;> exact ⟨_, rfl⟩
theorem postCell_cases {c j u a} (e : postCell h m c j u = some a) :
    (∃ b, postIn h m c j u = some b ∧ a = .inl b) ∨ (tabCell G c j u = some a ∧ ∃ b, a = .inr b) := by
  unfold postCell at e
  rcases k : postIn h m c j u with _ | b <;> rw [k] at e
  · refine .inr ⟨e, ?_⟩
    change tabCell G c j u = some a at e
    unfold tabCell at e
    split_ifs at e
    exact ⟨_, (Option.some.inj e).symm⟩
  · exact .inl ⟨b, rfl, (Option.some.inj e).symm⟩
/-- Two heads with one cell have one context, sender and step, and they are equal if they are read in one batch. -/
theorem postCell_same (hs : SetupOk st) {c c' : Dig} {j j' : F} {u v : List ℕ} (hu : ∀ x ∈ u, x < 256)
    (hv : ∀ x ∈ v, x < 256) (hj : j ∈ committee st) (hj' : j' ∈ committee st) {a}
    (e : postCell h m c j.val u = some a) (e' : postCell h m' c' j'.val v = some a) :
    c = c' ∧ j = j' ∧ u.getD 0 0 = v.getD 0 0 ∧ (m.out = m'.out → m.out.card ≤ st.f.val → j ∉ m.out → u = v) := by
  rcases postCell_cases e with ⟨b, e1, rfl⟩ | ⟨e1, b, rfl⟩ <;> rcases postCell_cases e' with ⟨b', e2, k⟩ | ⟨e2, b', k⟩
  · obtain rfl := Sum.inl.inj k
    obtain ⟨k1, d, rfl⟩ := postIn_some e1
    obtain ⟨k2, d', k⟩ := postIn_some e2
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at k
    obtain ⟨rfl, k'⟩ := Prod.mk.inj (In.id.inj k)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj k'
    refine ⟨rfl, rfl, k1.trans k2.symm, fun o hX n => ?_⟩
    rw [postIn_head hs hu hX (Finset.mem_sdiff.2 ⟨hj, n⟩) e1,
      postIn_head hs hv (o ▸ hX) (Finset.mem_sdiff.2 ⟨hj, o ▸ n⟩) e2, dealHead, dealHead, o]
  · cases k
  · cases k
  · obtain ⟨k1, k2, rfl⟩ := tabCell_inj hu hv e1 e2
    have := (Batch.Proof.mem_committee' hs.2.1).1 hj
    have := (Batch.Proof.mem_committee' hs.2.1).1 hj'
    have := hs.2.1
    exact ⟨k1, ZMod.val_injective _ (by omega), rfl, fun _ _ _ => rfl⟩
/-- The body that a member reads follows from the digest of no part, the parties left out and the squares. -/
theorem bodyOf_plain {H : Calls} (h1 : H.S.part [] = h (.part none)) (h2 : H.S.kemValid = G.base.S.kemValid)
    {r r' : Member F (types st)} {s : Step} (h3 : s = .deal ∨ s = .state → r.out = r'.out)
    (h4 : s = .gatherKeys → r.squares.getD 0 = r'.squares.getD 0) (π i x) :
    (bodyOf H st π r s i x).1 = (bodyOf (plain h) st (proc G 0) r' s i x).1 := by
  have d : digestsOf H st = digestsOf (plain h) st := by
    funext l j; simp only [digestsOf, Session.digestsOf, h1]; rfl
  cases s
  case join => simp only [bodyOf, h2]; exact (apply_ite Prod.fst ..).trans (apply_ite Prod.fst ..).symm
  case deal =>
    simp only [bodyOf, Batch.Proof.active_congr (h3 (.inl rfl)), d]
    cases (if x.parts.length = st.n.val then unpackF x.body ((3 * st.f.val + 1) * 36) else none) <;> rfl
  case state => simp only [bodyOf, Batch.Proof.active_congr (h3 (.inr rfl))]
  case spread =>
    by_cases k : x.parts.length = st.n.val
    · rw [Batch.Proof.spread_fst k, Batch.Proof.spread_fst k, d]
    · simp only [bodyOf, ne_eq, k, not_false_eq_true, if_true]
  case spreadKeys => simp only [bodyOf, d]
  case gatherKeys => simp only [bodyOf, h4 rfl]
  all_goals rfl
theorem gotUp_fst (known j s i x) : (gotUp h T known m j s i x).1 = bodyAt h m s i x := by
  rw [Twins.gotUp_fst, bodyAt, bodyOf_plain Twins.part_nil rfl (fun _ => rfl) fun _ => rfl]
theorem bodyAt_step (s i x) : (bodyAt h m s i x).step = s := by
  rw [bodyAt, Twins.bodyUp_step, Twins.bodyOf_step]
theorem bodyAt_parses (_hs : SetupOk st) (s i x) : _root_.Seed.Phase.Real.Parses h (bodyAt h m s i x) := by
  rw [← gotUp_fst (T := fun _ => 0) [] 0, Twins.gotUp_fst]
  exact Twins.bodyUp_parses ..
/-- A malformed dealing has its digest from the table of H(post; ·). -/
theorem postIn_bad (hs : SetupOk st) {i : F} {u : List ℕ} {x : Log.Message}
    (h1 : x.parts = if Batch.Proof.Formed st.n.val u then Log.digestsIn u (u.getD 1 0) else [0])
    (h2 : Batch.Proof.Formed st.n.val u → x.body = u.drop (2 + 48 * u.getD 1 0)) {s w}
    (e : bodyAt h m .deal i x = .malformed s w) (c : Dig) : postIn h m c i.val u = none := by
  rw [postIn_eq]
  split
  swap
  · rfl
  rename_i k
  split
  swap
  · rfl
  rename_i kn
  have hf : Formed st.n.val u := ⟨by omega, .inr kn, k.1⟩
  rw [if_pos hf] at h1
  rw [bodyAt, bodyOf_deal, h1, h2 hf, Batch.Proof.digestsIn_length, if_pos kn] at e
  rcases w : unpackF (u.drop (2 + 48 * u.getD 1 0)) ((3 * st.f.val + 1) * 36) with _ | l
  · rfl
  · rw [w] at e; cases e

end Refine.Seed.BatchTop.Proof.Cells
