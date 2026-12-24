import Refine.RangeKeys.Proof.Game.BlindAnswer
/-! # The reduction at Answer -/
noncomputable section
namespace Refine.RangeKeys.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Bridge Classical Function
open Refine.Nilas (label eval eval_pure eval_bind eval_call first terms encodeList)
open Refine.Nilas.Code (value)
open _root_.RangeKeys (Party Op Cover Forgery Ending Full.Point Full.Move Full.host)

variable {Y : Setting} {g : Group} {W : World (frame Y g)} {κ : Fin Y.U} {l : Fin Y.n} {m m' : Model Y} {O : Oracles}
variable {π : GamePlan (frame Y g)}

theorem acts_answer (z : Signer) (req : Bytes) : acts g κ l (.signer z) (.answer req) = (do
    let T ← fetch (blank Y) (commits κ (z.layout.lots g (number (req.take 4))) (cut req 5 (51 * (g.f + 1))))
    let w := (z.layout.opened (tabled (based Y g.a) T κ z.session.sid) z.session.sid (number (req.take 4)) (cut req 5 (51 * (g.f + 1)))
      (padFrom g.b z.nonces[number (req.take 4)]!.sum)).2
    let T ← fetch T [.h (z.nonces[number (req.take 4)]!.mu ++ w1Encode (ShortLived.steered g.row.radius.val g.a.2 (ShortLived.dec w)))]
    let T ← fetch T [.h (challenge (tabled (based Y g.a) T κ z.session.sid) g z.nonces[number (req.take 4)]!.mu w).1]
    match (step (tabled (based Y g.a) T κ z.session.sid) g (.signer z) (.answer req)).2 with
    | some (.ok r) => do
      let zz ← ask κ l (.answer (number (req.take 4)) (opsOf (req.drop 5)))
      pure ((step (tabled (based Y g.a) T κ z.session.sid) g (.signer z) (.answer req)).1, some (.ok (plus r (List.ofFn (zz.getD 0)))))
    | _ => (if Charges (number (req.take 4)) (.signer z) (step (tabled (based Y g.a) T κ z.session.sid) g (.signer z) (.answer req)).1 then
        (fun _ => step (tabled (based Y g.a) T κ z.session.sid) g (.signer z) (.answer req)) <$>
          ask κ l (.answer (number (req.take 4)) (opsOf (req.drop 5)))
        else pure (step (tabled (based Y g.a) T κ z.session.sid) g (.signer z) (.answer req)))) := by
  unfold acts
  dsimp only
  generalize step (tabled (based Y g.a) (fun _ => Classical.ofNonempty) κ (Local.signer z).sid) g (Local.signer z) (Call.answer req) = y
  rcases y with ⟨a, _ | _ | _⟩ <;> rfl
/-- Openings under a table that holds the fetched commitments. -/
theorem opened_agree (hY : Y.Ok) {sid : Bytes} (reads : Reads W κ O sid) (dok : π.deal.Ok) {y : Layout} {v : ℕ}
    (hw : y.width = Y.G.D) (hp : ∀ j : Fin Y.G.D, y.place v j.val = ((π.place (some v) j).1.val + 1, (π.place (some v) j).2.val))
    {ops : Bytes} (fit : SeedsFit ops) (len : ops.length = 51 * Y.G.D) {T' : Table Y.sam}
    (hT : ∀ j : Fin Y.G.D, T' (.g (κ, π.place (some v) j) (opsOf ops j)) = W.T (.g (κ, π.place (some v) j) (opsOf ops j)))
    {b : ℕ} (hb : b = Y.G.b) (u : Pad b) :
    y.opened (tabled (based Y g.a) T' κ sid) sid v ops u = y.opened O sid v ops u := by
  subst hb
  have e : ∀ j ∈ Finset.range y.width, commitNonce (tabled (based Y g.a) T' κ sid) Y.G.b sid (y.place v j).1 (y.place v j).2
      (cut ops (51 * j) 51) = commitNonce O Y.G.b sid (y.place v j).1 (y.place v j).2 (cut ops (51 * j) 51) := fun j hj => by
    have hj : j < Y.G.D := hw ▸ Finset.mem_range.1 hj
    rw [hp ⟨j, hj⟩, ← opBytes_opsOf fit ⟨j, hj⟩ (by rw [len]; exact Nat.mul_le_mul_left _ hj),
      tabled_nonce (T' := T') (i := (π.place (some v) ⟨j, hj⟩).1) (b := (π.place (some v) ⟨j, hj⟩).2) hY _ (hT ⟨j, hj⟩)]
    exact (reads.nonce _ _ _ ((dok.2 _).2.1 _)).symm
  simp only [Layout.opened]
  rw [List.flatMap_congr fun j hj => congrArg Prod.fst (e j (Finset.mem_range.2 (List.mem_range.1 hj))), Finset.sum_congr rfl fun j hj =>
    congrArg Prod.snd (e j hj)]
theorem addVals_ofFn {n : ℕ} (a b : Fin n → Fq) : addVals (List.ofFn a) (List.ofFn b) = List.ofFn (a + b) :=
  List.ext_getElem (by simp only [addVals, List.length_zipWith, List.length_ofFn, min_self]) fun _ _ _ => by
    simp only [addVals, List.getElem_zipWith, List.getElem_ofFn, Pi.add_apply]
/-- A reply of Answer that is not empty is the share of the nonce. -/
theorem answer_share {x : Signer} {req r : Bytes} (h : (answer O g req x).1 = .ok r) (hr : r ≠ []) :
    r = pack (answer O g req x).2.nonces[number (req.take 4)]!.share := by
  rw [answer_eq] at h ⊢
  split at h
  · cases h
  · cases h
  rename_i v _ e2
  obtain rfl := index_ok e2
  dsimp only at h ⊢
  split at h
  · cases h
  rename_i c
  rw [if_neg c]
  split at h
  · cases h
  split at h
  · cases h
  dsimp only at h ⊢
  split_ifs at h <;> cases h
  · exact absurd rfl hr
  · rfl
theorem charges_hide {m₁ : Model Y} (x z : Signer) (v : ℕ) :
    Charges v (.signer (hideS W κ l m π x)) (.signer (hideS W κ l m₁ π z)) ↔ Charges v (.signer x) (.signer z) := by
  simp only [Charges, hide_stage]

theorem mirrors_answer (hY : Y.Ok) (hF : (frame Y g).Ok) {x : Signer} (plays : Plays W κ l m (.signer x)) {x' : Local}
    (blind : Blind W κ l m (.signer x) x') (p : Plain Y g.a O) (reads : Reads W κ O x.session.sid) {req : Bytes} (le : m.1.Le m'.1)
    (known : (m'.1.proc κ l).known = knownAfter O g (m.1.proc κ l).known (.signer x) (.answer req) (.signer (answer O g req x).2))
    (t : Told' W κ l m m' O (.signer x) (.answer req)) : Mirrors W κ l m m' O (.signer x) x' (.answer req) := by
  obtain ⟨π, hπ, rfl⟩ := blind_signer blind
  obtain ⟨π', holds, -, dok, -, -, -, -, non, -⟩ := plays
  obtain rfl : π = π' := Option.some.inj (hπ.symm.trans holds.1)
  have hD : Y.G.D = g.f + 1 := congrArg (· + 1) hF.f
  have hb : g.b = Y.G.b := hF.2.2.2.2.2.2.2.2.2.1.symm
  have fs := hide_fields (W := W) (κ := κ) (l := l) (m := m) (π := π) x (number (req.take 4))
  have facts : ∀ v < x.nonces.length, x.nonces[v]!.stage ≠ .Charged →
      x.nonces[v]!.share ≠ [] ∧ x.nonces[v]!.openings ≠ [] ∧ (m.1.proc κ l).known v = none := fun v hv c => by
    have e := (non.2.2.2.2 v (non.2.2.1 ▸ hv)).1.2
    rw [if_neg c] at e
    refine ⟨?_, ?_, e.1⟩
    · rw [e.2.1]; exact List.ne_nil_of_length_pos (by rw [List.length_ofFn]; norm_num)
    · rw [e.2.2.1]; exact List.ne_nil_of_length_pos (by rw [opVals_length]; exact Nat.mul_pos (by norm_num) (Nat.succ_pos _))
  /- openings under any table that holds the fetched commitments -/
  have op : number (req.take 4) < x.nonces.length → 5 + 51 * (g.f + 1) ≤ req.length → SeedsFit (cut req 5 (51 * (g.f + 1))) →
      ∀ T' : Table Y.sam, (∀ z ∈ commits κ (x.layout.lots g (number (req.take 4))) (cut req 5 (51 * (g.f + 1))), T' z.point = W.T z.point) →
      ∀ u : Pad g.b, x.layout.opened (tabled (based Y g.a) T' κ x.session.sid) x.session.sid (number (req.take 4))
        (cut req 5 (51 * (g.f + 1))) u = x.layout.opened O x.session.sid (number (req.take 4)) (cut req 5 (51 * (g.f + 1))) u :=
    fun hv len fit T' hT u => by
      have pl := (non.2.2.2.2 _ (non.2.2.1 ▸ hv)).2
      have ol : (cut req 5 (51 * (g.f + 1))).length = 51 * Y.G.D := by rw [cut_length, hD]; omega
      have lots : x.layout.lots g (number (req.take 4)) = List.ofFn fun j =>
          ((π.place (some (number (req.take 4))) j).1.val + 1, (π.place (some (number (req.take 4))) j).2.val) := by
        refine List.ext_getElem (by simp only [Layout.lots, List.length_map, List.length_range, List.length_ofFn, hD]) fun k _ h' => ?_
        simp only [Layout.lots, List.getElem_map, List.getElem_range, List.getElem_ofFn]
        exact pl ⟨k, by simpa only [List.length_ofFn] using h'⟩
      exact opened_agree hY reads dok non.2.1 pl fit ol (fun j => hT (.g (κ, π.place (some (number (req.take 4))) j) (opsOf _ j))
        (lots ▸ mem_commits (κ := κ) hY hF fit ol (π.place (some (number (req.take 4)))) j)) hb u
  simp only [Told', step, stays] at t
  simp only [Mirrors, step, stays]
  refine ⟨.signer (hideS W κ l m' π (answer O g req x).2), ?_, π, (le.proc κ l).plan _ hπ, rfl⟩
  rw [acts_answer]
  refine (yields_fetch _ _).bind ((yields_fetch _ _).bind ((yields_fetch _ _).bind ?_))
  simp only [hideS_session, hideS_layout, fs.2.2.2.2.1, fs.2.2.2.2.2.1]
  generalize h1 : fetched W.T (blank Y) _ = T1
  generalize hw : (x.layout.opened (tabled (based Y g.a) T1 κ x.session.sid) x.session.sid (number (req.take 4))
    (cut req 5 (51 * (g.f + 1))) (padFrom g.b x.nonces[number (req.take 4)]!.sum)).2 = w
  generalize h2 : fetched W.T T1 _ = T2
  generalize h3 : fetched W.T T2 _ = T3
  have a1 : ∀ z ∈ commits κ (x.layout.lots g (number (req.take 4))) (cut req 5 (51 * (g.f + 1))), T1 z.point = W.T z.point :=
    fun z hz => h1 ▸ fetched_at _ _ _ _ (.inr ⟨z, hz, rfl⟩)
  have a2 : T2 (.h (x.nonces[number (req.take 4)]!.mu ++ w1Encode (ShortLived.steered g.row.radius.val g.a.2 (ShortLived.dec w)))) = W.T _ :=
    h2 ▸ fetched_at _ _ _ _ (.inr ⟨_, List.mem_singleton_self _, rfl⟩)
  have keep2 : ∀ q, T1 q = W.T q → T2 q = W.T q := fun q h => h2 ▸ fetched_at _ _ _ _ (.inl h)
  have keep3 : ∀ q, T2 q = W.T q → T3 q = W.T q := fun q h => h3 ▸ fetched_at _ _ _ _ (.inl h)
  have a3 : T3 (.h (challenge (tabled (based Y g.a) T2 κ x.session.sid) g x.nonces[number (req.take 4)]!.mu w).1) = W.T _ :=
    h3 ▸ fetched_at _ _ _ _ (.inr ⟨_, List.mem_singleton_self _, rfl⟩)
  have H := answer_hide (W := W) (κ := κ) (l := l) (m := m) (π := π) (m₁ := m') p (plain_tabled T3 g.a κ x.session.sid) facts
    (fun hv len fit => op hv len fit T3 fun z hz => keep3 _ (keep2 _ (a1 z hz))) (fun hv len fit => by
      rw [op hv len fit T1 a1] at hw
      rw [hw]
      have b2 : (tabled (based Y g.a) T2 κ x.session.sid).h _ = O.h _ := a2.trans (reads.h _).symm
      have b3 : (tabled (based Y g.a) T3 κ x.session.sid).h _ = O.h _ := (keep3 _ a2).trans (reads.h _).symm
      have b4 : (tabled (based Y g.a) T3 κ x.session.sid).h _ = O.h _ := a3.trans (reads.h _).symm
      simp only [challenge] at b4 ⊢
      rw [b2] at b4
      rw [b3, b4]) known
  simp only [step, stays, H]
  cases e : (answer O g req x).1 with
  | error k =>
    rw [e] at t
    simp only [repOf, charges_hide]
    simp only [Silent] at t
    split at t
    · rename_i c; rw [if_pos c]; exact (yields_ask t).map _
    · rename_i c; rw [if_neg c]; have t := t.symm; subst t; exact yields_pure _
  | ok r =>
    rw [e] at t
    obtain ⟨out, sv, hr⟩ := t
    cases r with
    | nil => exact (yields_ask sv).bind (by rw [plus_nil]; exact yields_pure _)
    | cons a r =>
      obtain ⟨π', hπ', z, hz, c, hc, hq⟩ := hr.resolve_left nofun
      obtain rfl : π = π' := Option.some.inj (hπ.symm.trans hπ')
      obtain rfl : out = some z := hz
      have sh := answer_share e nofun
      have ne : (answer O g req x).2.nonces[number (req.take 4)]!.share ≠ [] := fun k => by rw [k, pack_nil] at sh; cases sh
      have lt : number (req.take 4) < (answer O g req x).2.nonces.length := by
        by_contra k; exact ne (by rw [getElem!_neg (answer O g req x).2.nonces _ k]; rfl)
      refine (yields_ask sv).bind ?_
      simp only [repOf]
      rw [hq, hide_nonce, if_pos lt]
      simp only [hideNonce, if_neg ne, show (m'.1.proc κ l).known _ = some c from hc, Option.elim_some, Option.getD_some]
      rw [plus_pack (by rw [List.length_ofFn, List.length_ofFn]) (List.ne_nil_of_length_pos (by rw [List.length_ofFn]; norm_num)),
        addVals_ofFn, ← add_assoc]
      exact yields_pure _

end Refine.RangeKeys.Code
