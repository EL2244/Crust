import Refine.RangeKeys.Proof.Game.BlindVouch
import Refine.RangeKeys.Proof.Game.Run
/-! # The reduction in rounds 1 and 2 of signing, and at Forget -/
noncomputable section
namespace Refine.RangeKeys.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Bridge Classical Function
open Refine.Nilas (label eval eval_pure eval_bind eval_call first terms encodeList)
open Refine.Nilas.Code (value)
open _root_.RangeKeys (Party Op Cover Forgery Ending Full.Point Full.Move Full.host)

variable {Y : Setting} {g : Group} {W : World (frame Y g)} {κ : Fin Y.U} {l : Fin Y.n} {m m' : Model Y} {O : Oracles}

/-- The reduction's state for a signer. -/
def hideS (W : World (frame Y g)) (κ : Fin Y.U) (l : Fin Y.n) (m : Model Y) (π : GamePlan (frame Y g)) (x : Signer) : Signer :=
  ⟨x.session, x.plan, x.pk, x.tr, theirSum W κ l π none, x.layout, x.nonces.mapIdx (hideNonce W κ l m π), x.ledger⟩
variable {π : GamePlan (frame Y g)}
theorem blind_signer {x : Signer} {x' : Local} (h : Blind W κ l m (.signer x) x') :
    ∃ π ∈ (m.1.proc κ l).plan, x' = .signer (hideS W κ l m π x) := by
  obtain ⟨π, hπ, rfl⟩ := h; exact ⟨π, hπ, rfl⟩
theorem hideS_blind (x : Signer) (hπ : π ∈ (m.1.proc κ l).plan) : Blind W κ l m (.signer x) (.signer (hideS W κ l m π x)) := ⟨π, hπ, rfl⟩
theorem hide_nonce (x : Signer) (v : ℕ) : (hideS W κ l m π x).nonces[v]! = if v < x.nonces.length then hideNonce W κ l m π v x.nonces[v]! else default := by
  simp only [hideS]
  by_cases c : v < x.nonces.length
  · rw [if_pos c, getElem!_pos _ v (by simpa using c), List.getElem_mapIdx, getElem!_pos x.nonces v c]
  · rw [if_neg c, getElem!_neg _ v (by simpa using c)]
theorem hide_stage (x : Signer) (v : ℕ) : (hideS W κ l m π x).nonces[v]!.stage = x.nonces[v]!.stage := by
  rw [hide_nonce]; split
  · rfl
  · rw [getElem!_neg _ v (by omega)]
theorem hide_fields (x : Signer) (v : ℕ) : let e := (hideS W κ l m π x).nonces[v]!; let e' := x.nonces[v]!
    e.stage = e'.stage ∧ e.digests = e'.digests ∧ e.mark = e'.mark ∧ e.request = e'.request ∧ e.mu = e'.mu ∧ e.sum = e'.sum ∧
      (e.share = [] ↔ e'.share = []) ∧ (e.openings = [] ↔ e'.openings = []) := by
  intro e e'
  simp only [e, e', hide_nonce]; split
  · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · show (if _ then _ else _) = [] ↔ _
      split
      · simp_all
      · rename_i h; exact ⟨fun k => absurd (congrArg List.length k) (by rw [List.length_ofFn, List.length_nil]; norm_num), fun k => absurd k h⟩
    · show (if _ then _ else _) = [] ↔ _
      split
      · simp_all
      · rename_i h
        refine ⟨fun k => absurd (congrArg List.length k) ?_, fun k => absurd k h⟩
        rw [opVals_length]; exact Nat.pos_iff_ne_zero.1 (Nat.mul_pos (by norm_num) (Nat.succ_pos _))
  · rw [getElem!_neg _ v (by omega)]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, .rfl, .rfl⟩
theorem hide_length (x : Signer) : (hideS W κ l m π x).nonces.length = x.nonces.length := by simp [hideS]
theorem hide_put (x : Signer) {v : ℕ} (hv : v < x.nonces.length) (e : Nonce) :
    hideS W κ l m π (x.put v e) = (hideS W κ l m π x).put v (hideNonce W κ l m π v e) := by
  simp only [hideS, Signer.put, Signer.mk.injEq, true_and, and_true]
  refine List.ext_getElem (by simp) fun u h1 h2 => ?_
  simp only [List.getElem_mapIdx, List.getElem_set]
  split <;> rename_i c
  · subst c; rfl
  · rfl
theorem hideNonce_of (v : ℕ) (e : Nonce) (h1 : e.share = []) (h2 : e.openings = []) : hideNonce W κ l m π v e = e := by
  obtain ⟨a, b, c, d, e, f, g, h⟩ := e
  simp only at h1 h2; subst h1 h2; rfl

theorem acts_forget (z : Signer) (v : ℕ) :
    acts g κ l (.signer z) (.forget v) = pure (step (tabled (based Y g.a) (blank Y) κ z.session.sid) g (.signer z) (.forget v)) := by
  show _ = pure (step (tabled (based Y g.a) (fun _ => Classical.ofNonempty) κ (Local.signer z).sid) g (Local.signer z) (Call.forget v))
  unfold acts
  dsimp only
theorem forget_hide (x : Signer) (v : ℕ) : (hideS W κ l m π x).forget v = hideS W κ l m π (x.forget v) := by
  unfold Signer.forget
  rw [hide_length, hide_stage]
  split
  · rename_i c
    rw [hide_put x c.1, hide_nonce, if_pos c.1]
    congr 1
  · rfl
theorem mirrors_forget {x : Signer} {x' : Local} (blind : Blind W κ l m (.signer x) x') {v : ℕ}
    (t : Told' W κ l m m' O (.signer x) (.forget v)) : Mirrors W κ l m m' O (.signer x) x' (.forget v) := by
  obtain ⟨π, hπ, rfl⟩ := blind_signer blind
  simp only [Told', step] at t
  have t := t.symm; subst t
  refine ⟨.signer ((hideS W κ l m π x).forget v), ?_, ?_⟩
  · rw [acts_forget]; exact yields_pure _
  · rw [forget_hide]; exact hideS_blind _ hπ

theorem hideNonce_with (v : ℕ) (e : Nonce) (st : signer.Stage) (d mu s : Bytes) :
    hideNonce W κ l m π v { e with stage := st, request := d, mu := mu, sum := s } =
      { hideNonce W κ l m π v e with stage := st, request := d, mu := mu, sum := s } := rfl
@[simp] theorem hideS_session (x : Signer) : (hideS W κ l m π x).session = x.session := rfl
@[simp] theorem hideS_tr (x : Signer) : (hideS W κ l m π x).tr = x.tr := rfl
@[simp] theorem hideS_plan (x : Signer) : (hideS W κ l m π x).plan = x.plan := rfl
@[simp] theorem hideS_layout (x : Signer) : (hideS W κ l m π x).layout = x.layout := rfl
@[simp] theorem hideS_ledger (x : Signer) : (hideS W κ l m π x).ledger = x.ledger := rfl
theorem echo_hide {O' : Oracles} (p : Plain Y g.a O) (p' : Plain Y g.a O') (x : Signer) {req : Bytes} {u : ℕ} {ctx M : Bytes}
    (hh : O'.h (x.tr ++ Nilas.formatted ctx M) = O.h (x.tr ++ Nilas.formatted ctx M)) :
    echo O' g req u ctx M (hideS W κ l m π x) = ((echo O g req u ctx M x).1, hideS W κ l m π (echo O g req u ctx M x).2) := by
  have mk : short O' "range-keys/mark" = short O "range-keys/mark" := by rw [p'.short_eq "range-keys/mark", p.short_eq "range-keys/mark"]
  have dg : dig O' "range-keys/request" = dig O "range-keys/request" := by rw [p'.dig_eq "range-keys/request", p.dig_eq "range-keys/request"]
  have ec : Links.echo O' = Links.echo O := by rw [p'.echo_eq, p.echo_eq]
  have fs := fun v => hide_fields (W := W) (κ := κ) (l := l) (m := m) (π := π) x v
  unfold echo
  simp only [mk, dg, ec, hide_length, hideS_session, hideS_tr, hideS_plan, (fs _).2.2.1, (fs _).1, (fs _).2.2.2.1, hh]
  generalize hr : (do
    x.session.on g
    let v ← index req
    if req.length ≠ 4 + 192 * g.b then .error .Malformed else
    if v ≠ u ∨ x.nonces.length ≤ v then .error .Index else
    if short O "range-keys/mark" (req.drop 4) ≠ x.nonces[v]!.mark then .error .Sum else
    if 255 < ctx.length then .error .Malformed else pure v : Except Spec.Abort ℕ) = r
  cases r with
  | error k => rfl
  | ok v =>
    have hv : v < x.nonces.length := by
      revert hr; cases x.session.on g <;> cases index req <;> simp only [Bind.bind, Except.bind] <;> intro hr
      · cases hr
      · cases hr
      · cases hr
      · split_ifs at hr with c1 c2 <;> cases hr; omega
    dsimp only
    split_ifs
    · rw [hide_put x hv, hide_nonce, if_pos hv]; rfl
    · rfl
    · rfl

theorem acts_request (z : Signer) (req : Bytes) (u : ℕ) (ctx M : Bytes) : acts g κ l (.signer z) (.request req u ctx M) = (do
    let T ← fetch (blank Y) [.h (z.tr ++ Nilas.formatted ctx M)]
    let y := step (tabled (based Y g.a) T κ z.session.sid) g (.signer z) (.request req u ctx M)
    match y.2 with
    | some (.ok _) => if z.nonces[number (req.take 4)]!.stage = .Fresh then
        (fun _ => y) <$> ask κ l (.request (number (req.take 4)) (Nilas.formatted ctx M) (padFrom Y.G.b (req.drop 4))) else pure y
    | _ => pure y) := by
  unfold acts
  dsimp only
  generalize step (tabled (based Y g.a) (fun _ => Classical.ofNonempty) κ (Local.signer z).sid) g (Local.signer z)
    (Call.request req u ctx M) = y
  rcases y with ⟨a, _ | _ | _⟩ <;> rfl
theorem mirrors_request {x : Signer} {x' : Local} (blind : Blind W κ l m (.signer x) x') (p : Plain Y g.a O)
    (reads : Reads W κ O x.session.sid) {req : Bytes} {u : ℕ} {ctx M : Bytes} (le : m.1.Le m'.1)
    (known : (m'.1.proc κ l).known = (m.1.proc κ l).known)
    (t : Told' W κ l m m' O (.signer x) (.request req u ctx M)) : Mirrors W κ l m m' O (.signer x) x' (.request req u ctx M) := by
  obtain ⟨π, hπ, rfl⟩ := blind_signer blind
  have T1 := fetched_at W.T (blank Y) [.h (x.tr ++ Nilas.formatted ctx M)] (.h (x.tr ++ Nilas.formatted ctx M))
    (.inr ⟨_, List.mem_singleton_self _, rfl⟩)
  have e := echo_hide (W := W) (κ := κ) (l := l) (m := m) (π := π) (O' := tabled (based Y g.a)
    (fetched W.T (blank Y) [.h (x.tr ++ Nilas.formatted ctx M)]) κ x.session.sid) p (plain_tabled _ g.a κ x.session.sid) x (req := req)
    (u := u) (ctx := ctx) (M := M) (T1.trans (reads.h _).symm)
  refine ⟨.signer (hideS W κ l m' π (echo O g req u ctx M x).2), ?_, π, (le.proc κ l).plan _ hπ, rfl⟩
  rw [acts_request]
  refine (yields_fetch _ _).bind ?_
  simp only [step, stays, hideS_session, hideS_tr]
  rw [e]
  rw [show hideS W κ l m' π = hideS W κ l m π from by funext z; simp only [hideS, hideNonce_known (π := π) known]]
  simp only [Told', step, stays] at t
  cases e1 : (echo O g req u ctx M x).1 with
  | error k =>
    rw [e1] at t
    have t := t.symm; subst t
    exact yields_pure _
  | ok r =>
    rw [e1] at t
    simp only [Said] at t
    have st := (hide_fields (W := W) (κ := κ) (l := l) (m := m) (π := π) x (number (req.take 4))).1
    dsimp only
    rw [st]
    split at t
    · rename_i c; rw [if_pos c]; exact (yields_ask t).map _
    · rename_i c; rw [if_neg c]; have t := t.symm; subst t; exact yields_pure _

theorem hold_hide {O' : Oracles} (p : Plain Y g.a O) (p' : Plain Y g.a O') (x : Signer) (v : ℕ) (tags : Bytes) :
    hold O' g v tags (hideS W κ l m π x) = ((hold O g v tags x).1, hideS W κ l m π (hold O g v tags x).2) := by
  have hl : Links.hold O' = Links.hold O := by rw [p'.hold_eq, p.hold_eq]
  have fs := hide_fields (W := W) (κ := κ) (l := l) (m := m) (π := π) x v
  unfold hold Signer.stage
  simp only [hl, hide_length, hideS_session, fs.1, fs.2.2.2.1]
  by_cases hv : v < x.nonces.length
  · simp only [hv, if_true]
    cases x.nonces[v]!.stage
    · rfl
    · dsimp only
      cases Links.hold O g x.session.links x.nonces[v]!.request tags
      · rfl
      · dsimp only; rw [hide_put x hv, hide_nonce, if_pos hv]; rfl
    · rfl
    · rfl
  · simp only [hv, if_false]
theorem hold_keeps (x : Signer) (v : ℕ) (tags : Bytes) : ∀ u : ℕ, ((hold O g v tags x).2.nonces[u]!.openings = x.nonces[u]!.openings ∧
    (hold O g v tags x).2.nonces[u]!.share = x.nonces[u]!.share) ∧ (hold O g v tags x).2.nonces.length = x.nonces.length := by
  intro u
  unfold hold Signer.stage
  by_cases hv : v < x.nonces.length
  · simp only [hv, if_true]
    cases x.nonces[v]!.stage
    · refine ⟨⟨?_, ?_⟩, ?_⟩ <;> first | rfl | trivial
    · dsimp only
      cases Links.hold O g x.session.links x.nonces[v]!.request tags
      · refine ⟨⟨?_, ?_⟩, ?_⟩ <;> first | rfl | trivial
      · dsimp only
        simp only [Signer.put, List.length_set, and_true]
        rw [get_set! _ _ _ _ hv]; split <;> rename_i c
        · subst c; exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
    · refine ⟨⟨?_, ?_⟩, ?_⟩ <;> first | rfl | trivial
    · refine ⟨⟨?_, ?_⟩, ?_⟩ <;> first | rfl | trivial
  · simp only [hv, if_false]; refine ⟨⟨?_, ?_⟩, ?_⟩ <;> first | rfl | trivial
theorem hold_ok_lt {x : Signer} {v : ℕ} {tags : Bytes} {a : Unit} (h : (hold O g v tags x).1 = .ok a) : v < x.nonces.length := by
  unfold hold Signer.stage at h
  by_contra hv
  simp only [hv, if_false] at h
  cases h
theorem acts_open (z : Signer) (req : Bytes) : acts g κ l (.signer z) (.open req) =
    match step (tabled (based Y g.a) (blank Y) κ z.session.sid) g (.signer z) (.open req) with
    | (z', some (.ok r)) => do
      let some o ← ask κ l (.open (number (req.take 4))) | pure (z', some (.ok r))
      pure (z', some (.ok (plus r (opVals o))))
    | y => pure y := by
  show _ = match step (tabled (based Y g.a) (fun _ => Classical.ofNonempty) κ (Local.signer z).sid) g (.signer z) (.open req) with
    | (z', some (Except.ok r)) => do
      let some o ← ask κ l (.open (number (req.take 4))) | pure (z', some (Except.ok r))
      pure (z', some (Except.ok (plus r (opVals o))))
    | y => pure y
  unfold acts
  dsimp only
  generalize step (tabled (based Y g.a) (fun _ => Classical.ofNonempty) κ (Local.signer z).sid) g (Local.signer z) (Call.open req) = y
  rcases y with ⟨a, _ | _ | _⟩ <;> rfl
theorem pack_nil : pack [] = [] := by simp [pack, packedLen, le]
theorem plus_nil (v : Vals) : plus [] v = [] := if_pos rfl
theorem mirrors_open {x : Signer} {x' : Local} (blind : Blind W κ l m (.signer x) x') (p : Plain Y g.a O) {req : Bytes}
    (t : Told' W κ l m m' O (.signer x) (.open req)) : Mirrors W κ l m m' O (.signer x) x' (.open req) := by
  obtain ⟨π, hπ, rfl⟩ := blind_signer blind
  have q := plain_tabled (blank Y) g.a κ x.session.sid
  have tr := open_eq (O := O) (g := g) x req
  have hd := open_eq (O := tabled (based Y g.a) (blank Y) κ x.session.sid) (g := g) (hideS W κ l m π x) req
  rw [hideS_session] at hd
  simp only [Told', step, stays] at t
  simp only [Mirrors, step, stays]
  rw [acts_open]
  simp only [step, stays, hideS_session]
  /- the cases of a refusal -/
  have refuse : ∀ k y, «open» O g req x = (.error k, y) → «open» (tabled (based Y g.a) (blank Y) κ x.session.sid) g req (hideS W κ l m π x) =
      (.error k, hideS W κ l m π y) → ∃ y', Yields W (match (Local.signer («open» (tabled (based Y g.a) (blank Y) κ x.session.sid) g req
        (hideS W κ l m π x)).2, some («open» (tabled (based Y g.a) (blank Y) κ x.session.sid) g req (hideS W κ l m π x)).1) with
        | (z', some (.ok r)) => do
          let some o ← ask κ l (.open (number (req.take 4))) | pure (z', some (.ok r))
          pure (z', some (.ok (plus r (opVals o))))
        | y => pure y) m (y', some («open» O g req x).1) m' ∧
        Blind (W.after κ l (.signer x) (.signer («open» O g req x).2)) κ l m' (.signer («open» O g req x).2) y' := fun k y r1 r2 => by
    rw [r1] at t
    have t := t.symm; subst t
    rw [r1, r2]
    exact ⟨_, yields_pure _, π, hπ, rfl⟩
  cases e1 : x.session.on g with
  | error k => exact refuse k x (by rw [tr, e1]) (by rw [hd, e1])
  | ok _ =>
  cases e2 : index req with
  | error k => exact refuse k x (by rw [tr, e1, e2]) (by rw [hd, e1, e2])
  | ok v =>
  have hv := index_ok e2
  cases e3 : hold O g v (req.drop 4) x with
  | mk a y =>
  have h3 := hold_hide (W := W) (κ := κ) (l := l) (m := m) (π := π) p q x v (req.drop 4)
  rw [e3] at h3
  cases a with
  | error k => exact refuse k y (by rw [tr, e1, e2]; simp only [e3]) (by rw [hd, e1, e2]; simp only [h3])
  | ok u =>
  have r1 : «open» O g req x = (.ok (pack y.nonces[v]!.openings), y) := by rw [tr, e1, e2]; simp only [e3]
  have r2 : «open» (tabled (based Y g.a) (blank Y) κ x.session.sid) g req (hideS W κ l m π x) =
      (.ok (pack (hideS W κ l m π y).nonces[v]!.openings), hideS W κ l m π y) := by rw [hd, e1, e2]; simp only [h3]
  rw [r1] at t
  obtain ⟨rfl, π', hπ', o, sv, hr⟩ := t
  obtain rfl : π = π' := Option.some.inj (hπ.symm.trans hπ')
  have hlt := hold_ok_lt (O := O) (show (hold O g v (req.drop 4) x).1 = .ok u by rw [e3])
  have keep := hold_keeps (O := O) (g := g) x v (req.drop 4) v
  rw [e3] at keep
  rw [r1, r2]
  refine ⟨_, ?_, π, hπ, rfl⟩
  dsimp only
  refine (yields_ask (hv ▸ sv : Serves W κ l (.open (number (req.take 4))) (some o) m' m')).bind ?_
  show Yields W (pure _) _ _ _
  rw [hr, ← hv, ← keep.1.1, hide_nonce, if_pos (keep.2 ▸ hlt)]
  simp only [hideNonce]
  split
  · rw [pack_nil, plus_nil]; exact yields_pure _
  · rw [plus_pack (by rw [opVals_length, opVals_length]) (List.ne_nil_of_length_pos (by
      rw [opVals_length]; exact Nat.mul_pos (by norm_num) (Nat.succ_pos _))), opVals_add]
    exact yields_pure _

end Refine.RangeKeys.Code
