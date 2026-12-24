import Refine.RangeKeys.Proof.Game.BlindOpen
/-! # The reduction in round 8 -/
noncomputable section
namespace Refine.RangeKeys.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Bridge Classical Function
open Refine.Nilas (label eval eval_pure eval_bind eval_call first terms encodeList)
open Refine.Nilas.Code (value)
open _root_.RangeKeys (Party Op Cover Forgery Ending Full.Point Full.Move Full.host)

variable {Y : Setting} {g : Group} {W : World (frame Y g)} {κ : Fin Y.U} {l : Fin Y.n} {m m' : Model Y} {O : Oracles}

/-- The reduction fetches the commitments that a list of openings calls. -/
theorem mem_commits (hY : Y.Ok) (hF : (frame Y g).Ok) {ops : Bytes} (fit : SeedsFit ops) (len : ops.length = 51 * Y.G.D)
    (e : Fin Y.G.D → Fin Y.n × Fin Y.G.Λ) (j : Fin Y.G.D) :
    Open.g (κ, e j) (opsOf ops j) ∈ commits κ (List.ofFn fun j => ((e j).1.val + 1, (e j).2.val)) ops := by
  have hD : Y.G.D = Y.f + 1 := rfl
  rw [commits, List.take_of_length_le (by simp only [List.length_ofFn]; rfl), List.mem_filterMap]
  refine ⟨(((e j).1.val + 1, (e j).2.val), j.val), ?_, ?_⟩
  · exact List.mem_iff_getElem.2 ⟨j.val, by simp only [List.length_zipIdx, List.length_ofFn]; exact j.isLt, by
      simp only [List.getElem_zipIdx, List.getElem_ofFn, zero_add]⟩
  · have := j.isLt
    dsimp only
    rw [← opBytes_opsOf fit j (by rw [len]; exact Nat.mul_le_mul_left _ (Nat.succ_le_of_lt j.isLt)), named_stem hY [] (e j).1 (e j).2]
    rfl
/-- The tabled oracles answer as the table where it holds the true answers. -/
theorem tabled_key (hY : Y.Ok) {T' : Table Y.sam} {sid : Bytes} (i : Fin Y.n) (b : Fin Y.G.Λ) (op : Op)
    (h : T' (.g (κ, i, b) op) = W.T (.g (κ, i, b) op)) :
    commitKey (tabled (based Y g.a) T' κ sid) sid (i.val + 1) b.val (opBytes op) =
      (List.ofFn (W.T (.g (κ, i, b) op) : Dig × Cover Y.G).1, (W.T (.g (κ, i, b) op) : Dig × Cover Y.G).2.1) := by
  rw [(commits_tabled (T := T') hY κ sid i b op).1, h]
theorem tabled_nonce (hY : Y.Ok) {T' : Table Y.sam} {sid : Bytes} (i : Fin Y.n) (b : Fin Y.G.Λ) (op : Op)
    (h : T' (.g (κ, i, b) op) = W.T (.g (κ, i, b) op)) :
    commitNonce (tabled (based Y g.a) T' κ sid) Y.G.b sid (i.val + 1) b.val (opBytes op) =
      (List.ofFn (W.T (.g (κ, i, b) op) : Dig × Cover Y.G).1, (W.T (.g (κ, i, b) op) : Dig × Cover Y.G).2.2) := by
  rw [(commits_tabled (T := T') hY κ sid i b op).2, h]
theorem openKey_eq {O O' : Oracles} {sid sid' : Bytes} {K lots : List ℕ} {cms ops : Bytes} {sum : Vec 6 Fq}
    (h : SeedsFit ops → ops.length = 51 * K.length → ∀ j < K.length, commitKey O sid K[j]! lots[j]! (cut ops (51 * j) 51) =
      commitKey O' sid' K[j]! lots[j]! (cut ops (51 * j) 51)) :
    openKey O sid K lots cms ops sum = openKey O' sid' K lots cms ops sum := by
  unfold openKey
  by_cases c1 : ops.length ≠ 51 * K.length
  · simp only [if_pos c1]
  simp only [if_neg c1]
  by_cases c2 : SeedsFit ops
  · have e := h c2 (not_not.1 c1)
    have i1 : (∀ j < K.length, cut cms (64 * j) 64 = (commitKey O sid K[j]! lots[j]! (cut ops (51 * j) 51)).1) ↔
        ∀ j < K.length, cut cms (64 * j) 64 = (commitKey O' sid' K[j]! lots[j]! (cut ops (51 * j) 51)).1 :=
      forall₂_congr fun j hj => by rw [e j hj]
    have s1 : ∑ j ∈ Finset.range K.length, (commitKey O sid K[j]! lots[j]! (cut ops (51 * j) 51)).2 =
        ∑ j ∈ Finset.range K.length, (commitKey O' sid' K[j]! lots[j]! (cut ops (51 * j) 51)).2 :=
      Finset.sum_congr rfl fun j hj => by rw [e j (Finset.mem_range.1 hj)]
    by_cases c3 : ∀ j < K.length, cut cms (64 * j) 64 = (commitKey O sid K[j]! lots[j]! (cut ops (51 * j) 51)).1
    · rw [if_pos ⟨c2, c3⟩, if_pos ⟨c2, i1.1 c3⟩, s1]
    · rw [if_neg fun k => c3 k.2, if_neg fun k => c3 (i1.2 k.2)]
  · simp only [c2, false_and, if_false]

theorem acts_vouch (z : KeyOpened) (i : Identity) (ops r : Bytes) : acts g κ l (.opened z) (.vouch i ops r) = (do
    let T ← fetch (blank Y) (commits κ (z.plan.makers.zip z.lots) ops)
    let .signer y := (step (tabled (based Y g.a) T κ z.session.sid) g (.opened z) (.vouch i ops r)).1
      | pure (step (tabled (based Y g.a) T κ z.session.sid) g (.opened z) (.vouch i ops r))
    let T ← fetch T [.h y.pk]
    (fun _ => step (tabled (based Y g.a) T κ z.session.sid) g (.opened z) (.vouch i ops r)) <$>
      ask κ l (.vouch (opsOf ops) (g.h ++ z.session.terms.bytes))) := by
  unfold acts
  dsimp only
  generalize step (tabled (based Y g.a) (fun _ => Classical.ofNonempty) κ (Local.opened z).sid) g (Local.opened z) (Call.vouch i ops r) = y
  rcases y with ⟨a, _ | _ | _⟩ <;> rfl
theorem step_vouch (O : Oracles) (z : KeyOpened) (i : Identity) (ops r : Bytes) :
    step O g (.opened z) (.vouch i ops r) = next .signer (z.vouch O g i ops r) := rfl
/-- The reduction's state for an opened key. -/
def hideOpened (W : World (frame Y g)) (κ : Fin Y.U) (l : Fin Y.n) (m : Model Y) (π : GamePlan (frame Y g)) (x : KeyOpened) : KeyOpened :=
  ⟨x.session, x.plan, x.digest, x.lots, x.digests, List.ofFn (theirSum W κ l π none), x.layout, x.nonces.mapIdx (hideNonce W κ l m π)⟩
set_option maxRecDepth 4000 in
theorem hideOpened_eq (W : World (frame Y g)) (κ : Fin Y.U) (l : Fin Y.n) (m : Model Y) (π : GamePlan (frame Y g)) (x : KeyOpened) :
    (hideOpened W κ l m π x).session = x.session ∧ (hideOpened W κ l m π x).plan = x.plan ∧ (hideOpened W κ l m π x).lots = x.lots ∧
      (hideOpened W κ l m π x).digests = x.digests ∧ (hideOpened W κ l m π x).digest = x.digest ∧
      (hideOpened W κ l m π x).layout = x.layout ∧ (hideOpened W κ l m π x).share = List.ofFn (theirSum W κ l π none) ∧
      (hideOpened W κ l m π x).nonces = x.nonces.mapIdx (hideNonce W κ l m π) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem hideNonce_known {π : GamePlan (frame Y g)} (h : (m'.1.proc κ l).known = (m.1.proc κ l).known) :
    hideNonce W κ l m' π = hideNonce W κ l m π := by
  funext v e; simp only [hideNonce, h]
theorem mirrors_vouch (hY : Y.Ok) (hF : (frame Y g).Ok) {x : KeyOpened} (plays : Plays W κ l m (.opened x)) {x' : Local}
    (blind : Blind W κ l m (.opened x) x') (p : Plain Y g.a O) (reads : Reads W κ O x.session.sid) {id ops rnd}
    (known : (m'.1.proc κ l).known = (m.1.proc κ l).known) (le : m.1.Le m'.1)
    (t : Told' W κ l m m' O (.opened x) (.vouch id ops rnd)) : Mirrors W κ l m m' O (.opened x) x' (.vouch id ops rnd) := by
  obtain ⟨π, hπ, rfl⟩ := blind
  obtain ⟨π', holds, inn, pl, t0, lots, digs, share, non, kn⟩ := plays
  obtain rfl : π = π' := Option.some.inj (hπ.symm.trans holds.1)
  have dok := pl.2.1
  have mk : x.plan.makers = List.ofFn fun j => (π.place none j).1.val + 1 := pl.2.2.2.1
  have hL : x.plan.makers.zip x.lots = List.ofFn fun j => ((π.place none j).1.val + 1, (π.place none j).2.val) := by
    rw [mk, lots]
    exact List.ext_getElem (by simp) fun k h1 h2 => by rw [List.getElem_zip, List.getElem_ofFn, List.getElem_ofFn, List.getElem_ofFn]
  /- under any table that holds the fetched points, the openings give the key of the model -/
  have key1 : ∀ T' : Table Y.sam, (∀ z ∈ commits κ (x.plan.makers.zip x.lots) ops, T' z.point = W.T z.point) →
      openKey (tabled (based Y g.a) T' κ x.session.sid) x.session.sid x.plan.makers x.lots x.digests ops x.plan.sum =
        openKey O x.session.sid x.plan.makers x.lots x.digests ops x.plan.sum := fun T' hT => by
    by_cases c : SeedsFit ops ∧ ops.length = 51 * Y.G.D
    · refine openKey_eq fun fit len j hj => ?_
      rw [mk, List.length_ofFn] at hj
      have e1 : (List.ofFn fun j => (π.place none j).1.val + 1)[j]! = (π.place none ⟨j, hj⟩).1.val + 1 := ofFn_get _ ⟨j, hj⟩
      have e2 : x.lots[j]! = (π.place none ⟨j, hj⟩).2.val := by rw [lots]; exact ofFn_get _ ⟨j, hj⟩
      rw [mk, e1, e2, ← opBytes_opsOf fit ⟨j, hj⟩ (by rw [c.2]; exact Nat.mul_le_mul_left _ hj),
        tabled_key (i := (π.place none ⟨j, hj⟩).1) (b := (π.place none ⟨j, hj⟩).2) hY _
          (hT (.g (κ, π.place none ⟨j, hj⟩) (opsOf ops ⟨j, hj⟩)) (hL ▸ mem_commits (κ := κ) hY hF c.1 c.2 (π.place none) ⟨j, hj⟩))]
      exact (reads.key (π.place none ⟨j, hj⟩).1 (π.place none ⟨j, hj⟩).2 _ (dok.2 _).1).symm
    · refine openKey_eq fun fit len => absurd ⟨fit, by rw [len, mk, List.length_ofFn]⟩ c
  have k1 := key1 (fetched W.T (blank Y) (commits κ (x.plan.makers.zip x.lots) ops)) fun z hz => fetched_at _ _ _ _ (.inr ⟨z, hz, rfl⟩)
  have sg : ∀ T' (s : Bytes), id.sign (tabled (based Y g.a) T' κ x.session.sid) "range-keys/vouch" s rnd =
      id.sign O "range-keys/vouch" s rnd := fun T' s => by rw [(plain_tabled T' g.a κ x.session.sid).sign_eq, p.sign_eq]
  obtain ⟨G, V⟩ : ∃ G : Session → Except range_keys.Abort Unit, ∀ (O₁ : Oracles) (z : KeyOpened), z.vouch O₁ g id ops rnd =
      (G z.session >>= fun _ =>
      openKey O₁ z.session.sid z.plan.makers z.lots z.digests ops z.plan.sum >>= fun t =>
      id.sign O₁ "range-keys/vouch" (statement g (PK.of g.a t).encode z.session.terms) rnd >>= fun σ =>
      pure (⟨z.session, z.digest, (PK.of g.a t).encode, take 64 (O₁.h (PK.of g.a t).encode), vec5 z.share, z.layout, z.nonces, 0⟩, σ)) :=
    ⟨fun s => s.on g >>= fun _ => if g.key s.links.me ≠ id.pub then .error .Identity else .ok (), fun _ z => by
      unfold KeyOpened.vouch
      dsimp only
      cases z.session.on g
      · rfl
      · simp only [Bind.bind, Except.bind]; split <;> rfl⟩
  show Mirrors W κ l m m' O (.opened x) (.opened (hideOpened W κ l m π x)) (.vouch id ops rnd)
  have s₀ := hideOpened_eq W κ l m π x
  generalize hideOpened W κ l m π x = x₀ at s₀ ⊢
  have U : ∀ T', step (tabled (based Y g.a) T' κ x₀.session.sid) g (.opened x₀) (.vouch id ops rnd) =
      next .signer (KeyOpened.vouch (tabled (based Y g.a) T' κ x.session.sid) g x₀ id ops rnd) := fun _ => by
    rw [s₀.1]; rfl
  have refuse : ∀ e, x.vouch O g id ops rnd = .error e →
      KeyOpened.vouch (tabled (based Y g.a) (fetched W.T (blank Y) (commits κ (x.plan.makers.zip x.lots) ops)) κ x.session.sid) g x₀
        id ops rnd = .error e → Mirrors W κ l m m' O (.opened x) (.opened x₀) (.vouch id ops rnd) := fun e r1 r2 => by
    simp only [Told', step_vouch, r1, next] at t
    obtain rfl : m' = m := t
    simp only [Mirrors, step_vouch, r1, next]
    refine ⟨.gone, ?_, rfl⟩
    rw [acts_vouch]
    refine (yields_fetch _ _).bind ?_
    simp only [s₀.2.1, s₀.2.2.1, U, r2, next]
    exact yields_pure _
  cases e_on : G x.session with
  | error e => exact refuse e (by rw [V, e_on]; rfl) (by rw [V, s₀.1, e_on]; rfl)
  | ok _ =>
  cases e_k : openKey O x.session.sid x.plan.makers x.lots x.digests ops x.plan.sum with
  | error e => exact refuse e (by rw [V, e_on]; simp only [Bind.bind, Except.bind, e_k]) (by
      rw [V, s₀.1, s₀.2.1, s₀.2.2.1, s₀.2.2.2.1, e_on]; simp only [Bind.bind, Except.bind]; rw [k1, e_k])
  | ok tk =>
  cases e_s : id.sign O "range-keys/vouch" (statement g (PK.of g.a tk).encode x.session.terms) rnd with
  | error e => exact refuse e (by rw [V, e_on]; simp only [Bind.bind, Except.bind, e_k, e_s]) (by
      rw [V, s₀.1, s₀.2.1, s₀.2.2.1, s₀.2.2.2.1, e_on]; simp only [Bind.bind, Except.bind]; rw [k1, e_k]; simp only [sg, e_s])
  | ok σ =>
  have k2 := key1 (fetched W.T (fetched W.T (blank Y) (commits κ (x.plan.makers.zip x.lots) ops)) [.h (PK.of g.a tk).encode])
    fun z hz => fetched_at _ _ _ _ (.inl (fetched_at _ _ _ _ (.inr ⟨z, hz, rfl⟩)))
  have hh : (fetched W.T (fetched W.T (blank Y) (commits κ (x.plan.makers.zip x.lots) ops)) [.h (PK.of g.a tk).encode])
      (.h (PK.of g.a tk).encode) = O.h (PK.of g.a tk).encode :=
    (fetched_at _ _ _ _ (.inr ⟨_, List.mem_singleton_self _, rfl⟩)).trans (reads.h _).symm
  have r1 : x.vouch O g id ops rnd = .ok (⟨x.session, x.digest, (PK.of g.a tk).encode, take 64 (O.h (PK.of g.a tk).encode),
      vec5 x.share, x.layout, x.nonces, 0⟩, σ) := by
    rw [V, e_on]; simp only [Bind.bind, Except.bind, e_k, e_s]; rfl
  have r₁ : ∃ z, KeyOpened.vouch (tabled (based Y g.a) (fetched W.T (blank Y) (commits κ (x.plan.makers.zip x.lots) ops)) κ x.session.sid)
      g x₀ id ops rnd = .ok (z, σ) ∧ z.pk = (PK.of g.a tk).encode := by
    rw [V, s₀.1, s₀.2.1, s₀.2.2.1, s₀.2.2.2.1, e_on]; simp only [Bind.bind, Except.bind]; rw [k1, e_k]; simp only [sg, e_s]
    exact ⟨_, rfl, rfl⟩
  obtain ⟨z₁, r₁, pk₁⟩ := r₁
  have r₂ : KeyOpened.vouch (tabled (based Y g.a) (fetched W.T (fetched W.T (blank Y) (commits κ (x.plan.makers.zip x.lots) ops))
      [.h (PK.of g.a tk).encode]) κ x.session.sid) g x₀ id ops rnd = .ok (⟨x.session, x.digest, (PK.of g.a tk).encode,
      take 64 (O.h (PK.of g.a tk).encode), theirSum W κ l π none, x.layout, x.nonces.mapIdx (hideNonce W κ l m π), 0⟩, σ) := by
    rw [V, s₀.1, s₀.2.1, s₀.2.2.1, s₀.2.2.2.1, e_on]; simp only [Bind.bind, Except.bind]; rw [k2, e_k]
    simp only [sg, e_s, s₀.2.2.2.2.1, s₀.2.2.2.2.2.1, s₀.2.2.2.2.2.2.1, s₀.2.2.2.2.2.2.2, vec5_ofFn]
    show Except.ok _ = _
    exact congrArg (fun h => Except.ok (Signer.mk x.session x.digest (PK.of g.a tk).encode (take 64 h) _ _ _ 0, σ)) hh
  simp only [Told', step_vouch, r1, next] at t
  obtain ⟨sv, -⟩ := t
  simp only [Mirrors, step_vouch, r1, next]
  refine ⟨.signer ⟨x.session, x.digest, (PK.of g.a tk).encode, take 64 (O.h (PK.of g.a tk).encode), theirSum W κ l π none, x.layout,
    x.nonces.mapIdx (hideNonce W κ l m π), 0⟩, ?_, ?_⟩
  · rw [acts_vouch]
    refine (yields_fetch _ _).bind ?_
    simp only [s₀.2.1, s₀.2.2.1, U, r₁, next]
    refine (yields_fetch _ _).bind ?_
    simp only [pk₁, U, r₂, next]
    rw [s₀.1]
    exact (yields_ask sv).map _
  · simp only [World.after]
    exact ⟨π, (le.proc κ l).plan _ holds.1, by rw [hideNonce_known known]⟩

end Refine.RangeKeys.Code
