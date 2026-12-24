import Refine.Seed.Proof.BatchTop.Machine.Calls

/-! # What a member holds does not change with the round's calls, the listed keys or the parts in its trail -/

set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.BatchTop.Proof.Machine

open Aeneas Aeneas.Std varve Classical Finset Refine.Seed Refine.Seed.Batch Refine.Seed.BatchTop
open _root_.Seed (through hankel)
open _root_.Seed.Phase (Plan Env Member Body Ctx Step Inbox Got Post Part Point Dealing Slot Host Scene Act active nameOf
  runOf frameOf countedOf seedOf context view under catchUp recorded seedsIn joinsIn trueDeal trueShare trueSlices trueRead
  keyPair capsule streamTo sharing parts dealing checked nodes valuesOf maskedOf extract slices note late)
open _root_.Seed.Phase.Real (In)
open _root_.Refine.Seed.Session (Wide rising parties present following packF unpackF setOfPoints words octets numbers sourceOf)
open _root_.Refine.Seed.SessionTop (Block ofBlock toBlock Posts fit vec ringOf ran Ct Vk Msg ctBytes tabled decoded)
open _root_.Refine.Seed.SessionTop.Proof.Machine (Bytes)
open _root_.Refine.Seed.Batch.Proof (Inv Core Many Joined Noted Under)
attribute [local irreducible] rising ofBlock toBlock List.ofFn vec

variable {st : setup.Setup} {G : Given st}

section Trail
variable {H : Calls} {γ : Ground} {π : Process} {c c' : session.Carry} {d : Member F (types st)} {t u : Trail}
theorem Alike.first (h : Alike t u) {s l x} (hx : u.first s l = some x) :
    ∃ x', t.first s l = some x' ∧ x'.id = x.id ∧ x'.parts = x.parts ∧ x'.body = x.body := by
  have e := h.2.2 s l
  rw [hx] at e
  obtain ⟨x', e1, e2⟩ := Option.map_eq_some_iff.1 e
  exact ⟨x', e1, congrArg (·.id) e2, congrArg (·.parts) e2, congrArg (·.body) e2⟩
theorem Alike.none (h : Alike t u) {s l} (hx : u.first s l = none) : t.first s l = none := by
  have e := h.2.2 s l
  rw [hx] at e
  exact Option.map_eq_none_iff.1 e
theorem inv_alike (h : Alike t u) (I : Inv H st γ π c d t) : Inv H st γ π c d u := by
  refine ⟨h.1 ▸ I.toCore, fun s l x hx => ?_, fun s l hx => I.unseen s l (h.none hx), I.twice⟩
  obtain ⟨x', e, e1, e2, e3⟩ := h.first hx
  obtain ⟨a, k, b1, ⟨hd, b2⟩, b3⟩ := I.first s l x' e
  refine ⟨a, k, b1.trans (by rw [Batch.Proof.body_congr e1 e2 e3]), ⟨hd, ?_⟩, b3⟩
  rw [← h.2.1, ← e1, ← e2, ← e3]
  exact b2
theorem holds_alike (h : Alike t u) {r} (I : Holds H st γ π d c t r) : Holds H st γ π d c u r := by
  have e : ∀ s, ((present (parties st) (u.first s)).map fun y => (number s, y.1.val, y.2.id, y.2.body)) =
      (present (parties st) (t.first s)).map fun y => (number s, y.1.val, y.2.id, y.2.body) := fun s => by
    simp only [present, List.map_filterMap, Option.map_map]
    refine List.filterMap_congr fun l _ => ?_
    have := congrArg (Option.map fun x : Log.Message => (number s, l.val, x.id, x.body)) (h.2.2 s l)
    simp only [Option.map_map] at this
    exact this.symm
  unfold Holds Recorded at I ⊢
  simp only [e, ← h.1]
  exact I
theorem inv_carry (h1 : (start st c').batch = (start st c).batch) (h2 : (start st c').out = (start st c).out)
    (I : Inv H st γ π c d t) : Inv H st γ π c' d t :=
  ⟨⟨I.batch.trans h1.symm, I.out.trans h2.symm, I.joins, I.posted, I.early, I.framed, I.went, I.unvalued, I.valued,
    I.values, I.squares, I.squared, I.held⟩, I.first, I.unseen, I.twice⟩
theorem holds_found {r} (x) : Holds H st γ π { d with found := x } c t r ↔ Holds H st γ π d c t r := Iff.rfl
end Trail

/-! ## Calls that agree on what a state reads -/
section Agree
variable {H H' : Calls} {γ : Ground} {π : Process} {c : session.Carry} {d : Member F (types st)} {t : Trail}
/-- The calls agree on posts, runs, names, valid keys and the digest of no part. -/
structure Agree (H H' : Calls) : Prop where
  post : H'.S.post = H.S.post
  run : H'.S.run = H.S.run
  batch : H'.batch = H.batch
  valid : H'.S.kemValid = H.S.kemValid
  nil : H'.S.part [] = H.S.part []
variable (a : Agree H H')
include a
theorem Agree.body (s l x) : bodyOf H' st π d s l x = bodyOf H st π d s l x := by
  have e : Batch.digestsOf H' st = Batch.digestsOf H st := by
    funext u v; simp only [Batch.digestsOf, Session.digestsOf, a.nil]
  unfold bodyOf
  rw [e, a.valid, a.nil]
theorem Agree.name : nameOf (planOf H' st γ d) d = nameOf (planOf H st γ d) d := congrFun (congrFun (congrFun a.batch _) _) _
theorem Agree.runOf : runOf (planOf H' st γ d) d = runOf (planOf H st γ d) d := by
  show (H'.S.run (nameOf (planOf H' st γ d) d) _, _) = (H.S.run (nameOf (planOf H st γ d) d) _, _)
  rw [a.name, a.run]
  rfl
theorem Agree.id : (planOf H' st γ d).id = (planOf H st γ d).id := by
  funext r i u
  exact congrFun (congrFun (congrFun a.post _) _) _
theorem Agree.inv (I : Inv H st γ π c d t) : Inv H' st γ π c d t := by
  refine ⟨⟨I.batch, I.out, fun L hL => ?_, I.posted, I.early, I.framed, I.went, I.unvalued, I.valued, I.values, I.squares,
    I.squared, I.held⟩, fun s l x hx => ?_, I.unseen, I.twice⟩
  · have := I.joins L hL
    unfold Batch.Proof.Joined at this ⊢
    rwa [a.valid]
  · obtain ⟨b0, k, b1, b2, b3⟩ := I.first s l x hx
    refine ⟨b0, k, by rwa [a.body], ?_, ?_⟩
    · unfold Noted at b2 ⊢
      rwa [a.post]
    · cases s <;> simp only [Under] at b3 ⊢ <;> first | exact b3 | rwa [a.name] | rwa [a.runOf]
end Agree

theorem sharing_congr {τ : _root_.Seed.Phase.Types} {q q' : Plan F τ} (h1 : q'.run = q.run) (h2 : q'.kem = q.kem)
    (h3 : q'.streamed = q.streamed) (T fr i s κ x) : sharing q' T fr i s κ x = sharing q T fr i s κ x := by
  simp only [sharing, nodes, streamTo, capsule, _root_.Seed.Phase.Frame.run, h1, h2, h3]

section Calls
variable {T : Posts} {Nm : Names st} {y : Y G} {j : F} {K K' μ μ' J J' ρ ρ' jk jk' sk sk'} {H H' : Calls}
  (e : H = callsOf T Nm K μ y J ρ jk sk j) (e' : H' = callsOf T Nm K' μ' y J' ρ' jk' sk' j)
  (h1 : μ'.batch = μ.batch) (h2 : μ'.out = μ.out) {c : session.Carry} {d : Member F (types st)} {t : Trail}
include e e' h1 h2
theorem agree_calls : Agree H H' := by
  subst e e'
  refine ⟨?_, ?_, rfl, rfl, (part_nil rfl).trans (part_nil rfl).symm⟩
  · funext k l head
    have : postIn y.2.2.1 μ' k l head = postIn y.2.2.1 μ k l head := by
      unfold postIn
      dsimp only
      rw [Batch.Proof.bodyOf_congr (m := bare μ') (m' := bare μ) h2 rfl]
    show ((postIn y.2.2.1 μ' k l head).map _).getD _ = ((postIn y.2.2.1 μ k l head).map _).getD _
    rw [this]
  · unfold callsOf
    dsimp only
    rw [h1, h2]
theorem inv_calls (I : Inv H st (ground G) (proc G j) c d t) : Inv H' st (ground G) (proc G j) c d t :=
  (agree_calls e e' h1 h2).inv I
omit h1 h2 in
theorem same_calls : H'.go = H.go ∧ H'.keyLeaf = H.keyLeaf ∧ H'.S.node = H.S.node ∧ H'.S.kemKey = H.S.kemKey ∧
    H'.S.kemExpanded = H.S.kemExpanded ∧ H'.S.encaps = H.S.encaps ∧ H'.S.decaps = H.S.decaps := by
  subst e e'
  unfold callsOf reading
  dsimp only
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
omit e' h1 h2 in
theorem hedgeSeed_zero : hedgeSeed H st (ground G) (proc G j) d = 0 := by
  subst e
  unfold hedgeSeed
  generalize nameOf _ d = n
  unfold callsOf
  simp
theorem tables_calls (hJ : J' = J) : tables H' st = tables H st := by
  have a : H'.S.drawWide = H.S.drawWide ∧ (∀ s i c l, H'.S.drawKey s i c 1 l = H.S.drawKey s i c 1 l) ∧
      H'.S.drawValues = H.S.drawValues ∧ H'.S.stream = H.S.stream ∧ H'.S.weigh = H.S.weigh := by
    subst e e' hJ
    unfold callsOf
    dsimp only
    rw [h1, h2]
    exact ⟨rfl, fun _ _ _ _ => (if_pos rfl).trans (if_pos rfl).symm, rfl, rfl, rfl⟩
  unfold tables
  simp only [a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2]
theorem holds_calls (hs : sk' = sk) (hJ : t.posted = some .deal → J' = J)
    (hc : countedOf (planOf H' st (ground G) d) d = countedOf (planOf H st (ground G) d) d) {r}
    (I : Holds H st (ground G) (proc G j) d c t r) : Holds H' st (ground G) (proc G j) d c t r := by
  have a := agree_calls e e' h1 h2
  obtain ⟨go, kl, nd, k1, k2, k3, k4⟩ := same_calls e e'
  have ctx : context (planOf H' st (ground G) d) d = context (planOf H st (ground G) d) d := funext fun s => by
    cases s <;> simp only [context, a.name, a.runOf, hc]
    all_goals exact congrArg Ctx.go (congrFun (congrFun go _) _)
  have sd : (env H' st (proc G j)).seed = (env H st (proc G j)).seed := funext fun n => by
    rw [seed_is e, seed_is e', h1, h2]
  have seed : seedOf (planOf H' st (ground G) d) (env H' st (proc G j)) d =
      seedOf (planOf H st (ground G) d) (env H st (proc G j)) d := by rw [seedOf, seedOf, sd, a.name]
  have hedge : hedgeSeed H' st (ground G) (proc G j) d = hedgeSeed H st (ground G) (proc G j) d := by
    rw [hedgeSeed_zero e, hedgeSeed_zero e']
  have sg : signer H' st (proc G j) = signer H st (proc G j) := by rw [signer_is e, signer_is e', hs]
  have ks : KeysAre H' st (ground G) d = KeysAre H st (ground G) d := by
    funext k; simp only [KeysAre, keyLeaves, kl, nd]
  have own : t.posted = some .deal → ∀ s κ x, sharing (planOf H' st (ground G) d) (tables H' st)
      (frameOf (planOf H' st (ground G) d) d) x s κ x = sharing (planOf H st (ground G) d) (tables H st)
      (frameOf (planOf H st (ground G) d) d) x s κ x := fun p s κ x => by
    have tb := tables_calls e e' h1 h2 (hJ p)
    have fr : frameOf (planOf H' st (ground G) d) d = frameOf (planOf H st (ground G) d) d := by
      unfold frameOf
      rw [a.name]
      rfl
    rw [tb, fr]
    refine sharing_congr (q := planOf H st (ground G) d) (q' := planOf H' st (ground G) d) ?_ ?_ rfl ..
    · funext n x
      show (H'.S.run n _, _) = (H.S.run n _, _)
      rw [a.run]
    · show (⟨fun s => (H'.S.kemKey s, H'.S.kemExpanded s), H'.S.encaps, H'.S.decaps⟩ : _root_.Seed.Kem _ _ _ _ _ _) =
        ⟨fun s => (H.S.kemKey s, H.S.kemExpanded s), H.S.encaps, H.S.decaps⟩
      rw [k1, k2, k3, k4]
  unfold Holds at I ⊢
  dsimp only at I ⊢
  rw [ctx, a.name, a.runOf, a.id, hc, seed, hedge, sg, ks]
  by_cases p : t.posted = some .deal
  · simp only [own p]
    exact I
  · rw [if_neg p] at I ⊢
    exact I
end Calls

/-! ## The setup with other listed keys -/

section ReEq
variable {R : setup.Keyring} {H : Calls}
/-- The setup with other listed keys. -/
abbrev re (st : setup.Setup) (R : setup.Keyring) : setup.Setup := { st with keys := R }
theorem partBytes_re : partBytes (st := re st R) = partBytes (st := st) := by
  funext a x; rcases x with _ | ⟨c, r⟩ <;> rfl
theorem plan_re : plan H (re st R) = plan H st := by
  funext γ a w; unfold plan; rw [partBytes_re]; rfl
theorem planOf_re : planOf H (re st R) = planOf H st := by
  funext γ m; unfold planOf; rw [plan_re]; rfl
theorem bodyOf_re : bodyOf H (re st R) = bodyOf H st := by
  funext π m s i x
  unfold bodyOf
  cases s <;> dsimp only
  case deal =>
    show (match (if x.parts.length = st.n.val then unpackF x.body ((3 * st.f.val + 1) * 36) else none) with
      | some l => _ | none => _) = _
    cases (if x.parts.length = st.n.val then unpackF x.body ((3 * st.f.val + 1) * 36) else none) <;> rfl
  case spread =>
    refine if_congr Iff.rfl rfl ?_
    show (match x.part.map (unpackF · (width st)) with | none => _ | some none => _ | some (some l) => _) = _
    rcases x.part.map (unpackF · (width st)) with _ | _ | _ <;> rfl
  all_goals rfl
theorem contextOf_re : contextOf (re st R) = contextOf st := funext fun c => by cases c <;> rfl
theorem postOf_re : postOf H (re st R) = postOf H st := by
  funext π m c b k s j; unfold postOf; rw [contextOf_re]; rfl
theorem inboxAt_re : Batch.inboxAt H (re st R) = Batch.inboxAt H st := by
  funext π m c t b k; unfold Batch.inboxAt; rw [postOf_re, bodyOf_re]; rfl
theorem contexts_re : Batch.contexts H (re st R) = Batch.contexts H st := by
  funext γ π m c t b s; unfold Batch.contexts; rw [planOf_re, inboxAt_re]; rfl
theorem inboxOf_re : Batch.inboxOf H (re st R) = Batch.inboxOf H st := by
  funext γ π m c t b; unfold Batch.inboxOf; rw [contexts_re, inboxAt_re]
theorem next_re : next H (re st R) = next H st := by
  funext γ π m c t b; unfold next; rw [planOf_re, inboxOf_re]; rfl
theorem trailTo_re : Batch.trailTo H (re st R) = Batch.trailTo H st := by
  funext γ π m c t b m'; unfold Batch.trailTo; rw [contexts_re, postOf_re]; rfl
theorem hedgeSeed_re : hedgeSeed H (re st R) = hedgeSeed H st := by
  funext γ π m; unfold hedgeSeed; rw [planOf_re]; rfl
theorem holds_re : Holds H (re st R) = Holds H st := by
  funext γ π m c t r; unfold Holds; rw [planOf_re, contextOf_re, hedgeSeed_re]; rfl
theorem clashes_re : Clashes H (re st R) = Clashes H st := by
  funext γ π m c t b; unfold Clashes; rw [contexts_re, postOf_re, contextOf_re]
theorem repeats_re : Repeats H (re st R) = Repeats H st := by
  funext γ π m c t b; unfold Repeats; rw [contexts_re, postOf_re, bodyOf_re]; rfl
theorem mimics_re : Mimics H (re st R) = Mimics H st := by
  funext γ π m c t b; unfold Mimics; rw [planOf_re, inboxOf_re, trailTo_re]; rfl
theorem refusal_re : refusal H (re st R) = refusal H st := by
  funext γ π m c t b; unfold refusal; rw [planOf_re, inboxOf_re]; rfl
theorem bodyBytes_re : bodyBytes (re st R) = bodyBytes st := by
  funext π m u
  cases u
  case state x =>
    refine congrArg (List.flatMap · _) (funext fun i => ?_)
    rcases x i with _ | ⟨_, _⟩ <;> rfl
  all_goals rfl
theorem partsBytes_re : partsBytes (re st R) = partsBytes st := by
  funext m u
  obtain ⟨k, u, p⟩ := u
  unfold partsBytes
  rw [partBytes_re]
  cases u
  case spreadKeys x => cases x <;> rfl
  all_goals rfl
theorem reply_re : Batch.reply H (re st R) = Batch.reply H st := by
  funext γ π m a b u; unfold Batch.reply; rw [planOf_re, contextOf_re, hedgeSeed_re, bodyBytes_re, partsBytes_re]; rfl
theorem inv_re {γ π c t} {d : Member F (types st)} (I : Inv H st γ π c d t) : Inv H (re st R) γ π c d t := by
  refine ⟨⟨I.batch, I.out, I.joins, I.posted, I.early, I.framed, I.went, I.unvalued, I.valued, ?_, I.squares,
    I.squared, I.held⟩, fun s l x hx => ?_, I.unseen, I.twice⟩
  · rw [plan_re]; exact I.values
  · obtain ⟨b0, k, b1, b2, b3⟩ := I.first s l x hx
    refine ⟨b0, k, by rw [bodyOf_re]; exact b1, ?_, ?_⟩
    · unfold Noted at b2 ⊢
      rw [contextOf_re]; exact b2
    · cases s <;> simp only [Under] at b3 ⊢ <;> first | exact b3 | (rw [planOf_re]; exact b3)
end ReEq

section Re
open Aeneas.Std.WP
variable [varve_keys.Ext] {R : setup.Keyring} {H : Calls} {γ : Ground} {π : Process} {c : session.Carry}
  {d : Member F (types st)} {t : Trail} {r : varve_keys.batch.Member}
theorem new_re (me : U16) (x : table.Table) (hH : CallsAre H) (hs : SetupOk st)
    (h1 : table.Table.root x ⦃ u => dig u = γ.root ⦄) (h2 : x.head.sid = st.sid ∧ dig x.head.run = γ.run) (h3 : me.val = π.me) (h4 : Fits st π c)
    (h5 : c.faulty.length < 2 ^ 16) :
    varve_keys.batch.Member.new { st with keys := R } me x c ⦃ o =>
      if Admits st γ π c ∧ (signer H st π).isSome then ∃ r, o = .Ok r ∧ Holds H st γ π (start st c) c {} r else o = .Err c ⦄ := by
  have := Batch.Proof.new H (re st R) γ π me x c hH hs h1 h2 h3 h4 h5
  rw [holds_re] at this
  exact this
theorem round_re (hH : CallsAre H) (hr : Ready H { st with keys := R }) (hf : Fits st π c) (ha : Admits st γ π c)
    (I : Inv H st γ π c d t) (hh : Holds H st γ π d c t r) {id : setup.Identity} (b : Slice U8) {k}
    (hk : signer H st π = some k) (hid : Log.SigningOk id.signing) (hd : 25 ≤ last st d → d.digits.isSome)
    (h1 : d.last ≠ some .reveal) (h2 : d.last ≠ some .show) (c1 : ¬ Clashes H st γ π d c t (Rust.nats b.val))
    (c2 : ¬ Repeats H st γ π d c t (Rust.nats b.val)) :
    varve_keys.batch.Member.step r { st with keys := R } id b ⦃ o =>
      let b := Rust.nats b.val
      if d.last ≠ none ∧ Log.entriesFrom b 0 = none then o = (.Err .Malformed, r) else
      match next H st γ π d c t b with
      | none => o = (.Err .TooFew, r)
      | some (m', y) => Holds H st γ π m' c (Batch.trailTo H st γ π d c t b m') o.2 ∧ match y with
        | none => o.1 = .Err (refusal H st γ π d c t b)
        | some y => Log.outcome octets o.1 = (Batch.reply H st γ π m' id.signing k y).elim (.inr .Signing) .inl ⦄ := by
  have := Batch.Proof.round_of (st := re st R) (m := d) ⟨hH, hr, hf, ha, inv_re I, by rw [holds_re]; exact hh⟩ (id := id) b hk hid hd h1 h2
  rw [clashes_re, repeats_re, next_re, holds_re, trailTo_re, refusal_re, reply_re] at this
  refine spec_mono this fun o ho => ?_
  have ho := (ho.resolve_left c1).resolve_left c2
  dsimp only at ho ⊢
  by_cases k : d.last ≠ none ∧ Log.entriesFrom (Rust.nats b.val) 0 = none
  · rw [if_pos k] at ho ⊢; exact ho
  rw [if_neg k] at ho ⊢
  generalize next H st γ π d c t (Rust.nats b.val) = u at ho ⊢
  rcases u with _ | ⟨m', _ | y⟩ <;> exact ho
theorem void_re (hH : CallsAre H) (hr : Ready H { st with keys := R }) (hf : Fits st π c) (ha : Admits st γ π c)
    (I : Inv H st γ π c d t) (hh : Holds H st γ π d c t r) (b : Slice U8) (hl : d.last = some .reveal)
    (c1 : ¬ Repeats H st γ π d c t (Rust.nats b.val)) (c2 : ¬ Mimics H st γ π d c t (Rust.nats b.val)) :
    varve_keys.batch.Member.blame r { st with keys := R } b ⦃ o =>
      let b := Rust.nats b.val
      if Log.entriesFrom b 0 = none then o = (.Err .Malformed, r) else
      ∃ m', next H st γ π d c t b = some (m', none) ∧
        if m'.last = some .reveal then
          o.1 = .Err .TooFew ∧ Holds H st γ π m' c (Batch.trailTo H st γ π d c t b m') o.2 else
        ∃ named silent c', o.1 = .Ok (.Void named silent c') ∧
          (∃ y ∈ m'.found, (words named).Perm (numbers y.1) ∧ (words silent).Perm (numbers y.2)) ∧
          start st c' = { m' with found := none } ∧
          c'.run = c.run ∧ c'.keys = c.keys ∧ c'.batch.val = c.batch.val + 1 ∧
          words c'.faulty = addNew (addNew (words c.faulty) (words named)) (if st.plan.timely then words silent else []) ∧
          Fits st π c' ⦄ := by
  have := Batch.Proof.void_of (st := re st R) (m := d) ⟨hH, hr, hf, ha, inv_re I, by rw [holds_re]; exact hh⟩ b hl
  rw [repeats_re, mimics_re, next_re, holds_re, trailTo_re] at this
  refine spec_mono this fun o ho => ?_
  have ho := (ho.resolve_left c1).resolve_left c2
  dsimp only at ho ⊢
  by_cases k : Log.entriesFrom (Rust.nats b.val) 0 = none
  · rw [if_pos k] at ho ⊢; exact ho
  rw [if_neg k] at ho ⊢
  obtain ⟨m', e, ho⟩ := ho
  refine ⟨m', e, ?_⟩
  by_cases l : m'.last = some .reveal
  · rw [if_pos l] at ho ⊢; exact ho
  rw [if_neg l] at ho ⊢
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, -⟩ := ho
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩
theorem stops_re (hH : CallsAre H) (hs : SetupOk st) (id : setup.Identity) (b : Slice U8) (hk : Log.KeysOk r.carry.keys)
    (h1 : 1 ≤ r.me.val) (h2 : r.me.val ≤ st.n.val) (own : r.carry.sid = st.sid) (hl : r.last = some .Show) :
    varve_keys.batch.Member.step r { st with keys := R } id b ⦃ o =>
      o = (.Err (if (Log.entriesFrom (Rust.nats b.val) 0).isSome then .Order else .Malformed), r) ⦄ :=
  Batch.Proof.round_late id b (.inr hl) ▸ (Batch.Proof.stops H (re st R) id r b hH hs hk h1 h2).1 own (.inr hl)
end Re

end Refine.Seed.BatchTop.Proof.Machine
