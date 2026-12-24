import MoulinMajority.Adaptive.OnBytes.Witness.Runs.TieParts
/-! # A reply, on both wires -/
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Witness.Runs
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {σ β β' : Type} {Q : Keep G} {L : ActS G σ} {act : ActA G σ} {mover : σ → Party G} {kind : σ → ℕ} {Fr : ℕ → Bytes → Prop}
  {armed : σ → Prop} {l : MoulinMajority.Link (S0 G)} {rid : Option (SessionId G)} {wide : Option ℕ}

abbrev Any : σ → Prop := fun _ => True
theorem any_steady : Steady mover kind armed (Any (σ := σ)) := fun _ _ _ _ _ _ => trivial
/-- What a look shows, on both wires. -/
def upLook (y : List MoulinMajority.Step × List (Party G × MoulinMajority.KeyInfo)) : List Step × List (Party G × KeyInfo) := (y.1.map (·.up), y.2.map fun x => (x.1, x.2.up))
/-- Code that starts by reading the wire, from two given states. -/
theorem al_get_at {f : MoulinMajority.Wires (S0 G) → MoulinMajority.W (S0 G) β} {f' : Wires G → W G β} {w w' s y w₁ s₁} (rs : Rel Q w w')
    (u : Al Q L act Any Any Eq (f w) (f' w')) (p : MoulinMajority.Approvals.Path L ((get >>= f) w) s (some y, w₁) s₁) :
    ∃ w₁', MoulinMajority.Approvals.Path act ((get >>= f') w') s (some y, w₁') s₁ ∧ Rel Q w₁ w₁' :=
  let ⟨_, w₁', d, r, e, _⟩ := u w w' s y w₁ s₁ rs trivial p; ⟨w₁', e ▸ d, r⟩
variable (T : Tied L act mover kind Fr)
include T
theorem al_look : Al Q L act Any Any (fun y y' => y' = upLook y) (MoulinMajority.down .look) (down .look) :=
  Al.down (x := .look) (x' := .look) fun s y s' _ c => let ⟨e, a⟩ := T.look s y s' c; ⟨upLook y, e ▸ a, rfl, trivial⟩
/-- The step of a reply, with the seed of the wide masks before it. -/
theorem al_step {S : β → β' → Prop} (w : WideOk l wide) (r p) {c : Prop} [Decidable c] (hc : c ↔ l.n = 23 ∧ l.task matches .keygen _)
    {l' : Option ℕ → Link G} (hl : ∀ v, l' v = upLink l rid v) {r'} {p' : Option ℕ → Private G} (hr : r' = upB r) (hp : ∀ v, p' v = upP p)
    {k : _ → _ → MoulinMajority.W (S0 G) β} {k' : Option ℕ → _ → _ → W G β'} {u u'}
    (hk : ∀ v y z, WideOk l v → Al Q L act Any Any S (k y z) (k' v (upLook y) (upR z))) :
    Al Q L act Any Any S (MoulinMajority.down .look >>= fun y => MoulinMajority.down (.step l r p) >>= k y)
      (if c then down (.sec (.source l.party) u) >>= fun _ => (some <$> down (.sec .seed u')) >>= fun v =>
          down .look >>= fun y => down (.step (l' v) r' (p' v)) >>= k' v y
        else pure wide >>= fun v => down .look >>= fun y => down (.step (l' v) r' (p' v)) >>= k' v y) := by
  subst hr
  obtain rfl : p' = fun _ => upP p := funext hp
  obtain rfl : l' = upLink l rid := funext hl
  by_cases n : l.n = 23 ∧ l.task matches .keygen _
  · rw [if_pos (hc.2 n)]
    intro w w' s a w₁ s₁ e _ ⟨y, s₀, c₁, z, s₂, c₂, c₃⟩
    obtain ⟨rfl, d₁⟩ := T.look _ _ _ c₁
    obtain ⟨t₁, t₂, x, a₁, a₂, a₃, a₄⟩ := T.wide l r p _ z s₂ rid c₂ n.1 n.2
    obtain ⟨a', w₁', d, m⟩ := hk (some x) y z (.inr ⟨n.2, n.1.ge⟩) w w' s₂ a w₁ s₁ e trivial c₃
    exact ⟨a', w₁', ⟨_, _, a₁, _, _, a₂, _, _, a₃ _ d₁, _, _, a₄, d⟩, m⟩
  · rw [if_neg (mt hc.1 n)]
    refine (al_look T).bind fun y y' e => Al.bind (R := fun z z' => z' = upR z) (Al.down (x := .step l r p) (x' := .step _ _ _) fun s z s' _ c =>
      ⟨upR z, T.step l r p s z s' rid wide c n w, rfl, trivial⟩) fun z z' e' => ?_
    subst e e'
    exact hk wide y z w
omit T
def finS {G : MoulinMajority.Setup} (t : MoulinMajority.Task G) (l : MoulinMajority.Link G) (c : ℕ) (r : MoulinMajority.Broadcast G) (before : List MoulinMajority.Step × List (MoulinMajority.Party G × MoulinMajority.KeyInfo))
    (said : MoulinMajority.Response G) : MoulinMajority.W G Bytes := do
  let now ← MoulinMajority.down .look
  let at' := if before.1.length < now.1.length then .inr before.1.length else l.runBelow
  if before.2.length < now.2.length then
    modify fun s => { s with stored := (now.2.take 1).map (fun y => (l.party, l.digest, y.2, l.keys)) ++ s.stored }
  let live := match at'.getRight?.bind (now.1[·]?) with | some (.testValue y) => (List.range 32).countP (y · ≠ none) | _ => l.live
  let picks := match at'.getRight?.bind (now.1[·]?) with
    | some (.testValue y) => (List.range 32).flatMap fun τ => (y τ).elim [] fun c => List.ofFn fun e => .ofNat 256 (c e % 3).toNat | _ => []
  let taken := (MoulinMajority.fit G.point t.parties t.f r.list).elim 0 fun y => (List.range live).countP fun n => (y 0 n).1 = 1
  let l := if before.1.length < now.1.length ∧ t.slots ≠ 0 then { l with task := t.afterCommit, n := 17 } else l
  MoulinMajority.Link.put { l with runBelow := at', live := live, taken := taken, picks := picks } c said
def finA {G : Setup} (t : Task G) (l : Link G) (c : ℕ) (r : Broadcast G) (before : List Step × List (Party G × KeyInfo)) (said : Response G) : W G Bytes := do
  let now ← down .look
  let at' := if before.1.length < now.1.length then .inr before.1.length else l.runBelow
  if before.2.length < now.2.length then
    modify fun s => { s with stored := (now.2.take 1).map (fun y => (l.party, l.digest, y.2, l.keys)) ++ s.stored }
  let live := match at'.getRight?.bind (now.1[·]?) with | some (.testValue y) => (List.range 32).countP (y · ≠ none) | _ => l.live
  let picks := match at'.getRight?.bind (now.1[·]?) with
    | some (.testValue y) => (List.range 32).flatMap fun τ => (y τ).elim [] fun c => List.ofFn fun e => .ofNat 256 (c e % 3).toNat | _ => []
  let taken := (fit G.point t.parties t.f r.list).elim 0 fun y => (List.range live).countP fun n => (y 0 n).1 = 1
  let l := if before.1.length < now.1.length ∧ t.slots ≠ 0 then { l with task := t.afterCommit, n := 17 } else l
  Link.put { l with runBelow := at', live := live, taken := taken, picks := picks } c said
def midS {G : MoulinMajority.Setup} (t : MoulinMajority.Task G) (l : MoulinMajority.Link G) (x : MoulinMajority.Cut G) (s : MoulinMajority.Wires G) (c : ℕ) (common : Bytes)
    (bad : Finset (MoulinMajority.Party G)) (a : Stream) : MoulinMajority.W G Bytes :=
  let r := l.common x s a common
  let l := { l with ditherSalt := if l.n = 2 then x.word else l.ditherSalt, audited := if l.n = 3 then r.audited else l.audited }
  MoulinMajority.down .look >>= fun before => MoulinMajority.down (.step l r ⟨fun _ => none, l.received x, bad⟩) >>= finS t l c r before
def midA {G : Setup} (k : Kit G) (t : Task G) (l : Link G) (x : Cut G) (s : Wires G) (c : ℕ) (common : Bytes) (bad : Finset (Party G)) (a : Stream) : W G Bytes :=
  let r := l.common x s a common
  let l' (wide : Option ℕ) : Link G := { l with
    ditherSalt := if l.n = 2 then x.word else l.ditherSalt, audited := if l.n = 3 then r.audited else l.audited
    rid := if l.n = 1 then (⟨t, [r]⟩ : Transcript G).sid else l.rid, wide := wide }
  let go (wide : Option ℕ) : W G Bytes := down .look >>= fun before => down (.step (l' wide) r ⟨fun _ => none, (l' wide).received x, bad⟩) >>= finA t (l' wide) c r before
  if l.n = 23 ∧ t matches .keygen _ then down (.sec (.source (k.host l.party))) >>= fun _ => (some <$> down (.sec .seed)) >>= go else pure l.wide >>= go
def restS {G : MoulinMajority.Setup} (k : MoulinMajority.Kit G) (l : MoulinMajority.Link G) (x : MoulinMajority.Cut G) (s : MoulinMajority.Wires G) (c : ℕ) (common : Bytes) : MoulinMajority.W G Bytes := do
  let t := l.task
  let bad ← l.spoiled x
  let sid ← if l.n = 0 then MoulinMajority.Hash "rid" (l.parts ++ (t.partyList ++ t.receiverList).map x.bytes) else pure l.sid
  let l := { l with sid := sid, n := l.n + 1, digest := ← MoulinMajority.Hash "view" [if l.n = 0 then sid else l.digest, common] }
  let l ← if l.n = 1 then l.keyed k x s else pure l
  let a ← if l.n = 3 ∧ t.attempts ≠ 0 then MoulinMajority.down (.sec (.ask (.g (label "audit") (encode [sid, x.word])))) else pure 0
  midS t l x s c common bad a
def restA {G : Setup} (k : Kit G) (l : Link G) (x : Cut G) (s : Wires G) (c : ℕ) (common : Bytes) : W G Bytes := do
  let t := l.task
  let bad ← l.spoiled x
  let sid ← if l.n = 0 then Hash "rid" (l.parts ++ (t.partyList ++ t.receiverList).map x.bytes) else pure l.sid
  let l := { l with sid := sid, n := l.n + 1, digest := ← Hash "view" [if l.n = 0 then sid else l.digest, common] }
  let l ← if l.n = 1 then l.keyed k x s else pure l
  let a ← if l.n = 3 ∧ t.attempts ≠ 0 then down (.sec (.ask (.g (label "audit") (encode [sid, x.word])))) else pure 0
  midA k t l x s c common bad a
theorem up_step (a : ℕ ⊕ ℕ) (l : List MoulinMajority.Step) : a.getRight?.bind ((l.map (·.up))[·]?) = (a.getRight?.bind (l[·]?)).map (·.up) := by
  cases a <;> simp
include T
theorem al_fin (e : LinkRel Q l (upLink l rid wide)) (c : ℕ) (r y z) :
    Al Q L act Any Any Eq (finS l.task l c r y z) (finA (upT l.task) (upLink l rid wide) c (upB r) (upLook y) (upR z)) := by
  obtain ⟨armed, just, sec⟩ := T.sec
  have ht : l.task.slots = 0 := e.2.1
  unfold finS finA
  refine (al_look T).bind fun now now' q => ?_
  subst q
  have put (at' live taken picks) : Al Q L act Any Any Eq (MoulinMajority.Link.put { l with runBelow := at', live := live, taken := taken, picks := picks } c z)
      (Link.put { upLink l rid wide with runBelow := at', live := live, taken := taken, picks := picks } c (upR z)) :=
    al_put (l := { l with runBelow := at', live := live, taken := taken, picks := picks }) sec any_steady ⟨rfl, e.2.1, e.2.2.1, e.2.2.2⟩ (T.audits _) c z
  simp only [upLook, List.length_map, up_step, up_slots, up_parties, up_f, ht, ne_eq, not_true_eq_false, and_false, if_false]
  generalize hat : (if y.1.length < now.1.length then Sum.inr y.1.length else l.runBelow) = at'
  erw [hat]
  generalize at'.getRight?.bind (now.1[·]?) = v
  have mod : ∀ w w', Rel Q w w' → Rel Q { w with stored := (now.2.take 1).map (fun y => (l.party, l.digest, y.2, l.keys)) ++ w.stored }
      { w' with stored := ((upLook now).2.take 1).map (fun y => ((upLink l rid wide).party, l.digest, y.2, (upLink l rid wide).keys)) ++ w'.stored } := fun w w' r =>
    ⟨r.pk, r.links, r.committees, r.barred, by
      simp only [r.stored, upLook]
      erw [List.map_append, ← List.map_take, List.map_map, List.map_map]; rfl, r.fallen⟩
  rcases v with _ | _ | _ | _ | _ | _ <;> exact Al.ite Iff.rfl (fun _ => Al.bind (Al.modify mod) fun _ _ _ => put _ _ _ _) fun _ => put _ _ _ _
theorem al_mid (K : Kem) (pairs r') (e : LinkRel Q l (upLink l rid wide)) (x : MoulinMajority.Cut (S0 G)) {s s'} (rs : Rel Q s s') (c common bad a) :
    Al Q L act Any Any Eq (midS l.task l x s c common bad a) (midA ⟨K, id, pairs, r'⟩ (upT l.task) (upLink l rid wide) (upCut x) s' c common bad a) := by
  unfold midS midA
  rw [up_common' e.2.1 x rs, up_word]
  generalize l.common x s a common = r
  let m : MoulinMajority.Link (S0 G) := { l with ditherSalt := if l.n = 2 then x.word else l.ditherSalt, audited := if l.n = 3 then r.audited else l.audited }
  let I := if l.n = 1 then (⟨upT l.task, [upB r]⟩ : Transcript G).sid else rid
  have rc (v) : (upLink m I v).received (upCut x) = m.received x := up_received (l := m) e.2.1 x
  exact al_step T (l := m) (rid := I) (wide := wide) (S := Eq) e.2.2.1 r ⟨fun _ => none, m.received x, bad⟩ (c := l.n = 23 ∧ (upT l.task) matches .keygen _)
    (and_congr_right' (by dsimp only [m]; cases l.task <;> exact Iff.rfl)) (l' := upLink m I) (fun _ => rfl) rfl (p' := fun v => ⟨fun _ => none, (upLink m I v).received (upCut x), bad⟩)
    (fun v => congrArg (Private.mk _ · _) (rc v)) (k := finS l.task m c r) (k' := fun v => finA (upT l.task) (upLink m I v) c (upB r))
    (u := rfl) (u' := rfl) fun v y z hv => al_fin T (l := m) ⟨rfl, e.2.1, hv, e.2.2.2⟩ c r y z
theorem al_rest (K : Kem) (m pairs r') (e : LinkRel Q l (upLink l rid wide)) (x : MoulinMajority.Cut (S0 G)) {s s'} (rs : Rel Q s s') (c common)
    (same : l.n = 0 → l.task.receivers ≠ ∅ → ∀ z ∈ x.ps, ∃ b' ∈ x.peerLink s z.1.2, b'.parts = l.parts ∧ (b'.sent l.party).1 = z.2) :
    Al Q L act Any Any Eq (restS ⟨K, id, m⟩ l x s c common) (restA ⟨K, id, pairs, r'⟩ (upLink l rid wide) (upCut x) s' c common) := by
  obtain ⟨armed, just, sec⟩ := T.sec
  have st : Steady mover kind armed (Any (σ := σ)) := any_steady
  unfold restS restA
  refine (al_spoiled sec st x).bind fun bad bad' r => ?_
  subst r
  refine Al.join (R := Eq) Iff.rfl (fun _ => al_hash sec st _ ?_) (fun _ => .pure rfl) fun sid sid' r => ?_
  · rw [e.task, up_lists]; exact congrArg _ (List.map_congr_left fun j _ => (up_bytes x j).symm)
  subst r
  refine (al_hash sec st _ rfl).bind fun dg dg' r => ?_
  subst r
  refine Al.join (R := fun a a' => a' = upLink a rid wide ∧ ∃ keys runs apart,
      a = { l with sid := sid, n := l.n + 1, digest := dg, keys := keys, runs := runs, apart := apart }) Iff.rfl
    (fun q => al_keyed (l := { l with sid := sid, n := l.n + 1, digest := dg }) sec st K m pairs r' x rs (same (Nat.add_right_cancel (m := 1) (k := 0) q)))
    (fun _ => .pure ⟨rfl, _, _, _, rfl⟩) fun a a' ⟨r, keys, runs, apart, ea⟩ => ?_
  subst r ea
  rw [e.task, up_attempts]
  have ask (a b d : Bytes) (h : b = d) {u u'} : Al Q L act Any Any (Eq (α := (Fun.g a b).Ans))
      (MoulinMajority.down (.sec (.ask (.g a b)) u)) (down (.sec (.ask (.g a d)) u')) := by subst h; exact al_ask sec st (.g _ _)
  refine Al.join (R := Eq) Iff.rfl (fun _ => ask _ _ _ (congrArg (encode [sid, ·]) (up_word x).symm)) (fun _ => .pure rfl) fun u u' r => ?_
  subst r
  exact al_mid T (l := { l with sid := sid, n := l.n + 1, digest := dg, keys := keys, runs := runs, apart := apart }) K pairs r'
    ⟨rfl, e.2.1, e.2.2.1.imp_right fun q => ⟨q.1, q.2.trans (Nat.le_succ _)⟩, e.2.2.2⟩ x rs c common bad u
theorem al_reply (K : Kem) (m pairs r') (e : LinkRel Q l (upLink l rid wide)) (c : ℕ) (a b : Bytes) (w₀ : MoulinMajority.Wires (S0 G))
    (same : ∀ x, l.n = 0 → l.task.receivers ≠ ∅ → l.cut a b = some x →
      ∀ z ∈ x.ps, ∃ b' ∈ x.peerLink w₀ z.1.2, b'.parts = l.parts ∧ (b'.sent l.party).1 = z.2) {w' s y w₁ s₁} (rs : Rel Q w₀ w')
    (p : MoulinMajority.Approvals.Path L (l.reply ⟨K, id, m⟩ c a b w₀) s (some y, w₁) s₁) :
    ∃ w₁', MoulinMajority.Approvals.Path act ((upLink l rid wide).reply ⟨K, id, pairs, r'⟩ c a b w') s (some y, w₁') s₁ ∧ Rel Q w₁ w₁' := by
  obtain ⟨armed, just, sec⟩ := T.sec
  have st : Steady mover kind armed (Any (σ := σ)) := any_steady
  unfold MoulinMajority.Link.reply at p
  unfold Link.reply
  refine al_get_at rs ?_ p
  refine (Al.need id).bind fun _ _ _ => Al.bind (Al.modify fun w w' r => r.set c ⟨rfl, e.2.1, e.2.2.1, e.2.2.2⟩) fun _ _ _ => ?_
  rw [e.cut]
  rcases hx : l.cut a b with _ | x
  · exact .failure
  have rest := al_rest T K m pairs r' e x rs c a fun n u => same x n u hx
  dsimp -zeta only [Option.map_some]
  erw [up_listed x l.party]
  rcases hy : x.listed l.party with _ | y
  · exact rest
  · have ky : Plainish y.1 := by
      obtain ⟨z, mz, rfl⟩ := Option.map_eq_some_iff.1 hy
      exact e.cut_plainish x hx z (List.mem_of_find?_eq_some mz)
    refine Al.bind (al_entry sec st e.2.1 (T.audits l) l.last y.1 ky) fun v v' r => ?_
    subst r
    exact Al.bind (Al.need id) fun _ _ _ => rest
end MoulinMajority.Adaptive.OnBytes.Witness.Runs
