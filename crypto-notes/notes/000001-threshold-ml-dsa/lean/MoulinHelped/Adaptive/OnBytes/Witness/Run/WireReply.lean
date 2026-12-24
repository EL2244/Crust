import MoulinHelped.Adaptive.OnBytes.Witness.Run.WireParts
/-! # A reply, on both wires -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Witness.Run
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Adaptive.Witness (three)
open MoulinHelped.ByteMove.Run (Tri Sit)
variable {σ β β' : Type} {o : MoulinHelped.Oracles} {h : Bytes → Dig} {L : MoulinHelped.ByteMove.Run.Low σ o h} {act : (x : Vault three) → σ → x.Reply → σ → Prop}
  {mover : σ → Sit} {armed : σ → Prop} {l : MoulinHelped.Link Tri} {rid : Ghost} {wide : Option ℕ}

theorem up_common' (t : l.task = tS) (x : MoulinHelped.Cut Tri) {s s'} (r : Rel s s') (a : Stream) (c : Bytes) :
    (upLink l rid wide).common (upCut x) s' a c = upB (l.common x s a c) := by
  have ta : (upLink l rid wide).task = tA := by simp only [upLink, t]; rfl
  unfold Link.common MoulinHelped.Link.common upB MoulinHelped.Broadcast.up
  rw [ta, t]
  dsimp only
  congr 1
  · rw [up_find x _ _ fun f => ?_]
    cases f <;> rfl
  · rw [up_find x _ _ fun f => ?_]
    cases f <;> rfl
  · funext j
    erw [up_listed]
    cases x.listed j with
    | none => rfl
    | some y => exact congrArg (unpack · y.2) (up_entry' y.1 j)
  · funext j
    erw [up_bytes]
    by_cases n : l.n = 1
    · erw [if_pos n, if_pos ⟨n, notMem_empty _⟩]
      have := up_peer x r j
      generalize x.peerLink s j = p at this
      generalize (upCut x).peerLink s' j = p' at this
      cases this with
      | none => rfl
      | some e => rw [e.1]; rfl
    · erw [if_neg n, if_neg fun c : l.n = 1 ∧ _ => n c.1]
theorem up_received (t : l.task = tS) (x : MoulinHelped.Cut Tri) : (upLink l rid wide).received (upCut x) = l.received x := by
  have ta : (upLink l rid wide).task = tA := by simp only [upLink, t]; rfl
  funext b j
  unfold Link.received MoulinHelped.Link.received
  rw [ta, t, if_neg (c := tA.slots ≠ 0) (fun c => c rfl), if_neg (c := tS.slots ≠ 0) (fun c => c rfl)]
  by_cases q : j = l.party
  · erw [if_pos q, if_pos q]; rfl
  erw [if_neg q, if_neg q]
  simp only [upCut]
  erw [List.find?_map]
  have (p p' : (MoulinHelped.Field Tri × Sit) × Bytes → Bool) (e : p = p') :
      ((x.ps.find? p).map fun y => ((upField y.1.1, y.1.2), y.2)).elim 0 (fun y => unpack (y.1.1.piece tA).1 y.2) =
        (x.ps.find? p').elim 0 fun y => unpack (y.1.1.piece tS).1 y.2 := by
    subst e
    cases x.ps.find? p with
    | none => rfl
    | some y => exact congrArg (fun f => unpack f.1 y.2) (up_piece y.1.1)
  refine this _ _ (funext fun ⟨⟨f, i⟩, y⟩ => decide_eq_decide.2 (and_congr Iff.rfl (or_congr ?_ (up_inj_deal f b))))
  cases f <;> rfl
abbrev Any : σ → Prop := fun _ => True
theorem any_steady : Steady mover armed (Any (σ := σ)) := fun _ _ _ _ _ => trivial
/-- What a look shows, on both wires. -/
def upLook (y : List MoulinHelped.Step × List (Sit × MoulinHelped.KeyInfo)) : List Step × List (Party three × KeyInfo) := (y.1.map (·.up), y.2.map fun x => (x.1, x.2.up))
variable (T : Tied L act mover)
include T
theorem al_look : Al L act Any Any (fun y y' => y' = upLook y) (MoulinHelped.down .look) (down .look) :=
  Al.down (x := .look) (x' := .look) fun s y s' _ c => let ⟨e, a⟩ := T.look s y s' c; ⟨upLook y, e ▸ a, rfl, trivial⟩
/-- The step of a reply, with the seed of the wide masks before it. -/
theorem al_step {S : β → β' → Prop} (t : l.task = tS) (w : l.n < 23 → wide = none) (r p) {c : Prop} [Decidable c] (hc : c ↔ l.n = 23)
    {l' : Option ℕ → Link three} (hl : ∀ v, l' v = upLink l rid v) {r'} {p' : Option ℕ → Private three} (hr : r' = upB r) (hp : ∀ v, p' v = upP p)
    {k : _ → _ → MoulinHelped.W Tri β} {k' : Option ℕ → _ → _ → W three β'} {u u'}
    (hk : ∀ v y z, (l.n < 23 → v = none) → Al L act Any Any S (k y z) (k' v (upLook y) (upR z))) :
    Al L act Any Any S (MoulinHelped.down .look >>= fun y => MoulinHelped.down (.step l r p) >>= k y)
      (if c then down (.sec (.source l.party) u) >>= fun _ => (some <$> down (.sec .seed u')) >>= fun v =>
          down .look >>= fun y => down (.step (l' v) r' (p' v)) >>= k' v y
        else pure wide >>= fun v => down .look >>= fun y => down (.step (l' v) r' (p' v)) >>= k' v y) := by
  subst hr
  obtain rfl : p' = fun _ => upP p := funext hp
  obtain rfl : l' = upLink l rid := funext hl
  by_cases n : l.n = 23
  · rw [if_pos (hc.2 n)]
    intro w w' s a w₁ s₁ e _ ⟨y, s₀, c₁, z, s₂, c₂, c₃⟩
    obtain ⟨rfl, d₁⟩ := T.look _ _ _ c₁
    obtain ⟨t₁, t₂, x, a₁, a₂, a₃, a₄⟩ := T.wide l r p _ z s₂ rid c₂ t n
    obtain ⟨a', w₁', d, m⟩ := hk (some x) y z (by omega) w w' s₂ a w₁ s₁ e trivial c₃
    exact ⟨a', w₁', ⟨_, _, a₁, _, _, a₂, _, _, a₃ _ d₁, _, _, a₄, d⟩, m⟩
  · rw [if_neg (mt hc.1 n)]
    refine (al_look T).bind fun y y' e => Al.bind (R := fun z z' => z' = upR z) (Al.down (x := .step l r p) (x' := .step _ _ _) fun s z s' _ c =>
      ⟨upR z, T.step l r p s z s' rid wide c t n w, rfl, trivial⟩) fun z z' e' => ?_
    subst e e'
    exact hk wide y z w
omit T
def finS {G : MoulinHelped.Setup} (t : MoulinHelped.Task G) (l : MoulinHelped.Link G) (c : ℕ) (r : MoulinHelped.Broadcast G) (before : List MoulinHelped.Step × List (MoulinHelped.Party G × MoulinHelped.KeyInfo))
    (said : MoulinHelped.Response G) : MoulinHelped.W G Bytes := do
  let now ← MoulinHelped.down .look
  let at' := if before.1.length < now.1.length then .inr before.1.length else l.runBelow
  if before.2.length < now.2.length then
    modify fun s => { s with stored := (now.2.take 1).map (fun y => (l.party, l.digest, y.2, l.keys)) ++ s.stored }
  let live := match at'.getRight?.bind (now.1[·]?) with | some (.testValue y) => (List.range 32).countP (y · ≠ none) | _ => l.live
  let picks := match at'.getRight?.bind (now.1[·]?) with
    | some (.testValue y) => (List.range 32).flatMap fun τ => (y τ).elim [] fun c => List.ofFn fun e => .ofNat 256 (c e % 3).toNat | _ => []
  let taken := (MoulinMajority.fit G.point t.parties t.f r.list).elim 0 fun y => (List.range live).countP fun n => (y 0 n).1 = 1
  let l := if before.1.length < now.1.length ∧ t.slots ≠ 0 then { l with task := t.afterCommit, n := 17 } else l
  MoulinHelped.Link.put { l with runBelow := at', live := live, taken := taken, picks := picks } c said
def finA {G : Setup} (t : Task G) (l : Link G) (c : ℕ) (r : Broadcast G) (before : List Step × List (Party G × KeyInfo)) (said : Response G) : W G Bytes := do
  let now ← down .look
  modify fun s => { s with rounds := if l.fast ∧ l.runBelow.isRight ∧ l.party ∈ l.task.signers ∧ said matches .sent _ then l :: s.rounds else s.rounds }
  let at' := if before.1.length < now.1.length then .inr before.1.length else l.runBelow
  if before.2.length < now.2.length then
    modify fun s => { s with stored := (now.2.take 1).map (fun y => (l.party, l.digest, y.2, l.keys)) ++ s.stored }
  let live := match at'.getRight?.bind (now.1[·]?) with | some (.testValue y) => (List.range 32).countP (y · ≠ none) | _ => l.live
  let picks := match at'.getRight?.bind (now.1[·]?) with
    | some (.testValue y) => (List.range 32).flatMap fun τ => (y τ).elim [] fun c => List.ofFn fun e => .ofNat 256 (c e % 3).toNat | _ => []
  let taken := (fit G.point t.parties t.f r.list).elim 0 fun y => (List.range live).countP fun n => (y 0 n).1 = 1
  let l := if before.1.length < now.1.length ∧ t.slots ≠ 0 then { l with task := t.afterCommit, n := 17 } else l
  Link.put { l with runBelow := at', live := live, taken := taken, picks := picks } c said
def midS {G : MoulinHelped.Setup} (t : MoulinHelped.Task G) (l : MoulinHelped.Link G) (x : MoulinHelped.Cut G) (s : MoulinHelped.Wires G) (c : ℕ) (common : Bytes)
    (bad : Finset (MoulinHelped.Party G)) (a : Stream) (m : Option Bytes) : MoulinHelped.W G Bytes :=
  let r := l.common x s a common
  let l := { l with ditherSalt := if l.n = 2 then x.word else l.ditherSalt, audited := if l.n = 3 then r.audited else l.audited
                    masked := if l.n = 19 ∧ l.attempts = 0 ∧ l.task.attempts ≠ 0 then MoulinHelped.decoded l.task r.list else l.masked }
  l.owing (MoulinHelped.marked m r) >>= fun l => MoulinHelped.down .look >>= fun before =>
    MoulinHelped.down (.step l (MoulinHelped.marked m r) ⟨fun _ => none, l.received x, bad⟩) >>= fun y => finS t l c r before (l.deposits y)
def midA {G : Setup} (k : Kit G) (t : Task G) (l : Link G) (x : Cut G) (s : Wires G) (c : ℕ) (common : Bytes) (bad : Finset (Party G)) (a : Stream) (m : Option Bytes) : W G Bytes :=
  let r := l.common x s a common
  let l' (wide : Option ℕ) : Link G := { l with
    ditherSalt := if l.n = 2 then x.word else l.ditherSalt, audited := if l.n = 3 then r.audited else l.audited
    masked := if l.n = 19 ∧ l.attempts = 0 ∧ l.task.attempts ≠ 0 then decoded l.task r.list else l.masked
    rid := if l.n = 1 then (⟨t, [r]⟩ : Transcript G).sid else l.rid, wide := wide, past := marked m r :: l.past, fallen := s.fallen }
  let go (wide : Option ℕ) : W G Bytes := (l' wide).owing (marked m r) >>= fun l => down .look >>= fun before =>
    down (.step l (marked m r) ⟨fun _ => none, l.received x, bad⟩) >>= fun y => finA t l c r before (l.deposits y)
  if l.n = 23 ∧ t matches .keygen _ then down (.sec (.source (k.host l.party))) >>= fun _ => (some <$> down (.sec .seed)) >>= go else pure l.wide >>= go
def restS {G : MoulinHelped.Setup} (k : MoulinHelped.Kit G) (l : MoulinHelped.Link G) (x : MoulinHelped.Cut G) (s : MoulinHelped.Wires G) (c : ℕ) (common : Bytes) : MoulinHelped.W G Bytes := do
  let t := l.task
  let bad ← l.spoiled x
  let sid ← if l.n = 0 then MoulinHelped.Hash "rid" (l.parts ++ (t.partyList ++ t.receiverList).map x.bytes) else pure l.sid
  let m ← l.facts x s common
  let v := MoulinHelped.viewed (if l.n = 0 then sid else l.digest) common m
  let l := { l with sid := sid, n := l.n + 1, digest := ← MoulinHelped.Hash v.1 v.2 }
  let l ← if l.n = 1 then l.keyed k x s else pure l
  let a ← if l.n = 3 ∧ t.attempts ≠ 0 then MoulinHelped.down (.sec (.ask (.g (label "audit") (encode [sid, x.word])))) else pure 0
  midS t l x s c common bad a m
def restA {G : Setup} (k : Kit G) (l : Link G) (x : Cut G) (s : Wires G) (c : ℕ) (common : Bytes) : W G Bytes := do
  let t := l.task
  let bad ← l.spoiled x
  let sid ← if l.n = 0 then Hash "rid" (l.parts ++ (t.partyList ++ t.receiverList).map x.bytes) else pure l.sid
  let m ← l.facts x s common
  let v := viewed (if l.n = 0 then sid else l.digest) common m
  let l := { l with sid := sid, n := l.n + 1, digest := ← Hash v.1 v.2 }
  let l ← if l.n = 1 then l.keyed k x s else pure l
  let a ← if l.n = 3 ∧ t.attempts ≠ 0 then down (.sec (.ask (.g (label "audit") (encode [sid, x.word])))) else pure 0
  midA k t l x s c common bad a m
theorem up_step (a : ℕ ⊕ ℕ) (l : List MoulinHelped.Step) : a.getRight?.bind ((l.map (·.up))[·]?) = (a.getRight?.bind (l[·]?)).map (·.up) := by
  cases a <;> simp
theorem owS {l : MoulinHelped.Link Tri} (t : l.task = tS) (a : l.attempts = 0) (r) : l.owing r = pure l := by
  unfold MoulinHelped.Link.owing; rw [if_neg fun c => c.2.2 (by rw [t]; rfl), if_neg fun c => c.2 a]
theorem owA {l : Link three} (t : l.task = tA) (a : l.attempts = 0) (r) : l.owing r = pure l := by
  unfold Link.owing; rw [if_neg fun c => c.2.2 (by rw [t]; rfl), if_neg fun c => c.2 a]
theorem depS {l : MoulinHelped.Link Tri} (t : l.task = tS) (y) : l.deposits y = y := by
  cases y <;> first | rfl | exact congrArg _ (if_neg fun c => c.2.2 (by rw [t]; rfl))
theorem depA {l : Link three} (t : l.task = tA) (y) : l.deposits y = y := by
  cases y <;> first | rfl | exact congrArg _ (if_neg fun c => c.2.2 (by rw [t]; rfl))
theorem al_skipModify {p : MoulinHelped.W Tri β} {p' : W three β'} {S : β → β' → Prop} {f' : Wires three → Wires three} (v : ∀ w w', Rel w w' → Rel w (f' w'))
    (u : Al L act Any Any S p p') : Al L act Any Any S p (modify f' >>= fun _ => p') := fun w w' s a w₁ s₁ e i c => u w (f' w') s a w₁ s₁ (v w w' e) i c
include T
theorem al_fin (e : LinkRel l (upLink l rid wide)) (c : ℕ) (r y z) :
    Al L act Any Any Eq (finS tS l c r y z) (finA tA (upLink l rid wide) c (upB r) (upLook y) (upR z)) := by
  obtain ⟨armed, sec⟩ := T.sec
  unfold finS finA
  refine (al_look T).bind fun now now' q => ?_
  subst q
  refine al_skipModify (fun w w' r => ⟨r.pk, r.links, r.committees, r.barred, r.stored, r.fallen⟩) ?_
  have put (at' live taken picks) : Al L act Any Any Eq (MoulinHelped.Link.put { l with runBelow := at', live := live, taken := taken, picks := picks } c z)
      (Link.put { upLink l rid wide with runBelow := at', live := live, taken := taken, picks := picks } c (upR z)) :=
    al_put (l := { l with runBelow := at', live := live, taken := taken, picks := picks }) sec any_steady ⟨rfl, e.2.1, e.2.2.1, e.2.2.2⟩ c z
  simp only [upLook, List.length_map, up_step, show tS.slots = 0 from rfl, show tA.slots = 0 from rfl, ne_eq, not_true_eq_false, and_false, if_false]
  generalize hat : (if y.1.length < now.1.length then Sum.inr y.1.length else l.runBelow) = at'
  erw [hat]
  generalize at'.getRight?.bind (now.1[·]?) = v
  have mod : ∀ w w', Rel w w' → Rel { w with stored := (now.2.take 1).map (fun y => (l.party, l.digest, y.2, l.keys)) ++ w.stored }
      { w' with stored := ((upLook now).2.take 1).map (fun y => ((upLink l rid wide).party, l.digest, y.2, (upLink l rid wide).keys)) ++ w'.stored } := fun w w' r =>
    ⟨r.pk, r.links, r.committees, r.barred, by
      simp only [r.stored, upLook]
      erw [List.map_append, ← List.map_take, List.map_map, List.map_map]; rfl, r.fallen⟩
  rcases v with _ | _ | _ | _ | _ | _ <;> exact Al.ite Iff.rfl (fun _ => Al.bind (Al.modify mod) fun _ _ _ => put _ _ _ _) fun _ => put _ _ _ _
theorem al_mid (e : LinkRel l (upLink l rid wide)) (x : MoulinHelped.Cut Tri) {s s'} (rs : Rel s s') (c common bad a) :
    Al L act Any Any Eq (midS tS l x s c common bad a none) (midA kit tA (upLink l rid wide) (upCut x) s' c common bad a none) := by
  unfold midS midA
  have no : ¬ (l.n = 19 ∧ l.attempts = 0 ∧ l.task.attempts ≠ 0) := fun c => c.2.2 (by rw [e.task.1]; rfl)
  have no' : ¬ ((upLink l rid wide).n = 19 ∧ (upLink l rid wide).attempts = 0 ∧ (upLink l rid wide).task.attempts ≠ 0) := fun c => c.2.2 (by rw [e.task.2]; rfl)
  simp only [if_neg no, if_neg no', rs.fallen, MoulinHelped.marked, marked]
  rw [up_common' e.task.1 x rs, up_word]
  generalize l.common x s a common = r
  let m : MoulinHelped.Link Tri := { l with ditherSalt := if l.n = 2 then x.word else l.ditherSalt, audited := if l.n = 3 then r.audited else l.audited }
  let I : Ghost := (if l.n = 1 then (⟨tA, [upB r]⟩ : Transcript three).sid else rid.1, upB r :: rid.2)
  have ta (v) : (upLink m I v).task = tA := by simp only [upLink, m, e.task.1]; rfl
  have o₁ (f : _ → MoulinHelped.W Tri Bytes) : m.owing r >>= f = f m := by rw [owS (l := m) e.task.1 e.2.2.1 r, pure_bind]
  have o₂ (v) (f : _ → W three Bytes) : (upLink m I v).owing (upB r) >>= f = f (upLink m I v) := by rw [owA (ta v) e.2.2.1 (upB r), pure_bind]
  have d₁ := funext (depS (l := m) e.task.1)
  have d₂ (v) := funext (depA (ta v))
  change Al L act Any Any Eq (m.owing r >>= fun l => _) (if _ then _ >>= fun _ => _ >>= fun v => (upLink m I v).owing (upB r) >>= _ else _ >>= fun v => (upLink m I v).owing (upB r) >>= _)
  simp only [o₁, o₂, d₁, d₂]
  have rc (v) : (upLink m I v).received (upCut x) = m.received x := up_received (l := m) e.task.1 x
  exact al_step T (l := m) (rid := I) (wide := wide) (S := Eq) e.task.1 e.2.2.2 r ⟨fun _ => none, m.received x, bad⟩ (c := (upLink l rid wide).n = 23 ∧ True)
    ⟨fun q => q.1, fun q => ⟨q, trivial⟩⟩ (l' := upLink m I) (fun _ => rfl) rfl (p' := fun v => ⟨fun _ => none, (upLink m I v).received (upCut x), bad⟩)
    (fun v => congrArg (Private.mk _ · _) (rc v)) (k := finS tS m c r) (k' := fun v => finA tA (upLink m I v) c (upB r))
    (u := rfl) (u' := rfl) fun v y z hv => al_fin T (l := m) ⟨rfl, e.2.1, e.2.2.1, hv⟩ c r y z
theorem al_rest (e : LinkRel l (upLink l rid wide)) (x : MoulinHelped.Cut Tri) {s s'} (rs : Rel s s') (c common) :
    Al L act Any Any Eq (restS MoulinHelped.ByteMove.Run.kit l x s c common) (restA kit (upLink l rid wide) (upCut x) s' c common) := by
  obtain ⟨armed, sec⟩ := T.sec
  have st : Steady mover armed (Any (σ := σ)) := any_steady
  have t := e.task.1
  unfold restS restA
  refine (al_spoiled sec st t x).bind fun bad bad' r => ?_
  subst r
  refine Al.join (R := Eq) Iff.rfl (fun _ => al_hash sec st _ ?_) (fun _ => .pure rfl) fun sid sid' r => ?_
  · rw [e.task.2, t]; exact congrArg _ (List.map_congr_left fun j _ => (up_bytes j x).symm)
  subst r
  have f₁ : l.facts x s common = pure none := if_neg fun c => c.2 e.2.2.1
  have f₂ : (upLink l rid wide).facts (upCut x) s' common = pure none := if_neg fun c => c.2 e.2.2.1
  rw [f₁, f₂]
  refine (Al.pure (R := fun a a' => a = none ∧ a' = none) ⟨rfl, rfl⟩).bind fun m₁ m₂ ⟨q₁, q₂⟩ => ?_
  subst q₁ q₂
  refine (al_hash sec st _ rfl).bind fun dg dg' r => ?_
  subst r
  refine Al.join (R := fun a a' => a' = upLink a rid wide ∧ a.task = tS ∧ a.attempts = l.attempts ∧ a.n = l.n + 1) Iff.rfl
    (fun _ => al_keyed (l := { l with sid := sid, n := l.n + 1, digest := dg }) sec st t x rs) (fun _ => .pure ⟨rfl, t, rfl, rfl⟩) fun m m' ⟨r, tm, am, nm⟩ => ?_
  subst r
  rw [e.task.2, t]
  refine Al.join (R := Eq) Iff.rfl (fun q => (q.2 rfl).elim) (fun _ => .pure rfl) fun u u' r => ?_
  subst r
  exact al_mid T ⟨rfl, tm, am.trans e.2.2.1, fun q => e.2.2.2 (by omega)⟩ x rs c common bad u
theorem al_reply (e : LinkRel l (upLink l rid wide)) (c : ℕ) (a b : Bytes) :
    Al L act Any Any Eq (l.reply MoulinHelped.ByteMove.Run.kit c a b) ((upLink l rid wide).reply kit c a b) := by
  have t := e.task.1
  unfold MoulinHelped.Link.reply Link.reply
  refine Al.get.bind fun s s' rs => (Al.need id).bind fun _ _ _ => Al.bind (Al.modify fun w w' r => r.set c ⟨rfl, e.2.1, e.2.2.1, e.2.2.2⟩) fun _ _ _ => ?_
  rw [e.cut]
  rcases hx : l.cut a b with _ | x
  · exact .failure
  have rest := al_rest T e x rs c a
  dsimp -zeta only [Option.map_some]
  erw [up_listed l.party x]
  rcases hy : x.listed l.party with _ | y
  · exact rest
  · have ky : Keyish y.1 := by
      obtain ⟨z, mz, rfl⟩ := Option.map_eq_some_iff.1 hy
      exact e.cut_keyish x hx z (List.mem_of_find?_eq_some mz)
    refine Al.bind (al_entry t l.last y.1 ky) fun v v' r => ?_
    subst r
    exact Al.bind (Al.need id) fun _ _ _ => rest
end MoulinHelped.Adaptive.OnBytes.Witness.Run
