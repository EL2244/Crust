import Refine.RangeKeys.Proof.Game.Shares
/-! # The steps of signing play the game -/
noncomputable section
namespace Refine.RangeKeys.Bridge
open Common Rust Spec Classical Function
open Refine.Nilas (label eval eval_pure eval_bind eval_call bodyBytes padBytes)
open _root_.RangeKeys (Setting Party Label Op Cover Coins Request Ask Need act real Full.poly Full.Point Full.Move Full.host)

variable {F : Frame} {W : World F} {κ : Fin F.G.U} {l : Party F.G} {O : Oracles} {s : State F.G} {π : GamePlan F}

theorem index_ok {req : Bytes} {v : ℕ} (h : index req = .ok v) : v = number (req.take 4) := by
  unfold index at h; split at h <;> cases h; rfl
theorem put_get (x : Signer) {v : ℕ} (hv : v < x.nonces.length) (e : Nonce) (u : ℕ) :
    (x.put v e).nonces[u]! = if u = v then e else x.nonces[u]! := get_set! _ _ _ _ hv
/-- The facts of a signer that is in step under the plan π. -/
def Signs (W : World F) (κ : Fin F.G.U) (l : Party F.G) (s : State F.G) (π : GamePlan F) (x : Signer) : Prop :=
  s.1.HoldsPlan κ l π ∧ π.Ok ∧ π.deal.Ok ∧ In l x.session ∧ (∃ t ∈ (s.1.proc κ l).t, x.pk = (PK.of F.g.a t).encode) ∧
    x.tr = take 64 (W.T (.h x.pk)) ∧ x.share = sumAt W κ l π none ∧ NoncesIn W κ l s π x.layout x.nonces ∧
    x.ledger = (s.1.proc κ l).load 0 ∧ ∀ j, x.ledger j ≤ F.G.B * 2 ^ 32
/-- One nonce changes, in a game whose process changes at that index alone. -/
theorem Signs.put {x : Signer} (h : Signs W κ l s π x) {s' : State F.G} (m : Moved κ l s s') {v : ℕ} (hv : v < π.size) {e : Nonce}
    (he : NonceIn W κ l s' π v e) (ht : (s'.1.proc κ l).t = (s.1.proc κ l).t)
    (hr : ∀ u ≠ v, (s'.1.proc κ l).req u = (s.1.proc κ l).req u ∧ (s'.1.proc κ l).known u = (s.1.proc κ l).known u)
    {L : Fin 128 → ℕ} (hL : L = (s'.1.proc κ l).load 0) (hB : ∀ j, L j ≤ F.G.B * 2 ^ 32) :
    Signs W κ l s' π { x.put v e with ledger := L } := by
  obtain ⟨a, b, c, d, f, g, i, ⟨j1, j2, j3, j4, j5⟩, -⟩ := h
  refine ⟨m.le.holdsPlan a, b, c, d, ht ▸ f, g, i, ⟨j1, j2, by simpa [Signer.put] using j3,
    fun u hu => (hr u (by omega)).2.trans (j4 u hu), fun u hu => ⟨?_, (j5 u hu).2⟩⟩, hL, hB⟩
  show NonceIn W κ l s' π u (x.put v e).nonces[u]!
  rw [put_get x (j3 ▸ hv)]
  split
  · rename_i c; exact c ▸ he
  · rename_i c
    have h1 := (j5 u hu).1
    simp only [NonceIn, (hr u c).1, (hr u c).2] at h1 ⊢
    refine ⟨h1.1, ?_⟩
    have h2 := h1.2
    split at h2
    · rename_i c; rw [if_pos c]
      obtain ⟨r, c, a, b⟩ := h2
      exact ⟨r, c, m.le.holdsRequest a, b⟩
    · rename_i c; rw [if_neg c]
      refine ⟨h2.1, h2.2.1, h2.2.2.1, ?_⟩
      have h3 := h2.2.2.2
      split at h3
      · rename_i c; rw [if_pos c]; exact h3
      · rename_i c; rw [if_neg c]
        obtain ⟨r, a, b, c, d⟩ := h3
        exact ⟨r, a, b, c, fun k => m.le.holdsRequest (d k)⟩
theorem Signs.put' {x : Signer} (h : Signs W κ l s π x) {v : ℕ} (hv : v < π.size) {e : Nonce} (he : NonceIn W κ l s π v e) :
    Signs W κ l s π (x.put v e) :=
  h.put (.refl s) hv he rfl (fun _ _ => ⟨rfl, rfl⟩) h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2

theorem follows_forget {x : Signer} (h : Plays W κ l s (.signer x)) (v : ℕ) : Follows W κ l s O (.signer x) (.forget v) := by
  obtain ⟨π, h⟩ := h
  refine ⟨s, .refl s, ⟨π, ?_⟩, ⟨rfl, rfl⟩, rfl⟩
  show Signs W κ l s π (x.forget v)
  unfold Signer.forget; split
  · rename_i c
    have n := h.2.2.2.2.2.2.2.1
    have hv : v < π.size := n.2.2.1 ▸ c.1
    have e := (n.2.2.2.2 v hv).1
    refine Signs.put' h hv ⟨e.1, ?_⟩
    have e2 := e.2
    rw [if_pos c.2] at e2 ⊢
    obtain ⟨r, c, a, b, d, k⟩ := e2
    exact ⟨r, c, a, b, d, .inr (Prod.ext rfl (k.elim (congrArg Prod.snd) (congrArg Prod.snd)))⟩
  · exact h

theorem follows_request (hl : l ∉ F.G.C) {x : Signer} (h : Plays W κ l s (.signer x)) (hO : Reads W κ O x.session.sid)
    (req : Bytes) (u : ℕ) (ctx M : Bytes) : Follows W κ l s O (.signer x) (.request req u ctx M) := by
  obtain ⟨π, h⟩ := h
  have same : ∀ r : Except Abort Bytes, (∀ y, r = .ok y → x.nonces[number (req.take 4)]!.stage ≠ .Fresh) →
      echo O F.g req u ctx M x = (r, x) → Follows W κ l s O (.signer x) (.request req u ctx M) := fun r hr e => by
    simp only [Follows, step, stays, e]
    refine ⟨s, .refl s, ⟨π, h⟩, ⟨?_, rfl⟩, ?_⟩
    · cases r with
      | error k => rfl
      | ok y => exact (if_neg (hr y rfl)).symm
    · cases r with
      | error k => rfl
      | ok y => exact (if_neg (hr y rfl)).mpr rfl
  unfold echo at same
  generalize er : (do
    x.session.on F.g
    let v ← index req
    if req.length ≠ 4 + 192 * F.g.b then .error .Malformed else
    if v ≠ u ∨ x.nonces.length ≤ v then .error .Index else
    if short O "range-keys/mark" (req.drop 4) ≠ x.nonces[v]!.mark then .error .Sum else
    if 255 < ctx.length then .error .Malformed else pure v : Except Abort ℕ) = r at same
  cases r with
  | error k => exact same (.error k) (fun _ e => by cases e) rfl
  | ok v =>
    have hv : v = number (req.take 4) ∧ v < x.nonces.length := by
      cases e1 : x.session.on F.g <;> rw [e1] at er
      · cases er
      cases e2 : index req <;> rw [e2] at er
      · cases er
      simp only [bind, Except.bind] at er
      split_ifs at er with c1 c2 c3 c4
      cases er
      exact ⟨index_ok e2, by omega⟩
    by_cases c : x.nonces[v]!.stage = .Fresh
    swap
    · simp only [if_neg c] at same
      split at same
      · exact same (.error .Index) (fun _ e => by cases e) rfl
      · exact same _ (fun _ _ => hv.1 ▸ c) rfl
    have n := h.2.2.2.2.2.2.2.1
    have hs : v < π.size := n.2.2.1 ▸ hv.2
    have e := (n.2.2.2.2 v hs).1
    have e2 := e.2
    rw [if_neg (by rw [c]; exact nofun), if_pos c] at e2
    obtain ⟨t, ht, hpk⟩ := h.2.2.2.2.1
    set mu := take 64 (O.h (x.tr ++ Nilas.formatted ctx M)) with hmu
    let r : Request F.G := ⟨Nilas.formatted ctx M, mu, padFrom F.G.b (req.drop 4)⟩
    let p := s.1.proc κ l
    let s₁ := s.1.put κ l { p with req := update p.req v (some r) }
    have nx : _root_.RangeKeys.Next F.g.a s.1 κ l s₁ := .req π v r h.1.1 (by rw [ht]; exact nofun) hs e2.2.2.2
    have ev : eval (needs W) (act s.1 κ l F.g.a (.request v r.msg r.sum)) = some (some (), s₁) := by
      simp only [act, h.1.1, show (s.1.proc κ l).t = some t from ht, if_pos (And.intro hs e2.2.2.2), digest,
        _root_.RangeKeys.needHash, eval_bind, eval_call, Option.bind_some, eval_pure]
      have : mu = take 64 (needs W (.hash (take 64 (needs W (.hash (PK.of F.g.a t).encode)) ++ r.msg))) := by
        rw [hmu, hO.h, h.2.2.2.2.2.1, hpk]; rfl
      rw [← this]
      simp only [s₁, p, h.1.1, show (s.1.proc κ l).t = some t from ht]; rfl
    have hp : s₁.proc κ l = { p with req := update p.req v (some r) } := _root_.RangeKeys.put_same ..
    simp only [Follows, step, stays, echo, er, if_pos c, ← hmu]
    refine ⟨(s₁, s.2), .of_next nx, ⟨π, ?_⟩, ⟨?_, by rw [hp]; rfl⟩, ?_⟩
    · refine Signs.put (L := x.ledger) (e := { x.nonces[v]! with
          stage := .Echoed, request := dig O "range-keys/request" (x.plan ++ mu ++ req), mu, sum := req.drop 4 })
        h (.of_next nx) hs ⟨e.1, ?_⟩ (by rw [hp]) (fun u hu => by rw [hp]; exact ⟨update_of_ne hu .., rfl⟩)
        (by rw [hp]; exact h.2.2.2.2.2.2.2.2.1) h.2.2.2.2.2.2.2.2.2
      rw [if_neg nofun, if_neg nofun, hp]
      exact ⟨e2.1, e2.2.1, e2.2.2.1, r, update_self .., rfl, rfl, nofun⟩
    · simp only [reqAfter, ← hv.1, if_pos c, put_get x hv.2, if_pos, hp]; rfl
    · simp only [Said, ← hv.1, if_pos c]; exact hv.1 ▸ serves hl ev

/-- After a hold, the game holds the request, and only the stage of the nonce has changed. -/
theorem hold_step (hF : F.Ok) (hl : l ∉ F.G.C) {x : Signer} (h : Signs W κ l s π x) {req tags : Bytes} {v : ℕ}
    (hv : v = number (req.take 4)) (fair : HeardRequest κ l s O x req tags) :
    (∃ k, hold O F.g v tags x = (.error k, x)) ∨ ∃ y, hold O F.g v tags x = (.ok (), y) ∧ Signs W κ l s π y ∧ v < π.size ∧
      (y.nonces[v]!.stage = .Held ∨ y.nonces[v]!.stage = .Charged) ∧ y.session = x.session ∧ y.layout = x.layout ∧
      y.nonces[v]!.openings = x.nonces[v]!.openings ∧ (y.nonces[v]!.stage = .Charged ↔ x.nonces[v]!.stage = .Charged) ∧
      y.nonces[v]!.mu = x.nonces[v]!.mu ∧ y.nonces[v]!.sum = x.nonces[v]!.sum := by
  have n := h.2.2.2.2.2.2.2.1
  unfold hold Signer.stage
  by_cases c : v < x.nonces.length
  swap
  · exact .inl ⟨_, by rw [if_neg c]⟩
  have hs : v < π.size := n.2.2.1 ▸ c
  have e := (n.2.2.2.2 v hs).1
  rw [if_pos c]
  cases st : x.nonces[v]!.stage with
  | Fresh => exact .inl ⟨_, rfl⟩
  | Held => exact .inr ⟨x, rfl, h, hs, .inl st, rfl, rfl, rfl, by rw [st], rfl, rfl⟩
  | Charged => exact .inr ⟨x, rfl, h, hs, .inr st, rfl, rfl, rfl, by rw [st], rfl, rfl⟩
  | Echoed =>
    cases hh : x.session.links.hold O F.g x.nonces[v]!.request tags with
    | error k => exact .inl ⟨k, rfl⟩
    | ok _ =>
      have e2 := e.2
      rw [if_neg (by rw [st]; exact nofun), if_neg (by rw [st]; exact nofun)] at e2
      obtain ⟨a, b, d, r, hr, f, g, -⟩ := e2
      have q := quorum_of_hold hF hl h.2.2.2.1.2 hh (hv ▸ fair π h.1.1 r (hv ▸ hr)) ⟨h.1.1, r, hr, rfl, rfl⟩
      refine .inr ⟨_, rfl, h.put' (e := { x.nonces[v]! with stage := .Held }) hs ⟨e.1, ?_⟩, hs, ?_, rfl, rfl, ?_, ?_, ?_, ?_⟩
      · rw [if_neg nofun, if_neg nofun]
        exact ⟨a, b, d, r, hr, f, g, fun _ => ⟨h.1.1, hr, q⟩⟩
      all_goals simp [put_get x c]
/-- A held or charged nonce has a held request. -/
theorem Signs.held {x : Signer} (h : Signs W κ l s π x) {v : ℕ} (hv : v < π.size)
    (c : x.nonces[v]!.stage = .Held ∨ x.nonces[v]!.stage = .Charged) : ∃ r, s.1.HoldsRequest κ l π v r := by
  have e := (h.2.2.2.2.2.2.2.1.2.2.2.2 v hv).1.2
  rcases c with c | c
  · rw [if_neg (by rw [c]; exact nofun), if_neg (by rw [c]; exact nofun)] at e
    obtain ⟨-, -, -, r, -, -, -, d⟩ := e; exact ⟨r, d c⟩
  · rw [if_pos c] at e
    obtain ⟨r, -, d, -⟩ := e; exact ⟨r, d⟩

theorem follows_open (hF : F.Ok) (hl : l ∉ F.G.C) {x : Signer} (h : Plays W κ l s (.signer x)) (req : Bytes)
    (fair : Fair W κ l s O (.signer x) (.open req)) : Follows W κ l s O (.signer x) (.open req) := by
  obtain ⟨π, h⟩ := h
  have same : ∀ k, «open» O F.g req x = (.error k, x) → Follows W κ l s O (.signer x) (.open req) := fun k e => by
    simp only [Follows, step, stays, e]; exact ⟨s, .refl s, ⟨π, h⟩, ⟨rfl, rfl⟩, rfl⟩
  cases e1 : x.session.on F.g with
  | error k => exact same k (by simp [«open», need, e1, bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, StateT.bind, get,
      getThe, MonadStateOf.get, liftM, monadLift, MonadLift.monadLift, ExceptT.lift, StateT.get, Functor.map, StateT.map, pure, StateT.pure])
  | ok _ =>
  cases e2 : index req with
  | error k => exact same k (by simp [«open», need, e1, e2, bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, StateT.bind, get,
      getThe, MonadStateOf.get, liftM, monadLift, MonadLift.monadLift, ExceptT.lift, StateT.get, Functor.map, StateT.map, pure, StateT.pure])
  | ok v =>
  have hv := index_ok e2
  rcases hold_step hF hl h hv fair with ⟨k, e3⟩ | ⟨y, e3, hy, hs, st, -, -, ho, -⟩
  · exact same k (by simp [«open», need, e1, e2, e3, bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, StateT.bind, get,
      getThe, MonadStateOf.get, liftM, monadLift, MonadLift.monadLift, ExceptT.lift, StateT.get, Functor.map, StateT.map, pure, StateT.pure])
  have e : «open» O F.g req x = (.ok (pack y.nonces[v]!.openings), y) := by
    simp [«open», need, e1, e2, e3, bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, StateT.bind, get, ExceptT.pure,
      getThe, MonadStateOf.get, liftM, monadLift, MonadLift.monadLift, ExceptT.lift, StateT.get, Functor.map, StateT.map, pure, StateT.pure]
  obtain ⟨r, hr⟩ := hy.held hs st
  simp only [Follows, step, stays, e]
  refine ⟨s, .refl s, ⟨π, hy⟩, ⟨rfl, rfl⟩, rfl, π, h.1.1, _, hv ▸ serves (s := s) hl (x := .open v) (s₁ := s.1) (by
    simp only [act, hr.1, hr.2.1, if_pos hr, eval_map, eval_call]; rfl), ?_⟩
  rw [← hv, ← ho]
  have ops : opVals (fun j => (sharesAt W κ l π (some v) j).1) = opVals fun j => needs W (.openings κ π (some (v, r)) l) j +
      (theirs W κ l π (some v) j).1 := by simp only [sharesAt_eq]; rfl
  have e2 := (hy.2.2.2.2.2.2.2.1.2.2.2.2 v hs).1.2
  have : y.nonces[v]!.openings = opVals fun j => (sharesAt W κ l π (some v) j).1 := by
    split at e2
    · obtain ⟨_, _, -, -, -, a | a⟩ := e2 <;> exact congrArg Prod.snd a
    · exact e2.2.2.1
  split
  · rename_i c; rw [c]; rfl
  · rw [this, ops]

end Refine.RangeKeys.Bridge
