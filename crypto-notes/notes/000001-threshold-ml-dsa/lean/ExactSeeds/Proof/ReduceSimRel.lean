import ExactSeeds.Proof.ReduceGuard
import Common.Tools.Same
/-! # The relation between the nonces and the state of the simulator with the online game -/
noncomputable section
namespace ExactSeeds.Proof.Reduce
open Classical Finset Function Common Protocol
open LowerBounds.Exact (law fixedHash plainWorld)
variable {X : Ctx}

/-- The stage of an attempt in the online game, read off the ledger. -/
def Ledger.stage (L : Ledger X) (a : Name) : Online.Stage :=
  if L.spoils a.1 ≠ none ∨ ¬ L.Owns a ∨ L.response a ≠ none then .closed
  else if L.low a ≠ none then .opened (decide (L.Clean a true))
  else if L.mark a true ≠ none then .nonce (decide (L.Clean a false)) (decide (L.Clean a false ∧ L.Clean a true))
  else if L.mark a false ≠ none then .low (decide (L.Clean a false))
  else if L.settled a ≠ none then .topped else .ready
/-- The low part under a gate with the hidden summand `m`, over the integers. -/
def Ledger.openedV (L : Ledger X) (y : Nonces) (a g : Name) (c : Chal) (m : Gate) : Vec 6 ℤ :=
  fun k => X.u (y a) c k + (m k).val + L.named g k
/-- What the online game shows at its step `window`. -/
def Ledger.window (L : Ledger X) (y : Nonces) (a g : Name) (w : Tops) (c : Chal) (m : Gate) : Vec 6 ℤ × Option Online.Band :=
  (L.openedV y a g c m, if L.Clean a true ∧ Banded X.B w (X.hint c) (L.openedV y a g c m) then
    some fun k => if k ∈ doubt X.B w (X.hint c) (L.openedV y a g c m) then some (m k) else none else none)
/-- The simulator's answer to Band. -/
def simBand {ρ : Rule} (x : Sim ρ) (a g : Name) (D : Finset Place) : Vec 6 Fq := fun k => if k ∈ D then
  (((((x.opened a).bind Prod.snd).bind (· k)).elim 0 Fin.val + x.named g k : ℤ) : Fq) else 0
theorem sim_band (e : Rho → Mat) (x : Sim X.ρ) (a g : Name) (D : Finset Place) : (X.sim e).band a g D x = simBand x a g D := rfl
theorem sim_top (e : Rho → Mat) (x : Sim X.ρ) (a : Name) : (X.sim e).top a x = x.w1 a := rfl

/-- The nonces `y` and the summands `m` fit the simulator `x` and the online game `o`. -/
structure SimRel (L : Ledger X) (y : Nonces) (m : Name → Option Gate) (x : Sim X.ρ) (o : Online.State Online.Truth) : Prop where
  next : x.next = o.attempts.length
  inj : ∀ a a', L.Att a → L.Att a' → x.index a = x.index a' → a = a'
  entry : ∀ a, L.Att a → ∃ ct c msg, o.attempts[x.index a]? = some ⟨⟨y a, ct, c⟩, L.stage a, msg⟩ ∧
    ∀ msg' w, L.settled a = some (msg', w) → msg = msg' ∧ ct = (X.chal msg' w).1 ∧ c = (X.chal msg' w).2
  owner : ∀ k, x.owner k = (L.owner k).map x.index
  z : ∀ b, x.z b = (L.batch b).map (·.2.1)
  named : ∀ g, x.named g = L.named g
  top : ∀ a msg w, L.settled a = some (msg, w) → x.w1 a = w ∧ w = tops (X.w (y a))
  shifted : ∀ a side, x.shifted a side = (L.shift a side).map fun e => (e.2.2, e.2.1)
  marked : ∀ a side, x.marked a side = (L.mark a side).map (·.2.2.2)
  marks : ∀ a side w c v φ, L.mark a side = some (w, c, v, φ) → φ = L.markAns y a side c v
  shut : ∀ a, L.low a = none → x.opened a = none ∧ m a = none
  opened : ∀ a g msg w, L.low a = some g → L.settled a = some (msg, w) →
    ∃ mm, m a = some mm ∧ x.opened a = some (L.window y a g w (X.chal msg w).2 mm)
  shown : ∀ a k V, L.shown a k = some V → ∃ p, x.opened a = some p ∧ modq p.1 k = V
  whole : ∀ a g msg w V mm, L.low a = some g → L.settled a = some (msg, w) → L.whole a = some (V, mm) →
    simBand x a g (L.doubtOf a w (X.chal msg w).2 V) = mm
  response : ∀ a, x.response a = L.response a
  log : L.Covers o.log
/-- The relation on the two states. -/
abbrev SimRel₂ (L : Ledger X) (s : Nonces × (Name → Option Gate)) (t : Sim X.ρ × Online.State Online.Truth) : Prop :=
  SimRel L s.1 s.2 t.1 t.2
/-- One call is answered alike on both sides, and keeps the relation. -/
def SimStep (X : Ctx) (e : Rho → Mat) (x : VCall X) : Prop := ∀ L s t, L.Wf → L.Allowed x → SimRel₂ L s t →
  Coupled (fun r r' => r.1 = r'.1 ∧ SimRel₂ (L.record x r.1) r.2 r'.2) 1 0 (eager X x L s) (opOf (X.sim e) X.online x L t)

theorem simRel_empty : SimRel (Ledger.empty X) 0 (fun _ => none) (Sim.empty X.ρ) ⟨[], []⟩ := by
  have h : ∀ a, ¬ (Ledger.empty X).Att a := fun a ⟨r, h, _⟩ => by simp [Ledger.req, Ledger.empty] at h
  refine ⟨rfl, fun a _ ha => (h a ha).elim, fun a ha => (h a ha).elim, fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_,
    fun _ _ => rfl, fun _ _ => rfl, ?_, fun _ _ => ⟨rfl, rfl⟩, ?_, ?_, ?_, fun _ => rfl, ?_, ?_⟩ <;>
  simp [Ledger.empty]

/-! ## The online game, ask by ask -/

section Law
variable {α β : Type}
theorem law_pure' (a : α) : law (pure a : Prog Empty (fun _ => Unit) α) = .pure a := Env.law_pure _ a
theorem law_sample_seq' (l : PMF α) (f : α → Prog Empty (fun _ => Unit) β) : law (sample l >>= f) = l.bind fun a => law (f a) :=
  Env.law_sample_seq _ l f
theorem law_map' (f : α → β) (p : Prog Empty (fun _ => Unit) α) : law (f <$> p) = (law p).map f := Env.law_map _ f p
/-- A program with no calls runs under any host as its distribution. -/
theorem lawWith_via_empty {Q σ : Type} {R : Q → Type} (g : (y : Q) → σ → PMF (R y × σ)) (p : Prog Empty (fun _ => Unit) α)
    (k : (x : Empty) → Prog Q R Unit) (s : σ) : lawWith g (p.via k) s = (law p).map (·, s) := by
  induction p using Prog.induction_do with
  | hp a => rw [law_pure', PMF.pure_map]; rfl
  | hs _ l f ih => rw [via_bind, via_sample, lawWith_sample_seq, law_sample_seq', PMF.map_bind]; simp only [ih]
  | hc x => exact x.elim
end Law
variable {o : Online.State Online.Truth} {i : ℕ} {h : Online.Truth} {msg : Bytes}
theorem online_new : X.online (.inr (.attempt none)) o = (nonce 3).bind fun k => (nonce 2).map fun f =>
    (some (), { o with attempts := o.attempts ++ [⟨⟨join k f, [], 0⟩, .ready, []⟩] }) := by
  simp only [Ctx.online, Online.host, Online.real, Option.elim, bind_assoc, pure_bind, law_sample_seq', law_pure']
  rfl
theorem online_carry {s : Online.Stage} (e : o.attempts[i]? = some ⟨h, s, msg⟩) (c : X.Γ.carry = true) (f : s.Free) :
    X.online (.inr (.attempt (some i))) o = (nonce 2).map fun f => (some (), { o with
      attempts := o.attempts.set i ⟨h, .closed, msg⟩ ++ [⟨⟨join (keptOf h.y) f, [], 0⟩, .ready, []⟩] }) := by
  have c' : X.Γ.setting.carry = true ∧ s.Free := ⟨c, f⟩
  simp only [Ctx.online, Online.host, e, Online.real, Option.elim, bind_assoc, pure_bind, if_pos c', law_sample_seq', law_pure']
  rfl
theorem online_spoil (e : o.attempts[i]? = some ⟨h, .ready, msg⟩) :
    X.online (.inr (.spoil i)) o = .pure (some h.y, o.put i ⟨h, .closed, msg⟩) := by
  simp only [Ctx.online, Online.host, e, Online.real, pure_bind, law_pure']
theorem online_top (e : o.attempts[i]? = some ⟨h, .ready, msg⟩) (m : Bytes) :
    X.online (.inr (.top i m)) o = .pure (some (tops (X.w h.y)), o.put i
      ⟨⟨h.y, (X.chal m (tops (X.w h.y))).1, (X.chal m (tops (X.w h.y))).2⟩, .topped, m⟩ [(m, none)]) := by
  simp only [Ctx.online, Online.host, e, Online.real, digest, challengeOf, fixedHash, pure_bind, law_pure', Ctx.chal]
theorem online_low (e : o.attempts[i]? = some ⟨h, .topped, msg⟩) (lie : Option Chal) :
    X.online (.inr (.low i lie)) o =
      let l := leakW (X.w h.y) (scale (lie.getD h.c) X.s.2)
      let out := if lie = none ∧ X.Γ.σ.low.Clear l then none else some l
      .pure (some out, o.put i ⟨h, .low out.isNone, msg⟩) := by
  simp only [Ctx.online, Online.host, e, Online.real, pure_bind, law_pure']
  rfl
theorem online_nonce {clear : Bool} (e : o.attempts[i]? = some ⟨h, .low clear, msg⟩) (lie : Option Chal) :
    X.online (.inr (.nonce i lie)) o =
      let l := leakY h.y (scale (lie.getD h.c) X.s.1)
      let out := if clear ∧ lie = none ∧ X.Γ.σ.ClearY l then none else some l
      .pure (some out, o.put i ⟨h, .nonce clear out.isNone, msg⟩) := by
  simp only [Ctx.online, Online.host, e, Online.real, pure_bind, law_pure']
  rfl
theorem online_window {clear : Bool} (e : o.attempts[i]? = some ⟨h, .nonce true clear, msg⟩) {named : Vec 6 ℤ}
    (hn : ∀ k, 0 ≤ named k ∧ named k ≤ X.Γ.f * 1023) :
    X.online (.inr (.window i named)) o = (unif Gate).map fun m =>
      let V : Vec 6 ℤ := fun k => X.u h.y h.c k + (m k).val + named k
      let w := tops (X.w h.y)
      (some (V, if clear ∧ Banded X.B w (X.hint h.c) V then
        some fun k => if k ∈ doubt X.B w (X.hint h.c) V then some (m k) else none else none),
        o.put i ⟨h, .opened clear, msg⟩) := by
  have hn' : ∀ k, 0 ≤ named k ∧ named k ≤ X.Γ.setting.f * 1023 := hn
  simp only [Ctx.online, Online.host, e, Online.real, Online.opening, if_pos hn', bind_assoc, pure_bind, law_sample_seq',
    law_pure']
  rfl
theorem online_release (e : o.attempts[i]? = some ⟨h, .opened true, msg⟩)
    (hc : #{k | Hints (tops (X.w h.y) k) (X.hint h.c k) (X.u h.y h.c k)} ≤ 55) :
    X.online (.inr (.release i)) o =
      let σ := assemble X.a.2 X.pk.2 (tops (X.w h.y)) h.ct h.c (X.z h.y h.c)
      .pure (some (some σ), o.put i ⟨h, .closed, msg⟩ [(msg, some σ)]) := by
  have hc' : #{k | Hints (tops (X.a.2.app (modq h.y)) k) (scale h.c (low (image X.a.2 X.s)) k)
    (kappa (X.a.2.app (modq h.y) k) + scale h.c X.s.2 k)} ≤ 55 := hc
  simp only [Ctx.online, Online.host, e, Online.real, if_pos hc', law_pure']
  rfl
end ExactSeeds.Proof.Reduce
