import Seed.Proof.LazyEpochRealSession
import Seed.Proof.LazyEpochRealPhaseHost
import Seed.Proof.LazyEpoch
/-! # The reduction to EUF-CMA security for phase keys is local -/
noncomputable section
namespace Seed.Lz.ER
open Classical Common Function Finset Seed.Keys Seed.KeysSim Seed.EpochReal Seed.EpochReal.World
variable {w : EpochReal.World} {N : ℕ}
attribute [local irreducible] square Ph.wide Session.Real.roundReads
namespace Euf

abbrev All (w : EpochReal.World) := w.Seeds × w.KeysDraws
abbrev Signer (w : EpochReal.World) := Prog (Option (w.Signable × w.Rn)) (Sig.Reply w.VK w.Sg)
/-- What was read at the start, the session's state, and the state of the phase and the sender. -/
abbrev Held (w : EpochReal.World) := Start w × Kept w × KeysOpen.State w.Lb w.keys w.Dg
variable (seeds : Bool) (π : w.Pr) (key : w.VK)
abbrev keysOf (ψ : w.Pr → w.Ss) := Function.update (phaseKeys ψ) π key
/-- The game's host, with the session's state kept. -/
def keptHost (y : All w) : (u : w.Inner) → Held w → u.Reply × Held w
  | .seed x, s => (fun a => (a.1, s.1, a.2, s.2.2)) (xKept (keysOf π key s.1.1) seeds s.1 y.1.2 x s.2.1)
  | .begin r u _, s => ((), s.1, s.2.1, (KeysOpen.serve w.kem y.2 (.begin (leftKept r s.2.1) u) s.2.2).2)
  | u, s => (fun o => (o.1, s.1, s.2.1, o.2.2)) (host seeds (keysOf π key s.1.1) s.1.1 y.1.2 y.2 u ([], s.2.2))
def heldOf (y : All w) (σ : w.State) : Held w := (start y.1, keptOf (keysOf π key y.1.1) y.1.2 σ.1, σ.2)
theorem keptHost_eq (y : All w) (u : w.Inner) (σ : w.State) : keptHost seeds π key y u (heldOf π key y σ) =
    (fun o => (o.1, heldOf π key y o.2)) (host seeds (keysOf π key y.1.1) y.1.1 y.1.2 y.2 u σ) := by
  obtain ⟨xs, ⟨_ | n, τ, h⟩⟩ := σ <;> rcases u with x | _ | (_ | _ | _ | _ | _) | _ | _ | _
  any_goals rfl
  all_goals exact congrArg (fun a => (a.1, start y.1, a.2, _)) (xKept_eq (keysOf π key y.1.1) seeds y.1 xs x)
/-- The inner host asks the signer while no forgery is found. -/
def innerHost (y : All w) (free : Prop) (u : w.Inner) (t : Held w × List w.Signable) :
    Signer w (u.Reply × Held w × List w.Signable) := match u with
  | .sign ρ m c => if ρ = π ∧ free then
      (fun g : w.Sg => (g, t.1, m :: t.2)) <$> call (R := Sig.Reply w.VK w.Sg) (some (m, c))
    else pure (w.key.sign (w.key.keygen (t.1.1.1 ρ)).2 m c, t)
  | u => pure ((fun o => (o.1, o.2, t.2)) (keptHost seeds π key y u t.1))
abbrev Outer (w : EpochReal.World) :=
  (Option w.Run × Bool) × (Held w × List w.Signable) × Option (w.Signable × w.Sg)
def found (x : w.Call) (s : Outer w) : Option (w.Signable × w.Sg) :=
  s.2.2 <|> (s.1.1.map (offered · π x)).bind (·.find? fun o => w.key.verify key o.1 o.2 ∧ o.1 ∉ s.2.1.2)
def outerHost (y : All w) (x : w.Call) (s : Outer w) : Signer w (x.Reply × Outer w) :=
  (fun a => (a.1.1, a.1.2, a.2, found π key x s)) <$>
    (front x s.1).serve (innerHost seeds π key y (found π key x s = none)) s.2.1
def onKey (𝒜 : w.Adversary) : Signer w (Option (w.Signable × w.Sg)) := whole (All w) >>= fun y =>
  pure ((none, false), ((start y.1, ({}, []), {}), []), none) >>= fun s =>
    𝒜.serve (outerHost seeds π key y) s >>= fun o => pure o.2.2.2
theorem serve_lift {Q Q' α β σ τ : Type} {R : Q → Type} {R' : Q' → Type} (abs : σ → τ)
    {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {h' : (x : Q) → τ → Prog Q' R' (R x × τ)}
    (e : ∀ x s, (fun r => (r.1, abs r.2)) <$> h x s = h' x (abs s)) (p : Prog Q R α) (s : σ)
    (f : α × τ → Prog Q' R' β) :
    p.serve h s >>= (fun r => f (r.1, abs r.2)) = p.serve h' (abs s) >>= f := by
  rw [← serve_abs abs e, bind_map_left]
theorem toEuf_eq (𝒜 : w.Adversary) :
    toEuf seeds π 𝒜 = call (R := Sig.Reply w.VK w.Sg) none >>= fun key => onKey seeds π key 𝒜 := by
  unfold toEuf onKey
  refine congrArg (call _ >>= ·) (funext fun key => congrArg (sample _ >>= ·) (funext fun y => ?_))
  rw [pure_bind]
  refine serve_lift (fun s : (Option w.Run × Bool) × (w.State × List w.Signable) × Option (w.Signable × w.Sg) =>
    ((s.1, (heldOf π key y s.2.1.1, s.2.1.2), s.2.2) : Outer w)) (fun x s => ?_) 𝒜 _ fun o => pure o.2.2.2
  unfold outerHost
  rw [← serve_abs (fun t : w.State × List w.Signable => (heldOf π key y t.1, t.2)) (fun u t => ?_), Functor.map_map,
    Functor.map_map]
  · rfl
  cases u with
  | sign ρ m c =>
    unfold innerHost found
    dsimp only
    split <;> rfl
  | _ =>
    unfold innerHost
    dsimp only
    rw [keptHost_eq]
    rfl

variable {a b : ℕ}
def weight (a b : ℕ) : w.Inner → ℕ
  | .seed x => cost isRound a 4 x | .keys (.act x) => cost Dg.isRound b 0 x | .keys _ => 2 | .seal _ => 7 | _ => 0
theorem k_keptHost (ha : 64 * square Zp w.V ≤ a) (hb : 189 * (Ph.wide Zp * Ph.wide Zp) ≤ b) (u : w.Inner) (s : Held w) :
    Knows (w.seedCells.prod w.keysCells) (weight a b u) fun y => keptHost seeds π key y u s := by
  obtain ⟨s, k, o, τ, h⟩ := s
  let st (o τ h) : KeysOpen.State w.Lb w.keys w.Dg := ⟨o, τ, h⟩
  rcases u with x | _ | x | x | _ | _
  · exact ((k_xKept (keysOf π key s.1) seeds s x k).fst.map fun a => (a.1, s, a.2, st o τ h)).mono
      (cost_mono ha le_rfl x)
  · exact (knows_const ()).of_fixes fun _ _ _ => rfl
  · rcases o with _ | n
    · cases x <;> exact (knows_const ()).of_fixes fun _ _ _ => rfl
    cases x with
    | act x => exact (Dg.k_act n.1 τ hb x).snd.map fun a => (some a.1, s, k, st (some n) a.2 h)
    | _ => exact (Dg.k_look n.1 τ _).snd.map fun a => (a, s, k, st (some n) τ h)
  · exact (k_sealAt (o.bind fun n => τ.secret.join.map (Phase.valsOf · n.2)) h x).snd.snd.map
      fun a => (a.1, s, k, st o τ a.2)
  all_goals exact (knows_const ()).of_fixes fun _ _ _ => rfl
theorem pays_inner (ha : 64 * square Zp w.V ≤ a) (hb : 189 * (Ph.wide Zp * Ph.wide Zp) ≤ b) (free : Prop) (u t) :
    Pays (w.seedCells.prod w.keysCells) (fun _ => 1) (weight a b u + signWeight u)
      fun y => innerHost seeds π key y free u t := by
  have k := ((k_keptHost seeds π key ha hb u t.1).map fun o => (o.1, o.2, t.2)).pays
    (v := fun _ => 1) (R := Sig.Reply (M := w.Signable) (Rn := w.Rn) w.VK w.Sg)
  cases u with
  | sign ρ m c => exact pays_ite _ ((pays_call le_rfl).map _) (pays_pure _)
  | _ => exact k
theorem own_cost {x : w.SeedCall} (h : Own x) (a b : ℕ) : cost isRound a b x = b := by
  rcases x with (_ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ <;> first | rfl | cases h
theorem costs_outer (h1 : 1 ≤ N) (hN : ∀ s, #(w.p.committee s) ≤ N) (n : ℕ) (x : w.Call) (s) :
    Costs (fun u => weight n n u + signWeight u) (front x s)
      (cost (· matches .seed (.signed (.round ..)) | .round ..) n 0 x + 16 * (4 * N + 2 * Fintype.card w.R + 1)) := by
  refine (costs_add (costs_front (a := 4) (b := 0) (c := 0) (e := 0) (t := True)
    (d := fun | .seed x => cost isRound n 4 x | .round .. => n | _ => 7) ⟨fun x h => (own_cost h _ _).le,
    fun _ _ _ => le_rfl, fun _ => le_rfl, fun _ => le_rfl, fun _ _ _ _ => rfl, fun _ => rfl, fun _ => le_rfl,
    fun _ _ _ _ _ => le_rfl, fun _ _ => Nat.zero_le _, fun x hx => ?_, fun _ => le_rfl⟩ hN h1 x (fun _ => trivial) s)
    (costs_signs hN h1 x s)).mono ?_
  · cases x <;> first | exact absurd rfl hx | exact (by omega : 2 ≤ 7)
  · rcases x with ((_ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ <;>
      simp only [cost, isRound, if_true, Bool.false_eq_true, if_false, Bool.toNat_true, Bool.toNat_false] <;> omega
end Euf
theorem euf_local (h1 : 1 ≤ N) (hN : ∀ s, #(w.p.committee s) ≤ N) (seeds : Bool) (π : w.Pr) :
    ∃ B : w.VK → w.Adversary → _,
      (∀ 𝒜, toEuf seeds π 𝒜 = call (R := Sig.Reply w.VK w.Sg) none >>= fun key => B key 𝒜) ∧
      ∀ key, Local (w.seedCells.prod w.keysCells) (whole _) (w.reads N) w.opening (B key) := by
  have e1 := roundReads_eq w.V Zp
  have e2 := wide_le w.V Zp
  have e3 : 3 * Fintype.card (w.Pr ⊕ w.P) ≤ w.opening := by unfold opening; omega
  refine ⟨Euf.onKey seeds π, Euf.toEuf_eq seeds π, fun key => local_of ⟨_, _, _, _, fun _ => True, fun _ => rfl,
    ⟨((none, false), ((start (Classical.arbitrary _), ({}, []), {}), []), none), trivial⟩, fun _ => trivial,
    fun _ _ _ _ => leaves_true _, (k_start.fst.map fun u =>
      (((none, false), ((u, ({}, []), {}), []), none) : Euf.Outer w)).mono e3 _ _, fun x s _ => ?_,
    fun _ => reads_pure _⟩⟩
  exact (((pays_const (noDraw_front x s.1) (Euf.costs_outer h1 hN (4 * Session.Real.roundReads w.V Zp) x s.1)).serve
    (Euf.pays_inner seeds π key (by omega) (by omega) _) s.2.1).map _).reads
end Seed.Lz.ER
