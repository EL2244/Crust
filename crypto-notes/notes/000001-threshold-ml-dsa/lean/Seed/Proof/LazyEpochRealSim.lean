import Seed.Proof.LazyEpochRealSimStep
import Seed.Proof.LazyEpoch
/-! # The adversaries of the session's game and of one key's game are local -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Lz.ER
open Classical Common Function Finset Seed.Phase Seed.Phase.Real Seed.Lz.Ph
open Seed.Keys Seed.KeysSim Seed.EpochReal Seed.EpochReal.World
variable {w : EpochReal.World} {N : ℕ} (c : Code w.keys.keys w.Dg)
attribute [local irreducible] Ph.wide square Session.Real.roundReads
namespace Sim
variable {D Q : Type} {P : Q → Type} {cells : Cells D}

theorem costs_mid (h1 : 1 ≤ N) (hN : ∀ s, #(w.p.committee s) ≤ N) {a : w.SeedCall → ℕ} {s : ℕ} (hs : s ≤ 8)
    (ha : ∀ y, a y ≤ cost ER.isRound (64 * square Zp w.V) 4 y) (x : w.Call) (st) :
    Costs (midWeight a 4 0 s (222 * (Ph.wide Zp * Ph.wide Zp)) 6) (front x st) (w.reads N x) := by
  have own : ∀ y, Own y → a y ≤ 4 := fun y h => (ha y).trans (by
    rcases y with (_ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ <;> first | exact le_rfl | cases h)
  refine (costs_front (a := 4) (b := Fintype.card w.R * 4 + 0) (c := 12) (e := 8) (t := True)
    (d := fun | .seed y => cost ER.isRound (64 * square Zp w.V) 4 y
              | .round .. => 0 + (40 * (Ph.wide Zp * Ph.wide Zp) + 222 * (Ph.wide Zp * Ph.wide Zp)) | _ => 8)
    ⟨own, fun _ _ _ => le_rfl, fun _ => le_rfl, fun _ => le_rfl, fun _ _ _ _ => rfl, fun _ => rfl, ha,
      fun _ _ _ _ _ => le_rfl, fun _ _ => le_rfl, fun y hy => ?_, fun _ => hs⟩ hN h1 x (fun _ => trivial) st).mono ?_
  · cases y <;> first | exact le_rfl | exact absurd rfl hy
  have := roundReads_eq w.V Zp
  have := wide_le w.V Zp
  unfold reads
  rcases x with ((_ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ <;>
    simp only [cost, ER.isRound, if_true, Bool.false_eq_true, if_false] <;> omega
theorem held : Held w.fixedCells fun x => x.1 :=
  ⟨fun n i => (((knows_one w.Bs).row i).row n).fst.fst, fun a => ((knows_one w.Sd).row a).fst.snd.fst,
    fun a => ((knows_one w.Cn).row a).snd.snd.fst⟩
abbrev Signs (w : EpochReal.World) := (KeyV w.R → Bool) × (KeyV w.R → Zp)
def signed (u : Signs w) (z : w.keys.keys.Draws) : w.keys.keys.Draws := { z with flip := u.1, fresh := u.2 }
theorem entries (u : Signs w) : Entries (phaseCells w.keys.keys) (signed u) :=
  ⟨fun r i s => ((((knows_one (w.I → Zp)).row s).row i).row r).fst.of _,
    fun r i s => ((((knows_one (Fin w.k' → Zp)).row s).row i).row r).fst.snd.of _,
    fun r κ i j c => ((((((knows_one (Point Zp w.keys.keys.τ)).row c).row j).row i).row κ).row r).fst.snd.snd.of _,
    fun r κ i y => (((((knows_one w.G').row y).row i).row κ).row r).fst.snd.snd.snd.of _⟩
theorem k_signs : Knows (phaseCells w.keys.keys) (2 * Fintype.card (KeyV w.R)) fun z => ((z.flip, z.fresh) : Signs w) :=
  ((knows_all fun v => ((knows_one Bool).row v).fst.snd.snd.snd.snd.of _).pair
    (knows_all fun v => ((knows_one Zp).row v).snd.snd.snd.snd.snd.of _)).mono (by omega)
def fresh (x : w.Fixed) : Digests w := keep (w := KeysOpen.base w.keys) x.2.1 {.part none, .slice none}
theorem k_fresh : Knows w.fixedCells 2 fresh := by
  refine ((c_hash (w := KeysOpen.base w.keys) (Hs := w.Dg) (.part none)).pair (c_hash (.slice none))).snd.of_fixes
    fun x x' e => Prod.ext rfl (funext fun a => ite_congr rfl (fun h => ?_) fun _ => rfl)
  rw [Prod.mk.injEq] at e
  rcases mem_insert.1 h with rfl | h
  · exact congrArg some e.1
  · rw [mem_singleton.1 h]
    exact congrArg some e.2
theorem map_abs {Q' α β σ τ : Type} {R : Q' → Type} (g : α → β) (abs : σ → τ) {h : (x : Q') → σ → Prog Q P (R x × σ)}
    {h' : (x : Q') → τ → Prog Q P (R x × τ)} (e : ∀ x s, (fun r => (r.1, abs r.2)) <$> h x s = h' x (abs s))
    (p : Prog Q' R α) (s : σ) : (fun r => g r.1) <$> p.serve h s = (fun r => g r.1) <$> p.serve h' (abs s) := by
  rw [← serve_abs abs e, Functor.map_map]
theorem begin_same (x x' : w.Fixed) (σ : Plain w) (a b u) :
    dn (Frame.begin (up x σ) a b u) = dn (Frame.begin (up x' σ) a b u) := by
  simp only [Frame.begin, apply_ite dn]
  rfl

/-! ## The session's game -/
variable (ψ : w.Pr → w.Ss) (own : Bool)
def relayed (g : w.Run → w.U → w.Y) (y : w.SeedCall) (_ : Unit) : Asks w (y.Reply w.Y w.Ss × Unit) :=
  (fun a => (relay (if own then some g else none) y a, ())) <$> call y
theorem k_relay (y a) : Knows (.table w.Run (.table w.U (.one w.Y))) 1
    fun g => relay (if own then some g else none) y a := by
  cases own
  · exact knows_const (relay none y a)
  by_cases h : ∃ r u, y = onGame (.testSeed r u)
  · obtain ⟨r, u, rfl⟩ := h
    exact (((knows_one w.Y).row u).row r).map fun y => Option.map (Option.map fun _ => y) a
  refine (knows_const ()).of_fixes fun _ _ _ => ?_
  rcases y with ((y | _ | _ | _ | _) | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ <;> try rfl
  cases y <;> first | rfl | exact absurd ⟨_, _, rfl⟩ h
def simulator (x : w.Fixed) (z : (sim x).Draws w.Lb) (y : (sim x).Call w.Lb) (σ : (sim x).State w.Lb) :
    Asks w (y.Reply × (sim x).State w.Lb) := pure (Frame.host false z y σ)
def sessionHost (d : w.SessionDraws) (u : Signs w) :=
  behind (midOf c ψ d.1 (relayed own d.2.2) (simulator d.1 ((signed u d.2.1.1).to _, d.2.1.2)))
theorem toSession_eq (𝒜 : w.Adversary) : toSession c ψ own 𝒜 = w.sessionDraw >>= fun d =>
    pure ((d.2.1.1.flip, d.2.1.1.fresh), (none, false), (none, fresh d.1), (), {}) >>= fun s =>
      𝒜.serve (fun x s => (fun r => (r.1, s.1, r.2)) <$> sessionHost c ψ own d s.1 x s.2) s >>=
        fun o => pure ((o.1, o.2.2.1.2), d.2.1.2.1.2.1) := by
  unfold toSession sessionDraw
  simp only [bind_assoc, pure_bind]
  refine congrArg (sample _ >>= ·) (funext fun x => congrArg (sample _ >>= ·) (funext fun z =>
    congrArg (sample _ >>= ·) (funext fun g => ?_)))
  refine Eq.trans ?_ (serve_kept (sessionHost c ψ own (x, (plain z.1, z.2), g)) (z.1.flip, z.1.fresh) 𝒜 _
    fun o => pure ((o.1, o.2.1.2), z.2.1.2.1))
  have e := both_serve c ψ x (relayed own g) (simulator x z) 𝒜 ()
  rw [inner_serve, ← serve_abs ((), ·) (fun u s => ?_)] at e
  · rw [bind_pure_comp]
    have e := congrArg ((fun o => (o.1, z.2.1.2.1)) <$> ·) e
    simp only [Functor.map_map] at e
    exact e
  · cases u <;> rfl
end Sim
open Sim

theorem session_local (h1 : 1 ≤ N) (hN : ∀ s, #(w.p.committee s) ≤ N) (ψ own) :
    Local (w.fixedCells.prod <| ((phaseCells w.keys.keys).prod <| w.sealedCells.prod (.one _)).prod
      (.table w.Run (.table w.U (.one w.Y)))) w.sessionDraw (w.reads N) w.opening (toSession c ψ own) := by
  refine local_of ⟨_, _, _, _, fun _ => True, toSession_eq c ψ own, ⟨((fun _ => false, 0), (none, false),
    (none, fresh (Classical.arbitrary _)), (), {}), trivial⟩, fun _ => trivial, fun _ _ _ _ => leaves_true _,
    Knows.mono (b := w.opening) (((k_signs (w := w)).fst.fst.snd.pair (k_fresh (w := w)).fst).map
      fun a => (a.1, (none, false), (none, a.2), (), ({} : Plain w))) (by unfold opening; omega) _ _,
    fun x s _ => Reads.map (Pays.reads ?_) _,
    fun o => Knows.mono (b := w.opening) ((knows_one Bool).fst.snd.fst.snd.fst.snd.map ((o.1, o.2.2.1.2), ·))
      (by unfold opening; omega) _ _⟩
  refine pays_behind (fun u t => pays_mid c ψ (fun z => (knows_cell z).snd.fst) (a := fun _ => 2) (a₀ := 4)
    (fun _ _ => by omega) (fun y _ => ?_) (fun a b u σ => ?_) (fun y σ => ?_) (fun T y σ => ?_) u t)
    (costs_mid h1 hN (s := 7) (by omega)
      (fun y => by unfold cost; have := sizes (F := Zp) (V := w.V); split <;> omega) x) _
  · refine Pays.mapKnows (a := 1) (b := 1) (pays_call le_rfl) fun a => ?_
    exact (k_relay own y a).snd.snd.map (·, ())
  · exact ((knows_const ()).of_fixes fun d d' _ => congrArg ((), ·) (begin_same d.1 d'.1 σ a b u)).pays
  · exact ((k_sealAt (Frame.values σ) σ.held y).fst.snd.fst.snd.map fun a => (a.1, { σ with held := a.2 })).pays
  · have e := Sim.entries (w := w) s.1
    exact pays_lowered ⟨fun n i => (held.seed n i).fst, fun a => (held.key a).fst, fun a => (held.coins a).fst⟩
      ⟨fun r i s => (e.values r i s).fst.fst.snd, fun r i s => (e.blind r i s).fst.fst.snd,
        fun r κ i j c => (e.stream r κ i j c).fst.fst.snd, fun r κ i y => (e.weigh r κ i y).fst.fst.snd⟩
      (fun _ _ => ⟨rfl, rfl⟩) none (fun d T c σ => congrArg pure (host_keys d.1 _ T c σ)) T y σ

/-! ## One key's game -/
namespace Sim
abbrev Sealing (w : EpochReal.World) := Prog (Timelock.Call w.Lb w.C) Timelock.Call.Reply
abbrev Opened (w : EpochReal.World) := Start w × Signs w × Plant
def keyHostOn (d : w.KeyDraws) (u : Opened w) :=
  behind (midOf (Q := Timelock.Call w.Lb w.C) c u.1.1 d.2.1
    (fun y t => pure (xKept (phaseKeys u.1.1) false u.1 d.1.2 y t))
    (Frame.keyHost ((signed u.2.1 d.2.2.1).to _) u.2.2.1 u.2.2.2.1 u.2.2.2.2))
def keyFirst (y : (Start w × Signs w) × Digests w × (Fin 205 → Zp) × Bool) :
    Sealing w ((Opened w × (Option w.Run × Bool) × Mid w (ER.Kept w)) ⊕ Bool) :=
  (fun a : (Fin 8224 → Zp) × Option ((Fin 44 → Zp) × Keys.Vec) => a.2.elim (.inr y.2.2.2) fun b =>
    .inl ((y.1.1, y.1.2, b.1, b.2, y.2.2.1), (none, false), (none, y.2.1), ({}, []), {})) <$>
      call (Q := Timelock.Call w.Lb w.C) (R := Timelock.Call.Reply) .start
theorem toKey_eq (𝒜 : w.Adversary) : toKey c 𝒜 = w.keyDraw >>= fun d =>
    keyFirst ((start d.1, d.2.2.1.flip, d.2.2.1.fresh), fresh d.2.1, d.2.2.2) >>= Sum.elim (fun s =>
      𝒜.serve (fun x s => (fun r => (r.1, s.1, r.2)) <$> keyHostOn c d s.1 x s.2) s >>= fun o => pure o.1) pure := by
  unfold toKey keyDraw Frame.toKey keyFirst
  simp only [bind_assoc, pure_bind, bind_map_left]
  refine congrArg (sample _ >>= ·) (funext fun y => congrArg (sample _ >>= ·) (funext fun x =>
    congrArg (sample _ >>= ·) (funext fun e => congrArg (call _ >>= ·) (funext fun ⟨_, b⟩ => ?_))))
  rcases b with _ | ⟨ω, t⟩
  · rfl
  refine Eq.trans ?_ (serve_kept (keyHostOn c (y, x, plain e.1, e.2)) (start y, (e.1.flip, e.1.fresh), ω, t, e.2.1) 𝒜 _
    fun o => pure o.1)
  have k := both_serve (Q := Timelock.Call w.Lb w.C) c y.1 x
    (fun z t => pure (xKept (phaseKeys y.1) false (start y) y.2 z t)) (Frame.keyHost e.1 ω t e.2.1) 𝒜
    (keptOf (phaseKeys y.1) y.2 [])
  dsimp only
  rw [serve_map, serve_serve_pair, bind_pure_comp]
  rw [inner_serve] at k
  replace k := congrArg ((fun o => o.1.1) <$> ·) k
  simp only [Functor.map_map] at k ⊢
  refine Eq.trans (map_abs Prod.fst
    (fun s : List w.SeedCall × (sim x).State w.Lb => (keptOf (phaseKeys y.1) y.2 s.1, s.2)) (fun u s => ?_) _ _) k
  rcases u with u | u
  · simp only [joint, xKept_eq]
    rfl
  · simp only [joint, serve_map, serve_call, Functor.map_map]
end Sim

theorem key_local (h1 : 1 ≤ N) (hN : ∀ s, #(w.p.committee s) ≤ N) :
    Local (w.seedCells.prod <| w.fixedCells.prod <| (phaseCells w.keys.keys).prod <| (Cells.one _).prod (.one _))
      w.keyDraw (w.reads N) w.opening (toKey c) := by
  have first := ((k_start (w := w)).fst.pair (k_signs (w := w)).fst.snd.snd).pair ((k_fresh (w := w)).fst.snd.pair
    ((knows_one (Fin 205 → Zp)).fst.snd.snd.snd.pair (knows_one Bool).snd.snd.snd.snd))
  refine ⟨_, _, _, _, fun _ => True, Sim.toKey_eq c, ⟨((start (Classical.arbitrary _), (fun _ => false, 0), 0, 0, 0),
    (none, false), (none, fresh (Classical.arbitrary _)), ({}, []), {}), trivial⟩,
    fun _ => leaves_map _ fun a => by cases a.2 <;> trivial, fun _ _ _ _ => leaves_true _,
    Reads.mono (first.use (b := 1) (f := fun y _ => Sim.keyFirst y) fun _ => reads_const (brief_ask _ _))
      (by unfold opening; omega), fun x s _ => Reads.map (Pays.reads ?_) _, fun _ => reads_pure _⟩
  refine pays_behind (fun u t => pays_mid c s.1.1.1 (fun z => (knows_cell z).snd.fst.snd) (a₀ := 4)
    (a := cost ER.isRound (64 * square Zp w.V) 4) (fun y h => ?_)
    (fun y t => (k_xKept (phaseKeys s.1.1.1) false s.1.1 y t).fst.pays) (fun a b u σ => ?_) (fun y σ => ?_)
    (fun T y σ => ?_) u t) (costs_mid h1 hN (s := 1) (by omega) (fun _ => le_rfl) x) _
  · rcases y with (_ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ <;> first | exact le_rfl | cases h
  · exact ((knows_const ()).of_fixes fun d d' _ => congrArg ((), ·) (begin_same d.2.1 d'.2.1 σ a b u)).pays
  · have e : ∀ x : w.Fixed, Frame.Served (up x σ) ↔ Frame.Served σ := fun _ => Iff.rfl
    cases y <;> simp only [Sim.cast, Frame.keyHost, e, Functor.map_map] <;> first
      | exact pays_pure ((0, none), σ)
      | exact (pays_ite _ (pays_call le_rfl) (pays_pure _)).map fun a => (a, σ)
      | exact (pays_call le_rfl).map fun a => (a, σ)
  · have e := Sim.entries (w := w) s.1.2.1
    exact pays_lowered ⟨fun n i => (held.seed n i).fst.snd, fun a => (held.key a).fst.snd,
      fun a => (held.coins a).fst.snd⟩
      ⟨fun r i s => (e.values r i s).fst.snd.snd, fun r i s => (e.blind r i s).fst.snd.snd,
        fun r κ i j c => (e.stream r κ i j c).fst.snd.snd, fun r κ i y => (e.weigh r κ i y).fst.snd.snd⟩
      (fun _ _ => ⟨rfl, rfl⟩) (some s.1.2.2) (fun d T c σ => keyHost_keys d.2.1 _ _ _ _ T c σ) T y σ
end Seed.Lz.ER
