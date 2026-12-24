import Glaze.Game.Quantum.At228.Witness.WireSigns
import Glaze.Game.Quantum.At228.Proof.Engine.EachDeal
import Glaze.Game.Quantum.At228.Proof.Engine.HonestCalls
import Glaze.Game.Witness.WireSignsEach
/-! # An honest run on real messages signs under the key of each deal that passes, at 228 bits

Each declaration is the one of the same name in `Glaze/Game/Witness/WireSignsEach`, at the parameters for 228 bits that `At228/Main` lists, and the remarks of that file hold here. -/
namespace Glaze.Game.At228.OnWire
export Glaze.Game.OnWire (Attacker Counted isMove isOracle)
end Glaze.Game.At228.OnWire
namespace Glaze.Game.At228.OnWire.Witness
export Glaze.Game.OnWire.Witness (first_mem other_last signedUnder)
end Glaze.Game.At228.OnWire.Witness
noncomputable section
namespace Glaze.Game.At228.OnWire.Witness
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical At228.OnEngine
open Finset hiding image
open At228.OnEngine.Witness (task blank mem_map)
open MoulinUnaided.EngineWire (Suite Bounded)
variable {Γ : Setting} {R : ℕ} (J : Job Γ)

/-- The network of `SignsAll`, written again for any draws and both forms of the deal. It relays the session of the pool on real messages, and then it plays the honest network over ideal coins.
It drops the call that makes the coins, so `last` is idle. -/
def carrier (X : Draws Γ.ρ Γ.R) (oneKey : Bool) (Φ : Suite (setup Γ ∅ R)) (last : Party Γ.ρ) (d : ℕ) (n : Numbers) (Qr : ℕ) :
    MoulinUnaided.EngineWire.Attacker (rest ∅ R (All.model X oneKey d n Qr)).face Φ (Option Sig) := fun x => do
  let F := (rest ∅ R (All.model X oneKey d n Qr)).face; let t := task J.S J.B
  let move (y) := call (MoulinUnaided.EngineWire.Move.base (F := F) (Γ := Φ) (.inl y))
  let _ ← MoulinUnaided.EngineWire.Witness.relay (F := F) (Γ := Φ) t (layout t) (max (Γ.ρ.chain - 1) 6 + 7) J.id x
  (Job.network₃ J last (x.1.1, fun _ => none)).via fun
    | .oracle z => (·.getD (blank (.oracle z))) <$> move (.oracle (.inl z))
    | .step i run x => (·.getD none) <$> move (.step i run x)
    | .corrupt _ => pure none
    | .ideal .. => pure none
/-- **Some run passes all steps under a good key**: each matrix with even cosets, under each seed, and the key of each deal that the dealer can hand out. -/
def SignsEach : Prop := Played fun Γ R Φ n Qr r J => ∀ last d, 0 < d → ∀ a : Rho × Mat, Smoothing.Even (2⁻¹ ^ 110) (√32 * 1183) 1183 a.2 →
  ∀ D ∈ (given (deal Γ.ρ) Γ.Δ.pass).support,
    0 < chance (rules r) (signedUnder J (All.model (.exact Γ.ρ Γ.R) true d n Qr) ∅ R (a, image a.2 D.secret)) (carrier J (.exact Γ.ρ Γ.R) true Φ last d n Qr)
/-- **The two branches of the set-up**, in both forms of the deal. Key, estimate and parts come from one deal that passes, or the seed of the matrix and `t` are zero. -/
def Branches : Prop := ∀ (Γ : Setting) oneKey d g, ∀ y ∈ (fixed g (setup₄ Γ oneKey d)).support, let k := y.1.1
  (∃ D K, Γ.Δ.pass D ∧ k.2 = image k.1.2 D.secret ∧ y.1.2 = D.estimate ∅ ∧ ∀ i, (y.2.1 i).1.1.1 = dealt k D K i) ∨ (k.1.1 = 0 ∧ k.2 = 0)
/-- A control. With no deal, no network meets the event at a seed other than zero. -/
def Missed : Prop := ∀ (Γ : Setting) (X : Draws Γ.ρ Γ.R) oneKey n Qr C R (Φ : Suite (setup Γ C R)) r (J : Job Γ) (k : Public) A, k.1.1 ≠ 0 →
  chance (Φ := Φ) (rules r) (signedUnder J (All.model X oneKey 0 n Qr) C R k) A = 0
/-- **The network lies inside the counts of the bounds**, for any draws, the samplers among them, and both forms of the deal. With any reading of its result as a forgery, it makes at most `2²⁴` calls of
oracles and `2²⁰` other moves. At a cap of at least `2¹⁰` tosses it meets the counts of `2¹⁰` messages to honest parties of the engine and no call of `G`. It is shown to sign at exact draws alone,
and the bounds of `Statement/All` that end at a lattice problem are stated for samplers alone. -/
def Counts : Prop := Played fun Γ R Φ n Qr _ J => ∀ X oneKey last d (out : _ → Option Sig → Forgery (types Γ)),
  let A : Attacker (All.model X oneKey d n Qr) Φ := fun x => out x <$> carrier J X oneKey Φ last d n Qr x
  Counted A (2 ^ 24) (2 * 2 ^ 20) ∧ (2 ^ 10 ≤ R → Bounded A (2 ^ 10) 0)

theorem carrier_eq (Φ : Suite (setup Γ ∅ R)) (last d n Qr x) : let K := rest ∅ R (All.model (.exact Γ.ρ Γ.R) true d n Qr)
    carrier J (.exact Γ.ρ Γ.R) true Φ last d n Qr x = MoulinUnaided.EngineWire.Witness.relay (F := K.face) (Γ := Φ) (task J.S J.B) (layout (task J.S J.B)) (max (Γ.ρ.chain - 1) 6 + 7) J.id x >>= fun _ =>
      ((Job.network₃ J last (x.1.1, fun _ => none)).via AllPath.lift).via fun y =>
        (·.getD (AllPath.spare y)) <$> call (MoulinUnaided.EngineWire.Move.base (F := K.face) (Γ := Φ) (.inl y)) :=
  bind_congr fun _ => ((via_via ..).trans (congrArg (Prog.via · _) (funext fun y => by cases y <;> rfl))).symm
theorem signsEach : SignsEach := by
  intro Γ R Φ n Qr r J row spec sound fits cap ok hr last d hd a even D hD
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  obtain ⟨g, sup, y, hy, x, hx, go⟩ := AllPath.later_each (R := R) (d := d) row spec sound fits cap (Nat.pos_of_mul_pos_right ok.1) last even hD
  let K := rest ∅ R (All.model (.exact Γ.ρ Γ.R) true (d + 1) n Qr)
  let last' (σ) (g : K.σ) : Prog K.Z K.V Bool := (decide ·) <$> returns J.M (fun ok k => ok ∧ k = (a, image a.2 D.secret)) σ g
  have := wire_pos { K with last := last' } Φ g sup row hr fits.1 ok hx J.id hy trivial
    (fun i => (Job.network₃ J last (i.1, fun _ => none)).via AllPath.lift) AllPath.spare fun o he sums =>
      let ⟨r, hr, win⟩ := go (fun k i => coinAt ((MoulinUnaided.Engine.honestPart o).shares i) k) sums
      ⟨(), _, (PMF.mem_support_pure_iff ..).2 (by rw [← he]; rfl), r, hr, (congrArg (· ∈ _) (by simp)).mp (mem_map win)⟩
  rw [funext (carrier_eq J Φ last (d + 1) n Qr)]
  exact this.trans_eq (other_last K last' Φ layout J.id (fun _ => chance (rules r)) (fun _ => MoulinUnaided.EngineWire.Witness.relay (task J.S J.B) (layout (task J.S J.B)) (max (Γ.ρ.chain - 1) 6 + 7))
    (fun i => (Job.network₃ J last (i.1, fun _ => none)).via AllPath.lift) AllPath.spare)
theorem branches : Branches := by
  intro Γ oneKey d g y hy k
  obtain ⟨_ | ⟨D, s, κ, rho, K⟩, hr, hy⟩ := (PMF.mem_support_bind_iff ..).1 (Hop.fixed_bind g _ _ ▸ hy :)
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 hy
    refine .inr ⟨rfl, funext fun i => ?_⟩
    simp [k, Deal.secret, image, Mat.app, modq, ringMul]
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 hy
    obtain ⟨x, -, e⟩ := (PMF.mem_support_map_iff ..).1 (MoulinUnaided.Joined.Path.fixed_map' g _ _ ▸ first_mem hr :)
    split_ifs at e with pass
    cases e
    exact .inl ⟨D, K, pass, rfl, rfl, fun _ => rfl⟩
open Game.OnWire.Kept in
theorem missed : Missed := fun Γ X oneKey n Qr C R Φ r J k A hk => by
  let M := All.model X oneKey 0 n Qr
  let zero (p : (types Γ).Pub) : Prop := p.1.1.1 = 0
  refine barred _ (signedUnder J M C R k) (fun w => zero w.1.log.pub) (fun _ => rfl)
    (asked (rest C R M) layout (I := fun c => zero c.log.pub) (answer M C R zero) (enter M C R zero))
    (Game.OnWire.Kept.handed (rest C R M) (I := fun c => zero c.log.pub) (enter M C R zero)) (fun σ w h => mapped ?_) A
  cases σ
  exacts [@decide_eq_false _ (_) id, seq (any _) fun _ _ => @decide_eq_false _ (_) fun e => hk (e.2 ▸ h)]
/-- The calls of the network under a mark, from those of its two halves. -/
theorem carrier_le (X oneKey) {n : Numbers} (row : Γ.ρ ∈ rows) (fits : J.Fits n.Qa n.Qs) (Φ : Suite (setup Γ ∅ R)) (last d Qr x) (o) (c a b : Bool) {m : ℕ}
    (h : ∀ y, Game.Tally.relayed y → o y → c) (ha : ∀ z, o (.base (.inl (.oracle z))) = a) (hb : ∀ i run z, o (.base (.inl (.step i run z))) = b)
    (u : (Job.network₃ J last (x.1.1, fun _ => none)).Calls (Game.Tally.sort a b) m) : (carrier J X oneKey Φ last d n Qr x).Calls o (2 ^ 10 * c.toNat + m) := by
  obtain ⟨-, -, hT, hn⟩ := Game.Tally.sizes _ row
  refine Prog.Calls.bind_le (Game.Tally.relay_le _ _ _ _ _ h) (fun _ => Prog.Calls.via (k := 1) (fun y => ?_) u) (add_le_add (Nat.mul_le_mul_right _ ?_) (one_mul _).le)
  · rcases y with z | ⟨i, run, z⟩ | _ | _
    exacts [⟨by rw [ha, one_mul]; rfl, fun _ => trivial⟩, ⟨by rw [hb, one_mul]; rfl, fun _ => trivial⟩, trivial, trivial]
  · have : #J.S * (max (Γ.ρ.chain - 1) 6 + 7 + 2) ≤ 20 * 30 := Nat.mul_le_mul (fits.1.le.trans hT) (by omega)
    exact (Nat.succ_le_succ this).trans (by norm_num)
theorem carrier_none (last x) : (Job.network₃ J last (x, fun _ => none)).Calls (Game.Tally.sort false false) 0 :=
  (Prog.Calls.none _ 0).of_le fun y => by cases y <;> exact id
theorem counts : Counts := by
  intro Γ R Φ n Qr r J row _ _ fits _ _ _ X oneKey last d out A
  refine ⟨fun x => ⟨?_, ?_⟩, fun cap => ⟨fun x => ?_, fun x => ?_, cap⟩⟩
  · exact (carrier_le J X oneKey row fits Φ last d Qr x isOracle false true false (fun y => by cases y <;> nofun) (fun _ => rfl) (fun _ _ _ => rfl)
      (Tally.network_le J row fits last _).1).map.law
  · exact (carrier_le J X oneKey row fits Φ last d Qr x isMove true false true (fun _ _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) (Tally.network_le J row fits last _).2).map.law
  · refine (carrier_le J X oneKey row fits Φ last d Qr x _ true false false (fun _ _ _ => rfl) (fun _ => ?_) (fun _ _ _ => ?_) (carrier_none J last _)).map <;> rfl
  · refine (carrier_le J X oneKey row fits Φ last d Qr x _ false false false (fun y => ?_) (fun _ => ?_) (fun _ _ _ => ?_) (carrier_none J last _)).map
    exacts [by cases y <;> nofun, rfl, rfl]

end Glaze.Game.At228.OnWire.Witness
