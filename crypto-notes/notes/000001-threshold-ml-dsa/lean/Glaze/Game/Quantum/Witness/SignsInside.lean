import Glaze.Game.Witness.WireSignsEach
import Glaze.Game.Quantum.Witness.AllOracles
/-! # Two honest networks: one on real messages inside the counts with all oracles in superposition, and one that signs on the engine's own network -/
noncomputable section
namespace Glaze.Game.Quantum.Witness.SignsInside
open Common hiding Vec
open Common.Threshold Common.KeyOnly Classical _root_.Quantum OnEngine Tossing
open OnWire.Witness (carrier signedUnder carrier_le carrier_none)
open OnEngine.Witness (task blank)
/-- The network that signs in `Glaze/Game/Witness/WireSignsEach`, with any reading of its result as a forgery, meets `AllCounts` with no query and `Mailed`, for any draws and both forms of the
deal. So it lies inside the counts of `AllSecure`. It is shown to sign at exact draws alone, in the game of `AllToCoins`, and not with the samplers of `AllSecure`. -/
def Inside : Prop := OnWire.Witness.Played fun Γ R Φ n Qr _ J => ∀ X oneKey last d (out : _ → Option Sig → Forgery (types Γ)), 2 ^ 10 ≤ R →
  ∃ 𝒜 : Networked (All.model X oneKey d n Qr) Φ Nothing, let A := 𝒜.plays fun _ => .pure ()
    (A = fun x => out x <$> carrier J X oneKey Φ last d n Qr x) ∧ AllCounts 𝒜 0 0 (2 ^ 24) (2 ^ 20) ∧ Mailed A (2 ^ 10)
/-- The claim `Signs` of `Witness/OnNetwork` under each matrix with even cosets, each seed and the key of each deal that the dealer can hand out. The draws are exact, no party is corrupt,
and no rate and no count of the calls of this network is shown. As on real messages, the positive chance shows that some run passes all steps, and it does not rest on the key. The argument `last` is idle. -/
def NetSignsEach : Prop := ∀ (Γ : Setting) R (n : Numbers) Qr r (J : Job Γ) last k, Γ.ρ ∈ rows → Γ.R = .spec → Γ.Δ.Sound n.R → J.Fits n.Qa n.Qs → Γ.ρ.T ≤ Qr →
  (Row.request Γ.ρ (J.B * Γ.ρ.K)).Accepted → 0 < R → Γ.ρ.N ≤ r → 0 < k → ∀ a : Rho × Mat, Smoothing.Even (2⁻¹ ^ 110) (√32 * 1183) 1183 a.2 →
  ∀ D ∈ (given (deal Γ.ρ) Γ.Δ.pass).support, let M := All.model (.exact Γ.ρ Γ.R) true k n Qr; let F := (rest ∅ R M).face; let t := task J.S J.B
  let move (y) := call (Moulin.Engine.Move.base (F := F) (.inl y))
  0 < ((signedUnder J M ∅ R (a, image a.2 D.secret)).real (rules r)).chance fun x =>
    ofCoins (MoulinUnaided.Engine.Witness.relays (F := F) t (layout t) (max (Γ.ρ.chain - 1) 6 + 7) J.id) >>= fun _ =>
    (J.network₃ last (x.1.1, fun _ => none)).via fun
      | .oracle z => (·.getD (blank (.oracle z))) <$> move (.oracle (.inl z))
      | .step i run x => (·.getD none) <$> move (.step i run x)
      | .corrupt _ => pure none
      | .ideal .. => pure none

theorem inside : Inside := by
  intro Γ R Φ n Qr r J row spec sound fits cap ok hr X oneKey last d out hR
  obtain ⟨c, b⟩ := OnWire.Witness.counts Γ R Φ n Qr r J row spec sound fits cap ok hr X oneKey last d out
  obtain ⟨𝒜, e, u⟩ := allCovered Γ _ _ _ R Φ _ (2 ^ 24) (2 ^ 20) fun x => ⟨(carrier_le J X oneKey row fits Φ last d Qr x isHashed false true false (fun y => by cases y <;> nofun)
    (fun _ => rfl) (fun _ _ _ => rfl) (Tally.network_le J row fits last _).1).map.law, (c x).2⟩
  exact ⟨𝒜, e, u, e ▸ ⟨fun x => ((b hR).messages x).of_le fun y => by cases y <;> exact id, hR⟩⟩
set_option linter.auxLemma false in
open MoulinUnaided.Engine in
theorem other_last {G : Moulin.Engine.Setup} {α β : Type} (K : Rest G α) (last : β → K.σ → Prog K.Z K.V Bool) (lay) (v : K.W)
    (ch : ∀ F, Moulin.Engine.After F β → (F.I × Moulin.Engine.Crs G → Prog (Moulin.Engine.Move F) Moulin.Engine.Move.Reply β) → ℝ)
    (rel : ∀ F : Moulin.Engine.Face G, F.W → Prog (Moulin.Engine.Move F) Moulin.Engine.Move.Reply (Option F.T))
    (p : K.I → Prog K.Q K.R β) (d : (y : K.Q) → K.R y) : let K' : Rest G β := { K with last }
    ch _ (K'.after lay) (fun x => rel K'.face v >>= fun _ => (p x.1).via fun y => (·.getD (d y)) <$> call (Moulin.Engine.Move.base (F := K'.face) (.inl y))) =
    ch _ { K.after lay with last a w := last a w.1 } fun x => rel K.face v >>= fun _ =>
      (p x.1).via fun y => (·.getD (d y)) <$> call (Moulin.Engine.Move.base (F := K.face) (.inl y)) := by
  delta Rest.after Rest.functionality Rest.handOver Rest.face Rest.Reply Rest.Reply.match_1 Rest.functionality.match_1
  rfl
open OnEngine.Witness in
theorem netSignsEach : NetSignsEach := by
  intro Γ R n Qr r J last k row spec sound fits cap ok h0 hr hk a even D hD
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  intro M F t move
  let last' (σ) (g : (rest ∅ R M).σ) : Prog (rest ∅ R M).Z (rest ∅ R M).V Bool := (decide ·) <$> returns J.M (fun ok k => ok ∧ k = (a, image a.2 D.secret)) σ g
  refine lt_of_lt_of_eq ?_ (.trans (other_last (rest ∅ R M) last' layout J.id (fun _ K => (K.real (rules r)).chance)
    (fun F v => ofCoins (MoulinUnaided.Engine.Witness.relays (F := F) t (layout t) (max (Γ.ρ.chain - 1) 6 + 7) v))
    (fun i => (J.network₃ last (i.1, fun _ => none)).via AllPath.lift) AllPath.spare)
    (congrArg _ (funext fun x => bind_congr fun _ => (via_via ..).trans (congrArg (Prog.via · _) (funext fun y => by cases y <;> rfl)))))
  let K : MoulinUnaided.Engine.Rest (setup Γ ∅ R) (Option Sig) := { rest ∅ R M with last := last' }
  obtain ⟨g, sup, y, hy, x, hx, go⟩ := AllPath.later_each (R := R) (d := d) row spec sound fits cap (Nat.pos_of_mul_pos_right ok.1) last even hD
  obtain ⟨s, hs, o, l, w, he, sums, path⟩ := pool_at (r := r) K g row h0 hr ((by decide +kernel : ∀ ρ ∈ rows, 0 < ρ.T) _ row)
    (Finset.disjoint_empty_right _) fits.1 ok hx
  obtain ⟨b, hb, win⟩ := go (fun k i => coinAt ((MoulinUnaided.Engine.honestPart o).shares i) k) sums
  refine chance_pos K (rules r) s g _ sup hs hy (r := (b.1, w, b.2, l)) ?_ ((congrArg (· ∈ _) (by simp)).mp (mem_map win))
  rw [serve_seq]
  refine mem_then _ (path J.id y.2 () _ trivial ((PMF.mem_support_pure_iff ..).2 rfl)) ?_
  erw [serve_base]
  exact mem_map (by rw [← show o.t = task J.S J.B from he] at hb; exact hb)
end Glaze.Game.Quantum.Witness.SignsInside
