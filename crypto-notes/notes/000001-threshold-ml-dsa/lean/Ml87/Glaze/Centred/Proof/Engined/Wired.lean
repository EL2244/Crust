import Ml87.Glaze.Centred.Proof.Runs.SignsInstall
import Ml87.Glaze.Centred.Proof.Check.Listing
import Ml87.Glaze.Centred.Game.Proof.Engine.AllPath
import Ml87.Glaze.Centred.Game.Proof.Engine.WirePath
-- A copy of `Glaze.Centred.Proof.Engined.Wired` at the constants of ML-DSA-87.
/-! # The honest network installs a file, relays the pool on real messages and signs -/
noncomputable section
namespace Glaze.Game.Generated
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Game.Run OnEngine OnEngine.Stored
open Named hiding only_map only_bind only_call only_serve only_via leaves_served marked
open Finset hiding image pi
open OnEngine.AllPath (both planted)
open OnEngine.Witness (poolTask mem_map)
variable {Γ : Setting} {α : Type} {J : Job Γ} {last : Party Γ.ρ} {d : ℕ}
namespace Signing

theorem hushed_cpl {G : Answers₇ Γ} {bad sn F S} (blank : Blank G) (x w w') (ok : Asked sn F x) (m : Mirror sn F S w w') :
    Cpl (fun r r' => r.1 = r'.1 ∧ Told x r.1 ∧ Mirror sn F S r.2 r'.2) (lawWith (hushed G bad ((scheme₇ (exact Γ)).step · 0) S) (naming sn x) w)
      (hushed G.low bad ((scheme₃ Γ).step · 0) S x w') := by
  rcases x with y | ⟨y, h⟩ | x
  · exact naming_cpl (bad := bad) blank (.oracle y) w w' ok m
  · cases y <;> first | exact ok.elim | skip
    simp only [naming, lawWith_call, hushed]
    exact Coupled.pure ⟨trivial, trivial, m⟩
  · exact naming_cpl blank (.round x) w w' ok m
/-- The job under the name zero, and the two parts of the network. -/
abbrev zeroNamed (J : Job Γ) : Job Γ := { J with B := { J.B with name := some 0 } }
abbrev firstPart (kept : Option Dig) (J : Job Γ) : Adversary (scheme₇ (exact Γ)) (Party Γ.ρ → Option (Said₇ Γ)) :=
  carrying J.S fun _ => call (Q := Act (scheme₇ (exact Γ))) (.round (.inr (.install J.B.row J.B.file kept)))
abbrev secondPart (J : Job Γ) (last : Party Γ.ρ) : Adversary (scheme₇ (exact Γ)) (Option Sig) := carrying J.S fun pub =>
  (Prod.fst <$> ((zeroNamed J).lead₂ (step := step₂) pub last).run.serve opened fun _ => none).via (naming (J.B.row, 0))
/-- For one table and one list of values, the members install the file, and then they sign on stored shares of these values. -/
theorem two_parts {Qa Qs Qr} (row : Γ.ρ ∈ rows) (sized : Γ.Δ.OnRows) (spec : Γ.R = .spec) (rules : Γ.rules = Γ.Δ.steering)
    (centred : (Γ.row J.B.row).Centred) {kept} (file : Passable kept J.B.file) (fits : J.Fits Qa Qs) (B : 0 < J.B.blocks) (cap : #J.S ≤ Qr) (hl : last ∈ J.S)
    {k : Public} (even : Smoothing.Even (2⁻¹ ^ 110) (√32 * 941) 941 k.1.2) {D : Deal Γ.ρ}
    (ok : ∀ i ∈ J.S, (Γ.row J.B.row).Passes (Γ.Δ.rest D J.S i) (Γ.Δ.shape J.B.row (Γ.Δ.rest D J.S i))) :
    ∃ G : Answers₇ Γ, (∀ y, G y ∈ (laws₇ y).support) ∧ ∃ x ∈ (each J.B.size fun _ => (Γ.row J.B.row).values).support,
      ∀ h, Refuses G (model₇ (exact Γ) Qa Qs Qr) h → let pub := (k, D.estimate ∅)
      ∃ r ∈ (lawWith h (firstPart kept J (pub, fun _ => none))
        ⟨⟨pub, []⟩, fun i => (signing (exact Γ)).load ((dealt k D 0 i, fun _ => none), 0, fun _ => none), {}⟩).support,
      r.1 last = some (.installed (some (J.B.row, 0))) ∧ r.2.shared = {} ∧ ∀ i₀ u (z : Ideal Γ), (∀ n, ∑ i ∈ J.S, u n.val i = x n) →
        z.coins = update (fun _ => none) J.id (some ⟨J.S, Named.bare (zeroNamed J).B, i₀, 0, ∅, some u⟩) →
        ∃ a ∈ (lawWith h (secondPart J last (pub, fun _ => none)) { r.2 with shared := z }).support,
          True ∈ (fixed G (returns J.M (fun ok _ => ok) a.1 a.2)).support := by
  obtain ⟨o, fit, G, sup, low, σ, x, hx, go⟩ := hushed_signs (J := zeroNamed J) row sized spec fits.1 fits.2.2.2.2 B even ok (fun _ => False) last
  have blank : Blank (both G names) := ⟨fun _ _ _ _ _ _ => congrFun low (.inr (.content ..)), fun _ _ => rfl⟩
  refine ⟨both G names, ?_, x, hx, fun h H => ?_⟩
  · rintro ((x | (x | x) | x) | x)
    exacts [sup (.inl x), sup (.inr (.inl (.inl x))), sup (.inr (.inl (.inr x))), sup (.inr (.inr x)), names_mem x]
  intro pub
  let st (i : Party Γ.ρ) := (signing (exact Γ)).load ((dealt k D 0 i, fun _ => none), 0, fun _ => none)
  have one := (opens_cpl (both G names) (bad := fun _ => False) (M := model₇ (exact Γ) Qa Qs Qr) (S := J.S) (x := .inr (.install J.B.row J.B.file kept))
    (I := Installed) (I' := Installed) (code := ((scheme₇ (exact Γ)).step · 0)) (fun _ => (ite_self _).symm) ⟨fun _ => Installed, fun _ => id, fun _ => id, fun _ _ => id, fun i _ w h => ⟨⟨trivial, nofun⟩,
      fun _ _ _ _ _ _ _ m => (List.mem_cons.1 m).elim (fun e => by cases e; exact ⟨_, _, _, rfl⟩) (h _ _ _ _ _)⟩⟩ (pub := pub)
    (u := (fun _ => none, ⟨⟨pub, []⟩, st, {}⟩)) (w := (st, {})) ⟨fun _ => rfl, rfl, fun _ => by simp, funext fun _ => by simp [Log.Corrupt], rfl⟩
    nofun).right (install_round (sn := (J.B.row, 0)) fun i _ =>
      install_passes (fun x => congrFun low (.inl x)) (fun _ => rfl) fit (sized _) rules centred fits.2.2.2.2 file _)
  rw [← round_eq H _ fun _ _ => rfl] at one
  obtain ⟨r, hr⟩ := PMF.support_nonempty _
  obtain ⟨r', ⟨said, tied, logged⟩, shared, each⟩ := one.support hr
  refine ⟨(r.1, r.2.2), ?_, (congrFun said last).trans (each last hl).1, tied.shared.symm.trans shared, fun i₀ u z sum hz => ?_⟩
  · rw [firstPart, carrying, lawWith_map, lawWith_serve', PMF.map_comp, lawWith_call]
    exact (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩
  obtain ⟨valid, w, mem⟩ := go i₀ u { coins := update (fun _ => none) J.id (some ⟨J.S, (zeroNamed J).B, i₀, 0, ∅, some u⟩) } sum (by simp only [update_self])
  have two := Cpl.map_eq (f := (·.1)) (f' := (·.1)) (((given_lead (J := zeroNamed J) (sn := (J.B.row, 0)) rfl pub last fun _ => none).cpl
    (hushed_cpl (bad := fun _ => False) (S := J.S) blank) (s := (r'.2.1, z)) (t := (fun i => ((dealt k D 0 i, fun _ => none), 0, fun _ => none),
      { coins := update (fun _ => none) J.id (some ⟨J.S, (zeroNamed J).B, i₀, 0, ∅, some u⟩) })) ⟨fun i hi => by
      rw [(each i hi).2]; exact ⟨rfl, ⟨update_self .., nofun⟩, nofun⟩, fun id => by by_cases c : id = J.id <;> simp [hz, c]⟩).imp fun _ _ e => e.1)
  rw [lawWith_map, PMF.mem_support_map_iff] at mem
  obtain ⟨m, mem, e⟩ := mem
  obtain ⟨m', mem, e'⟩ := (PMF.mem_support_map_iff ..).1 (two ▸ (PMF.mem_support_map_iff ..).2 ⟨_, mem, rfl⟩)
  have three := Cpl.map_eq (f := fun a => (a.1, a.2.2.log.pub)) (f' := fun a => (a.1, pub)) ((fine_hushed H (pub := pub)
    (code := ((scheme₇ (exact Γ)).step · 0)) (fun _ => (ite_self _).symm) (fun _ _ => id) _
    (fine_naming (J := zeroNamed J) (sn := (J.B.row, 0)) rfl fits cap pub last) (u := (fun _ => none, { r.2.2 with shared := z })) (w := (r'.2.1, z))
    ⟨fun i => (tied.state i).trans (by rw [(tied.kept i).2 id]), rfl, fun _ => by simp, tied.corrupt, tied.pub⟩ logged).imp fun _ _ e => Prod.ext e.1 e.2)
  obtain ⟨a, ha, e⟩ := (PMF.mem_support_map_iff ..).1 (three ▸ (PMF.mem_support_map_iff ..).2 ⟨(some σ, m'.2), by
    rw [lawWith_via, lawWith_map]
    exact (PMF.mem_support_map_iff ..).2 ⟨m', mem, Prod.ext ((congrArg Prod.fst e').trans (congrArg Prod.fst e)) rfl⟩, rfl⟩)
  refine ⟨(a.1, a.2.2), ?_, ?_⟩
  · rw [secondPart, carrying, lawWith_map, lawWith_serve', PMF.map_comp]
    exact (PMF.mem_support_map_iff ..).2 ⟨a, ha, rfl⟩
  · obtain ⟨e, e'⟩ := Prod.ext_iff.1 e
    simp only [returns, show a.1 = some σ from e, show a.2.2.log.pub = pub from e', Option.elim_some]
    rw [Witness.fixed_map, AllPath.fixed_left, valid]
    exact (PMF.mem_support_map_iff ..).2 ⟨True, (PMF.mem_support_pure_iff ..).2 rfl, rfl⟩

/-! ## A dealer that reads one key -/
abbrev keyed (Γ : Setting) (d : ℕ) : Above Γ := Dealt.protocol (exact Γ) true d
def lift : (y : Move (scheme₇ (exact Γ))) → Prog (Move (keyed Γ d).scheme) Move.Reply y.Reply
  | .oracle z => call (Q := Move (keyed Γ d).scheme) (.oracle (.inl z))
  | .step i run x => call (Q := Move (keyed Γ d).scheme) (.step i run x)
  | .corrupt _ => pure none
  | .ideal .. => pure none
def spare : (y : Move (keyed Γ d).scheme) → y.Reply
  | .oracle (.inl z) => (laws₇ z).support_nonempty.some | .oracle (.inr z) => z.law.support_nonempty.some
  | .step .. => none | .corrupt _ => none | .ideal .. => none
def back (c : Config (keyed Γ d).scheme) : Config (scheme₇ (exact Γ)) := Seeding.sameState (setup := Dealt.dealer (exact Γ) true d) c
/-- A path of the game with an ideal dealer is a path of this game. -/
theorem run_back (G : Answers₇ Γ) (g : (z : Ora₄ Γ.ρ) → z.Ans) (R n Qr) (p : Prog (Move (scheme₇ (exact Γ))) Move.Reply α) (c : Config (keyed Γ d).scheme) {r}
    (h : r ∈ (lawWith (fun x c => fixed G ((rest (P := above (exact Γ)) ∅ R (model₇ (exact Γ) n.Qa n.Qs Qr)).answer x c)) p (back c)).support) :
    ∃ r' ∈ (fixed (both G g) ((p.via lift).serve (rest ∅ R (Dealt.model (exact Γ) true d n Qr)).answer c)).support, (r'.1, back r'.2) = r := by
  rw [serve_via, Run.fixed_serve, ← PMF.mem_support_map_iff (f := fun r' : α × Config (keyed Γ d).scheme => (r'.1, back r'.2))]
  refine (lawWith_abs back (h' := fun x c => fixed G ((rest (P := above (exact Γ)) ∅ R (model₇ (exact Γ) n.Qa n.Qs Qr)).answer x c))
    (fun x c => ?_) p c).symm ▸ h
  rcases x with y | ⟨i, run, x⟩ | i | ⟨a, x⟩
  case step => rw [lift, serve_call]; exact AllPath.step_same G g (setup := Dealt.dealer (exact Γ) true d) _ i run x c
  all_goals exact PMF.pure_map ..
theorem returns_back (G : Answers₇ Γ) (g : (z : Ora₄ Γ.ρ) → z.Ans) (m P σ) (c : Config (keyed Γ d).scheme) :
    fixed G (returns m P σ (back c)) = fixed (both G g) (returns m P σ c) := by
  rcases σ with _ | σ
  · rfl
  · exact (Witness.fixed_map ..).trans ((congrArg _ (AllPath.fixed_left G g _).symm).trans (Witness.fixed_map ..).symm)
end Signing
open Signing

set_option maxRecDepth 8000 in
theorem signsWired : SignsWired := by
  intro ρ row L cut zero Γ _ d R Φ n Qr r kept J last hd centred file fits hB ok cap hl hr M
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  obtain ⟨sized, -, sound⟩ := Centred.listSound ρ row L cut
  obtain ⟨rate, sound⟩ : ∃ x, Γ.Δ.Sound x := sound zero
  obtain ⟨A, even⟩ := Game.Path.exists_even
  obtain ⟨D, hD⟩ := (given (deal Γ.ρ) Γ.Δ.pass).support_nonempty
  have pass := given_passes (fun z => by simpa [z] using sound.rate) hD
  obtain ⟨G, sup, x, hx, go⟩ := two_parts (Γ := Γ) (k := ((0, A), image A D.secret)) (D := D) row sized rfl rfl centred file fits
    (Nat.pos_of_mul_pos_right ok.1) cap hl even (sound.check D pass J.S _ fits.1 fits.2.2.2.2)
  obtain ⟨a, ha, said, empty, go⟩ := go (fun x c => fixed G ((rest (P := above (exact Γ)) ∅ R (model₇ (exact Γ) n.Qa n.Qs Qr)).answer x c))
    ⟨fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  let g := planted (0, A) D 0
  let K := OnWire.Witness.wiredSigning ∅ R M J
  have start := mem_map (f := fun x => ((x.1, fun i => if i ∈ (∅ : Finset (Party Γ.ρ)) then some (x.2.1 i) else none),
    (⟨⟨x.1, (∅ : Finset (Party Γ.ρ)).toList.map .corrupt⟩, x.2.1, x.2.2⟩ : K.σ)))
    (AllPath.fixed_right G g (Dealt.dealer (exact Γ) true (d + 1)) ▸ mem_map (AllPath.planted_setup (d := d) (0, A) pass 0))
  obtain ⟨⟨b, c⟩, before, rfl⟩ := run_back (d := d + 1) G g R n Qr _ ⟨⟨_, (∅ : Finset (Party Γ.ρ)).toList.map .corrupt⟩, fun i => (_, fun _ => none), {}⟩
    (by simp only [Signing.back, Seeding.sameState, sameLog, toList_empty, List.map_nil]; exact ha)
  obtain ⟨i₀, hi⟩ := OnEngine.Witness.leads (C := ∅) (R := R) (B := (zeroNamed J).B) sized ((by decide +kernel : ∀ ρ ∈ rows, 0 < ρ.T) _ row) fits.1
  let v (y : K.Q) : MoulinUnaided.EngineWire.Witness.Player K.face Φ (K.R y) :=
    (·.getD (spare y)) <$> call (MoulinUnaided.EngineWire.Move.base (F := K.face) (Γ := Φ) (.inl y))
  have up {α : Type} (p : Prog (Move (scheme₇ (exact Γ))) Move.Reply α) {u} (h : ∀ y, (lift y).via v = u y) : (p.via lift).via v = p.via u :=
    (via_via ..).trans (congrArg (p.via ·) (funext h))
  refine (OnWire.Witness.wire_pos K Φ (both G g) ?_ (B := (zeroNamed J).B) row sized hr hB fits.1 ok hx J.id start spare
    (fun i => (firstPart kept J (i.1, fun _ => none)).via lift) before trivial ((secondPart J last ((((0, A), image A D.secret), D.estimate ∅), fun _ => none)).via lift) _ (fun s => ?_) fun o he sums => ?_).trans_eq
    (congrArg _ (funext fun x => congrArg (· >>= _) (up _ fun y => by cases y <;> rfl)))
  · rintro (z | z)
    exacts [sup z, AllPath.planted_mem _ (support_given_subset hD) _ z]
  · simp only [show b last = _ from said]
    exact bind_congr fun _ => (up _ fun y => by cases y <;> rfl).symm
  let u k i := coinAt ((MoulinUnaided.Engine.honestPart o).shares i) k
  have new : c.shared.coins = fun _ => none := congrArg Ideal.coins empty
  obtain ⟨a, ha, win⟩ := go i₀ u (store J.id (poolTask (C := ∅) (R := R) J.S (zeroNamed J).B) u c).shared sums (by
    simp only [store, new, hi, OnEngine.Witness.order_task (B := (zeroNamed J).B) sized hB ok]; rfl)
  obtain ⟨a', ha', rfl⟩ := run_back G g R n Qr _ (store J.id (poolTask (C := ∅) (R := R) J.S (zeroNamed J).B) u c) (by
    simp only [store, new, hi] at ha ⊢; exact ha)
  exact ⟨(), _, (PMF.mem_support_pure_iff ..).2 (by rw [← he]; rfl), a', ha', (congrArg (· ∈ _) (by simp)).mp (mem_map (returns_back G g _ _ _ _ ▸ win))⟩

end Glaze.Game.Generated
