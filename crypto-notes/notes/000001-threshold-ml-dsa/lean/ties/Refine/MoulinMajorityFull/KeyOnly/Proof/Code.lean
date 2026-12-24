import Refine.MoulinMajorityFull.KeyOnly.Proof.Steps
import Refine.MoulinMajorityFull.KeyOnly.Proof.Game
/-! # From the transfer to the bound over key-only forgery -/
open MoulinMajority MoulinMajority.OnBytes MoulinMajority.Approvals MoulinMajority.Approvals.Join
noncomputable section
namespace Refine.MoulinMajorityFull.KeyOnly
open Classical Finset Shared.Games Moulin.Proof Common Common.Hop Shared.Gauss.Tidy _root_.Real
open MoulinMajority.KeyOnly (Counts)
set_option exponentiation.threshold 6000
variable {G : Setup} {k : Kit G} {N : ℕ} {all : Bool} {α β γ : Type}

def Gives (p : D G β) (P : β → Prop) : Prop := ∀ s, Leaves (fun r => ∃ u, r.1 = some u ∧ P u) (p s)
theorem gives_bind {p : D G β} {f : β → D G γ} {P} (h : Gives p fun _ => True) (u : ∀ x, Gives (f x) P) : Gives (p >>= f) P := fun s => by
  rw [d_bind]
  exact leaves_then (h s) fun r ⟨x, e, _⟩ => by rw [e]; exact u x _
theorem gives_pure {P : β → Prop} {x : β} (h : P x) : Gives (pure x : D G β) P := fun _ => ⟨x, rfl, h⟩
theorem gives_ora (z) : Gives (ora z : D G _) fun _ => True := fun _ _ => ⟨_, rfl, trivial⟩
theorem gives_hashed (w y) : Gives (hashed w y : D G _) fun _ => True := fun _ _ => ⟨_, rfl, trivial⟩
theorem gives_holding (r : Report) : Gives (holding r : D G _) fun _ => True :=
  gives_bind (f := fun x => pure (255 :: x)) (gives_hashed _ _) fun _ => gives_pure trivial
theorem gives_key (r : Report) : Gives (r.keyHash : D G _) fun _ => True :=
  gives_bind (gives_ora _) fun _ => gives_bind (gives_hashed _ _) fun _ => gives_hashed _ _
theorem gives_cert (f : File) : Gives (certified f : D G _) fun _ => True :=
  gives_bind (gives_holding _) fun _ => gives_bind (gives_ora _) fun _ => gives_bind (gives_bind (gives_bind (gives_bind (gives_ora _)
    fun _ => gives_bind (gives_ora _) fun _ => gives_pure trivial) fun _ => gives_bind (gives_ora _) fun _ => gives_pure trivial)
    fun _ => gives_bind (gives_ora _) fun _ => gives_pure trivial) fun _ => gives_pure trivial
def Light (all : Bool) : Aim → Prop
  | .inl w => Counts all w | .inr (.inl o) => weight o.2.2.h ≤ 55 | .inr (.inr o) => weight o.2.2.2.h ≤ 55
theorem gives_tested {a : Aim} (h : Light all a) : Gives (tested a : D G _) (Counts all ·.2) := by
  rcases a with w | o | o
  · exact gives_pure h
  · exact gives_bind (gives_cert _) fun _ => gives_bind (gives_holding _) fun _ => gives_pure h
  · exact gives_bind (gives_cert _) fun _ => gives_bind (gives_key _) fun _ => gives_bind (gives_key _) fun _ =>
      gives_bind (gives_holding _) fun _ => gives_pure h
theorem counts_trim (o : Named G) : (o.trim all).Counts all := by
  unfold Named.trim; split_ifs with c
  · exact c
  · show weight (fun _ => false : Vec 6 Bool) ≤ 55
    simp [Common.weight]
theorem fin_light {o : Named G} (h : o.Counts all) (s : St G) : ∃ a, finCombined o s = pure a ∧ Light all a := by
  rcases o with (o | c | t)
  · cases o <;> exact ⟨_, rfl, h⟩
  · refine ⟨_, rfl, ?_⟩
    show Light all (.inr (.inl (match reportIn c.1 with | some rep => _ | none => _)))
    split <;> exact h
  · refine ⟨_, rfl, ?_⟩
    show Light all (.inr (.inr (match reportIn t.1, reportIn t.2.1 with | some old, some new => _ | _, _ => _)))
    split <;> exact h
theorem tidy_front (A : Attacker G (Named G)) (i) : Tidy' (fun _ => True) (Counts all) ((·.2.1.2) <$> trimmedFront k N all A i) := by
  rw [trimmedFront, Solvers.front_alone]
  refine tidy_map' (E := fun o => Counts all o.2.1.2) (tidy_run' _ (E := fun o : End G => Light all o.1) (fun _ => True)
    (fun _ => tidy_free' _) (fun _ _ _ => tidy_free' _) (fun a s h => MoulinMajority.KeyOnly.tidy_via ?_ fun _ => tidy_free' _)
    (fun j => tidy_run' _ (E := fun _ => True) (fun _ => True) (fun _ => tidy_free' _) (fun _ _ _ => tidy_free' _) (fun o s _ => ?_)
      (fun _ => tidy_any' _) j) i) fun _ h => h
  · exact leaves_then (gives_tested h s) fun r ⟨u, e, c⟩ => by show Counts all (r.1.getD _).2; rw [e]; exact c
  · obtain ⟨a, e, l⟩ := fin_light (counts_trim (all := all) o) s
    show Tidy' _ _ (_ <$> finCombined (o.trim all) s)
    rw [e]; exact l

theorem run_map (fin : β → St G → Dn G γ) (f : α → β) (A : Attacker G α) :
    (relay k N fin).run (fun i => f <$> A i) = (relay k N fun o => fin (f o)).run A := funext fun pk => by
  refine congrArg (aside _) (congrArg (Prog.bind _) (funext fun y => ?_))
  show Prog.bind (Prog.serve _ (Prog.bind _ fun a => .ret (f a)) _) _ = _
  rw [serve_bind_ret, Law.bind_assoc]; rfl
theorem distOn_map {Q σ : Type} {R : Q → Type} (ans : (x : Q) → σ → PMF (R x × σ)) (f : α → β) (p : Prog Q R α) (s : σ) :
    distOn ans (f <$> p) s = (distOn ans p s).map fun r => (f r.1, r.2) := by
  induction p generalizing s with
  | ret a => exact (PMF.pure_map (fun r : α × σ => (f r.1, r.2)) (a, s)).symm
  | draw q g ih => exact (congrArg _ (funext fun b => ih b s)).trans (PMF.map_bind ..).symm
  | ask x g ih => exact (congrArg _ (funext fun r : R x × σ => ih r.1 r.2)).trans (PMF.map_bind ..).symm
theorem chance_map {P : Program G} {r : Rest} (win : (g : Tables) → β → World P g → Prop) (f : α → β) (A : Attacker G α) :
    chance k N P r win (fun i => f <$> A i) = chance k N P r (fun g o w => win g (f o) w) A := by
  unfold chance play
  refine congrArg upper (funext fun d => ?_)
  simp only [distOn_map, ← PMF.map_bind, PMF.toOuterMeasure_map_apply]
  rfl

theorem gate_le (ok : k.Ok) {M : ℕ} (caps : Caps k (sent M)) {A : Attacker G (Named G)} {v : Gains} {q d h : ℝ} (hv : v.Bounds Move.isOra A)
    (hs : Sends Move.isOra A M) (fine : ∀ s ≤ 2 ^ 161, let w := (v.under id (own M)).under id s; Fine w q d h ∧ Finer w)
    (add : ∀ a b c, ((v.under id a).under id b).under id c = (v.under id a).under id (b + c)) :
    Game.chance ((approvalLayer k (outEnd (G := G))).comp (OnBytes.game k 0)) ((relay k N finEnd).run fun i => Named.trim all <$> A i) ≤
      (2.001 * √(d * q / 2 ^ 254) + 1 / 2 ^ 160 + √(ManyKeys.advantage k ((safe k false).run ((probed k 0).run (trimmedFront k N all A))) +
        h / 2 ^ 254 + 1 / 2 ^ 82 + total G all (trimmedIdeal k N all A))) ^ 2 := by
  have hf : Silent fun o : Named G => finCombined (o.trim all) := fun o s => finCombined_calls _ s
  obtain ⟨ho, hsent⟩ := (relay_costs k N _ hf).2 A M hs
  have hv1 := (tools.passes _ _ _ _ _ _ _ _ (relay k N fun o : Named G => finCombined (o.trim all)) Move.isOra isOra id
    (relay_forwards k N _)).1 ⟨{ pk := fun _ => [] }⟩ A _ (own M) ho hv
  have hv2 := (tools.passes _ _ _ _ _ _ _ _ (noAct (G := G) Aim) isOra Play.isOra id (noAct_profile _)).1 ⟨()⟩ _ _ 0
    (noAct_own _ _ hsent) hv1
  refine (gate_one_le_whole_adversary k N _).trans ?_
  rw [adversary, run_map]
  exact whole_le ok caps hv2 (noAct_sends _ _ hsent) (fine 0 (Nat.zero_le _)).1
    (fun s t l => by rw [add, add]; exact fine _ (by omega)) (tidy_front A)
theorem bound_mono {q d h Z : ℝ} {A : Adversary G Win} {adv : ℕ → ℝ} (l : ∀ κ, MoulinMajority.KeyOnly.advantage G all κ A + 1 / 2 ^ 290 ≤ adv κ) :
    (2.001 * √(d * q / 2 ^ 254) + 1 / 2 ^ 160 + √(Z + h / 2 ^ 254 + 1 / 2 ^ 82 + total G all A)) ^ 2 ≤ keyOnlyBound G q d h Z adv := by
  unfold keyOnlyBound total
  gcongr with κ
  · exact add_nonneg (add_nonneg (MoulinMajority.KeyOnly.nma_nonneg _) (by split_ifs; exacts [MoulinMajority.KeyOnly.recover_nonneg _, le_rfl])) (by positivity)
  · exact l κ
theorem advantage_le (A : Attacker G (Named G)) (κ pre) {f : Ladder.KeyOnly .rom → ℝ} (hf : ∀ F, World.rom.nma65 true F ≤ f F + 1 / 2 ^ 199) :
    MoulinMajority.KeyOnly.advantage G all κ (trimmedIdeal k N all A) + 1 / 2 ^ 290 ≤ ((forgers k N all A κ pre).map f).sum + 1 / 2 ^ 170 := by
  have a := (Forms.nma_eq _).trans_le (hf (MoulinMajority.KeyOnly.forger G.caps (MoulinMajority.KeyOnly.inner G all κ (trimmedIdeal k N all A))))
  have num : (1 : ℝ) / 2 ^ 199 + 1 / 2 ^ 199 + 1 / 2 ^ 171 + 1 / 2 ^ 290 ≤ 1 / 2 ^ 170 := by norm_num
  have p : (0 : ℝ) ≤ 1 / 2 ^ 199 + 1 / 2 ^ 171 := by positivity
  unfold MoulinMajority.KeyOnly.advantage forgers
  cases all
  · show _ + 0 + _ ≤ f _ + 0 + _
    linarith
  · have b := Forms.recover_le (MoulinMajority.KeyOnly.finder G.caps (MoulinMajority.KeyOnly.inner G true κ (trimmedIdeal k N true A))) pre
    have c := hf (signer G κ (trimmedIdeal k N true A) pre)
    replace b := b.trans (add_le_add c le_rfl)
    show _ + MoulinMajority.KeyOnly.recover _ + _ ≤ f _ + (f _ + 0) + _
    linarith
theorem under_of {A : Attacker G (Named G)} {q d h : ℕ} {c stop : ℝ} (t : c ≤ (2.001 * √(d * q / 2 ^ 254) + 1 / 2 ^ 160 +
      √(ManyKeys.advantage k ((safe k false).run ((probed k 0).run (trimmedFront k N all A))) +
        h / 2 ^ 254 + 1 / 2 ^ 82 + total G all (trimmedIdeal k N all A))) ^ 2 + stop) : UnderKeyOnly k N all A c q d h stop := fun pre =>
  ⟨t.trans (add_le_add (bound_mono fun κ => advantage_le A κ pre fun _ => le_add_of_nonneg_right (by positivity)) le_rfl),
    fun L pre' S l₁ l₂ => t.trans (add_le_add (bound_mono fun κ => advantage_le A κ pre fun F =>
      ((LowBits.Main.keyOnly .rom true Stock.key L _).trans_le ((LowBits.Main.forStockKeys L l₁ l₂).1 pre' S (2 ^ 38) _).1).trans
        (add_le_add le_rfl LowBits.Main.total)) le_rfl)⟩
theorem under_of_counts (ok : k.Ok) {M : ℕ} (caps : Caps k (sent M)) {A : Attacker G α} {f : α → Named G} (hf : ∀ o, (f o).Counts all)
    {v : Gains} {q d h : ℕ} (hv : v.Bounds Move.isOra A) (hs : Sends Move.isOra A M)
    (fine : ∀ s ≤ 2 ^ 161, let w := (v.under id (own M)).under id s; Fine w q d h ∧ Finer w)
    (add : ∀ a b c, ((v.under id a).under id b).under id c = (v.under id a).under id (b + c)) {c stop : ℝ}
    (t : c ≤ Game.chance ((approvalLayer k (outEnd (G := G))).comp (OnBytes.game k 0)) ((relay k N finEnd).run fun i => f <$> A i) + stop) :
    UnderKeyOnly k N all (fun i => f <$> A i) c q d h stop := by
  have e := gate_le (N := N) (all := all) ok caps (bounds_map' f hv hs) (fun i => Law.calls_map.2 (hs i)) fine add
  simp only [Functor.map_map, Named.trim, if_pos (hf _)] at e
  exact under_of (t.trans (add_le_add e le_rfl))
def Transfer (win : Verdict) (N : ℕ) (P : (G : Setup) → Program G) : Prop :=
  ∀ (G : Setup) (k : Kit G), k.Ok → k.Takes → ∀ r (A : Attacker G (Named G)) (v : Gains) M, Reach k M →
    v.Bounds Move.isOra A → Sends Move.isOra A M → chance k N (P G) r (fun g o w => win k g o w) A ≤
      Game.chance ((approvalLayer k (outEnd (G := G))).comp (OnBytes.game k 0)) ((relay k N (finEnd (G := G))).run A) + (stops v M + clashes k)
variable {win : Verdict} {P : (G : Setup) → Program G} (hT : Transfer win N P) {M : ℕ} (ok : k.Ok) (tk : k.Takes) (caps : Caps k (sent M))
  (reach : Reach k M) (r : Rest)
include hT ok tk caps reach
theorem trimmed_le {A : Attacker G (Named G)} {v : Gains} {q d h : ℝ} (hv : v.Bounds Move.isOra A) (hs : Sends Move.isOra A M)
    (fine : ∀ s ≤ 2 ^ 161, let w := (v.under id (own M)).under id s; Fine w q d h ∧ Finer w)
    (add : ∀ a b c, ((v.under id a).under id b).under id c = (v.under id a).under id (b + c)) (all) :
    chance k N (P G) r (fun g o w => win k g (o.trim all) w) A ≤ (2.001 * √(d * q / 2 ^ 254) + 1 / 2 ^ 160 +
      √(ManyKeys.advantage k ((safe k false).run ((probed k 0).run (trimmedFront k N all A))) +
        h / 2 ^ 254 + 1 / 2 ^ 82 + total G all (trimmedIdeal k N all A))) ^ 2 + (stops v M + clashes k) := by
  rw [← chance_map (fun g o w => win k g o w)]
  exact (hT G k ok tk r _ v M reach (bounds_map' _ hv hs) fun i => Law.calls_map.2 (hs i)).trans
    (add_le_add (gate_le ok caps hv hs fine add) le_rfl)
theorem quantum_le {A : Quantum.Attacker (Party G → Bytes) (Move G) Move.Reply (Named G)} {q d h : ℕ} (hA : A.Caps Move.isOra 1 q d h)
    (hq : q ≤ 2 ^ 180) (hd : d ≤ 2 ^ 32) (hh : h + own M ≤ 2 ^ 180) (hs : Sends Move.isOra A.shadow M) (all) :
    chance k N (P G) r (fun g o w => win k g (o.trim all) w) A.shadow ≤ (2.001 * √(d * q / 2 ^ 254) + 1 / 2 ^ 160 +
      √(ManyKeys.advantage k ((safe k false).run ((probed k 0).run (trimmedFront k N all A.shadow))) +
        (h + own M : ℕ) / 2 ^ 254 + 1 / 2 ^ 82 + total G all (trimmedIdeal k N all A.shadow))) ^ 2 + (stops (Mix.mixed q d h) M + clashes k) :=
  trimmed_le hT ok tk caps reach r (Mix.claim _ _ _ _ _ A q d h hA) hs (fun s l => by
    rw [mixed_under, mixed_under]; exact ⟨fine_mixed hq hd hh l, finer_mixed hq hd (by omega)⟩) (fun a b c => by simp only [mixed_under, add_assoc]) all
omit ok tk caps reach
theorem of_transfer : KeyOnlyOnCode win N P := fun _ _ _ ok tk caps reach r A h hA hh hs all => under_of
  (trimmed_le hT ok tk caps reach r ((tools.meets _ _ _ _ _).1 A h hA) hs (fun s l => by
    rw [counted_under, counted_under]; exact ⟨fine_counted hh l, finer_counted (by omega)⟩) (fun a b c => by simp only [counted_under, add_assoc]) all)
section
omit hT
open Quantum Quantum.Lifting MoulinMajority.UniformRelay MoulinMajority.UniformRelay.Approved
variable {r : α → Named G} {A : Quantum.Attacker (Party G → Bytes) (Move G) Move.Reply α} {c stop : ℝ} {q d h : ℕ}
theorem front_map (B : Attacker G α) : trimmedFront k N all (fun i => r <$> B i) = front k 0 (adversaryBy k N (fun o => finCombined ((r o).trim all)) B) := by
  rw [trimmedFront, adversaryBy, run_map]; rfl
theorem under_circuits (ok : k.Ok) (hA : A.Caps Move.isOra 1 q d h) (hs : Sends Move.isOra A.shadow M) {Q' T T' : Type} {R' : Q' → Type}
    {o' : Q' → Bool} {x y : ℕ → Layer (Party G → Bytes) (Move.Reply (G := G)) α Shows R' (Bytes × Sig)} {adv} {f : Ladder.KeyOnly .rom → ℝ}
    {pre} {data : ∀ κ, (x κ).σ → T} {data' : ∀ κ, (y κ).σ → T'} {fits fits'}
    (gx : ∀ κ, Algorithms.GrowsWithin (x κ) Move.isOra o' (data κ) fits ownIdeal)
    (gy : ∀ κ, Algorithms.GrowsWithin (y κ) Move.isOra o' (data' κ) fits' ownIdeal)
    (same : ∀ B B', (∀ i, SameOnTables o' (B i) (B' i)) → adv B = adv B') {B} (eB : B = fun i => r <$> A.shadow i)
    (ex : ∀ κ, f (MoulinMajority.KeyOnly.forger G.caps (MoulinMajority.KeyOnly.inner G all κ (trimmedIdeal k N all B))) = adv ((x κ).run A.shadow))
    (ey : ∀ κ, all = true → f (signer G κ (trimmedIdeal k N all B) pre) = adv ((y κ).run A.shadow))
    (t : c ≤ keyOnlyBound G q d (h + own M : ℕ) (ManyKeys.advantage k ((safe k false).run ((probed k 0).run (trimmedFront k N all B))))
      (fun κ => ((forgers k N all B κ pre).map f).sum + 1 / 2 ^ 170) + stop) :
    UnderCircuits k N all (fun o => finCombined ((r o).trim all)) A c q d h M stop x y o' adv := by
  have : Nonempty (Bytes × Sig) := ⟨([], noSig)⟩
  obtain ⟨-, -, kem, -⟩ := Solvers.solvers_named.2 G k N _ (fun o => finCombined ((r o).trim all)) ok fun o s => finCombined_calls _ s
  have c₀ := Solvers.circuit_of kem.2.1 hA hs
  have c₁ (κ) := Solvers.circuit_of (gx κ) hA hs
  have c₂ (κ) := Solvers.circuit_of (gy κ) hA hs
  refine ⟨⟨c₀.1, fun κ => ⟨(c₁ κ).1, (c₂ κ).1⟩⟩, fun D D₁ D₂ => ⟨c₀.2 D, fun κ => ⟨(c₁ κ).2 _, (c₂ κ).2 _⟩, t.trans_eq ?_⟩⟩
  have u (own) := Algorithms.same_advantage.2.2.2.2 _ _ _ _ (ManyKeys.game k.K (ManyKeys.Hosts k) k.m own) _ _ (c₀.2 D).2
  rw [ManyKeys.advantage, (congrArg _ eB).trans (front_map _), kem.1, ManyKeys.cca, u, u]
  refine congrArg (fun a => keyOnlyBound _ _ _ _ _ a + stop) (funext fun κ => congrArg (· + _) ?_)
  rw [← same _ _ ((c₁ κ).2 _).2, ← same _ _ ((c₂ κ).2 _).2, ← ex]
  cases all
  · rfl
  · rw [← ey κ rfl]; exact congrArg (_ + ·) (add_zero _)
theorem circuits_of (ok : k.Ok) (hA : A.Caps Move.isOra 1 q d h) (hs : Sends Move.isOra A.shadow M) {B} (eB : B = fun i => r <$> A.shadow i)
    (t : UnderKeyOnly k N all B c q d (h + own M) stop) : AtCircuits k N all r A c q d h M stop := by
  intro pre fin forger signer
  have hf : Silent fin := fun o s => finCombined_calls _ s
  obtain ⟨-, ideal, -⟩ := Solvers.solvers_named.2 G k N _ fin ok hf
  obtain ⟨t, t'⟩ := t pre
  have sv (κ) := ((LightSimulator.claims G ok.1).2.2 κ).1 all
  have p₁ (κ) := Solvers.paced (N := N) ok hf (sv κ).1.2
  have p₂ (κ) := paced_signing (Solvers.paced (N := N) ok hf (sv κ).2.2) pre
  have u₁ (κ) : Hop.Flat (forger κ).ν ∧ ∀ z, (forger κ).V z ∈ kinds := let ⟨_, g⟩ := (ideal κ all).2.2.1.2.1; g.2.2.2.1
  have u₂ (κ) : Hop.Flat (signer κ).ν ∧ ∀ z, (signer κ).V z ∈ kinds := let ⟨_, g⟩ := (ideal κ all).2.2.2.2.1; kinds_comp g.2.2.2.1 none_kind
  have e₀ : trimmedIdeal k N all B = MoulinMajority.reduced (k := k) fun j => (·.2.1.2) <$> front k 0 (adversaryBy k N fin A.shadow) j := by
    rw [trimmedIdeal, eB, front_map]
  have e₁ (κ i) : Same (MoulinMajority.KeyOnly.forger G.caps (MoulinMajority.KeyOnly.inner G all κ (trimmedIdeal k N all B)) i) ((forger κ).run A.shadow i) :=
    e₀ ▸ (ideal κ all).2.2.1.1 A.shadow i
  have e₂ (κ i) (a : all = true) : Same (MoulinMajority.signer G κ (trimmedIdeal k N all B) pre i) ((signer κ).run A.shadow i) := by
    subst a
    rw [tools.composes, MoulinMajority.signer, ← signing_run, e₀]
    exact same_run _ ((ideal κ true).2.2.2.1 A.shadow) i
  have out : Hop.Small (fun _ : Bytes => true) fun _ => Common.Out := Hop.small_const _
  have adv := advantages.2.2.2 .rom (fun _ => true) (advantages.1 _)
  refine ⟨under_circuits ok hA hs (fun κ => (ideal κ all).2.2.1.2.1)
    (fun κ => Algorithms.of_counted (Solvers.small G) out (u₂ κ) ((p₂ κ).counted (w' := 2 ^ 48) (by norm_num) fun _ _ u => u))
    (adv.2.2.2.1 _ _ _) eB (fun κ => adv.2.2.2.1 _ _ _ _ _ fun i σ g s _ => e₁ κ i σ g s)
    (fun κ a => adv.2.2.2.1 _ _ _ _ _ fun i σ g s _ => e₂ κ i a σ g s) t, fun L pre' S l₁ l₂ => ?_⟩
  have two : Hop.Small Sum.isLeft (Two (fun _ : Bytes => Common.Out) fun _ : Bytes => Option Sig) :=
    out.imp fun _ u => fun | .inl x, _ => u x rfl
  have euf (B B') (e : ∀ i, SameOnTables Sum.isLeft (B i) (B' i)) : World.rom.euf65 false L B = World.rom.euf65 false L B' :=
    (adv.2.2.2.2.1 _ B B' fun i σ g s u => e i σ g s fun x s hx => u x s (by cases x; exacts [rfl, nomatch hx])).1
  refine ⟨probing_sends pre' S, under_circuits ok hA hs
    (f := fun F => World.rom.euf65 false L (LowBits.reduce .rom pre' S (2 ^ 38) (LowBits.silent .rom F)))
    (fun κ => Algorithms.of_counted (Solvers.small G) two (kinds_comp (u₁ κ) none_kind)
      ((paced_probing (p₁ κ) pre' S).counted (w' := 2 ^ 48) (by norm_num) fun _ _ u => u))
    (fun κ => Algorithms.of_counted (Solvers.small G) two (kinds_comp (u₂ κ) none_kind)
      ((paced_probing (p₂ κ) pre' S).counted (w' := 2 ^ 48) (by norm_num) fun _ _ u => u)) euf eB (fun κ => ?_) (fun κ a => ?_)
    (t' L pre' S l₁ l₂)⟩
  all_goals rw [tools.composes]; refine (congrArg _ (probing_run ..).symm).trans (euf _ _ fun i σ g s _ => ?_)
  exacts [same_run _ (e₁ κ) i σ g s, same_run _ (e₂ κ · a) i σ g s]
theorem lifted_of (ok : k.Ok) {A : Attacker G α} (hA : ∀ i, Law.Calls Move.isOra (A i) h) (hs : Sends Move.isOra A M) {B}
    (eB : B = fun i => r <$> A i) (t : UnderKeyOnly k N all B c 0 0 (h + own M) stop) : AtCircuits k N all r (lifted A) c 0 0 h M stop :=
  let ⟨e, u⟩ := Solvers.lifted_caps G _ A h hA
  circuits_of ok u (e.symm ▸ hs) (e.symm ▸ eB) t
end
theorem at_circuits : KeyOnlyAtCircuits win N P := fun G k M ok tk caps reach r all =>
  ⟨fun _ _ _ _ hA hq hd hh hs => circuits_of ok hA hs (funext fun _ => (LawfulFunctor.id_map _).symm)
    (under_of (quantum_le hT ok tk caps reach r hA hq hd hh hs all)), fun A h hA hh hs =>
    lifted_of ok hA hs (funext fun _ => (LawfulFunctor.id_map _).symm) (of_transfer hT G k M ok tk caps reach r A h hA hh hs all)⟩
end Refine.MoulinMajorityFull.KeyOnly
