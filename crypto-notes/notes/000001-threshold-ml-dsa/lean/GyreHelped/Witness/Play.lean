import Gyre.Online.Witness.Play
import GyreHelped.Statement.Layer
import GyreHelped.Witness.Attempt
import GyreHelped.Witness.Opens
/-! # The games can be won, and the signing layer can be played

Under every hash, ExpandA and key, the stock verifier accepts some signature on the empty message. A forger with no bound
on its work finds one and wins, for sure and with no ask of the parties, the signing layer's game (`winnable`), the online
game with false replies (`onlineWinnable`) and the wrapped game of helped Gyre (`wrappedWinnable`). So the bounds on
these games are no statements about an event that cannot occur.

The signing layer can also be played to its end (`layer_plays`). With one holder, threshold one and any lock field, an honest
coordinator hands off a nonce, relays each sum, opens the lock and removes `G` from the packed mask, and the run ends with
a positive chance in a signature on its message that the stock verifier accepts: the same one whatever seed the holder
draws and whatever value `G` takes there, so the lock is read and `G` removed. The path takes the passing draw of
`GyreHelped.Witness.Attempt`, and the lock opens by `Layer.lockSum`. -/
noncomputable section
namespace GyreHelped.Witness
open Classical Function Common
open Finset hiding image
open LowerBounds.Exact (fixedHash)
open Gyre.Online (law_bind law_draw law_pure)
open GyreHelped.Layer (LockField Forger State game)

/-- Under every hash, matrix and short key, the stock verifier accepts some signature on the empty message. -/
theorem exists_accepted (H : Bytes → Out) (a : Rho × Mat) {s : Pair} (hs : Gyre.Online.Short s) :
    ∃ σ, accepts (fixedHash H) 55 (.of a (image a.2 s)) [] σ = pure True := by
  obtain ⟨x, σ, h⟩ := Gyre.Online.zero_accepted H a.2 hs 0 (Gyre.Online.muOf H (.of a (image a.2 s)) [])
  exact ⟨σ, Gyre.Online.passOut_valid hs (Gyre.Online.forward hs Gyre.Online.inRange_zero h).1⟩

/-- The forger that names no corrupt holder, asks nothing of the parties, and searches for a signature on the empty
message. -/
def search (H : Bytes → Out) (expandA : Rho → Mat) (L : LockField) (N : ℕ) : Forger H expandA L N where
  σ := (Rho × Mat) × Vec 6 Fq
  first pk := pure ((∅, fun _ => 0), pk)
  rest pk _ := pure ([], epsilon fun σ => accepts (fixedHash H) 55 (.of pk.1 pk.2) [] σ = pure True)

/-- **The game can be won.** For every hash, ExpandA, lock field, count of holders and threshold `T ≥ 1`, the searching
forger makes no hand-off and no call of `G`, and wins with chance 1. -/
theorem winnable (H : Bytes → Out) (expandA : Rho → Mat) (L : LockField) (N T : ℕ) (hT : 1 ≤ T) :
    (search H expandA L N).Bounds 0 0 ∧ (World.plain H expandA).Pr (game H expandA T (search H expandA L N)) = 1 := by
  refine ⟨fun _ _ => ⟨trivial, trivial⟩, ?_⟩
  change (LowerBounds.Exact.law (game H expandA T (search H expandA L N)) True).toReal = 1
  have e : LowerBounds.Exact.law (game H expandA T (search H expandA L N)) = .pure True := by
    refine (law_bind _ _).trans ((congrArg _ (funext fun a => ?_)).trans (PMF.bind_const _ _))
    refine (law_draw Stock.key _).trans ?_
    refine (bind_congr_support _ fun s hs => ?_).trans (PMF.bind_const _ _)
    have found := epsilon_spec (exists_accepted H a (Stock.key_short hs))
    change LowerBounds.Exact.law (if T ≤ (∅ : Finset (Fin N)).card then pure False else _) = _
    have hn : ¬ T ≤ (∅ : Finset (Fin N)).card := by rw [Finset.card_empty]; omega
    refine (congrArg LowerBounds.Exact.law (if_neg hn)).trans ?_
    refine (law_draw _ _).trans ((congrArg _ (funext fun K₀ => ?_)).trans (PMF.bind_const _ _))
    refine (law_draw _ _).trans ((congrArg _ (funext fun c1 => ?_)).trans (PMF.bind_const _ _))
    refine (law_draw _ _).trans ((congrArg _ (funext fun cσ => ?_)).trans (PMF.bind_const _ _))
    refine (congrArg LowerBounds.Exact.law (?_ : _ = pure True)).trans (law_pure _)
    change (accepts (fixedHash H) 55 _ [] _ >>= fun v => pure (v ∧ ¬ (State.empty : State L N).Signed ∅ [])) = _
    rw [found, pure_bind]
    simp [State.Signed, State.empty]
  rw [e, PMF.pure_apply_self, ENNReal.toReal_one]

/-- The forger of the online game with false replies that asks nothing and searches for a signature on the empty message. -/
def searchOnline (H : Bytes → Out) (expandA : Rho → Mat) : Online.Forger H expandA := fun pk =>
  pure ([], epsilon fun σ => accepts (fixedHash H) 55 (.of pk.1 pk.2) [] σ = pure True)

/-- **The online game with false replies can be won.** The searching forger starts no attempt and wins with chance 1. -/
theorem onlineWinnable (H : Bytes → Out) (expandA : Rho → Mat) :
    Online.Starts H expandA (searchOnline H expandA) 0 ∧
      (World.plain H expandA).Pr (Online.game H expandA (searchOnline H expandA)) = 1 := by
  refine ⟨fun _ => trivial, ?_⟩
  change (LowerBounds.Exact.law (Online.game H expandA (searchOnline H expandA)) True).toReal = 1
  have e : LowerBounds.Exact.law (Online.game H expandA (searchOnline H expandA)) = .pure True := by
    refine (law_bind _ _).trans ((congrArg _ (funext fun a => ?_)).trans (PMF.bind_const _ _))
    refine (law_draw Stock.key _).trans ?_
    refine (bind_congr_support _ fun s hs => ?_).trans (PMF.bind_const _ _)
    have found := epsilon_spec (exists_accepted H a (Stock.key_short hs))
    refine (congrArg LowerBounds.Exact.law (?_ : _ = pure True)).trans (law_pure _)
    change (accepts (fixedHash H) 55 _ [] _ >>= fun v => pure (v ∧ [] ∉ (Online.State.empty).log)) = _
    rw [found, pure_bind]
    simp [Online.State.empty]
  rw [e, PMF.pure_apply_self, ENNReal.toReal_one]

/-- The forger of the wrapped game of helped Gyre that asks nothing and searches for a signature on the empty
message. -/
def searchWrapped (H : Bytes → Out) (expandA : Rho → Mat) : prep.Forger H expandA := fun pk =>
  pure ([], epsilon fun σ => accepts (fixedHash H) 55 (.of pk.1 pk.2) [] σ = pure True)

/-- **The wrapped game of helped Gyre can be won.** The searching forger starts no attempt and wins with chance 1. -/
theorem wrappedWinnable (H : Bytes → Out) (expandA : Rho → Mat) :
    prep.Starts H expandA (searchWrapped H expandA) 0 ∧
      (World.plain H expandA).Pr (prep.game H expandA (searchWrapped H expandA)) = 1 := by
  refine ⟨fun _ => trivial, ?_⟩
  change (LowerBounds.Exact.law (prep.game H expandA (searchWrapped H expandA)) True).toReal = 1
  have e : LowerBounds.Exact.law (prep.game H expandA (searchWrapped H expandA)) = .pure True := by
    refine (law_bind _ _).trans ((congrArg _ (funext fun a => ?_)).trans (PMF.bind_const _ _))
    refine (law_draw Stock.key _).trans ?_
    refine (bind_congr_support _ fun s hs => ?_).trans (PMF.bind_const _ _)
    have found := epsilon_spec (exists_accepted H a (Stock.key_short hs))
    refine (congrArg LowerBounds.Exact.law (?_ : _ = pure True)).trans (law_pure _)
    change (accepts (fixedHash H) 55 _ [] _ >>= fun v =>
      pure (v ∧ [] ∉ (Wrapped.Prep.State.empty (P := prep)).log.map Prod.fst ∧
        (Wrapped.Prep.State.empty (P := prep)).stopped = false)) = _
    rw [found, pure_bind]
    simp [Wrapped.Prep.State.empty]
  rw [e, PMF.pure_apply_self, ENNReal.toReal_one]

/-! ## An honest run of the signing layer -/

section Plays
open GyreHelped.Layer
open Gyre.Online (View Shown signature kappa cOf ctOf muOf nonceOf lowOf Short Bounds bounds scale_modq_apply wide
  nonceOf_wide mem_boxInt passOut_valid)

/-- Some path of draws inside their supports ends in P. -/
def Can {α : Type} (P : α → Prop) : Prog Empty (fun _ => Unit) α → Prop
  | .ret a => P a
  | .draw p k => ∃ b ∈ p.support, Can P (k b)
  | .ask x _ => x.elim
/-- A path of a bound program: a path of the first part that ends where a path of the rest begins. -/
theorem can_bind {α β : Type} {P : β → Prop} (p : Prog Empty (fun _ => Unit) α) (f : α → Prog Empty (fun _ => Unit) β)
    (h : Can (fun a => Can P (f a)) p) : Can P (p.bind f) := by
  induction p with
  | ret a => exact h
  | draw p k ih => obtain ⟨b, hb, h⟩ := h; exact ⟨b, hb, ih b h⟩
  | ask x k ih => exact x.elim
/-- A path of draws inside their supports gives an outcome with a positive chance. -/
theorem can_support {α : Type} {P : α → Prop} (p : Prog Empty (fun _ => Unit) α) (h : Can P p) :
    ∃ a ∈ (LowerBounds.Exact.law p).support, P a := by
  induction p with
  | ret a => exact ⟨a, by rw [show (Prog.ret a : Prog Empty (fun _ => Unit) α) = pure a from rfl, Gyre.Online.law_pure]; simp, h⟩
  | draw p k ih =>
    obtain ⟨b, hb, h⟩ := h
    obtain ⟨a, ha, h⟩ := ih b h
    refine ⟨a, ?_, h⟩
    rw [Gyre.Online.law_draw, PMF.mem_support_bind_iff]
    exact ⟨b, hb, ha⟩
  | ask x k ih => exact x.elim

/-- With one party, the fill that sums to `x` gives that party `x`. -/
theorem mem_fill {Γ : Type} [AddCommGroup Γ] [Fintype Γ] [Nonempty Γ] (x : Γ) :
    (fun _ => x) ∈ (fill (N := 1) (univ \ ∅) x).support := by
  refine (PMF.mem_support_map_iff _ _ _).2 ⟨0, PMF.mem_support_uniformOfFintype _, funext fun j => ?_⟩
  obtain rfl : j = 0 := Subsingleton.elim _ _
  simp [Finset.univ_unique]

/-- A coordinator for one holder, as a program that asks the signing layer's parties. -/
abbrev CoordRun (L : LockField) := Prog (Empty ⊕ Ask L 1) (Two (fun _ : Empty => Unit) Ask.Reply)
/-- An honest coordinator for one holder: it hands off a nonce with its own share set to zero (there is no corrupt holder),
relays each sum as it is, reads the seed from the lock and removes `G` from the packed mask, and forms the signature. -/
def honestCoord (L : LockField) (H : Bytes → Out) (a : Rho × Mat) (t d : Vec 6 Fq) (msg : Bytes) : CoordRun L (Option Sig) :=
  let mu := muOf H (.of a t) msg
  .ask (.inr (.handoff d univ 0 0)) fun _ =>
  .ask (.inr (.round1 0 0 msg)) fun r1 => r1.elim (.ret none) fun e =>
  let w1 := highOfPacked d e
  let c := cOf H mu w1
  .ask (.inr (.round2 0 0 e)) fun r2 => r2.elim (.ret none) fun p =>
  let psi' := p.2 - 16 • scale c t
  .ask (.inr (.round3 0 0 p.1 psi')) fun r3 => r3.elim (.ret none) fun th =>
  .ask (.inr (.oracle (0, msg, e, p.1, psi') 0 (th.2 0))) fun G =>
  .ret (some (signatureOf a.2 t (ctOf H mu w1) c (w1, p.1, psi') (th.1 - G)))

/-- A path that ends in `P` ends in any weaker `P'`. -/
theorem can_mono {α : Type} {P P' : α → Prop} (h : ∀ a, P a → P' a) (p : Prog Empty (fun _ => Unit) α) (hp : Can P p) : Can P' p := by
  induction p with
  | ret a => exact h a hp
  | draw p k ih => obtain ⟨b, hb, hp⟩ := hp; exact ⟨b, hb, ih b hp⟩
  | ask x k ih => exact x.elim
/-- A path of a served ask: a path of the host's answer, then a path of the rest from there. -/
theorem can_ask {Q α σ : Type} {R : Q → Type} {P : α × σ → Prop} (h : (x : Q) → σ → Prog Empty (fun _ => Unit) (R x × σ)) (x : Q)
    (k : R x → Prog Q R α) (s : σ) (o : R x) (s' : σ) (h1 : Can (· = (o, s')) (h x s)) (h2 : Can P ((k o).serve h s')) :
    Can P ((Prog.ask x k).serve h s) :=
  can_bind _ _ (can_mono (fun r hr => by subst hr; exact h2) _ h1)

/-- The table with the one entry `k ↦ v`. -/
def upd {K V : Type} (k : K) (v : V) : K → Option V :=
  @update K (fun _ => Option V) (fun a b => propDecidable (a = b)) (fun _ => none) k (some v)
theorem upd_self {K V : Type} (k : K) (v : V) : upd k v k = some v := by simp [upd]
section
variable (L : LockField) (H : Bytes → Out) (A : Mat) (s : Pair) (pk : PK) (K : Fin 1 → Fin L.ℓ → L.F) (key : Fin 1 → KeyShare L 1)
/-- The signing layer's parties for one holder, with no corrupt holder. -/
abbrev honestHost := parties (Q₀ := Empty) (R₀ := fun _ => Unit) (Q := Empty) (R := fun _ => Unit) (fun y => call y) H L 1 A s pk ∅ K key
/-- The hand-off can take any draw of `ξ`, `u` and the masks, and gives the holder the whole total. -/
theorem handoff_step (d : Vec 6 Fq) (xi : Vec 5 Fq) (u : Vec 6 (ZMod 16)) (e : Pair) (he : e ∈ maskKey.support) :
    let x := scaled A xi (image A e) u
    let E := packE (digits d (rounded d x u))
    Can (· = (true, ⟨[⟨d, univ, fun _ => (xi, x, E, packMask (modq e.1), fun i => dot L (K i) (L.pack (E, xi, x))),
      fun _ => none, fun _ => none, fun _ => none⟩], fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩))
      (honestHost L H A s pk K key (.inr (.handoff d univ 0 0)) State.empty) := by
  intro x E
  simp only [honestHost, parties, card_univ, Fintype.card_fin, ne_eq, not_true_eq_false, if_false]
  refine ⟨xi, PMF.mem_support_uniformOfFintype _, u, PMF.mem_support_uniformOfFintype _, e, he, _, mem_fill _, ?_⟩
  change (_, _) = (_, _)
  simp [State.empty, x, E]
/-- Round 1 sends the holder's packed digits. -/
theorem round1_step (d sh p2 p3 tb msg) :
    Can (· = (some (sh.2.2.1), ⟨[⟨d, univ, fun _ => sh, update (fun _ => none) 0 (some msg), fun _ => none, fun _ => none⟩],
      upd (0, msg) (fun _ => 0), p2, p3, tb⟩))
      (honestHost L H A s pk K key (.inr (.round1 0 0 msg))
        ⟨[⟨d, univ, fun _ => sh, fun _ => none, fun _ => none, fun _ => none⟩], fun _ => none, p2, p3, tb⟩) := by
  simp only [honestHost, parties, List.getElem?_cons_zero, mem_univ, notMem_empty, not_false_eq_true, and_self, if_true, padAt]
  refine ⟨_, mem_fill _, ?_⟩
  change (_, _) = (_, _)
  simp only [List.set_cons_zero]
  exact Prod.ext (congrArg some (add_zero _)) rfl
/-- Round 2 sends the holder's shares of `ψ` and `ψ' + 16 c t`, weighted by its Lagrange weight. -/
theorem round2_step (d sh p1 p3 tb msg e) :
    let c := cOf H (muOf H pk msg) (highOfPacked d e)
    let w := Layer.weight univ (0 : Fin 1) • (key 0).1
    Can (· = (some (sh.1 + 8 • scale c w, sh.2.1 + 16 • A.app (scale c w)),
      ⟨[⟨d, univ, fun _ => sh, update (fun _ => none) 0 (some msg), update (fun _ => none) 0 (some e), fun _ => none⟩],
      p1, upd (0, msg, e) (fun _ => 0), p3, tb⟩))
      (honestHost L H A s pk K key (.inr (.round2 0 0 e))
        ⟨[⟨d, univ, fun _ => sh, update (fun _ => none) 0 (some msg), fun _ => none, fun _ => none⟩], p1, fun _ => none, p3, tb⟩) := by
  intro c w
  simp only [honestHost, parties, List.getElem?_cons_zero, update_self, if_true, padAt]
  refine ⟨_, mem_fill _, ?_⟩
  change (_, _) = (_, _)
  simp only [add_zero, List.set_cons_zero]
  rfl
/-- Round 3, on replies that pass the test, can draw any seed and value of `G`, and sends the masked packed mask and the lock. -/
theorem round3_step (d sh p1 p2 msg e psi psi' g G)
    (ok : Passes d (image A s) (cOf H (muOf H pk msg) (highOfPacked d e)) (highOfPacked d e, psi, psi')) :
    let c := cOf H (muOf H pk msg) (highOfPacked d e)
    Can (· = (some (sh.2.2.2.1 + G, lockOf L univ 0 sh (key 0) (K 0) g c (image A s) (L.pack (e, psi, psi'))),
      ⟨[⟨d, univ, fun _ => sh, update (fun _ => none) 0 (some msg), update (fun _ => none) 0 (some e),
        update (fun _ => none) 0 (some (psi, psi'))⟩],
      p1, p2, upd (0, msg, e, psi, psi') (fun _ => 0),
      upd ((0, msg, e, psi, psi'), 0, g) G⟩))
      (honestHost L H A s pk K key (.inr (.round3 0 0 psi psi'))
        ⟨[⟨d, univ, fun _ => sh, update (fun _ => none) 0 (some msg), update (fun _ => none) 0 (some e), fun _ => none⟩],
          p1, p2, fun _ => none, fun _ => none⟩) := by
  intro c
  simp only [honestHost, parties, List.getElem?_cons_zero, update_self, if_true, padAt, oracleAt]
  change Can _ (if Passes d (image A s) c (highOfPacked d e, psi, psi') then _ else _)
  rw [if_pos ok]
  refine ⟨g, PMF.mem_support_uniformOfFintype _, G, PMF.mem_support_uniformOfFintype _, _, mem_fill _, ?_⟩
  change (_, _) = (_, _)
  simp only [add_zero, List.set_cons_zero]
  rfl
/-- A call of `G` at a point already in the table gives the value there. -/
theorem oracle_step (ns p1 p2 p3 d3 g G g') (hg : g' = g) :
    Can (· = (G, ⟨ns, p1, p2, p3, upd (d3, 0, g) G⟩))
      (honestHost L H A s pk K key (.inr (.oracle d3 0 g')) ⟨ns, p1, p2, p3, upd (d3, 0, g) G⟩) := by
  subst hg
  simp only [honestHost, parties, oracleAt, upd_self]
  rfl
end

/-- An honest run of the signing layer, with one holder and threshold one, ends in one signature that the stock verifier
accepts, along a path of draws on which round 3 draws any seed `g` and `G` takes any value at it. -/
theorem layer_plays_path (L : LockField) (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (hs : Short s) (d : Vec 6 Fq) (msg : Bytes)
    (K : Fin 1 → Fin L.ℓ → L.F) :
    let key : Fin 1 → KeyShare L 1 := fun j => (shamir (modq s.1) (0 : Fin (1 - 1) → _) j,
      fun i => shamir (sigma L a.2 s (K i)) (0 : Fin (1 - 1) → _) j)
    ∃ σ, accepts (fixedHash H) 55 (.of a (image a.2 s)) msg σ = pure True ∧ ∀ (g : L.F) (G : Fin 640 → Fq),
      Can (fun r => r.1 = some σ ∧ ∃ d3, r.2.table (d3, 0, g) = some G)
        ((honestCoord L H a (image a.2 s) d msg).serve (honestHost L H a.2 s (.of a (image a.2 s)) K key) State.empty) := by
  intro key
  obtain ⟨x, σ, hz⟩ := attempt_zero_accepted H a.2 hs d (muOf H (.of a (image a.2 s)) msg)
  have hr : InRange (0, 0) := ⟨by simp, by simp⟩
  have hacc := passOut_valid hs (forward hs hr hz).1
  refine ⟨σ, hacc, fun g G => ?_⟩
  unfold tryOut at hz
  dsimp only at hz
  split_ifs at hz with ok
  swap; · cases hz
  obtain ⟨-, h2⟩ := Prod.mk.inj hz
  have hσ := Option.some.inj h2
  clear hz h2
  generalize (wide 0 : Vec 5 Fq) = xi at *
  have hk : (key 0).1 = modq s.1 := by simp [key, shamir]
  have hwt : Layer.weight (univ : Finset (Fin 1)) 0 = 1 := by
    unfold Layer.weight; rw [Finset.univ_unique]; exact Finset.prod_eq_one fun i hi => by simp at hi
  have hm : (0, 0) ∈ maskKey.support := by
    simp only [maskKey, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨0, mem_boxInt fun i => by simp, 0, mem_boxInt fun k => by simp, rfl⟩
  refine can_ask _ _ _ _ _ _ (handoff_step L H a.2 s _ K key d xi 0 (0, 0) hm) ?_
  refine can_ask _ _ _ _ _ _ (round1_step L H a.2 s _ K key _ _ _ _ _ msg) ?_
  refine can_ask _ _ _ _ _ _ (round2_step L H a.2 s _ K key _ _ _ _ _ msg _) ?_
  refine can_ask _ _ _ _ _ _ (round3_step L H a.2 s _ K key _ _ _ _ msg _ _ _ g G (by
    dsimp only
    rw [hk, hwt, one_smul, highOfPacked_packE, ← round2_eq, add_sub_cancel_right]; exact ok)) ?_
  have hl := lockSum L 1 1 a.2 s K univ xi (scaled a.2 xi (image a.2 (0, 0)) 0)
    (packE (digits d (rounded d (scaled a.2 xi (image a.2 (0, 0)) 0) 0)))
    (fun _ => (xi, scaled a.2 xi (image a.2 (0, 0)) 0, packE (digits d (rounded d (scaled a.2 xi (image a.2 (0, 0)) 0) 0)),
      packMask (modq (0 : Vec 5 ℤ)), fun i => dot L (K i) (L.pack (packE (digits d (rounded d (scaled a.2 xi (image a.2 (0, 0)) 0) 0)), xi, scaled a.2 xi (image a.2 (0, 0)) 0))))
    0 0 0 (cOf H (muOf H (.of a (image a.2 s)) msg) (rounded d (scaled a.2 xi (image a.2 (0, 0)) 0) 0))
    (L.pack (packE (digits d (rounded d (scaled a.2 xi (image a.2 (0, 0)) 0) 0)),
      xi + 8 • scale (cOf H (muOf H (.of a (image a.2 s)) msg) (rounded d (scaled a.2 xi (image a.2 (0, 0)) 0) 0)) (modq s.1),
      scaled a.2 xi (image a.2 (0, 0)) 0 - 16 • scale (cOf H (muOf H (.of a (image a.2 s)) msg) (rounded d (scaled a.2 xi (image a.2 (0, 0)) 0) 0)) (modq s.2)))
    (fun _ => g) (by norm_num [q]) (by simp) (by simp) 0 (mem_univ _)
  simp only [Fin.sum_univ_one, sub_self, dot_zero, add_zero, Prod.snd_zero, Pi.zero_apply] at hl
  refine can_ask _ _ _ _ _ _ (oracle_step L H a.2 s _ K key _ _ _ _ _ g G _ (by
    dsimp only
    rw [hk, hwt, one_smul, highOfPacked_packE, ← round2_eq, add_sub_cancel_right]; exact hl)) ?_
  refine ⟨?_, _, upd_self _ _⟩
  dsimp only
  rw [hk, hwt, one_smul, highOfPacked_packE, ← round2_eq, add_sub_cancel_right, add_sub_cancel_right,
    signatureOf_modq _ _ _ _ _ _ (by simp)]
  exact congrArg some hσ

/-- **The signing layer can be played.** With one holder, threshold one and any lock field, an honest coordinator's run
against the layer's parties ends with a positive chance in a signature on its message that the stock verifier accepts, for
every hash, seed and matrix, short key, opened value `D` and message. It is one signature whatever seed round 3 draws and
whatever value `G` takes at it, so the coordinator's reading of the seed from the lock and its removal of `G` from the packed
mask are part of what is shown. -/
theorem layer_plays (L : LockField) (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (hs : Short s) (d : Vec 6 Fq) (msg : Bytes)
    (K : Fin 1 → Fin L.ℓ → L.F) :
    let key : Fin 1 → KeyShare L 1 := fun j => (shamir (modq s.1) (0 : Fin (1 - 1) → _) j,
      fun i => shamir (sigma L a.2 s (K i)) (0 : Fin (1 - 1) → _) j)
    ∃ σ, accepts (fixedHash H) 55 (.of a (image a.2 s)) msg σ = pure True ∧ ∀ (g : L.F) (G : Fin 640 → Fq),
      ∃ r ∈ (LowerBounds.Exact.law ((honestCoord L H a (image a.2 s) d msg).serve
          (honestHost L H a.2 s (.of a (image a.2 s)) K key) State.empty)).support,
        r.1 = some σ ∧ ∃ d3, r.2.table (d3, 0, g) = some G := by
  obtain ⟨σ, hσ, h⟩ := layer_plays_path L H a s hs d msg K
  exact ⟨σ, hσ, fun g G => can_support _ (h g G)⟩

end Plays

end GyreHelped.Witness
