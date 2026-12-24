import RobustTables.Witness.Rows.Wins
import RobustTables.Proof.Sworn.Blind

/-! # The game with accounts, signatures and pair keys can be won

The forger with no bound on its work asks for the key, finds a short key for `t` and signs the empty message. It uses none of the new moves. -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Function Classical Firm Firm.Ledger
open MoulinCores.Wire.Witness.Wins (rob)
open MoulinCores.Witness (fixed_of_lazy)
open MoulinTables.Witness (shownKey keysPass)
open RobustTools (Accounting)
open RobustTables.Sworn (forgery sworn_eq oracles_eq)
open RobustTables.Sworn.Blinding (routes fixed_routed)
open Adaptive.Records (Scheme)
open Plays
namespace Robbing
variable {p : Profile} {X : Firm p} {α : Type}

/-- The forger. It asks for the key, and then calls the hash alone. -/
def robber (Y : X.Ledger) (C : Finset p.Party) : Y.Player C (Bytes × Sig) :=
  call (R := Two (fun _ => Out) Deed.Reply) (.inr (.move (.late (.call .key fun _ => {})))) >>= fun r =>
    (rob (r.bind Prod.fst)).via fun z => call (R := Two (fun _ => Out) Deed.Reply) (.inl z)
/-- Its run, as code of the game below. -/
def haul (X : Firm p) (C C' : Finset p.Party) (Q : ℕ) (key : Key) : X.Whole Prop :=
  Firm.move C C' Q key (.late (.call .key fun _ => {})) ({}, {}, {}) >>= fun r =>
    lift (lift (lift (rob r.1.1))) >>= fun y => forgery key y r.2.1 r.2.2.1.toCore r.2.2.2
variable {Y : X.Ledger} {C : Finset p.Party} (C' : Finset p.Party) (Q : ℕ) (key : Key)

/-- Code that calls neither the service for signatures nor an account passes through. -/
theorem port_via (x : Y.Code C α) (hash w ω) : (port (Y := Y) (C := C) x).via (Accounting.real (G := Y.accounting C) hash w ω) = lift x := by
  simp only [port, lift, via_via, via_call]; rfl
theorem serve_hash (c : P α) (s) : (c.via fun z => call (R := Two (fun _ => Out) Deed.Reply) (.inl z)).serve (Ledger.host (Y := Y) (C := C) C' Q key) s =
    port ((·, s) <$> Ledger.routed (lift (lift (lift c)))) := by
  simp only [port, Ledger.routed, lift, via_map, via_via, via_call]
  rw [serve_via, ← serve_still]
  refine congrArg (fun g => Prog.serve g c s) (funext₂ fun z B => (serve_call ..).trans ?_)
  simp only [Ledger.host, port, lift, via_call]
theorem tested_eq : tested C' Q key (robber Y C) (forgery key) = sample (unif (Y.Streams C)) >>= fun _ => lift (Ledger.routed (haul X C C' Q key)) := by
  rw [tested]
  refine bind_congr fun t => ?_
  have first : Ledger.host (Y := Y) C' Q key (.inr (.move (.late (.call .key fun _ => {})))) (({}, {}, {}), {}) = (fun r => (some r.1, r.2, {})) <$>
      port (Ledger.routed (Firm.move C C' Q key (.late (.call .key fun _ => {})) ({}, {}, {}))) := if_neg id
  have split {β γ : Type} (x : X.Whole β) (f : β → X.Whole γ) : lift (V := Scheme.Call.Reply Y.Γ p.N) (Ledger.routed (Y := Y) (C := C) (x >>= f)) =
      lift (Ledger.routed x) >>= fun a => lift (Ledger.routed (f a)) := by simp only [Ledger.routed, lift, via_bind]
  have mapped {β γ : Type} (x : Y.Code C β) (f : β → γ) : lift (V := Scheme.Call.Reply Y.Γ p.N) (f <$> x) = f <$> lift x := via_map ..
  rw [robber, serve_seq, serve_call, first, haul, split]
  simp only [serve_hash, via_bind, via_map, port_via, bind_map_left, LawfulMonad.bind_assoc, Option.bind_some, split, mapped]
/-- Code that makes no call of the service runs as beside the oracles alone. -/
theorem beside_lift {G : Type} {R : G → Type} (Γ : Scheme) (n : ℕ) (E : Env G R) (x : Prog G R α) : (Γ.beside n False E).law (lift x) = E.law x := by
  have one (b : Γ.Book n) (s : E.σ) : lawWith (Γ.beside n False E).answer (lift x) (b, s) = (lawWith E.answer x s).map fun r => (r.1, b, r.2) := by
    induction x generalizing s with
    | ret a => exact (PMF.pure_map (fun r : α × E.σ => (r.1, b, r.2)) (a, s)).symm
    | draw l k ih => simp only [lift, Prog.via, lawWith, PMF.map_bind] at ih ⊢; exact congrArg l.bind (funext fun a => ih a s)
    | ask z k ih =>
      show PMF.bind ((E.answer z s).map fun r => (r.1, b, r.2)) (fun r => lawWith (Γ.beside n False E).answer (lift (k r.1)) r.2) =
        ((E.answer z s).bind fun r => lawWith E.answer (k r.1) r.2).map _
      exact (PMF.bind_map ..).trans ((congrArg _ (funext fun r : R z × E.σ => ih r.1 r.2)).trans (PMF.map_bind ..).symm)
  refine ext_mean fun φ => ?_
  rw [Env.mean_law, Env.mean_law]
  refine (mean_bind (Γ.start n) (fun b => E.start.map (b, ·)) _).trans ((mean_congr _ fun b _ => ?_).trans (mean_const ..))
  refine (mean_map ..).trans (mean_congr _ fun s _ => ?_)
  exact (congrArg (mean · _) (one b s)).trans (mean_map ..)
/-- Under each family of functions in place of the oracles, the forger wins just if the key passes its test. -/
theorem haul_iff (h1 : size key.2.1 ≤ 4) (h2 : size key.2.2 ≤ 4) (g : Pairs.All X) : ∀ a ∈ (fixed g (haul X C C' Q key)).support, a ↔ KeyTest key.2 := by
  intro a ha
  obtain ⟨r, hr, ha⟩ := Pairs.mem_seq.1 ha
  obtain ⟨y, hy, ha⟩ := Pairs.mem_seq.1 ha
  have k := sure_key (X := X) (C := C) (C' := C') (Q := Q) (key := key)
  rw [Plays.asks, does, serve_call] at k
  obtain ⟨e, -, hB, -⟩ := k.ends g r hr
  simp only [forgery, Pairs.fixed_lift] at hy ha
  have f := forged_iff _ a ha
  rw [hB] at f
  rw [e] at hy
  by_cases hk : KeyTest key.2
  · rw [shownKey, if_pos hk] at hy f
    exact iff_of_true (f.2 (rob_valid _ h1 h2 _ hy).2 (Option.some_ne_none _) List.not_mem_nil) hk
  · exact iff_of_false (fun x => (f.1 x).1 (if_neg hk)) hk
end Robbing
open Robbing

/-- **The game with accounts, signatures and pair keys can be won.** For each profile, setting, ledger, pair of sets, cap and sampler, the forger with no bound on its work,
which makes one move beside its calls of the hash, wins exactly as often as a stock key passes the key test. This is at least 0.66. -/
theorem sworn_winnable {p : Profile} {X : Firm p} (Y : X.Ledger) (C C' : Finset p.Party) (Q : ℕ) (ν : Shares → PMF Pair) :
    let won := chance C' Q ν fun _ => robber Y C
    won = (Stock.key.toOuterMeasure {s | KeyTest s}).toReal ∧ 0.66 ≤ won := by
  intro won
  have e : won = (Stock.key.toOuterMeasure {s | KeyTest s}).toReal := by
    show ENNReal.toReal (Env.law _ _ True) = _
    rw [sworn_eq, Env.law_sample_seq, ← mean_ind_true, mean_bind, ← mean_ind, mean_congr (g' := fun key => ind (KeyTest key.2)) _ fun key hkey => ?_]
    · simp only [ideal, mean_bind', mean_pure', mean_const]
    · have s : key.2 ∈ Stock.key.support := by
        simp only [ideal, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkey
        obtain ⟨_, -, s, hs, rfl⟩ := hkey; exact hs
      simp only [tested_eq, Env.law_sample_seq, PMF.bind_const, beside_lift]
      rw [oracles, oracles_eq (Y := Y) (C := C) (fun _ => unif Out, ν), Env.law_random, mean_congr (g' := fun _ => ind (KeyTest key.2)) _ fun a ha => ?_, mean_const]
      obtain ⟨g, -, ha⟩ := fixed_of_lazy _ ha
      rw [fixed_routed] at ha
      rw [propext (haul_iff C' Q key (Stock.key_short s).1 (Stock.key_short s).2 _ a ha)]
  refine ⟨e, e ▸ (ENNReal.ofReal_le_iff_le_toReal ?_).1 keysPass⟩
  rw [← mean_ind]; exact mean_ind_ne_top _ _

end RobustTables.Witness
