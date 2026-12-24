import Common.OracleGames.Proof.AlikeLaw
import Rime.Mldsa87.Proof.Identity.Base
import Rime.Proof.Tools.PrimForge
open Common.Hop Rime.Mldsa87.Keygen
noncomputable section
namespace Rime.Mldsa87.Identity
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.Keygen Rime.Mldsa87.Keygen.Shell Rime.Tool
open Rime.Identity (unformat scheme hedged GivesUp strip)
open scoped ENNReal
variable {G : Setting} {T : Signer G} {α β σ τ : Type}

section
variable (L : Scheme) {ι : Type} [Fintype ι] (i : ι)
def forgingAt : Game (ι → L.VK) (Signing L ι) (Option (ι × Signed × L.Sig)) :=
  .on (Z := Empty) (V := Nothing) (fun e => e.elim)
    ((fun x => (fun i => (L.gen (x i)).1, x, ([] : List (ι × Signed)))) <$> sample (unif (ι → Key)))
    (fun c s => let y := L.sign (L.gen (s.1 c.1)).2 c.2.1.1 c.2.1.2 c.2.2
      pure (y, s.1, if y.isSome then (c.1, c.2.1) :: s.2 else s.2))
    fun a s => pure (@decide (∃ y ∈ a, y.1 = i ∧ L.verify (L.gen (s.1 y.1)).1 y.2.1.1 y.2.1.2 y.2.2 ∧ (y.1, y.2.1) ∉ s.2)
      (propDecidable _))
theorem euf_at (B : (ι → L.VK) → Prog (ι × Signed × Key) (Signing L ι) (Option (ι × Signed × L.Sig))) :
    euf L ((toSigner L i).run B) = (forgingAt L i).chance B := by
  rw [Hyb.euf_toSigner, forgingAt, Hyb.chance_on fixes, play, Hyb.val_bind, Hyb.val_map, Hyb.val_sample]
  unfold Hyb.forged
  refine congrArg ENNReal.toReal (congrArg _ (funext fun x => ?_))
  simp only [Hyb.val_bind, Hyb.val_pure]
  have one := Hyb.val_project (g := Hyb.tab (Z := Empty) (V := Nothing) fun e => e.elim) (R := Signing L ι)
    (h := fun c (s : (ι → Key) × List (ι × Signed)) => let y := L.sign (L.gen (s.1 c.1)).2 c.2.1.1 c.2.1.2 c.2.2
      pure (y, s.1, if y.isSome then (c.1, c.2.1) :: s.2 else s.2))
    (h' := Hyb.signing L i) (fun s _ => (s.1, Hyb.logOf i s.2)) (fun c s t G => by
      simp only [Hyb.val_pure, Hyb.signing, avg_pure]
      by_cases e : c.1 = i <;> cases (L.sign (L.gen (s.1 c.1)).2 c.2.1.1 c.2.1.2 c.2.2) <;> simp [Hyb.logOf, e])
    (Hyb.wonAt L i) (B fun j => (L.gen (x j)).1) (x, []) fun _ => none
  refine Eq.trans one.symm ?_
  refine congrArg (fun F => Hop.val _ F _ _) (funext₂ fun r t => ?_)
  obtain ⟨a, y, l⟩ := r
  simp only [Hyb.wonAt]
  congr 2
  refine propext ⟨fun ⟨z, hz, e, v, n⟩ => ⟨z, hz, e, e ▸ v, fun m => n ?_⟩, fun ⟨z, hz, e, v, n⟩ => ⟨z, hz, e, e ▸ v, fun m => n ?_⟩⟩
  · simp only [Hyb.logOf, List.mem_map, List.mem_filter]
    exact ⟨(z.1, z.2.1), ⟨m, by simp [e]⟩, rfl⟩
  · simp only [Hyb.logOf, List.mem_map, List.mem_filter] at m ⊢
    obtain ⟨⟨j, u⟩, ⟨hm, hj⟩, rfl⟩ := m
    obtain rfl : j = i := by simpa using hj
    exact e ▸ hm
end

section
variable {Q Q' Q'' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
theorem serve_serve (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (h' : (y : Q') → τ → Prog Q'' R'' (R' y × τ))
    (p : Prog Q R α) (s : σ) (l : τ) : (p.serve h s).serve h' l =
      (fun r => ((r.1, r.2.1), r.2.2)) <$> p.serve (fun x t => (fun r => (r.1.1, r.1.2, r.2)) <$> (h x t.1).serve h' t.2) (s, l) := by
  induction p generalizing s l with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b s l)
  | ask x k ih =>
    show ((h x s).bind fun r => (k r.1).serve h r.2).serve h' l = _
    rw [show ((h x s).bind fun r => (k r.1).serve h r.2) = h x s >>= fun r => (k r.1).serve h r.2 from rfl, serve_then]
    show _ = (fun r => ((r.1, r.2.1), r.2.2)) <$> ((fun r => (r.1.1, r.1.2, r.2)) <$> (h x s).serve h' l >>= fun r => (k r.1).serve _ r.2)
    rw [bind_map_left, _root_.map_bind]
    exact congrArg _ (funext fun r => ih r.1.1 r.1.2 r.2)
theorem serve_state (e : σ → τ) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (h' : (x : Q) → τ → Prog Q' R' (R x × τ))
    (he : ∀ x s, h' x (e s) = (fun r => (r.1, e r.2)) <$> h x s) (p : Prog Q R α) (s : σ) :
    p.serve h' (e s) = (fun r => (r.1, e r.2)) <$> p.serve h s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b s)
  | ask x k ih =>
    show h' x (e s) >>= (fun r => (k r.1).serve h' r.2) = (fun r => (r.1, e r.2)) <$> (h x s >>= fun r => (k r.1).serve h r.2)
    rw [he, bind_map_left, _root_.map_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2)
end
theorem lift_track (ρ : Route T) (x : HonestParty G → Key) (p : Full T α) (l : Asked G) :
    (p.via (lift ρ)).serve (track x) l = (p.serve (track x) l).via ρ := by
  induction p generalizing l with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b l)
  | ask c k ih =>
    rcases c with c | z
    · show (call (Sum.inl c) >>= fun r => (k r).via (lift ρ)).serve (track x) l = _
      rw [serve_then]; exact ih _ _
    · show (Shell.low (ρ z) >>= fun r => (k r).via (lift ρ)).serve (track x) l = (Prog.ask z fun v => ((k v).serve (track x) l)).via ρ
      rw [serve_then, low_track, bind_map_left]
      exact congrArg _ (funext fun v => ih v l)
theorem routed_call : routed (T := T) (fun _ => call) = toEuf T := by
  have (c : Sg G ⊕ Ora T ⊕ Cell G) : lift (T := T) call c = call c := by rcases c with c | z <;> rfl
  have e : (fun x s => (Shell.serve x s).via (lift (if x.isOra then call else call))) = Shell.serve (T := T) := by
    funext x s; rw [ite_self, funext this, via_self]
  exact congrArg (fun h => ({ toEuf T with host := h } : ToEuf T)) e

def answers (τ : ℕ → Route T) (c : Call T) (s : Now T) : Full T (c.Reply × Now T) :=
  (Shell.serve c s).via (lift (if c.isOra then call else τ (slot s.1 c)))
theorem read_routed (τ : ℕ → Route T) (x : HonestParty G → Key) (c : Call T) (t : Now T × Asked G) : read call τ c (t.1, x, t.2) =
    (fun r : c.Reply × Now T × Asked G => (r.1, r.2.1, x, r.2.2)) <$> (fun r : (c.Reply × Now T) × Asked G => (r.1.1, r.1.2, r.2)) <$>
      (answers τ c t.1).serve (track x) t.2 := by
  rw [answers, lift_track, Functor.map_map]; exact Hop.via_map ..
theorem at_keys (τ : ℕ → Route T) (i : HonestParty G) (x : HonestParty G → Key) (p : Prog (Call T) Call.Reply (Forgery G)) (s : Now T) :
    ((p.via hedge).serve (answers τ) s >>= fun r => Shell.low (Shell.found r.1 r.2)).serve (track x) [] >>=
      (fun r => pure (@decide (∃ a ∈ r.1, a.1 = i ∧ Wins x a r.2) (propDecidable _))) =
    p.serve (host call τ) (s, x, []) >>= fun r => closing call i r.1 r.2 := by
  have e : p.serve (host call τ) (s, x, []) = (p.via hedge).serve (read call τ) (s, x, []) := (Keygen.serve_via ..).symm
  rw [e, serve_state (fun t : Now T × Asked G => ((t.1, x, t.2) : St T)) _ _ (read_routed τ x) _ (s, []), serve_then,
    serve_serve, bind_map_left, bind_map_left, LawfulMonad.bind_assoc]
  refine congrArg _ (funext fun r => ?_)
  rw [low_track, bind_map_left, closing, via_self]
  exact congrArg (_ >>= ·) (funext fun _ => congrArg pure (decide_eq_decide.2 Iff.rfl))
theorem bind_unif (i i' : Fintype α) (j j' : Nonempty α) {F F' : α → PMF β} (h : ∀ a, F a = F' a) :
    (@unif α i j).bind F = (@unif α i' j').bind F' := by
  obtain rfl := Subsingleton.elim i i'; exact congrArg _ (funext h)
theorem forging_routed (τ : ℕ → Route T) (i : HonestParty G) (A : Attacker T) (hA : Hedged A) :
    (forgingAt G.W.identity i).chance ((routed τ).run A) = (game τ i).chance A := by
  refine (chance_on ..).trans (Eq.trans (congrArg (fun p : PMF Bool => (p true).toReal) ?_) (chance_game ..).symm)
  refine bind_unif (α := HonestParty G → Key) _ _ _ _ fun x => ?_
  let y := Shell.begin (T := T) fun j => (G.W.identity.gen (x j)).1
  refine (lazy_forging x ((A y.1).serve (answers τ) y.2 >>= fun r => Shell.low (Shell.found r.1 r.2))
    (fun r => @decide (∃ a ∈ r.1, a.1 = i ∧ Wins r.2.1 a r.2.2) (propDecidable _)) (fun _ => none) []).trans ?_
  exact (Alike.lazy_eq (Alike.bind_left (Alike.serve_left (Alike.bind_left (Alike.serve_left (hA y.1) _ _) _) _ _) _) _ _).trans
    (congrArg (lazy (Shell.law T) · _) (at_keys τ i x (A y.1) y.2))
theorem ties : Ties := fun _ T i A hA =>
  ⟨by rw [← routed_call, euf_at, forging_routed _ i A hA], by rw [toFresh, euf_at, forging_routed _ i A hA]⟩

theorem lift_trackR (ρ : Route T) (x : HonestParty G → Key) (p : Full T α) (l : Asked G) :
    (p.via (liftR ρ)).serve (track x) l = (p.serve (trackR x) l).via ρ := by
  induction p generalizing l with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b l)
  | ask c k ih =>
    rcases c with c | z
    · exact congrArg (Prog.draw _) (funext fun r => ih _ _)
    · show (Shell.low (ρ z) >>= fun r => (k r).via (liftR ρ)).serve (track x) l = (Prog.ask z fun v => ((k v).serve (trackR x) l)).via ρ
      rw [serve_then, low_track, bind_map_left]
      exact congrArg _ (funext fun v => ih v l)
def answersR (τ : ℕ → Route T) (c : Call T) (s : Now T) : Full T (c.Reply × Now T) :=
  (Shell.serve c s).via (liftR (if c.isOra then call else τ (slot s.1 c)))
theorem read_routedR (τ : ℕ → Route T) (x : HonestParty G → Key) (c : Call T) (t : Now T × Asked G) : readR call τ c (t.1, x, t.2) =
    (fun r : c.Reply × Now T × Asked G => (r.1, r.2.1, x, r.2.2)) <$> (fun r : (c.Reply × Now T) × Asked G => (r.1.1, r.1.2, r.2)) <$>
      (answersR τ c t.1).serve (track x) t.2 := by
  rw [answersR, lift_trackR, Functor.map_map]; exact Hop.via_map ..
theorem at_keysR (τ : ℕ → Route T) (i : HonestParty G) (x : HonestParty G → Key) (p : Prog (Call T) Call.Reply (Forgery G)) (s : Now T) :
    ((p.via hedge).serve (answersR τ) s >>= fun r => Shell.low (Shell.found r.1 r.2)).serve (track x) [] >>=
      (fun r => pure (@decide (∃ a ∈ r.1, a.1 = i ∧ Wins x a r.2) (propDecidable _))) =
    p.serve (hostR call τ) (s, x, []) >>= fun r => closing call i r.1 r.2 := by
  have e : p.serve (hostR call τ) (s, x, []) = (p.via hedge).serve (readR call τ) (s, x, []) := (Keygen.serve_via ..).symm
  rw [e, serve_state (fun t : Now T × Asked G => ((t.1, x, t.2) : St T)) _ _ (read_routedR τ x) _ (s, []), serve_then,
    serve_serve, bind_map_left, bind_map_left, LawfulMonad.bind_assoc]
  refine congrArg _ (funext fun r => ?_)
  rw [low_track, bind_map_left, closing, via_self]
  exact congrArg (_ >>= ·) (funext fun _ => congrArg pure (decide_eq_decide.2 Iff.rfl))
theorem forging_redraw (i : HonestParty G) (A : Attacker T) (hA : Hedged A) :
    (forgingAt G.W.identity i).chance ((toRedraw T).run A) = (gameR fresh i).chance A := by
  refine (chance_on ..).trans (Eq.trans (congrArg (fun p : PMF Bool => (p true).toReal) ?_) (chance_on ..).symm)
  refine bind_unif (α := HonestParty G → Key) _ _ _ _ fun x => ?_
  let y := Shell.begin (T := T) fun j => (G.W.identity.gen (x j)).1
  refine (lazy_forging x ((A y.1).serve (answersR fresh) y.2 >>= fun r => Shell.low (Shell.found r.1 r.2))
    (fun r => @decide (∃ a ∈ r.1, a.1 = i ∧ Wins r.2.1 a r.2.2) (propDecidable _)) (fun _ => none) []).trans ?_
  exact (Alike.lazy_eq (Alike.bind_left (Alike.serve_left (Alike.bind_left (Alike.serve_left (hA y.1) _ _) _) _ _) _) _ _).trans
    (congrArg (lazy (Shell.law T) · _) (at_keysR fresh i x (A y.1) y.2))
theorem tiesR : TiesR := fun _ T i A hA => by rw [euf_at, forging_redraw i A hA]
end Rime.Mldsa87.Identity
