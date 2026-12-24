import KeyMoves.Proof.EngineOne
import MoulinTables.Proof.Engine.Runs.ToRuns

/-! # One working key: the game below the engine's simulator is the game on the functionality -/
noncomputable section
namespace KeyMoves.OnEngine.Mail
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Common.Prog
open MoulinTables MoulinTables.Wire MoulinTables.Run MoulinTables.Run.Frame MoulinTables.Run.Swap MoulinTables.Run.Local
open MoulinCores.Run (Enters.bare Enters.passing Enters.ideal_law Enters.passing_law)
open MoulinCores.Run.Swap (lift aside_serve serve_quiet serve_forM calls_aside calls_forM)
attribute [local instance] exactDraws
variable (tm : Team) (Q : ℕ) (up : Bool) {α : Type}

section Ports
variable {Y Y' Z Z' β β' σ : Type} {A : Y → Type} {A' : Y' → Type} {B : Z → Type} {B' : Z' → Type}
/-- The host of one working key, on the code with exact noise. -/
def hostBy (E : Ports tm.F tm.C tm.C' Y A Z β B) (key : KeyOnly.Key) (υ : tm.F.Dg → tm.F.Rounds) : (c : Bytes ⊕ tm.F.Turn tm.C tm.C' Z) → tm.F.Home →
    tm.F.Code Y A (Two (fun _ => Out) (Turn.Reply β B) c × tm.F.Home)
  | .inl z, s => (·, s) <$> hashed z
  | .inr (.key a b), s => turnBy Q (if up then tm.raise E (tm.upper b) else E) key υ (.key a b) s
  | .inr x, s => turnBy Q E key υ x s
theorem host_eq (E : Ports tm.F tm.C tm.C' Y A Z β B) (key υ) : tm.host Q key E up υ = hostBy tm Q up E key υ := by
  funext c s
  rcases c with z | x
  · rfl
  · cases x <;> simp only [Team.host, hostBy, turn_exact]
theorem host_fixed (E : Ports tm.F tm.C tm.C' Y A Z β B) (key υ) (h : tm.F.Home) (x : tm.F.Turn tm.C tm.C' Z) (hx : ∀ k, x ≠ .fix k) :
    Leaves (fun r => r.2.fixed = h.fixed) (hostBy tm Q up E key υ (.inr x) h) := by
  cases x <;> (simp only [hostBy]; exact turn_fixed Q key υ h _ hx)
variable {b : (c : Y) → σ → Prog Y' A' (A c × σ)} {E : Ports tm.F tm.C tm.C' Y A Z β B} {E' : Ports tm.F tm.C tm.C' Y' A' Z' β' B'}
theorem host_key (key υ) (h : tm.F.Home) (s : σ) (W : Bridge b E E') (x y) : (hostBy tm Q up E key υ (.inr (.key x y)) h).serve (lift (lift b)) s =
    (·, s) <$> hostBy tm Q up E' key υ (.inr (.key x y)) h := by
  refine turn_key Q key υ h s ?_ x y
  cases up
  exacts [W, ⟨fun _ _ _ _ => W.store .., W.draw, W.result⟩]
/-- The hash is the function `g`. -/
def fixH (g : Bytes → Out) : (c : Y ⊕ Bytes) → Prog Y A (Two A (fun _ => Out) c) | .inl z => call z | .inr z => pure (g z)
theorem play_eq' (key g) (E : Ports tm.F tm.C tm.C' Y A Z β B) (P : tm.F.Player tm.C tm.C' Z β B α) (φ) : tm.play Q key g E up P φ =
    (aside Wire.Table.law do
      let υ ← sample (unif (tm.F.Dg → tm.F.Rounds)); let r ← P.serve (hostBy tm Q up E key υ) {}
      pure (φ r.1 r.2.desk.book.signed)).via (fixH g) := by
  simp only [← host_eq]; rfl
theorem fix_serve (g : Bytes → Out) (P : Prog (Y ⊕ Bytes) (Two A fun _ => Out) α) (s : σ) :
    (P.via (fixH g)).serve b s = (P.serve (lift b) s).via (fixH g) := by
  rw [serve_via, via_serve]
  congr 1; funext c s
  rcases c with c | z
  · simp only [fixH, serve_call, lift, via_via, via_call, via_self]
  · rfl
theorem play_serve' {σ' : Type} {u : (c : Bytes ⊕ tm.F.Turn tm.C tm.C' Z) → σ' → tm.F.Player tm.C tm.C' Z' β' B' (Two (fun _ => Out) (Turn.Reply β B) c × σ')}
    (key g) (s : σ) (a : (tm.F.Dg → tm.F.Rounds) → σ' → σ) (J : (tm.F.Dg → tm.F.Rounds) → tm.F.Home → σ' → Prop) (s' : σ') (start : ∀ υ, a υ s' = s ∧ J υ {} s')
    (e : ∀ υ c h s, J υ h s → (hostBy tm Q up E key υ c h).serve (lift (lift b)) (a υ s) =
      (fun r => ((r.1.1, r.2), a υ r.1.2)) <$> (u c s).serve (hostBy tm Q up E' key υ) h ∧
      Leaves (fun r => J υ r.2 r.1.2) ((u c s).serve (hostBy tm Q up E' key υ) h))
    (P : tm.F.Player tm.C tm.C' Z β B α) (φ) : Prod.fst <$> (tm.play Q key g E up P φ).serve b s = tm.play Q key g E' up (Prod.fst <$> P.serve u s') φ := by
  have out {Y : Type} {U : Y → Type} (ν : (y : Y) → PMF (U y)) {Q : Type} {A : Q → Type} {γ δ : Type} (f : γ → δ) (x : Prog (Q ⊕ Y) (Two A U) γ) :
      f <$> aside ν x = aside ν (f <$> x) := by simp only [aside, serve_map, Functor.map_map]
  have k (υ) := (start υ).1 ▸ swap (a υ) (J υ) (e υ) P {} s' (start υ).2
  rw [play_eq', play_eq', fix_serve, aside_serve, ← via_map, out]
  congr 2
  simp only [serve_seq, serve_sample, bind_map_left, map_bind, k, serve_map, serve_pure, map_pure]
end Ports

theorem serve_acts' (key : KeyOnly.Key) (υ) {x : tm.G.Acts α} (hx : x.Calls isFix 0) (h : tm.F.Home) :
    (x.via fun z => call (R := Two (fun _ => Out) (Turn.Reply (F := tm.F) (C := tm.C) (C' := tm.C') ℕ (Adv.Ans tm.G))) (.inr (.engine z))).serve
      (hostBy tm Q up (barePorts tm.F tm.C tm.C') key υ) h = (·, h) <$> port (acts x) := by
  rw [← serve_acts Q key υ hx h, serve_via, serve_via]
  rfl

theorem play_bare' (key g) (P : tm.F.MailPlayer tm.C tm.C' α) (φ) :
    Prod.fst <$> (tm.play Q key g (tm.F.mailPorts tm.C tm.C') up P φ).serve (Enters.bare tm.X.profile matching)
    ⟨none, fun _ _ => .unused, fun _ => none, fun _ _ _ => none, fun _ _ => none, fun _ _ _ => (0, none)⟩ =
      tm.play Q key g (barePorts tm.F tm.C tm.C') up (through tm.X P) φ := by
  refine play_serve' tm Q up key g _ whole Inv _ (fun υ => ⟨rfl, nofun, fun _ _ _ h => by simp [nameOf] at h⟩) ?_ P φ
  have W := mail_bridge tm.X
  have mail (key : KeyOnly.Key) (υ) (z : tm.F.Mail tm.C tm.C') (h s) : (hostBy tm Q up (tm.F.mailPorts tm.C tm.C') key υ (.inr (.engine z)) h).serve
      (lift (lift (Enters.bare tm.X.profile matching))) s = (fun r => ((r.1, h), r.2)) <$> port (Enters.bare tm.X.profile matching z.call s) := by
    show Prog.serve _ (_ <$> _) _ = _
    rw [serve_map, serve_port]
    exact congrArg _ (congrArg _ (serve_call ..))
  have keep (key υ h) (s : tm.G.Sim) (j : Inv υ h s) (x : tm.F.Turn tm.C tm.C' tm.G.Adv) (hx : ∀ k, x ≠ .fix k) : Leaves (fun r => Inv υ r.2 r.1.2)
      (((·, s) <$> call (R := Two (fun _ => Out) (Turn.Reply (F := tm.F) (C := tm.C) (C' := tm.C') ℕ (Adv.Ans tm.G))) (.inr x)).serve
        (hostBy tm Q up (barePorts tm.F tm.C tm.C') key υ) h) := by
    rw [serve_map, serve_call]
    exact leaves_map' (host_fixed tm Q up _ key υ h x hx) fun r e => ⟨fun a => j.1 (e ▸ a), j.2⟩
  have sim (key υ h) {s : tm.G.Sim} (j : Inv υ h s) {c : tm.G.Bare} (hc : (simulator tm.X.profile matching c s).Calls isFix 0)
      (e : simulator tm.X.profile matching c (whole υ s) = (fun r => (r.1, onto (s.known.map (patch υ)) r.2)) <$> simulator tm.X.profile matching c s)
      (l : Leaves (fun r => r.2.known = s.known ∧ Within (Holds υ s.known) r.2) (simulator tm.X.profile matching c s)) :
      let y := ((simulator tm.X.profile matching c s).via fun z => call (R := Two (fun _ => Out)
        (Turn.Reply (F := tm.F) (C := tm.C) (C' := tm.C') ℕ (Adv.Ans tm.G))) (.inr (.engine z))).serve (hostBy tm Q up (barePorts tm.F tm.C tm.C') key υ) h
      (fun r => ((r.1, h), r.2)) <$> port (acts (simulator tm.X.profile matching c (whole υ s))) = (fun r => ((r.1.1, r.2), whole υ r.1.2)) <$> y ∧
        Leaves (fun r => Inv υ r.2 r.1.2) y := by
    have l' : Leaves (fun r => r.2.known = s.known ∧ Within (Holds υ s.known) r.2) (port (F := tm.F) (acts (simulator tm.X.profile matching c s))) :=
      leaves_via (leaves_via l _) _
    intro y
    simp only [y, serve_acts' tm Q up key υ hc]
    refine ⟨?_, leaves_map' l' fun r hr => ⟨fun a => hr.1 ▸ j.1 a, hr.1 ▸ hr.2⟩⟩
    rw [e, acts, via_map, port_map, Functor.map_map, Functor.map_map, map_eq_pure_bind, map_eq_pure_bind]
    exact bind_leaves l' fun r hr => by simp only [whole, hr.1]
  rintro υ (z | z | ⟨a, b⟩ | k | rid | j | ⟨j, x⟩ | ⟨j, n⟩ | ⟨j, a⟩ | ⟨j, n, i, k⟩ | x | z) h s J
  · refine ⟨by simp only [hostBy, serve_map, serve_hashed, serve_call, Functor.map_map], ?_⟩
    simp only [serve_map, serve_call, hostBy, Functor.map_map]
    exact leaves_map _ fun _ => J
  · exact ⟨(turn_hash Q (E := tm.F.mailPorts tm.C tm.C') (E' := barePorts tm.F tm.C tm.C') key υ h _ z).trans
      (by simp only [serve_map, serve_call, Functor.map_map]; rfl), keep key υ h s J (.hash z) fun _ => nofun⟩
  · exact ⟨(host_key tm Q up key υ h _ W a b).trans (by simp only [serve_map, serve_call, Functor.map_map]), keep key υ h s J (.key a b) fun _ => nofun⟩
  · simp only [serve_map, serve_call, hostBy, turnBy]
    obtain ⟨known, runs, tracks, sent, told, made⟩ := s
    split
    · obtain ⟨t, rfl⟩ := Option.isSome_iff_exists.1 (J.1 ‹_›)
      exact ⟨rfl, J⟩
    · refine ⟨by cases known <;> rfl, leaves_map _ fun r => ⟨fun _ => rfl, fun i n rid hr => ?_⟩⟩
      obtain ⟨t, e, ht⟩ := J.2 i n rid hr
      cases e
      exact ⟨t, rfl, ht⟩
  · exact ⟨rfl, J⟩
  · exact ⟨(turn_draw Q key υ h _ W j).trans (by simp only [serve_map, serve_call, Functor.map_map]; rfl), keep key υ h s J (.draw j) fun _ => nofun⟩
  · simp only [serve_seq, serve_call, map_bind, hostBy, turnBy]
    split
    · rename_i g
      obtain ⟨known, runs, tracks, sent, told, made⟩ := s
      obtain ⟨t, rfl⟩ := Option.isSome_iff_exists.1 (J.1 g.1)
      have one (rid : tm.F.Dg) (n : ℕ) (h' : tm.F.Home) := sim key υ h' (s := ⟨some fun P => { t P with src := update (t P).src rid (withRounds ((t P).src rid) (υ rid)) },
        runs, tracks, sent, told, made⟩) ⟨fun _ => rfl, fun i n r hr => by
          obtain ⟨t', e, ht⟩ := J.2 i n r hr
          cases e
          refine ⟨_, rfl, fun P => ?_⟩
          by_cases a : r = rid
          · subst a; simp only [update_self]; rfl
          · simpa only [update_of_ne a] using ht P⟩ (c := .started j n x rid) (MoulinCores.Run.Enters.started_calls ..) (started_onto _ _ _ _ fun _ => rfl)
        (started_leaves _ _ (fun i n r hr => by
          obtain ⟨t', e, ht⟩ := J.2 i n r hr
          cases e
          refine ⟨_, rfl, fun P => ?_⟩
          by_cases a : r = rid
          · subst a; simp only [update_self]; rfl
          · simpa only [update_of_ne a] using ht P) _ _ ⟨_, rfl, fun P => by simp only [update_self]; rfl⟩)
      have same (rid : tm.F.Dg) : whole υ ⟨some fun P => { t P with src := update (t P).src rid (withRounds ((t P).src rid) (υ rid)) }, runs, tracks, sent, told, made⟩ =
          whole υ ⟨some t, runs, tracks, sent, told, made⟩ := by
        simp only [whole, onto, Option.map]
        congr 2; funext P
        simp only [Swap.patch]
        congr 1; funext r
        by_cases a : r = rid
        · subst a; simp only [update_self]; rfl
        · simp only [update_of_ne a]
      simp only [same] at one
      refine ⟨?_, ?_⟩
      · rw [serve_map, serve_port, bind_map_left]
        simp only [mailPorts, serve_call, Enters.bare, front, port_bind, map_bind]
        refine congrArg _ (funext fun a => ?_)
        obtain _ | ⟨rid, n⟩ := a
        · cases x <;> rfl
        · cases x <;>
          · simp only [serve_seq, serve_call, hostBy, turnBy, if_pos g, pure_bind, serve_map, Option.getD, Option.map, port_map, Functor.map_map]
            have this (h' : tm.F.Home) := congrArg (Functor.map fun r => ((some (rid, r.1.1), r.1.2), r.2)) (one rid n h').1
            simp only [Functor.map_map] at this
            exact this _
      · rw [bind_map_left]
        refine leaves_seq _ fun a => ?_
        obtain _ | ⟨rid, n⟩ := a
        · cases x <;> exact J
        · cases x <;>
          · simp only [serve_seq, serve_call, hostBy, turnBy, if_pos g, pure_bind, serve_map, Option.getD, Option.map]
            exact leaves_map' (one rid n _).2 fun _ h => h
    · exact ⟨rfl, J⟩
  · exact ⟨(turn_collect Q key υ h _ W j n).trans (by simp only [serve_map, serve_call, Functor.map_map]; rfl), keep key υ h s J (.collect j n) fun _ => nofun⟩
  · exact ⟨(turn_commit Q (E := tm.F.mailPorts tm.C tm.C') (E' := barePorts tm.F tm.C tm.C') key υ h _ j a).trans
      (by simp only [serve_map, serve_call, Functor.map_map]; rfl), keep key υ h s J (.commit j a) fun _ => nofun⟩
  · exact ⟨rfl, keep key υ h s J (.show j n i k) fun _ => nofun⟩
  · exact ⟨(turn_late Q (E := tm.F.mailPorts tm.C tm.C') (E' := barePorts tm.F tm.C tm.C') key υ h _ x).trans
      (by simp only [serve_map, serve_call, Functor.map_map]; rfl), keep key υ h s J (.late x) fun _ => nofun⟩
  · rw [mail]
    cases z with
    | hash z => exact ⟨rfl, keep key υ h s J (.engine (.hash z)) fun _ => nofun⟩
    | join j n y => exact sim key υ h J (join_calls ..) (join_onto _ _ J.2 holds_flat y) (join_leaves _ _ J.2 y)
    | reply j n y => exact sim key υ h J (reply_calls ..) (reply_onto _ _ J.2 holds_flat y) (reply_leaves _ _ J.2 y)
    | verdict j n y => exact sim key υ h J (verdict_calls ..) (verdict_onto _ _ J.2 holds_flat y) (verdict_leaves _ _ J.2 y)


end KeyMoves.OnEngine.Mail
