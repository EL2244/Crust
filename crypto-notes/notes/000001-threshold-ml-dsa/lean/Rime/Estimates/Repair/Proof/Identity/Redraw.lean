import Rime.Estimates.Repair.Proof.Identity.Base
import Rime.Estimates.Repair.Proof.Identity.Form
import Rime.Proof.Identity.Redraw
open Common.Hop
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
namespace Rime.Estimates.Repair.Still.Identity
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Still.Keygen Rime.Estimates.Repair.Still.Keygen.Shell
open Rime.Identity (asks_map asks_then' hedged)
set_option linter.unusedSectionVars false
variable [Spares]
variable {G : Setting} {T : Signer G} {α β γ ρ Z : Type} {V : Z → Type}

def Eqv (p p' : Low T α) : Prop := ∀ U, lazyT (Shell.law T) p U = lazyT (Shell.law T) p' U
theorem Eqv.refl (p : Low T α) : Eqv p p := fun _ => rfl
theorem Eqv.of_eq {p p' : Low T α} (h : p = p') : Eqv p p' := h ▸ Eqv.refl p
theorem Eqv.symm {p p' : Low T α} (h : Eqv p p') : Eqv p' p := fun U => (h U).symm
theorem Eqv.trans {p p' p'' : Low T α} (h : Eqv p p') (h' : Eqv p' p'') : Eqv p p'' := fun U => (h U).trans (h' U)
theorem Eqv.bind {p p' : Low T α} {f f' : α → Low T β} (h : Eqv p p') (h' : ∀ a, Eqv (f a) (f' a)) : Eqv (p >>= f) (p' >>= f') :=
  fun U => by rw [lazyT_bind, lazyT_bind, h U]; exact congrArg _ (funext fun r => h' r.1 r.2)
theorem Eqv.draw {q : PMF γ} {k k' : γ → Low T α} (h : ∀ b, Eqv (k b) (k' b)) : Eqv (.draw q k) (.draw q k') :=
  fun U => by rw [lazyT_draw, lazyT_draw]; exact congrArg _ (funext fun b => h b U)
theorem eqv_const (q : PMF γ) (p : Low T α) : Eqv (.draw q fun _ => p) p := fun U => by
  rw [lazyT_draw]; exact PMF.bind_const _ _
theorem eqv_swap (q : PMF γ) (p : Low T α) (k : γ → α → Low T β) :
    Eqv (.draw q fun b => p >>= k b) (p >>= fun a => .draw q fun b => k b a) := fun U => by
  rw [lazyT_draw, lazyT_bind]; simp only [lazyT_bind, lazyT_draw]; exact PMF.bind_comm _ _ _
theorem serve_eqv {h h' : (c : Call T) → St T → Low T (c.Reply × St T)} (e : ∀ c t, Eqv (h c t) (h' c t))
    (p : Prog (Call T) Call.Reply α) (t : St T) : Eqv (p.serve h t) (p.serve h' t) := by
  induction p generalizing t with
  | ret a => exact Eqv.refl _
  | draw q k ih => exact Eqv.draw fun b => ih b t
  | ask c k ih => exact Eqv.bind (e c t) fun r => ih r.1 r.2
theorem chance_of_eqv (i : HonestParty G) (A : Attacker T) (e : ∀ (c : Call T) (t : St T), Eqv (host call fresh c t) (hostR call fresh c t)) :
    (game fresh i).chance A = (gameR fresh i).chance A := by
  rw [game, gameR, chance_on, chance_on]
  refine congrArg (fun p : PMF Bool => (p true).toReal) ?_
  unfold play
  rw [lazy_bind, lazy_bind]
  refine congrArg _ (funext fun y => ?_)
  rw [lazy_bind, lazy_bind, serve_eqv e (A y.1.1) y.1.2 y.2]

def renewJ {Z : Type} {V : Z → Type} (i : Party G) : Option (Job G.W.identity β) → Prog Z V (Option (Job G.W.identity β))
  | some (.sign c m rnd k) => if Honest i then (fun r => some (.sign c m r k)) <$> sample (unif Key) else pure (some (.sign c m rnd k))
  | j => pure j
theorem job_eqR (x : HonestParty G → Key) (vk i) (j : Option (Job G.W.identity β)) (L : Asked G) :
    (Job.run (T := T) vk i j).serve (trackR x) L = renewJ i j >>= fun j' => pure (job x vk i j' L) := by
  rcases j with _ | b | ⟨c, m, rnd, k⟩
  · rfl
  · rfl
  · by_cases h : Honest i
    · simp only [Job.run, renewJ, dif_pos h, if_pos h]
      show (Prog.draw _ _ : Low T _) = Prog.draw _ _
      refine congrArg _ (funext fun r => ?_)
      simp only [job, dif_pos h]; rfl
    · simp only [Job.run, renewJ, dif_neg h, if_neg h]
      simp only [job, dif_neg h]; rfl
abbrev Unsigned (p : Full T α) : Prop := Rime.Keygen.Asks (fun c => c.isRight = true) p
theorem serve_tracks {p : Full T α} (h : Unsigned p) (x : HonestParty G → Key) (L : Asked G) :
    p.serve (trackR x) L = p.serve (track x) L := by
  induction p generalizing L with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b (h b) L)
  | ask c k ih =>
    rcases c with c | z
    · exact absurd h.1 (by simp)
    · exact congrArg (Prog.ask z) (funext fun v => ih v (h.2 v) L)
theorem unsigned_low (p : Low T α) : Unsigned (Shell.low p) := by
  unfold Shell.low; refine Rime.Keygen.asks_via (fun _ => ?_) p; exact ⟨rfl, fun _ => trivial⟩
theorem unsigned_refused (c : Call T) : Unsigned (refused c) := by
  cases c <;> first | exact unsigned_low _ | trivial
def Quietly : Call T → Prop
  | .ora _ | .name _ | .start _ | .recover .. | .request .. | .spare .. | .adopt .. | .away _ (.reopen ..) => True
  | _ => False
theorem unsigned_serve {c : Call T} (hc : Quietly c) (s : Now T) : Unsigned (Shell.serve c s) := by
  unfold Shell.serve
  split_ifs
  · exact asks_map _ (unsigned_refused c)
  refine Rime.Keygen.asks_bind (unsigned_low _) fun l => ?_
  split
  · exact asks_map _ (unsigned_refused c)
  cases c with
  | away j x =>
    cases x <;> try exact hc.elim
    simp only [work']
    split_ifs
    · refine asks_then' (unsigned_low _) (P := fun o => ∀ jb ∈ o, ∃ b, jb = .done b) ?_ fun o ho => ?_
      · refine Rime.Keygen.leaves_via _ (Rime.Keygen.leaves_via _ ?_)
        show Ends (fun jb => ∃ b, jb = Job.done b) (planAway _ _)
        unfold planAway
        repeat' first | with_reducible refine ends_bind fun _ => ?_ | dsimp only
        exact ends_map (Rime.Keygen.leaves_mono (leaves_true _) fun _ _ a _ => ⟨a, rfl⟩)
      · rcases o with _ | jb
        · trivial
        · obtain ⟨b, rfl⟩ := ho _ rfl; trivial
    · trivial
  | step m r => exact hc.elim
  | start i => exact asks_map _ (unsigned_low _)
  | _ => exact asks_map _ (unsigned_low _)
theorem step_quietly {c : Call T} (hc : Quietly c) (t : St T) : stepR c t = step c t := by
  have u : Unsigned (served Spares.free c t.1) := by
    obtain e | ⟨n, o, q, rfl, e⟩ := served_cases (free := Spares.free) c t.1 <;> rw [e]
    exacts [unsigned_serve hc t.1, trivial]
  unfold stepR step; rw [serve_tracks u]

def renewS (i : Party G) : Option (Job G.W.identity β × Dig) → Low T (Option (Job G.W.identity β × Dig))
  | some (jb, g) => (·.map (·, g)) <$> renewJ i (some jb)
  | none => pure none
def steppedR (p : Description G) (m : ℕ) (i : Party G) (a : Run G) (r : Reply G) (t : St T) : Low T (Option (Message G) × St T) :=
  (todo p i a r).run.via (priv i) >>= fun y => drawn a.sigma y >>= fun j => renewS i j >>= settle t m i a r
theorem low_trackR (x : HonestParty G → Key) (p : Low T α) (L : Asked G) : (Shell.low p).serve (trackR x) L = (·, L) <$> p := by
  rw [serve_tracks (unsigned_low p), low_track]
theorem stepR_step (m : ℕ) (r : Reply G) (t : St T) : stepR (.step m r) t = if t.1.2.forged.isSome then pure (none, t) else
    (brought t.1.1 (.step m r)).run.via base >>= fun l => match spot t.1 l with
      | some f => pure (none, (t.1.1, { t.1.2 with forged := f }), t.2)
      | none => match t.1.1.description, t.1.1.runs[m]? with
        | some p, some (i, some a) => steppedR p m i a r t
        | _, _ => pure (none, t) := by
  unfold stepR; rw [served_eq (.step m r) nofun]; unfold Shell.serve
  simp only [Call.isOra, Bool.false_eq_true, false_or]
  split_ifs
  · rfl
  rw [serve_then, low_trackR, bind_map_left, _root_.map_bind]
  refine congrArg _ (funext fun l => ?_)
  dsimp only
  split
  · rename_i f e; simp only [e]; rfl
  rename_i e; simp only [e, work']
  split
  · rename_i p i a hp hi
    simp only [hp, hi]
    rw [serve_then, as, low_trackR, bind_map_left, _root_.map_bind, plan_priv, steppedR, LawfulMonad.bind_assoc]
    refine congrArg _ (funext fun y => congrArg _ (funext fun j => ?_))
    rw [serve_then, job_eqR, LawfulMonad.bind_assoc, _root_.map_bind]
    have tail (jj : Option (Job G.W.identity (Next G) × Dig)) (hj : (jj.map (·.2)).getD 0 = (j.map (·.2)).getD 0) :
        (fun u => (u.1.1, u.1.2, t.2.1, u.2)) <$> (pure (job t.2.1 (t.1.1.vk i) i (jj.map (·.1)) t.2.2) >>= fun o =>
          Prog.serve (trackR t.2.1) (do
            let y ← o.1.1.elim (as i (a.spill i r)) fun x => pure (some x.1)
            pure (y, { t.1.1 with description := some p, runs := t.1.1.runs.set m (i, o.1.1.bind (·.2)) }, { t.1.2 with
              signed := o.1.2 ++ t.1.2.signed
              past := o.1.1.elim t.1.2.past fun x => t.1.2.past.modify m fun q =>
                { q with steps := q.steps ++ [(a, r, x.1, (j.map (·.2)).getD 0)] } })) o.2) = settle t m i a r jj := by
      rw [pure_bind, serve_then, settle, ← hj, ← hp]
      dsimp only
      generalize job t.2.1 (t.1.1.vk i) i (jj.map (·.1)) t.2.2 = o
      rcases o with ⟨⟨_ | x, l'⟩, L'⟩
      · rw [Option.elim_none, Option.elim_none, as, low_trackR, bind_map_left, _root_.map_bind]; rfl
      · rfl
    rcases j with _ | ⟨jb, g⟩
    · exact tail none rfl
    · rcases jb with b | ⟨c, d, rnd, k⟩
      · exact tail (some (.done b, g)) rfl
      · by_cases h : Honest i
        · simp only [Option.map_some, renewJ, renewS, if_pos h]
          exact congrArg (Prog.draw _) (funext fun u => tail (some (.sign c d u k, g)) rfl)
        · simp only [Option.map_some, renewJ, renewS, if_neg h]
          exact tail (some (.sign c d rnd k, g)) rfl
  · rename_i no; split
    · rename_i p i a hp hi; exact (no p i a hp hi).elim
    · rfl
def awayed (t : St T) (x : Away G) (o : (Option x.Reply × List (Party G × Signed)) × Asked G) : Option x.Reply × St T :=
  (o.1.1, ({ t.1.1 with away := (x.root.bind Sum.getLeft?).toList ++ t.1.1.away }, { t.1.2 with signed := o.1.2 ++ t.1.2.signed }),
    t.2.1, o.2)
theorem step_away (j : Party G) (x : Away G) (t : St T) (hb : brought t.1.1 (.away j x) = pure []) : step (.away j x) t =
    if t.1.2.forged.isSome then pure (none, t) else if Honest j ∧ ∀ p ∈ t.1.1.description, x.root ≠ some (.inl p) then
      (planAway (t.1.1.vk j) x).run.via (priv j) >>= fun o => pure (awayed t x (job t.2.1 (t.1.1.vk j) j o t.2.2))
    else pure (none, t) := by
  obtain ⟨⟨s, g⟩, xs, L⟩ := t
  have sp : spot (T := T) (s, g) (some []) = none := rfl
  have hb' : (brought s (.away j x)).run.via base = pure (some []) := by rw [show brought s (.away j x) = pure [] from hb]; rfl
  have w : work' (.away j x) (s, g) = if Honest j ∧ ∀ p ∈ s.description, x.root ≠ some (.inl p) then
      (as j (planAway (s.vk j) x) >>= fun o => Job.run (s.vk j) j o >>= fun o' =>
        pure (o'.1, { s with away := (x.root.bind Sum.getLeft?).toList ++ s.away }, { g with signed := o'.2 ++ g.signed }))
      else pure (none, (s, g)) := rfl
  split_ifs with f c
  · unfold step; rw [served_eq (.away j x) nofun]; unfold Shell.serve
    rw [if_pos (.inr f)]; rfl
  all_goals
    unfold step; rw [served_eq (.away j x) nofun]; unfold Shell.serve
    rw [if_neg (by simpa [Call.isOra] using f), serve_then, hb', low_track, bind_map_left, _root_.map_bind]
    simp only [pure_bind, sp]
    rw [w]
  · rw [if_pos c, serve_then, as, low_track, bind_map_left, _root_.map_bind]
    refine congrArg _ (funext fun o => ?_)
    rw [serve_then, job_eq, pure_bind]; rfl
  · rw [if_neg c]; rfl

theorem stepR_away (j : Party G) (x : Away G) (t : St T) (hb : brought t.1.1 (.away j x) = pure []) : stepR (.away j x) t =
    if t.1.2.forged.isSome then pure (none, t) else if Honest j ∧ ∀ p ∈ t.1.1.description, x.root ≠ some (.inl p) then
      (planAway (t.1.1.vk j) x).run.via (priv j) >>= fun o => renewJ j o >>= fun o' =>
        pure (awayed t x (job t.2.1 (t.1.1.vk j) j o' t.2.2))
    else pure (none, t) := by
  obtain ⟨⟨s, g⟩, xs, L⟩ := t
  have sp : spot (T := T) (s, g) (some []) = none := rfl
  have hb' : (brought s (.away j x)).run.via base = pure (some []) := by rw [show brought s (.away j x) = pure [] from hb]; rfl
  have w : work' (.away j x) (s, g) = if Honest j ∧ ∀ p ∈ s.description, x.root ≠ some (.inl p) then
      (as j (planAway (s.vk j) x) >>= fun o => Job.run (s.vk j) j o >>= fun o' =>
        pure (o'.1, { s with away := (x.root.bind Sum.getLeft?).toList ++ s.away }, { g with signed := o'.2 ++ g.signed }))
      else pure (none, (s, g)) := rfl
  split_ifs with f c
  · unfold stepR; rw [served_eq (.away j x) nofun]; unfold Shell.serve
    rw [if_pos (.inr f)]; rfl
  all_goals
    unfold stepR; rw [served_eq (.away j x) nofun]; unfold Shell.serve
    rw [if_neg (by simpa [Call.isOra] using f), serve_then, hb', low_trackR, bind_map_left, _root_.map_bind]
    simp only [pure_bind, sp]
    rw [w]
  · rw [if_pos c, serve_then, as, low_trackR, bind_map_left, _root_.map_bind]
    refine congrArg _ (funext fun o => ?_)
    rw [serve_then, job_eqR]
    simp only [LawfulMonad.bind_assoc, pure_bind, _root_.map_bind]
    rfl
  · rw [if_neg c]; rfl

theorem hostR_read (att : Reading T V) (τ : ℕ → Reading T V) (c : Call T) (h : ∀ j x, c ≠ .away j x) (t : St T) :
    hostR att τ c t = readR att τ c t := by
  cases c <;> first | exact bind_pure (m := Prog _ V) _ | exact (h _ _ rfl).elim
theorem hostR_ack (att : Reading T V) (τ : ℕ → Reading T V) (j : Party G) (gid : Dig) (x : Key) (t : St T) :
    hostR att τ (.away j (.ack gid x)) t = sample (unif Key) >>= fun y => readR att τ (.away j (.ack gid y)) t :=
  congrArg (Prog.draw _) (funext fun _ => bind_pure (m := Prog Z V) _)
theorem hostR_round (att : Reading T V) (τ : ℕ → Reading T V) (j : Party G) (U : Trail G) (k n : ℕ) (e : Dig) (x : Key) (t : St T) :
    hostR att τ (.away j (.round U k n e x)) t = sample (unif Key) >>= fun y => readR att τ (.away j (.round U k n e y)) t :=
  congrArg (Prog.draw _) (funext fun _ => bind_pure (m := Prog Z V) _)
theorem hostR_close (att : Reading T V) (τ : ℕ → Reading T V) (j : Party G) (z : Root G) (U pub : Dig) (n : ℕ) (secret tail : Bytes)
    (x : Key) (t : St T) : hostR att τ (.away j (.certify z U pub n secret tail x)) t =
      sample (unif Key) >>= fun y => readR att τ (.away j (.certify z U pub n secret tail y)) t :=
  congrArg (Prog.draw _) (funext fun _ => bind_pure (m := Prog Z V) _)
theorem hostR_run (att : Reading T V) (τ : ℕ → Reading T V) (j : Party G) (z : Root G) (r : Key) (t : St T) :
    hostR att τ (.away j (.run z r)) t = pure (none, t) := rfl
theorem hostR_reopen (att : Reading T V) (τ : ℕ → Reading T V) (j : Party G) (z : Root G) (U pub : Dig) (n : ℕ) (b : Box)
    (x : G.W.identity.Sig) (t : St T) : hostR att τ (.away j (.reopen z U pub n b x)) t = readR att τ (.away j (.reopen z U pub n b x)) t :=
  bind_pure (m := Prog Z V) _
theorem read_quietly {c : Call T} (h : Quietly c) (t : St T) : readR call fresh c t = read call fresh c t := by
  unfold read readR; rw [step_quietly h]
theorem renewJ_via {Z' : Type} {V' : Z' → Type} (r : (z : Ora T ⊕ Cell G) → Prog Z' V' (Below T z)) (j : Party G)
    (o : Option (Job G.W.identity β)) : (renewJ (Z := Ora T ⊕ Cell G) (V := Below T) j o).via r = renewJ j o := by
  rcases o with _ | b | ⟨c, m, rnd, k⟩
  · rfl
  · rfl
  · simp only [renewJ]; split_ifs <;> rfl
theorem eqv_renew (j : Party G) (D : Low T (Option γ)) (sg : γ → Key → Job G.W.identity β) (hsg : ∀ d, ∃ c m k, ∀ y, sg d y = .sign c m y k)
    (K : Option (Job G.W.identity β) → Low T ρ) :
    Eqv (.draw (unif Key) fun y => D >>= fun d => K (d.map (sg · y)))
      (.draw (unif Key) fun y => D >>= fun d => renewJ j (d.map (sg · y)) >>= K) := by
  refine (eqv_swap _ _ _).trans (Eqv.trans ?_ (eqv_swap _ _ _).symm)
  refine Eqv.bind (Eqv.refl _) fun d => ?_
  rcases d with _ | d
  · exact Eqv.refl _
  · obtain ⟨c, m, k, h⟩ := hsg d
    simp only [Option.map_some, h]
    by_cases hj : Honest j
    · simp only [renewJ, if_pos hj]
      exact (eqv_const (unif Key) _).symm
    · simp only [renewJ, if_neg hj]
      exact Eqv.refl _
theorem step_eqv (m : ℕ) (r : Reply G) (t : St T) :
    Eqv (read call fresh (.step m r) t) (readR call fresh (.step m r) t) := by
  unfold read readR
  simp only [Call.isOra, Bool.false_eq_true, if_false, slot]
  rw [step_step, stepR_step]
  split_ifs
  · exact Eqv.refl _
  rw [Hop.via_bind, Hop.via_bind]
  refine Eqv.bind (Eqv.refl _) fun l => ?_
  cases spot t.1 l with
  | some f => exact Eqv.refl _
  | none =>
  dsimp only
  rcases t.1.1.description with _ | p
  · exact Eqv.refl _
  rcases t.1.1.runs[m]? with _ | ⟨i, _ | a⟩
  · exact Eqv.refl _
  · exact Eqv.refl _
  · dsimp only
    rw [stepped, steppedR, Hop.via_bind, Hop.via_bind]
    refine Eqv.bind (Eqv.refl _) fun y => ?_
    rcases y with _ | ⟨b | ⟨c, d, U, k⟩, g⟩
    · exact Eqv.refl _
    · exact Eqv.refl _
    · simp only [drawn, Hop.via_bind, LawfulMonad.bind_assoc, pure_bind]
      by_cases h : Honest i
      · simp only [renewS, renewJ, if_pos h]
        have hX : (base (T := T) (.h (.draw a.sigma U .sig))).via (fresh m) = sample (unif Key) := rfl
        simp only [hX, Hop.via_map, Rime.Keygen.via_sample, bind_map_left, Functor.map_map]
        exact (eqv_const (unif Key) _).symm
      · simp only [renewS, renewJ, if_neg h]
        exact Eqv.refl _
theorem step_ack (j : Party G) (gid : Dig) (y : Key) (t : St T) : step (.away j (.ack gid y)) t =
    if t.1.2.forged.isSome then pure (none, t) else if Honest j then
      (planAway (t.1.1.vk j) (.ack gid y)).run.via (priv j) >>= fun o => pure (awayed t (.ack gid y) (job t.2.1 (t.1.1.vk j) j o t.2.2))
    else pure (none, t) := by
  rw [step_away j _ t rfl]
  exact if_congr Iff.rfl rfl (if_congr ⟨fun k => k.1, fun h => ⟨h, fun _ _ => nofun⟩⟩ rfl rfl)
theorem stepR_ack (j : Party G) (gid : Dig) (y : Key) (t : St T) : stepR (.away j (.ack gid y)) t =
    if t.1.2.forged.isSome then pure (none, t) else if Honest j then
      (planAway (t.1.1.vk j) (.ack gid y)).run.via (priv j) >>= fun o => renewJ j o >>= fun o' =>
        pure (awayed t (.ack gid y) (job t.2.1 (t.1.1.vk j) j o' t.2.2))
    else pure (none, t) := by
  rw [stepR_away j _ t rfl]
  exact if_congr Iff.rfl rfl (if_congr ⟨fun k => k.1, fun h => ⟨h, fun _ _ => nofun⟩⟩ rfl rfl)
theorem away_ack (j : Party G) (gid : Dig) (x : Key) (t : St T) :
    Eqv (host call fresh (.away j (.ack gid x)) t) (hostR call fresh (.away j (.ack gid x)) t) := by
  rw [host_ack, hostR_ack]
  simp only [read, readR, Call.isOra, Bool.false_eq_true, if_false, slot, step_ack, stepR_ack]
  split_ifs with f c
  · exact Eqv.refl _
  · have e1 (y : Key) : ((planAway (T := T) (t.1.1.vk j) (.ack gid y)).run.via (priv j) >>= fun o =>
        pure (awayed t (.ack gid y) (job t.2.1 (t.1.1.vk j) j o t.2.2))).via (fresh 0) =
        (pure (some ()) : Low T _) >>= fun d => pure (awayed t (.ack gid 0) (job t.2.1 (t.1.1.vk j) j (d.map fun _ => Job.sign "ack" gid y id) t.2.2)) := by
      rfl
    have e2 (y : Key) : ((planAway (T := T) (t.1.1.vk j) (.ack gid y)).run.via (priv j) >>= fun o => renewJ j o >>= fun o' =>
        pure (awayed t (.ack gid y) (job t.2.1 (t.1.1.vk j) j o' t.2.2))).via (fresh 0) =
        (pure (some ()) : Low T _) >>= fun d => renewJ j (d.map fun _ => Job.sign "ack" gid y id) >>= fun o' =>
          pure (awayed t (.ack gid 0) (job t.2.1 (t.1.1.vk j) j o' t.2.2)) := by
      simp only [Hop.via_bind, renewJ_via]; rfl
    refine Eqv.trans (Eqv.of_eq (congrArg (Prog.draw (unif Key)) (funext e1)))
      (Eqv.trans ?_ (Eqv.of_eq (congrArg (Prog.draw (unif Key)) (funext e2))).symm)
    exact eqv_renew j (pure (some ())) (fun _ y => Job.sign "ack" gid y id) (fun _ => ⟨_, _, _, fun _ => rfl⟩)
      (fun o => pure (awayed t (.ack gid 0) (job t.2.1 (t.1.1.vk j) j o t.2.2)))
  · exact Eqv.refl _
theorem awayed_round (t : St T) (U : Trail G) (k n : ℕ) (e : Dig) (y : Key) (o) : awayed t (Away.round U k n e y) o = awayed t (Away.round U k n e 0) o := by
  cases U <;> rfl
theorem step_round (j : Party G) (U : Trail G) (k n : ℕ) (e : Dig) (y : Key) (t : St T) : step (.away j (Away.round U k n e y)) t =
    if t.1.2.forged.isSome then pure (none, t) else if Honest j ∧ ∀ p ∈ t.1.1.description, (Away.round U k n e 0).root ≠ some (.inl p) then
      (planAway (t.1.1.vk j) (Away.round U k n e y)).run.via (priv j) >>= fun o => pure (awayed t (Away.round U k n e y) (job t.2.1 (t.1.1.vk j) j o t.2.2))
    else pure (none, t) := by
  rw [step_away j _ t rfl]
  exact if_congr Iff.rfl rfl (if_congr (by cases U <;> exact Iff.rfl) rfl rfl)
theorem stepR_round (j : Party G) (U : Trail G) (k n : ℕ) (e : Dig) (y : Key) (t : St T) : stepR (.away j (Away.round U k n e y)) t =
    if t.1.2.forged.isSome then pure (none, t) else if Honest j ∧ ∀ p ∈ t.1.1.description, (Away.round U k n e 0).root ≠ some (.inl p) then
      (planAway (t.1.1.vk j) (Away.round U k n e y)).run.via (priv j) >>= fun o => renewJ j o >>= fun o' =>
        pure (awayed t (Away.round U k n e y) (job t.2.1 (t.1.1.vk j) j o' t.2.2))
    else pure (none, t) := by
  rw [stepR_away j _ t rfl]
  exact if_congr Iff.rfl rfl (if_congr (by cases U <;> exact Iff.rfl) rfl rfl)
theorem plan_round (vk : Option G.W.identity.VK) (U : Trail G) (k n : ℕ) (e : Dig) (y : Key) :
    planAway (T := T) vk (Away.round U k n e y) = (fun d : Dig => Job.sign "round" d y id) <$> (U.value >>= fun v => H (T := T) (.round v k n e)) := by
  simp only [planAway, _root_.map_bind, Functor.map_map, bind_pure_comp]
theorem away_round (j : Party G) (U : Trail G) (k n : ℕ) (e : Dig) (x : Key) (t : St T) :
    Eqv (host call fresh (.away j (Away.round U k n e x)) t) (hostR call fresh (.away j (Away.round U k n e x)) t) := by
  rw [host_round, hostR_round]
  simp only [read, readR, Call.isOra, Bool.false_eq_true, if_false, slot, step_round, stepR_round]
  split_ifs with f c
  · exact Eqv.refl _
  · have e1 (y : Key) : ((planAway (T := T) (t.1.1.vk j) (Away.round U k n e y)).run.via (priv j) >>= fun o =>
        pure (awayed t (Away.round U k n e y) (job t.2.1 (t.1.1.vk j) j o t.2.2))).via (fresh 0) =
        ((U.value >>= fun v => H (T := T) (.round v k n e)).run.via (priv j)).via (fresh 0) >>= fun d =>
          pure (awayed t (Away.round U k n e 0) (job t.2.1 (t.1.1.vk j) j (d.map fun d : Dig => Job.sign "round" d y id) t.2.2)) := by
      rw [plan_round, OptionT.run_map]; simp only [Hop.via_bind, Hop.via_map, bind_map_left, Hop.via_pure, awayed_round]
    have e2 (y : Key) : ((planAway (T := T) (t.1.1.vk j) (Away.round U k n e y)).run.via (priv j) >>= fun o => renewJ j o >>= fun o' =>
        pure (awayed t (Away.round U k n e y) (job t.2.1 (t.1.1.vk j) j o' t.2.2))).via (fresh 0) =
        ((U.value >>= fun v => H (T := T) (.round v k n e)).run.via (priv j)).via (fresh 0) >>= fun d => renewJ j (d.map fun d : Dig => Job.sign "round" d y id) >>= fun o' =>
          pure (awayed t (Away.round U k n e 0) (job t.2.1 (t.1.1.vk j) j o' t.2.2)) := by
      rw [plan_round, OptionT.run_map]; simp only [Hop.via_bind, Hop.via_map, bind_map_left, Hop.via_pure, renewJ_via, awayed_round]
    refine Eqv.trans (Eqv.of_eq (congrArg (Prog.draw (unif Key)) (funext e1)))
      (Eqv.trans ?_ (Eqv.of_eq (congrArg (Prog.draw (unif Key)) (funext e2))).symm)
    exact eqv_renew j _ (fun (d : Dig) y => Job.sign "round" d y id) (fun _ => ⟨_, _, _, fun _ => rfl⟩)
      (fun o => pure (awayed t (Away.round U k n e 0) (job t.2.1 (t.1.1.vk j) j o t.2.2)))
  · exact Eqv.refl _
theorem awayed_close (t : St T) (z : Root G) (U pub : Dig) (n : ℕ) (secret tail : Bytes) (y : Key) (o) : awayed t (Away.certify z U pub n secret tail y) o = awayed t (Away.certify z U pub n secret tail 0) o := by
  cases z <;> rfl
theorem step_close (j : Party G) (z : Root G) (U pub : Dig) (n : ℕ) (secret tail : Bytes) (y : Key) (t : St T) : step (.away j (Away.certify z U pub n secret tail y)) t =
    if t.1.2.forged.isSome then pure (none, t) else if Honest j ∧ ∀ p ∈ t.1.1.description, (Away.certify z U pub n secret tail 0).root ≠ some (.inl p) then
      (planAway (t.1.1.vk j) (Away.certify z U pub n secret tail y)).run.via (priv j) >>= fun o => pure (awayed t (Away.certify z U pub n secret tail y) (job t.2.1 (t.1.1.vk j) j o t.2.2))
    else pure (none, t) := by
  rw [step_away j _ t rfl]
  exact if_congr Iff.rfl rfl (if_congr (by cases z <;> exact Iff.rfl) rfl rfl)
theorem stepR_close (j : Party G) (z : Root G) (U pub : Dig) (n : ℕ) (secret tail : Bytes) (y : Key) (t : St T) : stepR (.away j (Away.certify z U pub n secret tail y)) t =
    if t.1.2.forged.isSome then pure (none, t) else if Honest j ∧ ∀ p ∈ t.1.1.description, (Away.certify z U pub n secret tail 0).root ≠ some (.inl p) then
      (planAway (t.1.1.vk j) (Away.certify z U pub n secret tail y)).run.via (priv j) >>= fun o => renewJ j o >>= fun o' =>
        pure (awayed t (Away.certify z U pub n secret tail y) (job t.2.1 (t.1.1.vk j) j o' t.2.2))
    else pure (none, t) := by
  rw [stepR_away j _ t rfl]
  exact if_congr Iff.rfl rfl (if_congr (by cases z <;> exact Iff.rfl) rfl rfl)
theorem plan_close (vk : Option G.W.identity.VK) (z : Root G) (U pub : Dig) (n : ℕ) (secret tail : Bytes) (y : Key) :
    planAway (T := T) vk (Away.certify z U pub n secret tail y) = (fun d : Dig × Dig × B (32 * G.width) => Job.sign "certify" d.1 y fun s => (d.2.1, d.2.2, s)) <$> (z.value >>= fun v => H (T := T) (.group v U pub) >>= fun gid => H (.mac 0 gid n secret) >>= fun mac =>
          H (.box 0 mac) >>= fun pad => (·, mac, pad) <$> H (.certify gid n (xorBytes secret pad.bytes ++ tail, mac))) := by
  simp only [planAway, _root_.map_bind, Functor.map_map, bind_pure_comp]
theorem away_close (j : Party G) (z : Root G) (U pub : Dig) (n : ℕ) (secret tail : Bytes) (x : Key) (t : St T) :
    Eqv (host call fresh (.away j (Away.certify z U pub n secret tail x)) t) (hostR call fresh (.away j (Away.certify z U pub n secret tail x)) t) := by
  rw [host_close, hostR_close]
  simp only [read, readR, Call.isOra, Bool.false_eq_true, if_false, slot, step_close, stepR_close]
  split_ifs with f c
  · exact Eqv.refl _
  · have e1 (y : Key) : ((planAway (T := T) (t.1.1.vk j) (Away.certify z U pub n secret tail y)).run.via (priv j) >>= fun o =>
        pure (awayed t (Away.certify z U pub n secret tail y) (job t.2.1 (t.1.1.vk j) j o t.2.2))).via (fresh 0) =
        ((z.value >>= fun v => H (T := T) (.group v U pub) >>= fun gid => H (.mac 0 gid n secret) >>= fun mac =>
          H (.box 0 mac) >>= fun pad => (·, mac, pad) <$> H (.certify gid n (xorBytes secret pad.bytes ++ tail, mac))).run.via (priv j)).via (fresh 0) >>= fun d =>
          pure (awayed t (Away.certify z U pub n secret tail 0) (job t.2.1 (t.1.1.vk j) j (d.map fun d : Dig × Dig × B (32 * G.width) => Job.sign "certify" d.1 y fun s => (d.2.1, d.2.2, s)) t.2.2)) := by
      rw [plan_close, OptionT.run_map]; simp only [Hop.via_bind, Hop.via_map, bind_map_left, Hop.via_pure, awayed_close]
    have e2 (y : Key) : ((planAway (T := T) (t.1.1.vk j) (Away.certify z U pub n secret tail y)).run.via (priv j) >>= fun o => renewJ j o >>= fun o' =>
        pure (awayed t (Away.certify z U pub n secret tail y) (job t.2.1 (t.1.1.vk j) j o' t.2.2))).via (fresh 0) =
        ((z.value >>= fun v => H (T := T) (.group v U pub) >>= fun gid => H (.mac 0 gid n secret) >>= fun mac =>
          H (.box 0 mac) >>= fun pad => (·, mac, pad) <$> H (.certify gid n (xorBytes secret pad.bytes ++ tail, mac))).run.via (priv j)).via (fresh 0) >>= fun d => renewJ j (d.map fun d : Dig × Dig × B (32 * G.width) => Job.sign "certify" d.1 y fun s => (d.2.1, d.2.2, s)) >>= fun o' =>
          pure (awayed t (Away.certify z U pub n secret tail 0) (job t.2.1 (t.1.1.vk j) j o' t.2.2)) := by
      rw [plan_close, OptionT.run_map]; simp only [Hop.via_bind, Hop.via_map, bind_map_left, Hop.via_pure, renewJ_via, awayed_close]
    refine Eqv.trans (Eqv.of_eq (congrArg (Prog.draw (unif Key)) (funext e1)))
      (Eqv.trans ?_ (Eqv.of_eq (congrArg (Prog.draw (unif Key)) (funext e2))).symm)
    exact eqv_renew j _ (fun (d : Dig × Dig × B (32 * G.width)) y => Job.sign "certify" d.1 y fun s => (d.2.1, d.2.2, s)) (fun _ => ⟨_, _, _, fun _ => rfl⟩)
      (fun o => pure (awayed t (Away.certify z U pub n secret tail 0) (job t.2.1 (t.1.1.vk j) j o t.2.2)))
  · exact Eqv.refl _
theorem host_eqv (c : Call T) (t : St T) : Eqv (host call fresh c t) (hostR call fresh c t) := by
  have quiet {c : Call T} (h : Quietly c) (h' : ∀ j x, c ≠ .away j x) : Eqv (host call fresh c t) (hostR call fresh c t) := by
    rw [host_read _ _ _ h', hostR_read _ _ _ h', read_quietly h]; exact Eqv.refl _
  cases c with
  | ora z => exact quiet (c := .ora z) trivial nofun
  | name p => exact quiet (c := .name p) trivial nofun
  | start i => exact quiet (c := .start i) trivial nofun
  | recover i r => exact quiet (c := .recover i r) trivial nofun
  | request n l x => exact quiet (c := .request n l x) trivial nofun
  | spare n o q => exact quiet (c := .spare n o q) trivial nofun
  | adopt r q l => exact quiet (c := .adopt r q l) trivial nofun
  | step m r => rw [host_read _ _ (.step m r) nofun, hostR_read _ _ (.step m r) nofun]; exact step_eqv m r t
  | away j x =>
    cases x with
    | run z r => rw [host_run, hostR_run]; exact Eqv.refl _
    | reopen z U pub n b s =>
      rw [host_reopen, hostR_reopen, read_quietly (c := .away j (.reopen z U pub n b s)) trivial]; exact Eqv.refl _
    | ack gid y => exact away_ack j gid y t
    | round U k n e y => exact away_round j U k n e y t
    | certify z U pub n secret tail y => exact away_close j z U pub n secret tail y t
theorem redraws : Redraws := fun _ _ i A => chance_of_eqv i A host_eqv
end Rime.Estimates.Repair.Still.Identity
