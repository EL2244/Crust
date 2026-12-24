import Gyre.Records.Proof.Seats
import Gyre.Records.Proof.FollowFrame
/-! # Steps that change one process -/
noncomputable section
namespace Gyre.Records
open Common Gyre.Circuit Classical Finset Function
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Suite Note Ext header Coins gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask Act Bounded luck rowsOf dealt program slice pointsOf node tape)
open Gyre.Keyed (Key Nil closed Digest Long spread start inlay)
variable {p : Setup} {π : Primitives} {g : Whole p π} {z : Seeds p.N π} {keys : ℕ → Party p → Key} {ω : Coins p} {gf : ℕ → Party p → Vec 5 Fq}
  {enc : Text p π → Bytes} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {s s' u : Shadow p π} {t t₁ : Reshare.State p} {α : Type}

theorem dealer_put {st : State p π} {n : ℕ} {x y : Proc p π} (hx : u.state.procs[n]? = some x) (e : st.procs = u.state.procs.set n y)
    (k : x.Keeps y) : (u.on st).dealer = u.dealer := by
  funext sid i; simp only [Shadow.dealer, Shadow.on, e]
  cases sid.2 i with
  | none => rfl
  | some m =>
    simp only [Option.bind_some]
    by_cases c : n = m
    · subst c; rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1, hx]
      simp only [Option.filter, k.party, k.job, k.members]; split <;> simp [k.out, k.own]
    · rw [List.getElem?_set_ne c]
theorem Shows.congr {D D'} (h : Shows D s) (e : u.dealer = s.dealer) (w : Wider s u) (k : u.known = s.known) (d : ∀ y, D y → D' y) :
    Shows D' u := fun sid i y hy => by
  rw [e] at hy; obtain ⟨c, a, ha, r⟩ := h sid i y hy; exact ⟨c, a, w.sid ha, fun l hl => (r l (k ▸ hl)).imp id (d _)⟩
theorem Tied.put (T : TiedAt g z (widthOf Γ H E) ω gf enc s s' t) (m : Moved g s u) {st st' : State p π} {n : ℕ} {x y : Proc p π}
    (hx : s.state.procs[n]? = some x) (e : st.procs = s.state.procs.set n y) (good : Good (reader g z (widthOf Γ H E) ω gf) enc st (u.on st))
    (k : x.Keeps y) (bare : Dressed st' st) {y'} (e' : t₁.procs = t.procs.set n y') (dis : t₁.disclosed = t.disclosed)
    (me : Wider s (u.on st) → ∃ a W, Mirrors g ω (u.on st) t₁ n y a W) (old : ∀ c ∈ t.said, c ∈ t₁.said)
    (new : Wider s (u.on st) → ∀ c ∈ t₁.said, c ∈ t.said ∨ ∃ M, y.members = some M ∧ y.party = c.1 ∧
      trSid (u.on st) (y.job, M.1) = some c.2.1 ∧ ∃ b ∈ y.said, trClaim (u.on st) (y.job, M.1) b = some c.2.2)
    (disk : Wider s (u.on st) →
      List.Forall₂ (fun a b => a.1 = b.1 ∧ trName (u.on st) a.2.1 = some b.2.1 ∧ a.2.2 = b.2.2) st.disk t₁.disk)
    (first : Wider s (u.on st) → List.Forall₂
      (fun a b => trSid (u.on st) a.1 = some b.1 ∧ trView (u.on st) a.1 a.2.1 = some b.2.1 ∧ a.2.2 = b.2.2) st.first t₁.first)
    (ls : s.state.seeds <+: st.seeds := by exact List.prefix_rfl)
    (ld : s.state.disk <+: st.disk := by first | exact List.prefix_rfl | exact List.prefix_append ..) :
    TiedAt g z (widthOf Γ H E) ω gf enc (u.on st) (u.on st') t₁ := by
  have l := k.later hx e ls ld
  have w : Wider s (u.on st) := wider_of_later m.entries l
  have lt := (List.getElem?_eq_some_iff.1 hx).1
  have hy : st.procs[n]? = some y := by rw [e, List.getElem?_set_self lt]
  refine T.update (u := u.on st) (n := n) m.entries l m.listed
    (T.shows.congr ((dealer_put (m.state ▸ hx) (m.state ▸ e) k).trans m.dealer) w m.known fun _ h => by unfold Disclosed; rwa [dis])
    good bare (fun j c => ⟨by show st.procs[j]? = _; rw [e, List.getElem?_set_ne c.symm], by rw [e', List.getElem?_set_ne c.symm],
      congrFun m.items j, congrFun m.known j, fun h => m.opened ▸ h⟩) (by show _ = st.procs.length; rw [e, e']; simp [T.length])
    (fun y₀ h => by obtain rfl : y = y₀ := Option.some.inj (hy.symm.trans h); exact me w) old
    (fun c hc => (new w c hc).imp id fun ⟨M, h⟩ => ⟨y, M, hy, h⟩) (disk w) (first w) fun _ h => .inl (m.opened ▸ h)
/-- A move that changes no process. -/
theorem Tied.side (T : TiedAt g z (widthOf Γ H E) ω gf enc s s' t) (m : Moved g s u) {st st' : State p π} (e : st.procs = s.state.procs)
    (f : st.first = s.state.first) (good : Good (reader g z (widthOf Γ H E) ω gf) enc st (u.on st)) (l : s.state.Later st) (bare : Dressed st' st)
    {d} (disk : Wider s (u.on st) →
      List.Forall₂ (fun a b => a.1 = b.1 ∧ trName (u.on st) a.2.1 = some b.2.1 ∧ a.2.2 = b.2.2) st.disk d) :
    TiedAt g z (widthOf Γ H E) ω gf enc (u.on st) (u.on st') { t with disk := d } := by
  have w : Wider s (u.on st) := wider_of_later m.entries l
  have dl : (u.on st).dealer = s.dealer := by funext a b; simp only [Shadow.dealer, Shadow.on, e]
  refine T.update (u := u.on st) (n := s.state.procs.length) m.entries l m.listed (T.shows.congr dl w m.known fun _ h => h) good bare
    (fun j _ => ⟨congrArg (·[j]?) e, rfl, congrFun m.items j, congrFun m.known j, fun h => m.opened ▸ h⟩) (T.length.trans (congrArg _ e.symm))
    (fun y hy => by have : st.procs[s.state.procs.length]? = some y := hy; rw [e] at this; simp at this) (fun _ h => h) (fun _ h => .inl h)
    (disk w) (show List.Forall₂ _ st.first _ from f ▸ T.firstW w) fun _ h => .inl (m.opened ▸ h)
theorem on_self (m : Moved g s u) : u.on s.state = u := by rw [← m.state]; rfl
theorem Tied.stay (T : TiedAt g z (widthOf Γ H E) ω gf enc s s' t) (m : Moved g s u) (good : Good (reader g z (widthOf Γ H E) ω gf) enc s.state (u.on s.state)) :
    TiedAt g z (widthOf Γ H E) ω gf enc (u.on s.state) (u.on s'.state) t := by rw [on_self m] at *; exact T.moved m good
/-- A mirror after the process has changed in parts that dealing does not set. -/
theorem Mirrors.step {n x y a W W'} (r : Mirrors g ω s t n x a W) (w : Wider s u) (i : u.items = s.items) (kn : u.known = s.known)
    (o : u.opened = s.opened) (k : x.Keeps y) (old : ∀ c ∈ t.said, c ∈ t₁.said)
    (pr : t₁.procs[n]? = some ⟨x.party, a, x.members.map (·.1), W', y.halted, ownIdeal x⟩) (fresh : y.script = none → W' = [])
    (pts : y.points = x.points) (ks : y.keys = x.keys)
    (sc : y.script = x.script ∧ W' = W ∨ ∃ V ∈ x.script, ∃ e, y.script = some (V.push e) ∧ W' = W ++ [e])
    (sd : ∀ M ∈ x.members, ∀ c ∈ y.said, c ∈ x.said ∨ ∃ c' ∈ trClaim u (x.job, M.1) c, (x.party, (a, M.1), c') ∈ t₁.said)
    (hl : x.halted → y.halted) (vt : .vote ∈ y.said → .vote ∈ x.said ∨ y.halted := by exact .inl) : Mirrors g ω u t₁ n y a W' := by
  have r' := r.wider (t₁ := { t₁ with procs := t.procs }) w rfl (congrFun i n) (congrFun kn n) (fun h => o ▸ h) old
  refine ⟨k.job ▸ r'.task, by rw [pr, k.party, k.members, ownIdeal, ownIdeal, k.members, k.own, k.job], fresh,
    by rw [k.members, k.own, k.job, k.party, k.out, k.mine]; exact r'.dealt, fun V hV M hM => ?_, fun M hM c hc => ?_,
    fun h => (vt h).elim (fun h => hl (r.voted h)) id, fun h M hM => ?_⟩
  · rw [k.members] at hM; rw [k.job, k.party, pts, ks]
    rcases sc with ⟨a, rfl⟩ | ⟨V₀, h₀, e, a, rfl⟩
    · exact r'.script V (a ▸ hV) M hM
    · rw [a] at hV; cases hV
      obtain ⟨b, c, h', rfl, d⟩ := r'.script V₀ h₀ M hM
      exact ⟨trView_push e b, c, h', rfl, d⟩
  · rw [k.members] at hM; rw [k.job, k.party]
    exact (sd M hM c hc).elim (r'.said M hM c) id
  · rw [k.members] at hM; obtain ⟨a, b, c⟩ := r'.opened h M hM; exact ⟨hl a, k.said _ b, k.job ▸ c⟩
theorem host_other {mv : Move p π} (h : mv.kind ≠ 3) : lft g (hostSim z keys ω gf enc Γ H E (.inr mv)) s = lft g (driveSim z ω gf enc Γ H E mv) s := by
  cases mv <;> first | rfl | exact absurd rfl h
theorem sieve_kind (a : State p π) (mv) : (sieve a mv).kind = mv.kind := by
  unfold sieve; split
  · split <;> rfl
  · rfl
theorem sieved_kind (mv) : (sieved s mv).kind = mv.kind := by unfold sieved; split; rfl; exact sieve_kind ..
section
variable (inj : Injective enc) (T : TiedAt g z (widthOf Γ H E) ω gf enc s s' t) {mv : Move p π} (hk : mv.kind ≠ 3) (ha : ahead mv = pure ())
  (hd : ∀ n τ, mv ≠ .disclose n τ) {core : Code p π α} {fL fR : α → Sent p π × State p π}
  (eL : drive enc Γ H E (sieved s mv) s.state = fL <$> core) (eR : drive enc Γ H E (sieved s mv) s'.state = fR <$> core) (calm : Calm core)
include inj T hk ha hd eL eR calm
theorem step_after {mv' : Reshare.Move p} (fin : ∀ a u, Moved g s u → (reader g z (widthOf Γ H E) ω gf).Runs core s a u →
      Good (reader g z (widthOf Γ H E) ω gf) enc (fL a).2 (u.on (fL a).2) → ¬ u.Bad → (fL a).1 = (fR a).1 ∧ TiedAt g z (widthOf Γ H E) ω gf enc (u.on (fL a).2) (u.on (fR a).2)
        (if (fR a).2.procs ≠ s'.state.procs then (idealOn g ω Γ H E mv' t).2 else t)) :
    Coupled (Goal g z (widthOf Γ H E) ω gf enc) 1 0 (lft g (hostSim z keys ω gf enc Γ H E (.inr mv)) s) (rgt g ω Γ H E (after z enc Γ H E mv mv') (s', t)) := by
  rw [host_other hk]; unfold driveSim after; rw [lft_get, ha, pure_bind, lft_bind, rgt_bind]
  refine coupled_bind (couple_shadowed inj T (sieved_kind mv ▸ hk) eL eR calm) ?_
  rintro _ _ ⟨a, u, rfl, rfl, m, run, G, -⟩
  dsimp only; rw [lft_modify, if_neg (fun h => by cases mv <;> first | exact hd _ _ rfl | cases h.1)]
  by_cases b : u.Bad
  · exact coupled_left _ fun y hy => by cases (PMF.mem_support_pure_iff ..).1 hy; exact b
  obtain ⟨e, f⟩ := fin a u m run G b
  split <;> rename_i c
  · rw [rgt_bind, rgt_ideal, PMF.pure_bind]; rw [if_pos c] at f; exact Coupled.pure (.inr ⟨e, f⟩)
  · rw [if_neg c] at f; exact Coupled.pure (.inr ⟨e, f⟩)
theorem step_plain (fin : ∀ a u, Moved g s u → Good (reader g z (widthOf Γ H E) ω gf) enc (fL a).2 (u.on (fL a).2) →
      (fL a).1 = (fR a).1 ∧ TiedAt g z (widthOf Γ H E) ω gf enc (u.on (fL a).2) (u.on (fR a).2) t) :
    Coupled (Goal g z (widthOf Γ H E) ω gf enc) 1 0 (lft g (hostSim z keys ω gf enc Γ H E (.inr mv)) s)
      (rgt g ω Γ H E (Prod.fst <$> shadowed z enc Γ H E mv) (s', t)) := by
  rw [host_other hk]; unfold driveSim; rw [lft_get, ha, pure_bind, lft_bind, rgt_map, ← PMF.bind_pure_comp]
  refine coupled_bind (couple_shadowed inj T (sieved_kind mv ▸ hk) eL eR calm) ?_
  rintro _ _ ⟨a, u, rfl, rfl, m, run, G, -⟩
  dsimp only; rw [lft_modify, if_neg (fun h => by cases mv <;> first | exact hd _ _ rfl | cases h.1)]
  exact Coupled.pure (.inr (fin a u m G))
end
namespace Calm
variable {β : Type}
theorem pure (a : α) : Calm (pure a : Code p π α) := trivial
theorem bind {c : Code p π α} {f : α → Code p π β} (h : Calm c) (hf : ∀ a, Calm (f a)) : Calm (c >>= f) := Path.bind h fun a _ => hf a
theorem map {c : Code p π α} (f : α → β) (h : Calm c) : Calm (f <$> c) := Path.map h fun _ _ => trivial
theorem use (x : Service p.N π) : Calm (use x : Code p π _) := ⟨trivial, fun _ _ => trivial⟩
theorem ask (x : In p π) (h : calm (.inr x)) : Calm (ask x) := ⟨h, fun _ _ => trivial⟩
theorem closed (c : Prog Empty Nil α) : Calm (closed c : Code p π α) := Path.closed c
theorem signedBy (i m a) : Calm (signedBy enc i m a) := by cases a; exact pure _; exact use _
theorem linkTo (σ : Drawn p π) (a i u ek) : Calm (linkTo σ a i u ek) :=
  linkTo_ind (P := Calm) (pure _) (fun _ _ => use _) (fun _ _ => use _) ..
theorem checkRecord (u) (R : Record p π) (links) : Calm (checkRecord enc u R links) := map _ (Path.each' fun _ => signedBy ..)
theorem reach (σ) (x : Proc p π) (R) : Calm (reach σ x R) := map _ (Path.each' fun _ => by split; exacts [linkTo .., pure _])
theorem tagsOn (x : Proc p π) (sid y) : Calm (tagsOn x sid y) := Path.each' fun l => by
  cases x.keys l; exact pure _; exact bind (ask _ (by trivial)) fun _ => map _ (ask _ (by trivial))
theorem valid (x : Proc p π) (sid y τ) : Calm (valid enc x sid y τ) := map _ (Path.each' fun i => by
  split; exact bind (ask _ (by trivial)) fun _ => map _ (ask _ (by trivial)); exact signedBy ..; exact pure _)
end Calm
end Gyre.Records
