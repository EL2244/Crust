import RobustTables.Proof.Ahead.Feigned.Plan

/-! # The moves on an audited attempt -/
noncomputable section
namespace RobustTables.Ahead.Feigned
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open RobustTables.After (Hasher Gives)
open Pairs (gives_seq gives_map gives_each)
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {ν : Shares → PMF Pair} {key : Key} {τ : Type} {h : Hasher τ} {g : Values X} {ε : ℝ}
namespace Audit

theorem far_eq (x : X.Move) (nl : ∀ j b, x ≠ .lock j b) (s : Far X τ) : far C C' Q ν key h g (.inr x) s =
    (lawWith (aheadBy C C' Q ν key h g) (aheadMove C C' x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2) := by
  cases x with
  | lock j b => exact (nl _ _ rfl).elim
  | _ => rfl
/-- An audited attempt is made. -/
theorem made {F : X.Front} {W V j a} (ok : X.Ok ε) (i : Inv C C' key g F W V) (c : F.Audits j a) : .attempt a ∈ W.desk.book.made :=
  i.base.made _ ((i.base.locked j _ (.inr (.inr c.1))).2.2 _ (((ok.items _).2 _).2 rfl))
/-- The reveal of an audited attempt gives its nonce and mask. -/
theorem by_audited {G : X.Grove} {W V t G' U j a} (ok : X.Ok ε) (i : Inv C C' key g G.front W V) (e : Tie g (G, W, V, t) (G', (U, W, V), t))
    (c : G.front.Audits j a) : lawWith (aheadBy C C' Q ν key h g) (audited a) ((U, W, V), t) =
      .pure (((V.nonces a).x, (V.nonces a).mask), ({ U with shown := insert (.attempt a) U.shown }, W, V), t) := by
  have n : .attempt a ∉ U.used := fun u => by
    obtain ⟨K, k, b⟩ := (e.used _ u).2 a rfl
    obtain ⟨K', k', d⟩ := c.2
    exact b (Option.some.inj (k'.symm.trans k) ▸ d)
  rw [audited, lawWith_map, by_reveal, PMF.pure_map, Spare.reveal, if_pos ⟨made ok i c, n, nofun⟩]
  rfl
/-- The Commit at the true values. -/
def formAt (C' : Finset p.Party) (key : Key) (g : Values X) (F : X.Front) (V : Vault p) (a : Name) (j : p.Party) : Sent :=
  shaped C' key F V a j (tableAt g (.noise a j (keysAt g a (.inl j)) (centres C' F V a j)))
    fun l => if l ∈ (members a).erase j then tableAt g (.pad a s(j, l) (keysAt g a (.inr s(j, l)))) else 0
theorem ev_form (F : X.Front) (V a j) : ev C ν g (form C' key F V a j) = .pure (formAt C' key g F V a j) := by
  rw [form, ev_seq, ev_noise, PMF.pure_bind, ev_seq, ev_each (v := fun l => if l ∈ (members a).erase j then
    tableAt g (.pad a s(j, l) (keysAt g a (.inr s(j, l)))) else 0) fun l => by split_ifs <;> rfl, PMF.pure_bind]
  rfl
theorem by_remake (F : X.Front) (V : Vault p) (a j) : Gives (aheadBy C C' Q ν key h g)
    (remake drawnEarly key.1.2 a j (claimed C' (F.at' (some (.attempt a))) a (V.nonces a).x (V.nonces a).mask (keysAt g a) j)) (formAt C' key g F V a j) :=
  fun u => by
    rw [remake, gives_seq (by_early _), gives_seq (gives_each (v := fun l => if l ∈ (members a).erase j then
      tableAt g (.pad a s(j, l) (keysAt g a (.inr s(j, l)))) else 0) fun l => ?_)]
    · rfl
    · split_ifs with c
      · rw [show (claimed C' (F.at' (some (.attempt a))) a (V.nonces a).x (V.nonces a).mask (keysAt g a) j).keys l = _ from if_pos c]; exact by_early _
      · exact fun _ => rfl
end Audit
open Audit

theorem matches_audit (ok : X.Ok ε) (j a) : Matches C C' Q ν key h g (.audit j a) := by
  rintro ⟨G, W, V, t⟩ ⟨G', ⟨U, W', V'⟩, t'⟩ i e
  obtain rfl : W' = W := e.held
  obtain rfl : V' = V := e.vault
  obtain rfl : t' = t := e.hash
  have au : G'.front.Audits j a = G.front.Audits j a := by rw [show G'.front = _ from e.front]; rfl
  have at' : G'.front.at' = G.front.at' := by rw [show G'.front = _ from e.front]; rfl
  rw [far_eq _ fun _ _ e => by cases e]
  simp only [near, Ahead.beside, host, aheadMove, au, at']
  split_ifs with c
  swap
  · rw [lawWith_pure, PMF.pure_map]; exact Coupled.pure ⟨rfl, fun _ => e⟩
  have A : (W'.toCore.still.desk.setting []).A = key.1.2 := by
    have : W'.desk.book.key = some key.pub := i.keyed.resolve_left fun u => by
      have := made ok i c.1
      rw [i.bare u] at this; exact this
    show (W'.desk.book.key.map (·.1.2)).getD 0 = _
    rw [this]; rfl
  have s : (G'.front.formed j a).1 = saltAt g j a := e.salt j a (.inr (.inr c.1.1)) c.2
  rw [ev_seq, ev_keys, PMF.pure_bind, ev_seq, ev_form, PMF.pure_bind, ev_map, leave, ev_map, ev_salt, PMF.pure_map, PMF.pure_map,
    lawWith_seq, by_core, PMF.pure_bind, lawWith_seq, by_audited ok i e c.1, PMF.pure_bind, gives_seq (by_keys a), A, gives_seq (by_remake _ _ _ _),
    lawWith_pure, PMF.pure_map]
  refine Coupled.pure ⟨by rw [s], fun w => e.grow w (fun _ _ e => by cases e) e.front rfl e.leaf ?_ rfl rfl rfl (fun _ => .inl) fun y u =>
    u.elim (fun u => .inr (.inr ⟨a, u, c.1.2⟩)) .inl⟩
  show update G'.set _ _ = update G.set _ _
  rw [s, show G'.set = G.set from e.set, show G'.leaf = G.leaf from e.leaf]

theorem matches_sums (ok : X.Ok ε) (j a u) : Matches C C' Q ν key h g (.sums j a u) := by
  rintro ⟨G, W, V, t⟩ ⟨⟨F', L', T'⟩, ⟨U, W', V'⟩, t'⟩ i e
  obtain rfl : W' = W := e.held
  obtain rfl : V' = V := e.vault
  obtain rfl : t' = t := e.hash
  obtain ⟨m, rfl⟩ : ∃ m, F' = { G.front with formed := m } := ⟨_, e.front⟩
  rw [far_eq _ fun _ _ e => by cases e]
  simp only [near, Ahead.beside, host, aheadMove]
  by_cases c : G.front.Audits j a ∧ (j, a) ∉ G.front.summed
  swap
  · rw [if_neg c]; erw [if_neg c]; rw [lawWith_pure, PMF.pure_map]; exact Coupled.pure ⟨rfl, fun _ => e⟩
  rw [if_pos c]; erw [if_pos c]
  rw [ev_seq, ev_keys, PMF.pure_bind, ev_seq, ev_ask, PMF.pure_bind, lawWith_seq, by_audited ok i e c.1, PMF.pure_bind, gives_seq (by_keys a),
    gives_seq (by_early _), lawWith_pure, PMF.pure_map]
  exact Coupled.pure ⟨rfl, fun w => e.grow w (fun _ _ e => by cases e) rfl rfl e.leaf e.set rfl rfl rfl (fun _ => .inl) fun y u =>
    u.elim (fun u => .inr (.inr ⟨a, u, c.1.2⟩)) .inl⟩

theorem matches_single (j a) : Matches C C' Q ν key h g (.single j a) := by
  rintro ⟨G, W, V, t⟩ ⟨⟨F', L', T'⟩, u⟩ i e
  obtain ⟨m, rfl⟩ : ∃ m, F' = { G.front with formed := m } := ⟨_, e.front⟩
  rw [far_eq _ fun _ _ e => by cases e]
  simp only [near, Ahead.beside, host, aheadMove]
  by_cases c : G.front.Audits j a
  swap
  · rw [if_neg c]; erw [if_neg c]; rw [lawWith_pure, PMF.pure_map]; exact Coupled.pure ⟨rfl, fun _ => e⟩
  rw [if_pos c]; erw [if_pos c]
  rw [ev_map, ev_keys, PMF.pure_map, gives_map (by_keys a) _ u, PMF.pure_map]
  exact Coupled.pure ⟨rfl, fun w => e.grow w (fun _ _ e => by cases e) rfl rfl e.leaf e.set e.held e.vault e.hash (fun _ => .inl) fun _ => .inl⟩

theorem audits : Audits := fun _ _ _ _ _ _ _ _ _ _ F _ j a => ⟨matches_audit F.ok j a, matches_sums F.ok j a, matches_single j a⟩

end RobustTables.Ahead.Feigned
