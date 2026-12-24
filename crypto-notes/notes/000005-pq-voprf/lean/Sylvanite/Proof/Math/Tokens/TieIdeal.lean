import Sylvanite.Proof.Math.Tokens.Tie
/-! The ideal game on byte strings is the game on handles over the ideal vault. -/
open ENNReal
namespace Sylvanite.Tok.Pub
open Final Final.Model Final.Scheme Client Vault
open Sylvanite.Comp hiding pure
variable {pd : ℕ → Bytes} {Γ : Ctx} {Q : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) {M : Model Q R} {U : ℕ}

noncomputable def renewM (s : Notes) : ∀ q : MQ (lib pd), q.Ans Leak → Comp Q R (q.Ans Leak)
  | .reveal _, some h => some <$> renew S s h
  | .pair .., some h => do pure (some (← renew S s h.1, ← renew S s h.2))
  | _, a => pure a

noncomputable def plainI (U : ℕ) (k : Kind) (q : MQ (lib pd)) (w : BWorld pd × Notes) :
    Env M Leak (q.Ans Leak × BWorld pd × Notes) := do
  let ((a, w'), s) ← wrap blank (plain U k false q w.1) w.2
  (·, w', s) <$> alone (hon (renewM S s q a))

theorem drive_blank {α} (lim) (c : Env M Leak α) (s cl) :
    drive (gC (S.clients lim)) (wrap blank c s) cl =
      (fun o => ((o.1, o.2.1), o.2.2)) <$> drive (gC (blankBe S lim)) c (s, cl) := by
  rw [drive_wrap]; congr 2; funext q s
  cases q <;> simp [through, blank, blankBe, gC, map_def]
  congr 1; funext ⟨⟨_, r⟩, _⟩; rename_i l _ _; cases l <;> cases r <;> rfl

theorem renew_good (ok : Γ.Ok) {x : HCred} (g : Γ.Good x) (s : Notes) (ref) {y : HCred} (e : ∀ o, text y o = text x o) :
    renew S s (x.map Γ.f Γ.g).header = text y <$> freshOf S s ⟨ref, x.ext, x.inp, Γ.g x.inp.nonce⟩ := by
  have wf := g.wf ok
  have ex : ∃ p : Token × Bytes, p.1.WF ∧ (x.map Γ.f Γ.g).header = headerOf p.1 p.2 := ⟨(_, _), wf, rfl⟩
  obtain ⟨a, b⟩ := Pub.headerOf_inj wf ex.choose_spec.1 ex.choose_spec.2
  rw [renew, dif_pos ex, ← a, ← b, funext e]
  simp [fresh, freshOf, Cred.map, Inp.map, Cred.pair, Inp.token, g.auth, text, Cred.header, Token.input, map_def]

noncomputable abbrev gI (lim : ℕ∞) : ∀ q : VQ, V × Notes × S.Clients → M.Prog (q.Ans Leak × V × Notes × S.Clients) :=
  fun q s => hon (idealParty S lim q s)

theorem perform_calm (lim) (w : HWorld pd) (o ev f a s) :
    drive (gI (M := M) S lim) (performH U w o ev f a) s = drive (gV S (blankBe S lim) false) (performH U w o ev f a) s := by
  cases a <;> simp only [performH] <;> (repeat' split) <;> (try simp only [drive_map, drive_bind, drive_call]) <;> rfl

theorem query_ideal (hU : 2 ^ 24 ≤ U) (k lim) (q : MQ (lib pd)) (x : (BWorld pd × Notes) × S.Clients) (y)
    (h : Rel (x.1.1, x.1.2, x.2) y) :
    PRel (fun o o' => o.1 = o'.1 ∧ Rel (o.2.1.1, o.2.1.2, o.2.2) o'.2) (through (plainI S U k) (gC (S.clients lim)) q x)
      (through (pub U k) (gI (M := M) S lim) q y) := by
  have key : through (pub U k) (gI (M := M) S lim) q y = through (pub U k) (gV S (blankBe S lim) false) q y →
      (∀ s a, renewM S s q a = .pure a) → PRel (fun o o' => o.1 = o'.1 ∧ Rel (o.2.1.1, o.2.1.2, o.2.2) o'.2)
      (through (plainI S U k) (gC (S.clients lim)) q x) (through (pub U k) (gI (M := M) S lim) q y) := by
    intro e r t
    have e' : through (plainI S U k) (gC (M := M) (S.clients lim)) q x = (fun o => (o.1, (o.2.1, o.2.2.1), o.2.2.2)) <$>
        through (plain U k false) (gC (blankBe S lim)) q (x.1.1, x.1.2, x.2) := by
      simp [through, plainI, drive_blank, r, map_def]
    rw [e, e', run_map]
    exact Lift.map_left (query_rel S (M := M) hU k (blankBe S lim) false q _ y h t)
  obtain ⟨⟨wB, s⟩, cl⟩ := x
  obtain ⟨wH, v, _⟩ := y
  obtain ⟨rfl, Γ, rfl, h⟩ := h
  have same : Rel (wB, s, cl) (wH, Γ.v, s, cl) := ⟨rfl, Γ, rfl, h⟩
  cases q with
  | new | start => exact key rfl fun _ _ => rfl
  | step n ev f =>
    refine key ?_ fun _ _ => rfl
    simp only [through, pub]
    split
    · split
      · simp only [drive_map, perform_calm]
      · rfl
    · rfl
  | reveal j =>
    obtain ⟨e1, e2⟩ := h.hdr.2 j
    simp only [through, plainI, plain, pub, e1]
    cases e : wH.1.headers[j]?.join with
    | none => exact .pure ⟨rfl, rfl, Γ, rfl, h.drop j⟩
    | some x =>
      obtain ⟨g, hh⟩ := e2 x e
      obtain ⟨r, -, -, a1, -⟩ := hidden_of h.ok g hh
      simp only [pure_def, wrap_pure, pure_bind', Option.map_some, renewM, renew_good S h.ok g s r (y := x) fun _ => rfl,
        drive_call, gI, idealParty, a1, map_def, drive_bind, drive_alone, hon_bind, bind_assoc', hon_pure, alone_bind,
        alone_pure, drive_pure]
      exact .same _ fun o => .pure ⟨rfl, rfl, _, (by rfl), h.close hh⟩
  | pair j j' =>
    obtain ⟨e1, e2⟩ := h.hdr.2 j
    obtain ⟨e1', e2'⟩ := h.hdr.2 j'
    simp only [through, plainI, plain, pub, e1, e1']
    cases e : wH.1.headers[j]?.join with
    | none => exact .pure ⟨rfl, same⟩
    | some x =>
      cases e' : wH.1.headers[j']?.join with
      | none => exact .pure ⟨rfl, same⟩
      | some x' =>
        obtain ⟨g, hh⟩ := e2 x e
        obtain ⟨g', hh'⟩ := e2' x' e'
        simp only [Option.map_some]
        by_cases c : j ≠ j' ∧ AlikeH wH.1.refs x x'
        swap
        · rw [if_neg c, if_neg (by rwa [alike_iff h.ok g g', h.refsB, ← h.refsH])]
          exact .pure ⟨rfl, same⟩
        rw [if_pos c, if_pos (by rwa [alike_iff h.ok g g', h.refsB, ← h.refsH])]
        rw [h.refsH] at c
        obtain ⟨r, m, z, a1, -⟩ := hidden_of h.ok g hh
        obtain ⟨r', m', z', a1', -⟩ := hidden_of h.ok g' hh'
        have ne : x.inp.nonce ≠ x'.inp.nonce := fun e => c.1 (Place.hdr.inj (hh.1.symm.trans (e ▸ hh'.1)))
        have sm : Rec.Same ⟨r, x.ext, x.inp, Γ.g x.inp.nonce⟩ ⟨r', x'.ext, x'.inp, Γ.g x'.inp.nonce⟩ :=
          ⟨c.2.2.2.2.2 r m r' m' z (z'.trans c.2.2.2.2.1.symm), c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1⟩
        have h2 := (h.close hh).close (j := j') (i := x'.inp.nonce) ((close_ok h.ok hh).2.2 j' (Ne.symm c.1) _ hh')
        simp only [pure_def, wrap_pure, pure_bind', Bool.false_eq_true, if_false, renewM,
          renew_good S h.ok g s r (y := x) fun _ => rfl, renew_good S h.ok g' s r' (y := x) (text_alike c.2),
          drive_call, gI, idealParty, a1, a1', if_pos (And.intro ne sm), map_def, drive_bind, drive_alone, hon_bind,
          bind_assoc', hon_pure, alone_bind, alone_pure, drive_pure]
        exact .same _ fun o => .same _ fun o' => .pure ⟨rfl, rfl, _, (by rfl), h2⟩

theorem rel_init {ρ} (t : ρ) :
    Rel (({ wallets := fun _ => [] } : BWorld pd), t) (({ wallets := fun _ => ⟨0, []⟩ }, 0), {}, t) :=
  ⟨rfl, ⟨{}, [], fun _ => ⟨0, []⟩, fun _ => [], fun _ => [], fun _ => .obj 0⟩, rfl,
    ⟨rfl, by simp, by simp, fun _ _ => rfl, fun _ => ⟨⟨by simp, by simp, by simp, by simp⟩, by simp, by simp⟩⟩,
    rfl, rfl, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, by simp⟩, rfl, by simp⟩

theorem tie_ideal (hU : 2 ^ 24 ≤ U) (k lim) (A : MAdv M Leak pd Bool) :
    S.withClients lim (Prod.fst <$> wrap (plainI S U k) A ({ wallets := fun _ => [] }, {})) =
      M.run (Prod.fst <$> serve (idealParty S lim) (toVault U k A) ({}, {}, {})) := by
  rw [withClients, toVault, serve_map, serve_map, serve_wrap, serve_wrap]
  simp only [run_map', PMF.map_comp]
  exact close_zero ((run_lift_of (Ψ := fun o o' => o.1 = o'.1) fun t => (drive_lift
    (fun x y => Rel (x.1.1, x.1.2, x.2) y)
    (fun q s s' t h => (query_ideal S hU k lim q s s' h t).mono (fun _ _ e => ⟨e.1.1, e.1.2, e.2⟩) le_rfl) A
    (rel_init _) t).mono (fun _ _ e => e.1) le_rfl).close fun _ _ e => e)

end Sylvanite.Tok.Pub
