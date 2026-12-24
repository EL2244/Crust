import Pingo.Game.Wire.Step.RevealMid
import Pingo.Game.Wire.Step.RevealIdle
import Pingo.Game.Wire.Step.RevealActive

/-! # Pingo: the step Reveal keeps the likeness -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common Common.Threshold Coin Relation Pingo.Ledger
variable {Γ : Family} {X : Ctx Γ} {h : Ghost Γ} {s : Mir Γ} {L : Rec Γ} {J : Job Γ}

theorem Ctx.Fine.note {c} (F : X.Fine c s L) (d : List Dig) : X.Fine c s (⟨.note d, ()⟩ :: L) := by
  obtain ⟨h, N, D⟩ := F.rest
  obtain ⟨u, -, u', -⟩ := unmoved Γ X s L s (⟨.note d, ()⟩ :: L) h (.grow (List.suffix_cons ..))
  exact ⟨F.fine, F.tabs.plain (.note d), F.shut,
    ⟨h, u N, fun i n r e => let ⟨a, b, c, d, k⟩ := D.pool i n r e; ⟨a, b, c, d, u' _ _ _ _ k⟩, D.approved⟩, F.same⟩
/-- A signer that is bound to no content of the block has not answered on one. -/
theorem Unbound.mute {C Y j pid b ct} (u : Unbound s Y j pid b) (w : Legal C s.ledger)
    (pl : ∀ y, s.ledger.place ct = some y → y = (pid, b, Y)) : Mute s j ct := by
  have no (m : s.ledger.Has (.bind ct j)) : False := by
    obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 (bind_place w m)
    exact u ct (pl y e ▸ e) m
  rintro vw x e rfl
  refine ⟨fun m => ?_, fun p m => ?_⟩
  · obtain ⟨x', e', y, -, p, -, o⟩ := w.backed m
    cases e.symm.trans e'
    exact no (w.backed (w.own_prove o)).1
  · obtain ⟨-, x', e', m, -⟩ := w.backed m
    cases e.symm.trans e'
    exact no m
/-- It has sent no score. -/
theorem Unbound.unscored {C Y j pid b k c} (u : Unbound s Y j pid b) (w : Legal C s.ledger) (lay : s.ledger.layout pid = some Y) :
    ¬ s.ledger.Has (.score pid b k j c) := fun m => by
  obtain ⟨-, ⟨ct, Y', z, e, o⟩, -⟩ := w.backed m
  cases lay.symm.trans (place_layout e)
  exact u ct e (w.opens_bind o)

variable {c : Config (scheme Γ)} {n : ℕ} {Y : Layout Γ} {j : Place Γ} {x : Pool Γ} {m : Place Γ → Roots Γ} {tr : Dig} {b : Serial}
  {v : Vault Γ} {mu msg : Bytes} {cm : Slot Γ → Dig}
theorem Mid.known (M : Mid X h c n Y j x m tr b s L v) (hb : b < Y.blocks) (u : Unbound s Y j x.pid b) {ct d}
    (gc : L.Gave (.content tr b mu cm d) ct) (note : ⟨.note (List.ofFn cm), ()⟩ ∈ L)
    (ap : ∃ n r, (s.book.desk (Y.S j)).approved n = some (univ.map Y.S.toEmbedding, r) ∧ format r = msg)
    (dg : L.Digests X.p.key msg mu) : Job.Known ⟨Y, j, x.pid, tr, ct, d, b, mu, msg, cm⟩ X h s L :=
  ⟨M.layout, hb, by simp [M.own.1], M.own.2.2.2.1, ⟨m, M.own.2.2.2.2.2.2.1⟩, gc, note, ap, dg, fun y p q => (u y p q).elim⟩
theorem Mid.reveal (M : Mid X h c n Y j x m tr b s L v) (hb : b < Y.blocks) {u n' σ} (B : BlockOk X.g s L Y j x.pid tr b u)
    (note : ⟨.note (List.ofFn cm), ()⟩ ∈ L)
    (ap : ∃ n r, (s.book.desk (Y.S j)).approved n = some (univ.map Y.S.toEmbedding, r) ∧ format r = msg)
    (dg : L.Digests X.p.key msg mu) :
    X.Runs Y j (some (.reveal n' b cm σ)) (.ready x m tr) msg (reveal Y j x tr b mu cm σ u) v c.shared s L fun a v w s' L' =>
      w = c.shared ∧ Mid X h c n Y j x m tr b s' L' v ∧ BlockOk X.g s' L' Y j x.pid tr b a.2 := by
  have quiet {s' L'} (q : Quiet X.C s L s' L') (H : X.Held h s' L') : Mid X h c n Y j x m tr b s' L' v ∧
      BlockOk X.g s' L' Y j x.pid tr b u ∧ ⟨.note (List.ofFn cm), ()⟩ ∈ L' ∧
      (∃ n r, (s'.book.desk (Y.S j)).approved n = some (univ.map Y.S.toEmbedding, r) ∧ format r = msg) ∧ L'.Digests X.p.key msg mu :=
    ⟨M.quiet unmoved q H.fine H.tabs, (unmoved Γ X _ _ _ _ h q).2.2.2.1 _ _ _ _ _ _ B, q.record.subset note, by rw [q.book]; exact ap,
      dg.mono q.record⟩
  rcases σ with sum | d <;> cases u <;> try exact .pure ⟨rfl, M, trivial⟩
  · rename_i y own
    rw [Pingo.reveal]
    split_ifs with ok
    swap; · exact .pure ⟨rfl, M, trivial⟩
    refine .bind (.dig calls unmoved M.held (.inl M.shut) fun s₁ L₁ H₁ q₁ k₁ => ?_)
    refine .bind (.dig calls unmoved H₁ (.inl (quiet q₁ H₁).1.shut) fun s₂ L₂ H₂ q₂ k₂ => ?_)
    obtain ⟨M₂, ⟨lv, tw, rfl, ub⟩, note, ap, dg⟩ := quiet (q₁.trans q₂) H₂
    have K := M₂.known hb ub k₂.2 note ap dg
    have gs := Rec.Gave.mono k₁.2 q₂.record
    refine .seq (Job.reply calls unmoved K H₂ M₂.shut lv.1 ub tw gs ok.1 rfl (by rw [M₂.shared]) (M₂.vault.2 _ tw.1)) ?_
    rintro a _ _ s₃ L₃ ⟨rfl, rfl, H₃, S₃, ch, bd, rp⟩
    refine .pure ⟨rfl, Mid.revealed (J := ⟨Y, j, x.pid, tr, _, _, b, mu, msg, cm⟩) M₂ rfl ch H₃ S₃ bd.1, lv.frame ch, tw.frame ch, bd, rp,
      ⟨_, ch.gave k₂.2, ch.gave gs⟩, fun k => scored_eq_none.2 fun _ q => ub.unscored H₂.legal M₂.layout (ch.old q (by simp))⟩
  · rw [Pingo.reveal]
    refine .bind (.dig calls unmoved M.held (.inl M.shut) fun s₁ L₁ H₁ q₁ k₁ => ?_)
    obtain ⟨M₁, ⟨idle, ub⟩, note, ap, dg⟩ := quiet q₁ H₁
    have K := M₁.known hb ub k₁.2 note ap dg
    refine .seq (Job.gates calls unmoved K H₁ M₁.shut idle ub rfl (by rw [M₁.shared])) ?_
    rintro a _ _ s₂ L₂ ⟨rfl, rfl, H₂, S₂, ch, bd⟩
    exact .pure ⟨rfl, Mid.revealed (J := ⟨Y, j, x.pid, tr, _, _, b, mu, msg, cm⟩) M₁ rfl ch H₂ S₂ bd.1, idle, bd,
      (ub.mute H₁.legal fun y e => ch.legal.place_back ch.suffix e bd.1).frame ch⟩

theorem keepsReveal : KeepsReveal := by
  intro Γ X i n n' b cm σ
  refine Ctx.keeps_message fun c s L ⟨Y, j, u⟩ F e => ?_
  replace F := F.note (List.ofFn cm)
  have no := F.refused e (.reveal n' b cm σ)
  simp only [noted, Stage.step, In.block] at no ⊢
  cases u <;> try exact .pure no
  rename_i x m tr
  dsimp only
  split_ifs with hb
  swap; · exact .pure no
  obtain ⟨rfl, h, M, B⟩ := Mid.start F e hb
  refine .map (Ctx.Runs.mono (Q := fun a v w s' L' => w = c.shared ∧ Mid X h c n Y j x m tr b s' L' v ∧
    BlockOk X.g s' L' Y j x.pid tr b a.2) ?_ ?_)
  · rw [blocking, msgOf]
    rcases ap : (s.book.desk (Y.S j)).approved n' with _ | r
    · exact .pure ⟨rfl, M, trivial⟩
    dsimp only [Option.elim]
    split_ifs with hr
    swap; · exact .pure ⟨rfl, M, trivial⟩
    have t : Trace (hashOn X.g) (digest call X.p.key.pk (format r.2)) _ _ := (Trace.call _).bind ((Trace.call _).bind (.pure _))
    refine .bind (.pub calls unmoved (.fips t) M.held (.inl M.shut) fun s₁ L₁ H₁ q₁ k₁ => ?_)
    exact (M.quiet unmoved q₁ H₁.fine H₁.tabs).reveal hb ((unmoved Γ X _ _ _ _ h q₁).2.2.2.1 _ _ _ _ _ _ B)
      (q₁.record.subset List.mem_cons_self) ⟨n', r.2, by rw [q₁.book, ← hr]; exact ap, rfl⟩
      ⟨_, _, k₁ (.other (.fips _)) (by simp), k₁ (.other (.fips _)) (by simp), rfl⟩
  rintro a v _ s' L' ⟨rfl, M', B'⟩
  have d : s.book.desk (Y.S j) = s'.book.desk (Y.S j) := by
    have a := (F.same.state _ M.honest).2.2.1; have b := (M'.same.state _ M.honest).2.2.1
    simp only [withVault, update_self] at b; exact a.symm.trans b
  have := M'.finish B' (.reveal n' b cm σ) a.1
  rw [Mir.readied_late (y := { x with block := update x.block b a.2 }) M'.late, d, Mir.stepped_eq]
  rwa [(F.same.state _ M.honest).2.2.1, d] at this
end Pingo.Game
