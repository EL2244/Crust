import MoulinHelped.Witness.HelpersOnBytes.Spec
import MoulinHelped.Witness.PackedOnBytes.Quiet
open Common.Hop
noncomputable section
namespace MoulinHelped.Fast.Witb
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped MoulinHelped.ByteMove.Wit MoulinHelped.ByteMove.PkWit MoulinHelped.Fast.RealW
open Common (Layer Game Nothing)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {β γ : Type} {k : Kit G} {g : ByteMove.Wit.Tab k}

theorem keeps_look : ByteMove.PkWit.Keeps k g .look (fun _ => True) := by
  rintro ⟨m, lo⟩ r st' h
  obtain ⟨v, e⟩ : ∃ v, handler k .look (m, lo) = .ret (v, m, lo) := ⟨_, rfl⟩
  rw [e] at h
  rcases Prod.mk.inj ((PMF.mem_support_pure_iff _ _).1 h) with ⟨rfl, rfl⟩
  exact ⟨rfl, trivial⟩

theorem pads_none (l : Link G) (h : l.party ∉ l.task.signers) : l.pads false = pure 0 := by
  unfold Link.pads
  rw [List.filter_eq_nil_iff.2 fun j _ => by simp [h]]
  rfl

theorem state_brief_none (c : ℕ) (ts : List ℕ) (msg : Bytes) (x : MoulinMajority.Vals) (s : State G)
    (h : ∀ a ∈ s.runs[c]?, a.party ∉ a.transcript.task.signers) :
    State.answer bared (.fastSign c ts msg x) s = (pure (Response.quiet, s) : X (Response G × State G)) := by
  simp only [State.answer]
  rcases hc : s.runs[c]? with _ | a
  · rfl
  · have ha := h a (by simp [hc])
    simp only []
    rcases a.result with _ | _ | pool
    · rfl
    · rfl
    · simp only [ha, and_false, if_false]

theorem handler_brief (l : Link G) (e : ℕ) (ts : List ℕ) (msg : Bytes) (m : (Mid G).σ) (lo : (Lows k).σ)
    (hl : l.party ∉ l.task.signers) (h : ∀ a ∈ m.2.2.runs[e]?, a.party ∉ a.transcript.task.signers) :
    handler k (.fastSign l e ts msg) (m, lo) = .ret (.quiet, m, lo) := by
  obtain ⟨⟨⟩, z⟩ := m
  have hb : StepCall.answer (.fastSign e ts msg 0) z = .ret (.quiet, z.1, z.2) := by
    show (fun r => (r.1, z.1, r.2)) <$> State.answer bared (.fastSign e ts msg 0) z.2 = _
    rw [state_brief_none e ts msg 0 z.2 h]
    rfl
  have va : Vault.answer false (.fastSign l e ts msg) = bare (.fastSign e ts msg 0) := by
    show (l.pads false >>= fun x => bare (.fastSign e ts msg x)) = _
    rw [pads_none l hl]
    rfl
  unfold handler
  dsimp only [Mid, Layer.comp, vault, Layer.inner, Law.nest]
  rw [va]
  simp only [bare, Prog.via, core]
  simp only [Layer.inner, Prog.serve, Prog.bind, hb, Functor.map]
  rfl

inductive QuAt (st : (Mid G).σ × (Lows k).σ) (w : Wires G) (P : β → Prop) : Prog (Vault G) Vault.Reply (Option β × Wires G) → Prop
  | fail : QuAt st w P (.ret (none, w))
  | done {b : β} : P b → QuAt st w P (.ret (some b, w))
  | ask {q : Vault G} {K : q.Reply → Prog (Vault G) Vault.Reply (Option β × Wires G)} :
      (∀ r st', (r, st') ∈ (fixed g (raise (handler k q st))).support → st' = st) →
      (∀ r st', (r, st') ∈ (fixed g (raise (handler k q st))).support → QuAt st w P (K r)) → QuAt st w P (.ask q K)

theorem quAt_walk {st : (Mid G).σ × (Lows k).σ} {w : Wires G} {P : β → Prop} {p} (h : QuAt (k := k) (g := g) st w P p) {st'} {b}
    (u : Walk k g st p b st') : st' = st ∧ (b = (none, w) ∨ ∃ x, b = (some x, w) ∧ P x) := by
  induction h with
  | fail => obtain ⟨rfl, rfl⟩ := walk_ret_inv u; exact ⟨rfl, .inl rfl⟩
  | done v => obtain ⟨rfl, rfl⟩ := walk_ret_inv u; exact ⟨rfl, .inr ⟨_, rfl, v⟩⟩
  | ask h _ ih =>
    obtain ⟨r, st₁, m, u'⟩ := walk_ask_inv u
    have e := h _ _ m
    subst e
    exact ih _ _ m u'
theorem quAt_of_qu {st : (Mid G).σ × (Lows k).σ} {w : Wires G} {P : β → Prop} {p} (h : Qu k g w P p) : QuAt (k := k) (g := g) st w P p := by
  induction h with
  | fail => exact .fail
  | done v => exact .done v
  | ask h _ ih => exact .ask (fun r st' m => h _ _ _ m) fun r st' m => ih _ _ _ m
theorem quAt_bind {st : (Mid G).σ × (Lows k).σ} {w : Wires G} {P : β → Prop} {Q : γ → Prop} {p : W G β} {f : β → W G γ}
    (h : QuAt (k := k) (g := g) st w P (p w)) (hf : ∀ b, P b → QuAt (k := k) (g := g) st w Q (f b w)) :
    QuAt (k := k) (g := g) st w Q ((p >>= f) w) := by
  rw [run_bind]
  generalize p w = q at h
  induction h with
  | fail => exact .fail
  | done v => exact hf _ v
  | ask h _ ih => exact .ask h ih

theorem refused_wave_at {s : St k} {c : ℕ} {data : Bytes}
    (h : QuAt (k := k) (g := g) (s.1.2, s.2) s.1.1 (fun _ : Bytes => False) (act k (.sign c data) s.1.1)) :
    ∀ r s', Answers k g s (.sign c data) r s' → r = none ∧ s' = s := by
  intro r s' a
  unfold Answers at a
  rw [host_serve] at a
  erw [raise_map, ← bind_pure_comp, fixed_bind, PMF.mem_support_bind_iff] at a
  obtain ⟨⟨⟨r', w'⟩, st'⟩, m, e⟩ := a
  rcases Prod.mk.inj ((PMF.mem_support_pure_iff _ _).1 e) with ⟨rfl, rfl⟩
  obtain ⟨e1, e2⟩ := quAt_walk h m
  subst e1
  rcases e2 with e2 | ⟨_, -, f⟩
  · rcases Prod.mk.inj e2 with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · exact f.elim

theorem helper_short : RealW.HelperShort := by
  intro G k g s c e l data a b m hl he hrun hk hd
  apply refused_wave_at
  generalize hw : s.1.1 = w0
  rw [hw] at hl
  show QuAt _ w0 _ (act k (.sign c data) w0)
  unfold act
  refine quAt_bind (quAt_of_qu qu_get) fun st e' => ?_
  subst e'
  simp only [hl, hd, he]
  refine quAt_bind (quAt_of_qu (qu_need _)) fun _ _ => ?_
  refine quAt_bind (quAt_of_qu (qu_down keeps_look)) fun _ _ => ?_
  refine quAt_bind (quAt_of_qu (qu_down (keeps_hash _ _))) fun _ _ => ?_
  have hr : ∀ x ∈ s.1.2.2.2.runs[e]?, x.party ∉ x.transcript.task.signers := fun x hx => by
    obtain ⟨h1, h2⟩ := hrun x hx; rw [h1, h2]; exact hk
  refine quAt_bind (P := fun r => r = Response.quiet) ?_ fun r e' => ?_
  · refine .ask (fun r st' h => ?_) (fun r st' h => .done ?_)
    · rw [handler_brief _ _ _ _ _ _ (by exact hk) hr] at h
      exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).1 h)).2
    · rw [handler_brief _ _ _ _ _ _ (by exact hk) hr] at h
      exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).1 h)).1
  · subst e'; exact .fail
end MoulinHelped.Fast.Witb
