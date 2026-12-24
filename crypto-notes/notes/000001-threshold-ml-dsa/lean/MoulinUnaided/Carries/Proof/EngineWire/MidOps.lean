import MoulinUnaided.Carries.Proof.EngineWire.MidInv
import MoulinUnaided.Proof.EngineWire.MidOps
/-! # Steps of the parties, on both sides -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire
open Common Common.Channels Moulin.Engine Classical Finset Function
open MoulinUnaided.Engine (Rest)
variable {G : Setup} {α β γ : Type} {Γ : Suite G} {K : Rest G α} {ρ : Rules G} {s : Crs G} {L : Limits} {F : Face G}

theorem draws_settleC (l : List (Run G)) (c : ℕ) (a : Run G) (ha : a.kept = none) {n k} {p : Steps G (Kept G)} (hp : Shape n k p.run)
    (hn : a.dg.1.to = none → Never p.run) :
    Draws (F := F) (fun r => ∃ b, r.2.runs = l.set c b ∧ Moved a b n k r.1 r.2.tags.head?)
      (World.settle (realC ρ s) ⟨l, [], [], []⟩ c a p) := by
  refine (draws_advance hp hn _).bind ?_
  rintro ((_ | kept) | ⟨m, f⟩) h
  · exact .ret ⟨_, rfl, rfl, rfl, fun _ => rfl, nofun, nofun, by simp [ha]⟩
  · refine .ret ?_
    rw [if_neg (show ¬ (realC (F := F) ρ s).stops a kept from id)]
    refine ⟨_, rfl, rfl, rfl, nofun, ?_, nofun, fun _ => ⟨rfl, _, rfl, rfl⟩⟩
    rintro _ ⟨⟩
    exact ⟨rfl, rfl, nofun, fun h => absurd rfl h, by rintro _ ⟨⟩ _ _ _; rfl⟩
  obtain ⟨h1, h2, h3⟩ := h
  dsimp only at h1 h2 h3
  have mem {t : Tag G} : t ∈ (((m.echo.filter fun e : Echo => a.party ∈ e.senders a.dg.1).toList.map
      fun e => (⟨a.party, e, a.dg, m.dealing, m.coin⟩ : Tag G)) ++ []).head? ↔ ∃ e ∈ m.echo, a.party ∈ e.senders a.dg.1 ∧
      t = ⟨a.party, e, a.dg, m.dealing, m.coin⟩ := by
    rcases m.echo with _ | e
    · simp
    · by_cases c : a.party ∈ e.senders a.dg.1 <;> simp [Option.filter, c, eq_comm]
  refine .ret ⟨_, rfl, rfl, rfl, nofun, fun t ht => ?_, ?_, by simp [ha]⟩
  · obtain ⟨e, he, hs, rfl⟩ := mem.1 ht
    refine ⟨rfl, rfl, fun c n => (by cases c; cases (h1.2 n).symm.trans he), fun _ => ⟨(h2 e he).1, (h2 e he).2.2, hs⟩, ?_⟩
    rintro _ ⟨⟩ j h h'
    exact (if_pos (mem_inter.2 ⟨h, h'⟩)).symm
  · rintro _ _ ⟨⟩
    refine ⟨_, ?_, h3, fun t ht => ?_, h1, fun e he => ⟨(h2 e he).2.1, (h2 e he).2.2, fun hs => ⟨_, mem.2 ⟨e, he, hs, rfl⟩, rfl⟩⟩⟩
    · rcases e : m.echo with _ | e'
      exacts [le_rfl, (h2 e' e).1.le]
    · obtain ⟨e, he, -, rfl⟩ := mem.1 ht
      rw [show m.echo = some e from he]; exact le_rfl

variable (ρ s L) in
/-- The right side still has to draw the value `x` of a toss. -/
def TriSC (U : Coins G → St K Γ) (p : Code K.face Γ β) (p' : Code K.face Γ γ) (Q : β → γ → St K Γ → Prop) : Prop :=
  Cp (Post ρ Q) (p.serve (midC ρ s (K.after ρ.lay)) ((U (0, 0, 1, 0)).left ρ))
    (sample (unif _) >>= fun x => p'.serve (hybC ρ s L (K.after ρ.lay)) ((U x).right ρ))
variable {U : Coins G → St K Γ} {u : St K Γ} {Q : β → γ → St K Γ → Prop}
theorem TriSC.all {p : Code K.face Γ β} {p' : Code K.face Γ γ} (e : ∀ x, (U x).left ρ = (U (0, 0, 1, 0)).left ρ)
    (h : ∀ x, TriC ρ s L (U x) p p' Q) : TriSC ρ s L U p p' Q := Cp.right _ fun x _ => e x ▸ h x
theorem TriSC.bind {β' γ' : Type} {p : Code K.face Γ β} {p' : Code K.face Γ γ}
    {f : β → Code K.face Γ β'} {f' : γ → Code K.face Γ γ'} {Q' : β' → γ' → St K Γ → Prop} (h : TriSC ρ s L U p p' Q)
    (hf : ∀ a b u', Q a b u' → TriC ρ s L u' (f a) (f' b) Q') : TriSC ρ s L U (p >>= f) (p' >>= f') Q' := by
  unfold TriSC; simp only [serve_seq]; rw [← LawfulMonad.bind_assoc]
  refine Cp.bind h ?_
  rintro ⟨a, _⟩ ⟨b, _⟩ ⟨u', rfl, rfl, q⟩
  exact hf a b u' q
theorem cp_runC {P : Seen G × World G → Prop} {p : World G → Mid K.face (Seen G × World G)} (hp : Draws P (p ⟨u.w.runs, [], [], []⟩))
    (c i lead) {f : Option (Said G) → Code K.face Γ β} {f' : Option (Said G) → Code K.face Γ γ}
    (h : ∀ r, P r → TriSC ρ s L (u.after c i lead r) (f (saidL r)) (f' (saidR r)) Q) :
    Cp (Post ρ Q) ((ofCoins ((u.left ρ).1.1.run c i p)).serve (K.after ρ.lay).around (u.k, u.cl) >>= fun r =>
        (f r.1.1).serve (midC ρ s (K.after ρ.lay)) ((r.1.2, r.2), (u.left ρ).2))
      ((ofCoins (logged u.w lead p)).serve (K.after ρ.lay).around (u.k, u.cr) >>= fun r =>
        (f' r.1.1).serve (hybC ρ s L (K.after ρ.lay)) ((r.1.2, r.2), (u.right ρ).2)) := by
  rw [Parties.run, logged, oc_map, oc_bind]
  erw [serve_map, bind_map_left, serve_seq, LawfulMonad.bind_assoc]
  refine (hp.cp (K.after ρ.lay) _ _).bind ?_
  rintro ⟨⟨m, runs, _ | ⟨τ, l⟩, f₁, f₂⟩, _⟩ _ ⟨rfl, rfl, hr⟩ <;> exact (h _ hr).coin
theorem tri_baseC (x) : TriC ρ s L u (op (.base x)) (op (.base x)) fun a b u' => a = b ∧ ∃ k, u' = { u with k := k } := by
  unfold TriC; rw [serve_op, serve_op]
  show Cp _ (_ <$> (ofCoins (_ <$> answerC ρ s (realC ρ s) (.base x) ⟨[], [], [], []⟩)).serve _ _)
    (_ <$> (ofCoins (answerC ρ s (realC ρ s) (.base x) u.w)).serve _ _)
  rcases x with x | x
  · have (w : World G) : answerC ρ s (realC ρ s) (.base (F := K.face) (.inl x)) w = .ask (.base (.inl x)) fun r => .ret (some r, w) :=
      if_pos rfl
    rw [this, this]
    show Cp _ (_ <$> ((_ <$> K.answer x u.k) >>= fun r => pure _)) (_ <$> ((_ <$> K.answer x u.k) >>= fun r => pure _))
    simp only [bind_pure_comp, Functor.map_map]
    refine .map (.map ((Cp.refl _).mono ?_))
    rintro r _ rfl
    exact ⟨{ u with k := r.2 }, rfl, rfl, rfl, _, rfl⟩
  · have (w : World G) : answerC ρ s (realC ρ s) (.base (F := K.face) (.inr x)) w = .ret (none, w) := if_neg nofun
    rw [this, this]
    exact Cp.pure ⟨u, rfl, rfl, rfl, _, rfl⟩
theorem tri_passC (hK : Blind K) (c v) (h : ∀ a, u.w.runs[c]? = some a → a.Leads → a.kept.isSome → u.w.Tagged .final a.dg) :
    TriC ρ s L u (op (.pass c v)) (op (.pass c v)) fun a b u' => a = b ∧ ∃ k p, u' = { u with k := k, w := { u.w with passed := p } } := by
  unfold TriC; rw [serve_op, serve_op]
  show Cp _ (_ <$> (ofCoins (partiesC ρ s (.pass c v) ⟨u.w.runs, u.w.passed, u.own⟩)).serve _ _)
    (_ <$> (ofCoins (answerC ρ s (realC ρ s) (.pass c v) u.w)).serve _ _)
  have stay : Post ρ (fun (a b : Option K.face.T) u' => a = b ∧ ∃ k p, u' = { u with k := k, w := { u.w with passed := p } })
    (none, u.left ρ) (none, u.right ρ) := ⟨u, rfl, rfl, rfl, _, _, rfl⟩
  simp only [partiesC, answerC, answer]
  rcases e : u.w.runs[c]? with _ | a
  · exact Cp.pure stay
  dsimp only
  by_cases h1 : a.Leads ∧ a.kept.isSome ∧ c ∉ u.w.passed
  swap
  · rw [if_neg h1, if_neg fun h => h1 ⟨h.1, h.2.1, h.2.2.1⟩]; exact Cp.pure stay
  rw [if_pos h1, if_pos ⟨h1.1, h1.2.1, h1.2.2, h a e h1.1 h1.2.1⟩]
  simp only [realC, entry_bare]
  rcases u.w.entry ρ s a with _ | o
  · exact Cp.pure stay
  show Cp _ (_ <$> (K.handOver v _ (u.k, u.cl) >>= fun r => pure _)) (_ <$> (K.handOver v o (u.k, u.cr) >>= fun r => pure _))
  simp only [Rest.handOver]
  split_ifs
  swap
  · exact Cp.pure stay
  have : Engine.honestPart { o with given := fun j => if j ∈ o.t.new then o.given j else 0 } = { Engine.honestPart o with
      given := fun j => if j ∈ (Engine.honestPart o).t.new then (Engine.honestPart o).given j else (0 : Party G → Dealt) j } := by
    simp only [Engine.honestPart]; congr 1; funext j; split_ifs <;> simp [*]
  rw [this, hK]
  simp only [bind_pure_comp, Functor.map_map]
  refine .map ((Cp.refl _).mono ?_)
  rintro r _ rfl
  exact ⟨{ u with k := r.2, w := { u.w with passed := c :: u.w.passed } }, rfl, rfl, rfl, _, _, rfl⟩
end MoulinUnaided.EngineWire
