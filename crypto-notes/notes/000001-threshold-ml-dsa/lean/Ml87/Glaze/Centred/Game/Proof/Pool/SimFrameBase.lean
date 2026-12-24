import Ml87.Glaze.Centred.Game.Proof.Pool.SimFrameTill
-- A copy of `Glaze.Centred.Game.Proof.Pool.SimFrameBase` at the constants of ML-DSA-87.
/-! # The relation is kept when tables grow -/
noncomputable section
namespace Glaze.Game.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {C : Finset (Party Γ.ρ)} {k : Public} {s : Left Γ} {t t' : Right Γ}

theorem Stages.shift (e : ∀ id n x, t.Shift C id n x → t'.Shift C id n x) {i id S B b} {x y : Stage Γ} (h : Stages C t i id S B b x y) :
    Stages C t' i id S B b x y := by
  cases x
  case scored ct picks o => exact h.imp fun _ h => ⟨h.1, fun n hn => (h.2 n hn).imp_right (·.imp fun _ h => ⟨e _ _ _ h.1, h.2⟩)⟩
  case proved ct n c os => exact h.imp_right (·.imp fun _ h => ⟨e _ _ _ h.1, h.2⟩)
  all_goals exact h
theorem rel_imp {α β : Type} {R R' : α → β → Prop} (e : ∀ a b, R a b → R' a b) {x y} (h : Option.Rel R x y) : Option.Rel R' x y := by
  cases h
  exacts [.some (e _ _ ‹_›), .none]
/-- The ledgers stay related when each shift stays. -/
theorem Parties.shift (h : Parties C k s t) (e : ∀ id n x, t.Shift C id n x → t'.Shift C id n x) (i) (hi : i ∉ C) (id) :
    Option.Rel (fun h h₁ : Held Γ => h₁.set = h.set ∧ h₁.order = h.order ∧ h₁.tag = h.tag ∧
      ∀ b, Stages C t' i id h.set h.order b (h.stage b) (h₁.stage b)) ((s.ledger i).pools id) ((t.cfg.state i).2.1.pools id) :=
  rel_imp (fun _ _ m => ⟨m.1, m.2.1, m.2.2.1, fun b => (m.2.2.2 b).shift e⟩) (h.pools i hi id)
theorem Seats.coinOf_grows (h : Seats C s) {hidden : Tab (Ora₂.Ans (Γ := Γ))} (g : Grows s.key.hidden hidden) {i id p}
    (hp : s.up.seats i id = some p) : coinOf C s.coin hidden i id p = coinOf C s.coin s.key.hidden i id p := by
  obtain ⟨-, -, -, c, -, -, -, -, -, pads⟩ := h.honest i id p hp
  funext n
  unfold coinOf signed
  split_ifs with hn
  · congr 1
    exact sum_congr rfl fun l hl => by simp only [g.eq (pads n hn l hl)]
  · rfl
/-- The relation is kept when the tables below the coins grow, and no name, tag or twist is drawn. -/
theorem Rel.base (h : Rel C k s t) (key : KeySt Γ) (sec : SecSt Γ) (toss : TossSt Γ)
    (eK : key.K = s.key.K) (eo : key.ora = s.key.ora) (gh : Grows s.key.hidden key.hidden)
    (en : sec.names = s.sec.names) (em : sec.made = s.sec.made) (gt : Grows (V := fun _ => Dig) s.sec.table sec.table)
    (es : ∀ id i x, sec.seen ((0, id, i), 0, x) ≠ sec.table ((0, id, i), 0, x) →
      s.sec.seen ((0, id, i), 0, x) ≠ s.sec.table ((0, id, i), 0, x))
    (e₁ : toss.tags = s.toss.tags) (e₂ : toss.tossed = s.toss.tossed) (e₃ : toss.size = s.toss.size) (e₄ : toss.off = s.toss.off)
    (e₅ : toss.twists = s.toss.twists) (gz : Grows s.toss.table toss.table)
    (link : ∀ tag id, s.toss.tossed tag = some id → ∀ lam ∈ toss.table (.link tag), s.toss.table (.link tag) = some lam ∨
      ∀ n < s.toss.size id, ¬ ((s.toss.off id n).1 ≠ 0 ∧ ∀ j, (s.toss.off id n).2 j + (lam : Four) j * (s.toss.off id n).1 = 0))
    (good : ¬ toss.Bad) :
    Rel C k (s.1, s.hash, s.up, s.coin, key, sec, toss)
      ((t.log, t.st, { t.stand with table := joined (key, sec, toss), hidden := key.hidden }), t.2) := by
  obtain ⟨K, ora, pub, hidden⟩ := key
  obtain ⟨names, table, seen, made⟩ := sec
  obtain ⟨ttab, tags, tossed, size, off, twists, f₁, f₂, f₃, f₄⟩ := toss
  dsimp only at eK eo gh en em gt es e₁ e₂ e₃ e₄ e₅ gz link
  subst eK eo en em e₁ e₂ e₃ e₄ e₅
  have co := fun i id p => h.seats.coinOf_grows gh (i := i) (id := id) (p := p)
  have S := h.seats
  refine ⟨h.log, h.logs, { h.tables with pool := rfl, hidden := rfl }, { S with honest := ?_, names := ?_, seen := ?_, lam := ?_, lists := ?_ },
    { h.parties with stand := ?_, held := ?_, pools := h.parties.shift fun _ _ _ e => e }, ⟨h.pools.absent, h.pools.present⟩,
    fun e => e.elim (fun e => h.good (.inl e)) good⟩
  · intro i id p hp
    obtain ⟨a₁, a₂, a₃, c, b₁, b₂, b₃, b₄, b₅, pads⟩ := S.honest i id p hp
    exact ⟨a₁, a₂, a₃, c, b₁, b₂, b₃, b₄, b₅, fun n hn l hl => (gh.eq (pads n hn l hl)).trans_ne (pads n hn l hl)⟩
  · intro a id i
    exact ⟨(S.names a id i).1, fun p hp b => ⟨((S.names a id i).2 p hp b).1, fun x hx m hm =>
      gt _ _ (((S.names a id i).2 p hp b).2 x hx m hm)⟩⟩
  · exact fun id i x e => S.seen id i x (es id i x e)
  · intro id i
    refine ⟨(S.lam id i).1, fun p hp b => ?_⟩
    obtain ⟨a₁, a₂, a₃⟩ := (S.lam id i).2 p hp b
    exact ⟨a₁, gz _ _ a₂, fun n => (a₃ n).trans (congrArg _ (congrFun (co i id p hp) n).symm)⟩
  · intro id
    refine ⟨(S.lists id).1, fun L hL => ?_⟩
    obtain ⟨c, hc, a₁, a₂, a₃, a₄⟩ := (S.lists id).2 L hL
    exact ⟨c, hc, a₁, a₂, fun tag ht => ⟨(a₃ tag ht).1, fun lam hl =>
      (link tag id (a₃ tag ht).1 lam hl).elim ((a₃ tag ht).2 lam) fun e => e⟩, a₄⟩
  · intro i hi
    refine (h.parties.stand i hi).trans (congrArg _ (funext fun id => ?_))
    show (s.up.seats i id).map _ = (s.up.seats i id).map _
    rcases hp : s.up.seats i id with _ | p
    · rfl
    · simp only [Option.map_some, roundOf, co i id p hp]
  · intro i id p hp
    exact (h.parties.held i id p hp).trans (by simp only [co i id p hp])

end Glaze.Game.Hybrid
