import Ml87.Glaze.Groups.Proof.Pool.SimFrameTill
import Ml87.Glaze.Groups.Proof.Pool.SimFrameSeat
-- A copy of `Ml87.Glaze.Joined.Proof.Pool.SimFrameBase` for keys on small groups.
/-! # The relation is kept when tables grow -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Matrix
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {ν : PMF (Option Trial)} {C : Finset (Party Γ.ρ)} {k : Public} {s : Left Γ ν} {t : Right Γ ν}

/-- The relation is kept when the tables below the coins grow, and no name, mask, tag or rotation is drawn. -/
theorem Rel.base (h : Rel C k s t) (key : KeySt Γ) (sec : SecSt Γ) (toss : TossSt Γ)
    (eK : key.K = s.key.K) (eo : key.ora = s.key.ora) (ew : key.own = s.key.own) (gh : Grows s.key.hidden key.hidden)
    (en : sec.names = s.sec.names) (gt : Grows (V := fun _ => Dig) s.sec.table sec.table) (secrets : Secrets C s.up sec)
    (e₁ : toss.tags = s.toss.tags) (e₂ : toss.tossed = s.toss.tossed) (e₃ : toss.order = s.toss.order) (e₄ : toss.off = s.toss.off)
    (e₅ : toss.spins = s.toss.spins) (gz : Grows s.toss.table toss.table)
    (tie : ∀ tag id, s.toss.tossed tag = some id → ∀ l, ∀ Υ ∈ toss.table (.tie tag l), s.toss.table (.tie tag l) = some Υ ∨ ¬ s.toss.Fits id l Υ)
    (good : ¬ BaseSt.Bad (key, sec, toss)) :
    Rel C k (s.1, s.hash, s.up, s.coin, key, sec, toss)
      ((t.log, t.st, { t.stand with table := joined (key, sec, toss), hidden := key.hidden }), t.2) := by
  have stand (i hi) := h.rounds (s' := (s.1, s.hash, s.up, s.coin, key, sec, toss)) (i := i) hi rfl rfl eK gh ew en fun id c hc w hw => by
    show (s.coin.coins id).bind _ = _
    rw [Option.mem_def.1 hc]; exact hw
  obtain ⟨K, ora, pub, hidden, own⟩ := key
  obtain ⟨ttab, tags, tossed, order, off, spins, f₁, f₂, f₃⟩ := toss
  dsimp only at eK eo ew gh e₁ e₂ e₃ e₄ e₅ gz tie
  subst eK eo ew e₁ e₂ e₃ e₄ e₅
  have S := h.seats
  refine ⟨h.log, h.logs, { h.tables with pool := rfl, hidden := rfl },
    { S with secrets, sat i id p hp := (S.sat i id p hp).mono (hidden := gh) (toss := gz) (sec := gt), lists id := ⟨(S.lists id).1, fun L hL => ?_⟩ },
    { h.parties with stand }, ⟨h.pools.absent, fun id q hq => (h.pools.present id q hq).imp fun c a => ⟨a.1, { a.2 with
      tossed := ⟨a.2.tossed.1, fun τ hτ => ⟨gz _ _ (a.2.tossed.2 τ hτ).1, (a.2.tossed.2 τ hτ).2⟩⟩ }⟩⟩, fun e => e.elim (fun e => h.good (.inl e)) good⟩
  obtain ⟨c, hc, a₁, a₂, a₃⟩ := (S.lists id).2 L hL
  refine ⟨c, hc, a₁, a₂, fun tag ht => ?_⟩
  obtain ⟨b₁, b₂, sd, b₃, tr, b₄, b₅⟩ := a₃ tag ht
  exact ⟨b₁, fun l Υ hl => (tie tag id b₁ l Υ hl).elim (b₂ l Υ) fun e => e, sd, fun l hl => gt _ _ (b₃ l hl), tr, b₄, gz _ _ b₅⟩

end Glaze.Game.Joined.Hybrid
