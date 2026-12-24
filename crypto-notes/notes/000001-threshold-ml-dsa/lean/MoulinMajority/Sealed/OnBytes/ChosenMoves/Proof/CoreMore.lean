import MoulinMajority.Sealed.OnBytes.ChosenMoves.Proof.CoreGive
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Proof.CoreMarkA
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Fix ora val up Rel Party Live Phased Phases Logged Signed' Good Base Seats world opening Did Ideal Sim Now start moving judged closing left moves
  Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Sealed.OnBytes.Core (lockAt answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf Late lastOf)
variable {G : Setup} {α β : Type} {W : Wire G}
variable {w : Both W} {m : ℕ} {i : Party G} {run p : ℕ}
open MoulinMajority.Sealed.OnBytes.Core.Both (Grows.has)
variable {m' : ℕ}
namespace Both
/-- Other runs, deals, messages in the clear and seeds, and another state of the game. -/
abbrev richer (w : Both W) (roots : List (Dig × Task G × Root G)) (dealt : List ((Dig × Party G) × Message G)) (base : List ((Dig × Party G) × Base G))
    (said : List ((Dig × Party G) × Message G)) (d : Dict G) (z : GameState G) (sown : List (Sown G × (Fin 64 → Dig))) (used : Used G) : Both W :=
  { w with B := { w.B with roots := roots, dealt := dealt, base := base, said := said }, d := d, z := z, u := { w.u with sown := sown }, used := used }
/-- A party that opened a phase was known then. -/
theorem Inv.known (h : w.Inv m) (A : w.s.seen.Apart) {j v₀ o th H ts msg} (a : w.At j o th H) (op : (.inl (.opening th ts msg), v₀) ∈ w.s.seen)
    (s : (w.B.said.lookup (v₀, j)).isSome) : w.Known o := by
  obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 s
  rcases h.tags.true _ _ _ e with ⟨o', H', a', -⟩ | ⟨v₁, o', th', H', b, ts', m₁, X, bg, -, ld, -⟩
  · exact (a'.ne_led A op .first).elim
  obtain ⟨-, rfl, -⟩ := Led.unique A op bg.2.2.2.2.2.2.2 .first ld
  obtain ⟨rfl, -⟩ := a.same A h.static.seen bg.1
  exact bg.2.2.2.2.1
theorem Inv.more (h : w.Inv m) (A : w.s.seen.Apart) {roots dealt base said d z sown used} (r : Extends w.B.roots roots) (dl : Extends w.B.dealt dealt)
    (s : Extends w.B.said said) (u : Extends w.u.sown sown) (z₂ : z.2 = w.z.2) (tags : w.z.1.tags ⊆ z.1.tags) (tidy : Tidy d z)
    (room : z.1.runs.length + min G.n 256 * m' ≤ G.maxRuns ∧ leaders z.1 1 + m' ≤ G.maxBatches ∧ z.2.attemptsSpent + 32 * m' ≤ G.maxAttempts)
    (caps : leaders z.1 0 ≤ {rid | ∃ ρ root, roots.lookup rid = some (.keygen ρ, root)}.ncard ∧
      leaders z.1 2 ≤ {rid | ∃ S key ρ root, roots.lookup rid = some (.reshare S key ρ, root)}.ncard) :
    let w' := w.richer roots dealt base said d z sown used
    (∀ y ∈ sown, y.2 = seeds w.g y.1 ∧ ∃ o, o.x = y.1 ∧ isBatch o.t ∧ w.At y.1.i o y.1.th []) →
    (∀ y ∈ used, y ∈ w.used ∨ ∃ t nonces, (.inl (.rid t nonces), y.2.2) ∈ w.s.seen) →
    (∀ v j y, w'.Spoke v j y → w.Spoke v j y ∨ ∃ o, w.At j o v [] ∧ y = w.msg o []) →
    (∀ c p, w.B.base.lookup c = some p → (∀ r₁ spent k, Mirror w.z r₁ spent p k → Mirror z r₁ spent p k) ∧
      ∀ o root, Dealt w.g o w.z root p → Dealt w.g o z root p) →
    (∀ rid j p, base.lookup (rid, j) = some p → w.B.base.lookup (rid, j) = some p ∨ p.load = none ∧ w'.BaseRec rid j p) →
    (∀ c, (dealt.lookup c).isSome ↔ (base.lookup c).isSome) →
    (∀ rid t root, roots.lookup rid = some (t, root) → (∃ nonces, (.inl (.rid t nonces), rid) ∈ w.s.seen) ∧ t.Ok ∧ Ran w.S.log t rid ∧
      (∀ j c, root j = .inl c → c < z.1.runs.length) ∧
      (∀ j ∈ everyone t \ G.corrupt, ∃ c, root j = .inl c ∧ (dealt.lookup (rid, j) = none → z.1.runs[c]? = some (freshRun j t))) ∧ Tabled w.g z t root rid) →
    (∀ rid x, d.sids.lookup rid = some x → roots.lookup rid = some x) →
    (∀ rid t root j rid' t' root' j' c, roots.lookup rid = some (t, root) → roots.lookup rid' = some (t', root') →
      root j = .inl c → root' j' = .inl c → rid = rid' ∧ j = j') → w'.Inv m' := by
  intro w' hsown hused hsaid hmir hbase hdealt hroots hsids honce
  have kn {o} (k : w.Known o) : w'.Known o := ⟨fun v => dl.has (k.1 v), fun b v => u.has (k.2 b v)⟩
  have bg {j v₀ o th H a ts msg} (b : w.Began j v₀ o th H a ts msg) : w'.Began j v₀ o th H a ts msg :=
    ⟨b.1, b.2.1, b.2.2.1, b.2.2.2.1, kn b.2.2.2.2.1, b.2.2.2.2.2⟩
  have back {j v y} (e : w'.Spoke v j y) (n : ∀ o, ¬ w.At j o v []) : w.Spoke v j y := (hsaid _ _ _ e).resolve_right fun ⟨o, a, _⟩ => n o a
  have old {j v₀ th ts msg} (o : (.inl (.opening th ts msg), v₀) ∈ w.s.seen) (e : (said.lookup (v₀, j)).isSome) : (w.B.said.lookup (v₀, j)).isSome := by
    obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 e
    rw [show w.B.said.lookup (v₀, j) = some y from back e fun _ a => a.ne_led A o .first]; rfl
  have gb {j v₀ o th H a ts msg} (b : w'.Began j v₀ o th H a ts msg) (e : (w.B.said.lookup (v₀, j)).isSome) : w.Began j v₀ o th H a ts msg :=
    ⟨b.1, b.2.1, b.2.2.1, b.2.2.2.1, h.known A b.1 b.2.2.2.2.2.2.2 e, b.2.2.2.2.2⟩
  have tg {r₁ k j y} (v : tagAt w.z r₁ k j y) : tagAt z r₁ k j y := by
    unfold tagAt OnBytes.Core.tagAt at v ⊢; split at v
    exacts [z₂ ▸ v, tags v, v]
  refine ⟨⟨h.static.log, h.static.bad, tidy, room, caps, h.static.shown, h.static.armed, h.static.seen, hsown, z₂ ▸ h.static.signed⟩,
    { h.names with used := fun y c => (hused y c).elim (fun c => (h.names.used y c).imp_right s.has) .inl },
    { h.stores with game := z₂ ▸ h.stores.game, once := z₂ ▸ h.stores.once, began := fun rid c => ?_ },
    { h.seals with }, { h.records with view := fun v j f e => ?_, fail := fun rid j f e => ?_ },
    { h.tags with said := fun c j k v e x => ?_, «true» := fun v j y e => ?_ },
    ⟨fun j v₀ o th H a ts msg b e => ?_, fun v₀ j n e => ?_, fun j v₀ o th H a ts msg X v y q b ld sp => ?_, h.phases.apart, fun c p n e ld => ?_⟩,
    ⟨fun rid j p e => ?_, hdealt, hroots, hsids, honce⟩, fun i hi p => ?_⟩
  · obtain ⟨t, root, a, b⟩ := h.stores.began rid c; exact ⟨t, root, r _ _ a, b⟩
  · obtain ⟨o, r₀, H, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈⟩ := h.records.view v j f e
    refine ⟨o, r₀, H, a₁, a₂, kn a₃, a₄, a₅, a₆, a₇, a₈, a₉, b₁, b₂, b₃, b₄, b₅, b₆, b₇, ?_⟩
    by_cases c : w.B.Out .view v (tagging o.t (((r₀, f.handed, v) :: H).length + 1)) j o.ring
    · rw [if_pos c] at b₈; exact (if_pos c).mpr ⟨s _ _ b₈.1, b₈.2.1, dl.has b₈.2.2⟩
    · rw [if_neg c] at b₈
      refine (if_neg c).mpr (Option.eq_none_iff_forall_ne_some.2 fun y q => ?_)
      cases b₈.symm.trans (back q fun o' a => by cases (a.same A h.static.seen a₁).2)
  · obtain ⟨o, v, H, a₁, a₂, a₀, a₃, a₄⟩ := h.records.fail rid j f e
    exact ⟨o, v, H, a₁, a₂, a₀, kn a₃, a₄⟩
  · exact (h.tags.said c j k v e x).imp_left fun ⟨y, a, b⟩ => ⟨y, s _ _ a, b⟩
  · rcases hsaid _ _ _ e with e | ⟨o, a, rfl⟩
    · rcases h.tags.true _ _ _ e with ⟨o, H, a₁, a₂, a₃, a₄, a₅⟩ | ⟨v₀, o, th, H, a, ts, msg, X, a₁, a₂, a₃⟩
      · exact .inl ⟨o, H, a₁, a₂, a₃, a₄, fun f c n => let ⟨root, e₁, e₂⟩ := a₅ f c n; ⟨root, r _ _ e₁, tg e₂⟩⟩
      · exact .inr ⟨v₀, o, th, H, a, ts, msg, X, bg a₁, s.has a₂, a₃⟩
    · have st := sent_nil (W := W) (g := w.g) (K := w.K) a.2.2.1 a.mem
      refine .inl ⟨o, [], a, .inl rfl, st, rfl, fun _ c => ?_⟩
      rw [show echoOf (w'.A o []).2 = ∅ from (st.stage a.2.2.1 a.mem).2.2.2.2.2.2.2.2.2.2.1 rfl] at c; cases c
  · have e' := old b.2.2.2.2.2.2.2 e
    obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈⟩ := h.phases.opened j v₀ o th H a ts msg (gb b e') e'
    exact ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, fun l => ⟨(a₈ l).1, fun v₀' o' th' H' a' ts' m' b' f =>
      have f' := old b'.2.2.2.2.2.2.2 f; (a₈ l).2 v₀' o' th' H' a' ts' m' (gb b' f') f'⟩⟩
  · obtain ⟨o, th, H, a, ts, msg, root, a₁, a₂, a₃, a₄, a₅⟩ := h.phases.begun v₀ j n e
    refine ⟨o, th, H, a, ts, msg, root, bg a₁, r _ _ a₂, fun k c => ⟨(a₃ k c).1, s.has (a₃ k c).2⟩, z₂ ▸ a₄, fun X c => ?_⟩
    obtain ⟨v, y, b₁, b₂, b₃, b₄, b₅⟩ := a₅ X c
    exact ⟨v, y, b₁, s _ _ b₂, b₃, z₂ ▸ b₄, fun e c => ⟨(b₅ e c).1, (b₅ e c).2.1, fun n k ck =>
      let ⟨y', c₁, c₂⟩ := (b₅ e c).2.2 n k ck; ⟨y', s _ _ c₁, c₂⟩⟩⟩
  · have sp' := back sp fun _ a => a.ne_led A b.2.2.2.2.2.2.2 ld
    rcases h.tags.true v j y sp' with ⟨o₀, H₀, a₀, -⟩ | ⟨v₁, o₀, th₀, H₀, a₀, ts₀, m₀, X₀, b₀, s₀, ld₀, -⟩
    · exact (a₀.ne_led A b.2.2.2.2.2.2.2 ld).elim
    obtain ⟨rfl, -⟩ := Led.unique A b₀.2.2.2.2.2.2.2 b.2.2.2.2.2.2.2 ld₀ ld
    exact h.phases.tagged j _ o th H a ts msg X v y q (gb b s₀) ld sp'
  · have bk {c p n} (e : base.lookup c = some p) (ld : p.load = some n) : w.B.base.lookup c = some p :=
      (hbase c.1 c.2 p e).resolve_right fun v => by rw [v.1] at ld; cases ld
    obtain ⟨a₁, a₂, a₃⟩ := h.phases.loads c p n (bk e ld) ld
    exact ⟨z₂ ▸ a₁, a₂, fun c' p' e' ld' => a₃ c' p' (bk e' ld') ld'⟩
  · refine (hbase rid j p e).elim (fun e => ?_) (·.2)
    obtain ⟨o, root, v, H, a₁, a₂, a₃, a₄, a₅, a₀, a₆⟩ := h.runs.base rid j p e
    refine ⟨o, root, v, H, r _ _ a₁, a₂, a₃, a₄, dl _ _ a₅, a₀, fun f => ?_⟩
    obtain ⟨b₁, b₂, b₀, b₃, b₄⟩ := a₆ f
    have mi := hmir _ _ e
    refine ⟨b₁, b₂, b₀, b₃, ?_⟩
    split_ifs at b₄ ⊢
    · obtain ⟨r₀, list, th, c₁, c₂, c₃, c₄, c₅⟩ := b₄
      exact ⟨r₀, list, th, c₁, c₂, fun v₀ o' th' H' a ts msg b n => c₃ v₀ o' th' H' a ts msg (gb b (h.begun_said n)) n, mi.1 _ _ _ c₄, c₅⟩
    · exact ⟨fun v₀ o' th' H' a ts msg b n => b₄.1 v₀ o' th' H' a ts msg (gb b (h.begun_said n)) n, mi.1 _ _ _ b₄.2⟩
    · exact ⟨b₄.1, mi.2 _ _ b₄.2⟩
    · obtain ⟨c₀, r₀, v', y, c₁, c₂, c₃, c₄⟩ := b₄
      exact ⟨c₀, r₀, v', y, c₁, z₂ ▸ c₂, fun k mk => let ⟨b, d₁, d₂⟩ := c₃ k mk; ⟨b, s _ _ d₁, d₂⟩, mi.1 _ _ _ c₄⟩
    · exact ⟨b₄.1, mi.1 _ _ _ b₄.2⟩
  · refine (h.procs i hi p).imp_right fun ⟨a, a', e, e', sh, ok, ev, n, sd, c⟩ => ⟨a, a', e, e', sh, ok, ev, n, sd, fun l => (c l).imp_right ?_⟩
    rintro ⟨o, H, a₀, a₇, a₈, a₁, a₂, a₃, a₄, a₅, a₆⟩
    refine ⟨o, H, a₀, a₇, a₈, a₁, a₂, kn a₃, a₄, a₅, a₆.imp (fun ⟨b₁, b₂, b₃, b₄, b₅⟩ => ⟨b₁, b₂, b₃, fun n => s _ _ (b₄ n), b₅⟩)
      fun ⟨b₀, b₁, b₂, b₃, b, spent, b₄, b₅, b₆⟩ => ⟨b₀, b₁, b₂, b₃, b, spent, b₄, b₅, fun k => (b₆ k).imp_right fun ⟨c, ts, msg, c₁, c₂, c₃, c₄⟩ =>
        ⟨c, ts, msg, c₁, c₂, s.has c₃, c₄.imp_right fun ⟨X, y, d₁, d₂, d₃, d₄, d₅⟩ => ⟨X, y, d₁, d₂, d₃, s _ _ d₄, d₅⟩⟩⟩⟩
end Both
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Core
