import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreGive
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreMark
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : Both D} {m m' : ℕ} {i : Party G}

namespace Both
/-- Other runs, deals, open messages and seeds, and another state of the game. -/
abbrev richer (w : Both D) (roots : List (Dig × Task G × Root G)) (dealt : List ((Dig × Party G) × Message G)) (base : List ((Dig × Party G) × Base G))
    (said : List ((Dig × Party G) × Message G)) (z : GameState G) (u : Shelf G) : Both D :=
  { w with B := { w.B with roots := roots, dealt := dealt, base := base, said := said }, z := z, u := u }
def Grows {A C : Type} [BEq A] (l l' : List (A × C)) : Prop := ∀ a c, l.lookup a = some c → l'.lookup a = some c
theorem Grows.has {A C : Type} [BEq A] {l l' : List (A × C)} (h : Grows l l') {a} (u : (l.lookup a).isSome) : (l'.lookup a).isSome := by
  obtain ⟨c, e⟩ := Option.isSome_iff_exists.1 u; simp [h a c e]
theorem Grows.refl {A C : Type} [BEq A] (l : List (A × C)) : Grows l l := fun _ _ => id
theorem Grows.cons {A C : Type} [BEq A] [LawfulBEq A] {l : List (A × C)} {a c} (h : ∀ c', l.lookup a = some c' → c' = c) : Grows l ((a, c) :: l) := fun b c' e => by
  by_cases u : b = a
  · subst u; rw [lookup_at, h c' e]
  · rw [lookup_ne u, e]
/-- A party that opened a phase was known then. -/
theorem Inv.known (h : w.Inv m) (A : Apart w.s.seen) {j v₀ t x th H ts msg} (a : w.At j t x th H) (o : (.inl (.opening th ts msg), v₀) ∈ w.s.seen)
    (s : (w.B.said.lookup (v₀, j)).isSome) : w.Known t x := by
  obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 s
  rcases h.tags.true _ _ _ a.2.1 e with ⟨t', x', H', a', -⟩ | ⟨v₁, t', x', th', H', b, ts', m₁, X, bg, -, ld, -⟩
  · exact (Led.ne_tied A o .first a'.2.2.2).elim
  obtain ⟨-, rfl, -⟩ := Led.unique A o bg.2.2.2.2.2.2 .first ld
  obtain ⟨rfl, rfl, -⟩ := a.2.2.2.same A bg.1.2.2.2 (a.1.trans bg.1.1.symm)
  exact bg.2.2.2.1
theorem Inv.more (h : w.Inv m) (A : Apart w.s.seen) {roots dealt base said z} {u' : Shelf G} (r : Grows w.B.roots roots) (d : Grows w.B.dealt dealt)
    (s : Grows w.B.said said) (u : Grows w.u.sown u'.sown) (stock : Stocked w.g w.s.vault.fallen u') (z₂ : z.2 = w.z.2) (tags : w.z.1.tags ⊆ z.1.tags) (good : Sessions.Good z)
    (room : z.1.runs.length + min G.n 128 * m' ≤ G.maxRuns ∧ leads z.1 + m' ≤ G.maxBatches ∧ spent z.2 + 32 * m' ≤ G.maxAttempts) :
    let w' := w.richer roots dealt base said z u'
    (∀ y ∈ u'.sown, y.2 = seeds w.g y.1 ∧ ∃ t, Tied w.s.seen t y.1 y.1.th []) →
    (∀ v j y, w'.Spoke v j y → w.Spoke v j y ∨ ∃ t x, w.At j t x v [] ∧ y = w.msg t x []) →
    (∀ c p r₁ spent k, w.B.base.lookup c = some p → Twin w.z r₁ spent p k → Twin z r₁ spent p k) →
    (∀ rid j p, base.lookup (rid, j) = some p → w.B.base.lookup (rid, j) = some p ∨ p.load = none ∧ w'.BaseRec rid j p) →
    (∀ c, (dealt.lookup c).isSome ↔ (base.lookup c).isSome) →
    (∀ rid t root, roots.lookup rid = some (t, root) → (∃ nonces, (.inl (.rid t nonces), rid) ∈ w.s.seen) ∧ t.Ok ∧ Batched t ∧
      (∀ j c, root j = .inl c → c < z.1.runs.length) ∧
      (∀ j ∈ t.parties \ G.corrupt, (z.2.share t j).isSome → ∃ c, root j = .inl c ∧ (dealt.lookup (rid, j) = none → z.1.runs[c]? = some (freshRun j t))) ∧
      Tabled w.g w'.u z t root rid ∧ Lists w'.u t rid ∧ (z.1.tables.lookup (sidOf t root rid)).isSome) →
    (∀ rid t root j rid' t' root' j' c, roots.lookup rid = some (t, root) → roots.lookup rid' = some (t', root') →
      root j = .inl c → root' j' = .inl c → rid = rid' ∧ j = j') →
    (∀ rid, roots.lookup rid = none → u'.listed.lookup rid = none) → (roots.map (·.1)).Nodup →
    (∀ rid t root, roots.lookup rid = some (t, root) → ∃ i run x y n notes, .step i run x (y, some (t, rid, n)) notes ∈ w.S.log.events) → w'.Inv m' := by
  intro w' hsown hsaid hmir hbase hdealt hroots honce hunl hsingle hmarked
  have kn {t x} (k : w.Known t x) : w'.Known t x := ⟨d.has k.1, fun v => u.has (k.2 v)⟩
  have bg {j v₀ t x th H a ts msg} (b : w.Began j v₀ t x th H a ts msg) : w'.Began j v₀ t x th H a ts msg :=
    ⟨b.1, b.2.1, b.2.2.1, kn b.2.2.2.1, b.2.2.2.2⟩
  have old {j v₀ th ts msg} (o : (.inl (.opening th ts msg), v₀) ∈ w.s.seen) (e : (said.lookup (v₀, j)).isSome) : (w.B.said.lookup (v₀, j)).isSome := by
    obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 e
    rcases hsaid _ _ _ e with e | ⟨t, x, a, -⟩
    · rw [show w.B.said.lookup (v₀, j) = some y from e]; rfl
    · exact (Led.ne_tied A o .first a.2.2.2).elim
  have gb {j v₀ t x th H a ts msg} (b : w'.Began j v₀ t x th H a ts msg) (e : (w.B.said.lookup (v₀, j)).isSome) : w.Began j v₀ t x th H a ts msg :=
    ⟨b.1, b.2.1, b.2.2.1, h.known A b.1 b.2.2.2.2.2.2 e, b.2.2.2.2⟩
  have begun {j v₀} (b : w.Begun v₀ j) {t x th H a ts msg} (b' : w'.Began j v₀ t x th H a ts msg) : w.Began j v₀ t x th H a ts msg := by
    obtain ⟨n, e⟩ := Option.isSome_iff_exists.1 b
    obtain ⟨_, _, _, _, _, _, _, _, c, -, all, -⟩ := h.phases.begun _ _ _ b'.1.2.1 e
    exact gb b' (all j (mem_sdiff.2 ⟨c.2.2.1, c.1.2.1⟩)).2
  have tg {r₁ k j y} (v : tagAt w.z r₁ k j y) : tagAt z r₁ k j y := by
    unfold tagAt at v ⊢; split at v
    exacts [z₂ ▸ v, tags v, v]
  refine ⟨⟨h.static.log, h.static.bad, h.static.mute, h.static.pub, h.static.kept, z₂ ▸ h.static.keep, good, room, h.static.shown, h.static.vault, h.static.fallen, stock, h.static.draws, h.static.armed,
      h.static.seen, hsown, z₂ ▸ h.static.signed⟩, { h.seals with }, { h.records with view := fun v j f hj e => ?_, fail := fun rid j f hj e => ?_ },
    { h.tags with said := fun j k v e c => ?_, «true» := fun v j y hj e => ?_ },
    ⟨fun j v₀ t x th H a ts msg b e => ?_, fun v₀ j n hj e => ?_, h.phases.apart, fun c p n e ld => ?_, z₂ ▸ h.phases.below⟩,
    ⟨fun rid j p hj e => ?_, hdealt, hroots, honce, fun rid j p e => (hbase rid j p e).elim (fun e => let ⟨t, root, a, b⟩ := h.runs.based rid j p e; ⟨t, root, r _ _ a, b⟩)
      fun ⟨_, t, root, _, _, _, a, b, _⟩ => ⟨t, root, a, b⟩, hunl, hsingle, hmarked⟩, fun i hi p => ?_⟩
  · obtain ⟨t, x, r₀, H, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, b₁, b₂, b₃, b₄, b₅⟩ := h.records.view v j f hj e
    exact ⟨t, x, r₀, H, a₁, a₂, kn a₃, a₄, a₅, a₆, a₇, a₈, a₉, b₁, b₂, b₃, b₄, fun o => ⟨s _ _ (b₅ o).1, (b₅ o).2⟩⟩
  · obtain ⟨t, x, v, H, a₁, a₂, a₃, a₄⟩ := h.records.fail rid j f hj e
    exact ⟨t, x, v, H, a₁, a₂, kn a₃, a₄⟩
  · obtain ⟨y, a, b⟩ := h.tags.said j k v e c; exact ⟨y, s _ _ a, b⟩
  · rcases hsaid _ _ _ e with e | ⟨t, x, a, rfl⟩
    · rcases h.tags.true _ _ _ hj e with ⟨t, x, H, a₁, a₂, a₃, a₄, a₅⟩ | ⟨v₀, t, x, th, H, a, ts, msg, X, a₁, a₂, a₃⟩
      · exact .inl ⟨t, x, H, a₁, a₂, a₃, a₄, fun f c => let ⟨root, e₁, e₂⟩ := a₅ f c; ⟨root, r _ _ e₁, tg e₂⟩⟩
      · exact .inr ⟨v₀, t, x, th, H, a, ts, msg, X, bg a₁, s.has a₂, a₃⟩
    · obtain ⟨rfl, -, ad, -⟩ := id a
      refine .inl ⟨t, x, [], a, .inl rfl, sent_nil ad, rfl, fun _ c => ?_⟩
      rw [((sent_nil (D := D) (g := w.g) (K := w.K) ad).stage ad).2.2.2.2.2.2.2.2.2.2.1 rfl] at c; cases c
  · have e' := old b.2.2.2.2.2.2 e
    obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈⟩ := h.phases.opened j v₀ t x th H a ts msg (gb b e') e'
    exact ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, fun l => ⟨(a₈ l).1, fun v₀' t' x' th' H' a' ts' m' b' f =>
      have f' := old b'.2.2.2.2.2.2 f; (a₈ l).2 v₀' t' x' th' H' a' ts' m' (gb b' f') f'⟩⟩
  · obtain ⟨t, x, th, H, a, ts, msg, root, a₁, a₂, a₃, a₄, a₅⟩ := h.phases.begun v₀ j n hj e
    refine ⟨t, x, th, H, a, ts, msg, root, bg a₁, r _ _ a₂, fun k c => ⟨(a₃ k c).1, s.has (a₃ k c).2⟩, z₂ ▸ a₄, fun X c => ?_⟩
    obtain ⟨v, y, b₁, b₂, b₃, b₄, b₅⟩ := a₅ X c
    exact ⟨v, y, b₁, s _ _ b₂, b₃, z₂ ▸ b₄, fun e c => ⟨(b₅ e c).1, (b₅ e c).2.1, fun n k ck =>
      let ⟨y', c₁, c₂⟩ := (b₅ e c).2.2 n k ck; ⟨y', s _ _ c₁, c₂⟩⟩⟩
  · have back {c p n} (e : base.lookup c = some p) (ld : p.load = some n) : w.B.base.lookup c = some p :=
      (hbase c.1 c.2 p e).resolve_right fun v => by rw [v.1] at ld; cases ld
    obtain ⟨a₁, a₂, a₃⟩ := h.phases.loads c p n (back e ld) ld
    exact ⟨z₂ ▸ a₁, a₂, fun c' p' e' ld' => a₃ c' p' (back e' ld') ld'⟩
  · refine (hbase rid j p e).elim (fun e => ?_) (·.2)
    obtain ⟨t, root, x, v, H, a₁, a₂, a₃, a₄, a₅, a₆⟩ := h.runs.base rid j p hj e
    refine ⟨t, root, x, v, H, r _ _ a₁, a₂, a₃, a₄, d _ _ a₅, fun f => ?_⟩
    obtain ⟨b₁, b₂, b₃, b₄⟩ := a₆ f
    refine ⟨b₁, b₂, b₃, ?_⟩
    split_ifs at b₄ ⊢
    · obtain ⟨r₀, list, th, c₁, c₂, c₃, c₄, c₅⟩ := b₄
      exact ⟨r₀, list, th, c₁, c₂, fun v₀ t' x' th' H' a ts msg b n => c₃ v₀ t' x' th' H' a ts msg (begun n b) n, hmir _ _ _ _ _ e c₄, c₅⟩
    · exact ⟨fun v₀ t' x' th' H' a ts msg b n => b₄.1 v₀ t' x' th' H' a ts msg (begun n b) n, hmir _ _ _ _ _ e b₄.2⟩
  · refine (h.procs i hi p).imp_right fun ⟨a, a', e, e', sh, ad, n, ok⟩ => ⟨a, a', e, e', sh, ad, n, fun l => (ok l).imp_right ?_⟩
    rintro ⟨H, a₁, a₂, a₃, a₄, a₅, a₆⟩
    refine ⟨H, a₁, a₂, kn a₃, a₄, a₅, a₆.imp (fun ⟨b₁, b₂, b₃, b₄, b₅⟩ => ⟨b₁, b₂, b₃, fun n => s _ _ (b₄ n), b₅⟩)
      fun ⟨b₁, b₂, b₃, b, spent, b₄, b₅, b₆⟩ => ⟨b₁, b₂, b₃, b, spent, b₄, b₅, fun k => (b₆ k).imp_right fun ⟨c, ts, msg, c₁, c₂, c₃, c₄⟩ =>
        ⟨c, ts, msg, c₁, c₂, s.has c₃, c₄.imp_right fun ⟨X, y, d₁, d₂, d₃, d₄, d₅⟩ => ⟨X, y, d₁, d₂, d₃, s _ _ d₄, d₅⟩⟩⟩⟩
end Both
end MoulinMajority.Adaptive.Sealed.OnBytes.Core
