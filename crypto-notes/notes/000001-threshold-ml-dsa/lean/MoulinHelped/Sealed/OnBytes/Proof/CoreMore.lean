import MoulinHelped.Sealed.OnBytes.Proof.CoreGive
import MoulinHelped.Sealed.OnBytes.Proof.CoreMark
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : Both D} {m m' : ℕ} {i : Party G}

namespace Both
/-- Other runs, deals, open messages and seeds, and another state of the game. -/
abbrev richer (w : Both D) (roots : List (Dig × Task G × Root G)) (dealt : List ((Dig × Party G) × Message G)) (base : List ((Dig × Party G) × Base G))
    (said : List ((Dig × Party G) × Message G)) (z : GameState G) (sown : List (Sown G × (Fin 64 → Dig))) : Both D :=
  { w with B := { w.B with roots := roots, dealt := dealt, base := base, said := said }, z := z, u := { w.u with sown := sown } }
def Grows {A C : Type} [BEq A] (l l' : List (A × C)) : Prop := ∀ a c, l.lookup a = some c → l'.lookup a = some c
theorem Grows.has {A C : Type} [BEq A] {l l' : List (A × C)} (h : Grows l l') {a} (u : (l.lookup a).isSome) : (l'.lookup a).isSome := by
  obtain ⟨c, e⟩ := Option.isSome_iff_exists.1 u; simp [h a c e]
theorem Grows.refl {A C : Type} [BEq A] (l : List (A × C)) : Grows l l := fun _ _ => id
theorem Grows.cons {A C : Type} [BEq A] [LawfulBEq A] {l : List (A × C)} {a c} (h : ∀ c', l.lookup a = some c' → c' = c) : Grows l ((a, c) :: l) := fun b c' e => by
  by_cases u : b = a
  · subst u; rw [lookup_at, h c' e]
  · rw [lookup_ne u, e]
/-- A party that sealed on a hash was known then. -/
theorem Inv.known (h : w.Inv m) (A : Apart w.s.seen) {j t x th H} (a : w.At j t x th H) (s : w.B.Gave .view th j) : w.Known t x := by
  obtain ⟨f, e⟩ := Option.isSome_iff_exists.1 s
  obtain ⟨t', x', r, H', a', -, k, -⟩ := h.records.view _ _ _ e
  obtain ⟨rfl, rfl, -⟩ := At.same A a a'
  exact k
theorem Inv.more (h : w.Inv m) (A : Apart w.s.seen) {roots dealt base said z sown} (r : Grows w.B.roots roots) (d : Grows w.B.dealt dealt)
    (s : Grows w.B.said said) (u : Grows w.u.sown sown) (z₂ : z.2 = w.z.2) (tags : w.z.1.tags ⊆ z.1.tags) (good : Sessions.Good z)
    (room : z.1.runs.length + min G.n 128 * m' ≤ G.maxRuns ∧ leads z.1 + m' ≤ G.maxBatches ∧ z.2.attemptsSpent + 32 * m' ≤ G.maxAttempts) :
    let w' := w.richer roots dealt base said z sown
    (∀ y ∈ sown, y.2 = seeds w.g y.1 ∧ ∃ t, Tied w.s.seen t y.1 y.1.th []) →
    (∀ v j y, w'.Spoke v j y → w.Spoke v j y ∨ ∃ t x, w.At j t x v [] ∧ y = w.msg t x []) →
    (∀ c p r₁ t κ spent k, w.B.base.lookup c = some p → Mirror w.z r₁ t κ spent p k → Mirror z r₁ t κ spent p k) →
    (∀ rid j p, base.lookup (rid, j) = some p → w.B.base.lookup (rid, j) = some p ∨ p.load = none ∧ w'.BaseRec rid j p) →
    (∀ c, (dealt.lookup c).isSome ↔ (base.lookup c).isSome) →
    (∀ rid t root, roots.lookup rid = some (t, root) → (∃ nonces, (.inl (.rid t nonces), rid) ∈ w.s.seen) ∧ t.Ok ∧ Batched t ∧
      (∀ j c, root j = .inl c → c < z.1.runs.length) ∧
      (∀ j ∈ t.parties \ G.corrupt, (z.2.share t j).isSome → ∃ c, root j = .inl c ∧ (dealt.lookup (rid, j) = none → z.1.runs[c]? = some (freshRun j t))) ∧
      Tabled w.g z t root rid) →
    (∀ rid t root j rid' t' root' j' c, roots.lookup rid = some (t, root) → roots.lookup rid' = some (t', root') →
      root j = .inl c → root' j' = .inl c → rid = rid' ∧ j = j') → w'.Inv m' := by
  intro w' hsown hsaid hmir hbase hdealt hroots honce
  have kn {t x} (k : w.Known t x) : w'.Known t x := ⟨d.has k.1, fun v => u.has (k.2 v)⟩
  have bg {j f v₀ t x th H a ts msg} (b : w.Began j f v₀ t x th H a ts msg) : w'.Began j f v₀ t x th H a ts msg :=
    ⟨b.1, b.2.1, b.2.2.1, kn b.2.2.2.1, b.2.2.2.2⟩
  have old {j f v₀ th ts msg} (o : (.inl (.opening th f ts msg), v₀) ∈ w.s.seen) (e : w'.Opened f v₀ j) : w.Opened f v₀ j := by
    cases f
    swap; · exact e
    obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (show (said.lookup (v₀, j)).isSome from e)
    rcases hsaid _ _ _ e with e | ⟨t, x, a, -⟩
    · show (w.B.said.lookup (v₀, j)).isSome; rw [show w.B.said.lookup (v₀, j) = some y from e]; rfl
    · exact (Led.ne_tied A o .first a.2.2.2).elim
  have op {j f v₀} (e : w.Opened f v₀ j) : w'.Opened f v₀ j := by
    cases f
    exacts [s.has e, e]
  have gb {j f v₀ t x th H a ts msg} (b : w'.Began j f v₀ t x th H a ts msg) : w.Began j f v₀ t x th H a ts msg :=
    ⟨b.1, b.2.1, b.2.2.1, h.known A b.1 b.2.2.2.2.2.2.1, b.2.2.2.2⟩
  have sp {a} (e : Sessions.Spoke z a) : Sessions.Spoke w.z a := by unfold Sessions.Spoke at e ⊢; exact z₂ ▸ e
  have tg {r₁ k j y} (v : tagAt w.z r₁ k j y) : tagAt z r₁ k j y := by
    unfold tagAt at v ⊢; split at v
    exacts [z₂ ▸ v, tags v, v]
  refine ⟨⟨h.static.log, h.static.bad, h.static.mute, h.static.pub, h.static.kept, z₂ ▸ h.static.keep, good, room, h.static.shown, h.static.armed,
      h.static.seen, hsown, fun a e => h.static.signed a (sp e),
      z₂ ▸ h.static.pads, z₂ ▸ h.static.waits⟩, { h.seals with }, { h.records with view := fun v j f e => ?_, fail := fun rid j f e => ?_ },
    { h.tags with said := fun j k v e c => ?_, «true» := fun v j y e => ?_ },
    ⟨fun j f v₀ t x th H a ts msg b e => ?_, fun v₀ j n e => ?_, h.phases.apart, fun c p n e ld => ?_⟩, ⟨fun rid j p e => ?_, hdealt, hroots, honce⟩,
    { h.pads with record := fun v j f e => ?_ }, fun i hi p => ?_⟩
  · obtain ⟨t, x, r₀, H, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, b₁, b₂, b₃, b₄, b₅⟩ := h.records.view v j f e
    exact ⟨t, x, r₀, H, a₁, a₂, kn a₃, a₄, a₅, a₆, a₇, a₈, a₉, b₁, b₂, b₃, b₄, fun o => ⟨s _ _ (b₅ o).1, (b₅ o).2⟩⟩
  · obtain ⟨t, x, v, H, a₁, a₂, a₃, a₄⟩ := h.records.fail rid j f e
    exact ⟨t, x, v, H, a₁, a₂, kn a₃, a₄⟩
  · obtain ⟨y, a, b⟩ := h.tags.said j k v e c; exact ⟨y, s _ _ a, b⟩
  · rcases hsaid _ _ _ e with e | ⟨t, x, a, rfl⟩
    · rcases h.tags.true _ _ _ e with ⟨t, x, H, a₁, a₂, a₃, a₄, a₅⟩ | ⟨v₀, t, x, th, H, a, ts, msg, X, a₁, a₂, a₃⟩
      · exact .inl ⟨t, x, H, a₁, a₂, a₃, a₄, fun f c => let ⟨root, e₁, e₂⟩ := a₅ f c; ⟨root, r _ _ e₁, tg e₂⟩⟩
      · exact .inr ⟨v₀, t, x, th, H, a, ts, msg, X, bg a₁, s.has a₂, a₃⟩
    · obtain ⟨rfl, -, ad, -⟩ := id a
      have st := (sent_nil (D := D) (g := w.g) (K := w.K) ad).stage ad
      refine .inl ⟨t, x, [], a, .inl rfl, .inl (sent_nil ad), (if_neg st.2.2.2.1).symm, fun _ c => ?_⟩
      rw [echoAt, if_neg st.2.2.2.1, st.2.2.2.2.2.2.2.2.2.2.1 rfl] at c; cases c
  · obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈⟩ := h.phases.opened j f v₀ t x th H a ts msg (gb b) (old b.seen e)
    exact ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, fun l => ⟨(a₈ l).1, fun f' v₀' t' x' th' H' a' ts' m' b' o =>
      (a₈ l).2 f' v₀' t' x' th' H' a' ts' m' (gb b') (old b'.seen o)⟩⟩
  · obtain ⟨a₀, f, t, x, th, H, a, ts, msg, root, a₁, a₂, a₃, a₄⟩ := h.phases.begun v₀ j n e
    refine ⟨z₂ ▸ a₀, f, t, x, th, H, a, ts, msg, root, bg a₁, r _ _ a₂, fun k c => ⟨(a₃ k c).1, op (a₃ k c).2⟩, ?_⟩
    cases f
    swap
    · obtain ⟨⟨v, b, q₁, q₂, q₃, q₄, q₅, q₆⟩, q₇⟩ : w.Quick v₀ j t x a ts msg root n := a₄
      refine ⟨⟨v, b, q₁, q₂, q₃, q₄, q₅, fun l => ?_⟩, q₇⟩
      obtain ⟨π, c₁, c₂, c₃⟩ := q₆ l
      exact ⟨π, c₁, by unfold Waits at c₂ ⊢; exact z₂ ▸ c₂, c₃⟩
    obtain ⟨a₄, a₅⟩ := a₄
    refine ⟨z₂ ▸ a₄, fun X c => ?_⟩
    obtain ⟨v, y, b₁, b₂, b₃, b₄, b₅⟩ := a₅ X c
    exact ⟨v, y, b₁, s _ _ b₂, b₃, z₂ ▸ b₄, fun e c => ⟨(b₅ e c).1, (b₅ e c).2.1, fun n k ck =>
      let ⟨y', c₁, c₂⟩ := (b₅ e c).2.2 n k ck; ⟨y', s _ _ c₁, c₂⟩⟩⟩
  · have back {c p n} (e : base.lookup c = some p) (ld : p.load = some n) : w.B.base.lookup c = some p :=
      (hbase c.1 c.2 p e).resolve_right fun v => by rw [v.1] at ld; cases ld
    obtain ⟨a₁, a₂, a₃⟩ := h.phases.loads c p n (back e ld) ld
    exact ⟨z₂ ▸ a₁, a₂, fun c' p' e' ld' => a₃ c' p' (back e' ld') ld'⟩
  · refine (hbase rid j p e).elim (fun e => ?_) (·.2)
    obtain ⟨t, root, x, v, H, a₁, a₂, a₃, a₄, a₅, a₆⟩ := h.runs.base rid j p e
    refine ⟨t, root, x, v, H, r _ _ a₁, a₂, a₃, a₄, d _ _ a₅, fun f => ?_⟩
    obtain ⟨b₁, b₂, b₃, b₄⟩ := a₆ f
    refine ⟨b₁, b₂, b₃, ?_⟩
    split_ifs at b₄ ⊢
    · obtain ⟨r₀, list, th, c₁, c₂, c₀, c₃, c₄⟩ := b₄
      exact ⟨r₀, list, th, c₁, c₂, c₀, fun f v₀ t' x' th' H' a ts msg b n => c₃ f v₀ t' x' th' H' a ts msg (gb b) n, hmir _ _ _ _ _ _ _ e c₄⟩
    · exact ⟨fun f v₀ t' x' th' H' a ts msg b n => b₄.1 f v₀ t' x' th' H' a ts msg (gb b) n, hmir _ _ _ _ _ _ _ e b₄.2⟩
  · obtain ⟨v₀, t, x, th, H, a, ts, msg, Y, b, p₁, p₂⟩ := h.pads.record v j f e
    exact ⟨v₀, t, x, th, H, a, ts, msg, Y, b, bg p₁, p₂⟩
  · refine (h.procs i hi p).imp_right fun ⟨a, a', e, e', sh, ad, n, ok⟩ => ⟨a, a', e, e', sh, ad, n, fun l => (ok l).imp_right ?_⟩
    rintro ⟨H, a₁, a₂, a₃, a₄, a₅, a₆⟩
    refine ⟨H, a₁, a₂, kn a₃, a₄, a₅, a₆.imp (fun ⟨b₁, b₂, b₃, b₄, b₅⟩ => ⟨b₁, b₂, b₃, fun n => s _ _ (b₄ n), b₅⟩)
      fun ⟨b₁, b₂, b₀, b₃, b, spent, b₄, b₅, b₆⟩ => ⟨b₁, b₂, b₀, b₃, b, spent, b₄, b₅, fun k => (b₆ k).imp_right fun ⟨c, f, ts, msg, c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈⟩ =>
        ⟨c, f, ts, msg, c₁, c₂, op c₃, c₄, c₅, c₆, c₇, c₈.imp_right (Or.imp_right fun ⟨u, X, y, d₁, d₂, d₃, d₄, d₅⟩ => ⟨u, X, y, d₁, d₂, d₃, s _ _ d₄, d₅⟩)⟩⟩⟩
end Both
end MoulinHelped.Sealed.OnBytes.Core
