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
variable {w : Both D} {m : ℕ}

namespace Both
/-- The tables of seals, the failed sessions, the early runs and the released names change. -/
def failing (w : Both D) (s : Mid G) (b : Books D) (W : World G) (u : Shelf G) : Both D := { w with
  s := { w.s with formed := s.formed, fresh := s.fresh, held := s.held }
  B := { w.B with formed := b.formed, fresh := b.fresh, left := b.left, pads := b.pads, failed := b.failed }
  z := (W, w.z.2)
  u := { u with sown := w.u.sown } }
variable {s : Mid G} {b : Books D} {W : World G} {u : Shelf G}
/-- Nothing changes under the label view. -/
structure Views (w : Both D) (s : Mid G) (b : Books D) : Prop where
  (formed : ∀ v j, s.formed.lookup (.view, v, j) = w.s.formed.lookup (.view, v, j)) (held : ∀ v j, s.held.lookup (.view, v, j) = w.s.held.lookup (.view, v, j))
  (books : ∀ v j, b.formed.lookup (.view, v, j) = w.B.formed.lookup (.view, v, j))
variable (V' : w.Views s b)
include V'
theorem Views.gave {v j} : (w.failing s b W u).B.Gave .view v j ↔ w.B.Gave .view v j := by rw [Books.Gave, Books.Gave, ← V'.books]; rfl
theorem Views.whole {v S} : (w.failing s b W u).B.Whole .view v S ↔ w.B.Whole .view v S := forall₂_congr fun _ _ => V'.gave
theorem Views.open {t v H} : (w.failing s b W u).Open t v H ↔ w.Open t v H := or_congr_right V'.whole
theorem Views.passed {j t x v H} : (w.failing s b W u).Passed j t x v H ↔ w.Passed j t x v H :=
  forall₃_congr fun _ _ _ => and_congr_right' (and_congr_right' (and_congr_right' (forall₂_congr fun _ _ => and_congr_left' V'.open)))
theorem Views.began {j v₀ t x th H a ts msg} : (w.failing s b W u).Began j v₀ t x th H a ts msg ↔ w.Began j v₀ t x th H a ts msg :=
  and_congr_right' (and_congr_left' V'.passed)
theorem Views.held' {v j S m} (h : w.Held .view v j S m) : (w.failing s b W u).Held .view v j S m :=
  ⟨(V'.formed ..).trans h.1, h.2.imp (fun e => (V'.held ..).trans e) fun e => ⟨(V'.held ..).trans e.1, fun k mk => by
    have := e.2 k mk; rwa [Mid.Gave, ← V'.formed] at this⟩⟩
theorem Views.pad {v j S} : (w.failing s b W u).pad .view v j S = w.pad .view v j S := congrArg (Option.elim · _ _) (V'.held v j)
theorem Inv.failing (h : w.Inv m) (sl : (w.failing s b W u).Seals) (gr : Grown w.g w.u u)
    (fail : ∀ rid j f, j ∉ G.corrupt → b.formed.lookup (.failed, rid, j) = some f → (w.failing s b W u).FailRec rid j f)
    (failed : ∀ rid j κ, b.failed.lookup (rid, j) = some κ →
      ∃ t nonces, (.inl (.rid t nonces), rid) ∈ w.s.seen ∧ t.Ok ∧ Batched t ∧ j ∈ t.parties ∧ b.Whole .failed rid t.parties ∧
        ∀ k ∈ t.parties, κ k = streams w.g w.K j rid k)
    (shape : ∀ l v j S, s.formed.lookup (l, v, j) = some S → Shaped w.s.seen v S l)
    (more : ∀ c, b.failed.lookup c = none → w.B.failed.lookup c = none) (good : Sessions.Good (W, w.z.2)) (len : W.runs.length = w.z.1.runs.length)
    (ld : leads W ≤ leads w.z.1) (tags : w.z.1.tags ⊆ W.tags) (tables : W.tables = w.z.1.tables)
    (runs : ∀ e, W.runs[e]? = w.z.1.runs[e]? ∨ ∃ c p, w.B.base.lookup c = some p ∧ p.no = e ∧ (b.failed.lookup c).isSome) : (w.failing s b W u).Inv m := by
  obtain ⟨st, -, rc, tg, ph, rn, pr⟩ := id h
  have gr' : Grown w.g w.u (w.failing s b W u).u := ⟨gr.1, gr.2, gr.3, gr.4⟩
  have tag {r₁ mem j y} (v : tagAt w.z r₁ mem j y) : tagAt (W, w.z.2) r₁ mem j y := by
    unfold tagAt at v ⊢; split
    all_goals simp_all only
    exact tags v
  have same {rid t root j c} (r : w.B.roots.lookup rid = some (t, root)) (e : root j = .inl c)
      (n : w.B.base.lookup (rid, j) = none ∨ b.failed.lookup (rid, j) = none) : W.runs[c]? = w.z.1.runs[c]? := by
    refine (runs c).resolve_right fun ⟨⟨rid', j'⟩, p, e₁, e₂, e₃⟩ => ?_
    obtain ⟨t', root', r', e'⟩ := rn.based rid' j' p e₁
    obtain ⟨rfl, rfl⟩ := rn.once _ _ _ _ _ _ _ _ _ r r' e (e₂ ▸ e')
    rcases n with n | n
    · cases n.symm.trans e₁
    · rw [n] at e₃; cases e₃
  have mirror {rid t root j p r₁ sp mem} (r : w.B.roots.lookup rid = some (t, root)) (e : root j = .inl p.no) (n : b.failed.lookup (rid, j) = none)
      (v : Twin w.z r₁ sp p mem) : Twin (W, w.z.2) r₁ sp p mem := by
    have := same r e (.inr n)
    refine ⟨?_, fun s => (v.2 s).kept this fun _ _ u => tables ▸ u⟩
    replace v := v.1
    unfold Mirror at v ⊢; split
    all_goals simp only [*] at v ⊢
    · simpa only [World.own, tables, this] using v
    · exact v
  refine ⟨{ st with good := good, room := ⟨len ▸ st.room.1, by have := st.room.2.1; show leads W + m ≤ _; omega, st.room.2.2⟩, stock := st.stock.grown gr' }, sl,
    ⟨fun v j f hj e => ?_, fail, fun j v t x H v' t' x' H' l g g' => rc.line j v t x H v' t' x' H' l (V'.gave.1 g) (V'.gave.1 g'), failed,
      fun v j f t x H e a => rc.hist v j f t x H ((V'.books v j).symm.trans e) a, shape⟩,
    { tg with mine := fun j k v e hj c => ?_, true := fun v j y hj c => ?_, given := fun j t x v H a c => tg.given j t x v H a (V'.gave.1 c) }, { ph with opened := fun j v₀ t x th H a ts msg bg sd => ?_, begun := fun v₀ j n hj c => ?_ },
    { rn with base := fun rid j p hj c => ?_, roots := fun rid t root c => ?_, unlisted := fun rid c => gr'.listed ▸ rn.unlisted rid c }, fun i hi p => ?_⟩
  · obtain ⟨t, x, r, H, p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, q₁, q₂, q₃, q₄, q₅⟩ := rc.view v j f hj ((V'.books v j).symm.trans e)
    exact ⟨t, x, r, H, p₁, V'.passed.2 p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, q₁, q₂, V'.held' q₃, by rw [V'.pad]; exact q₄, fun c => q₅ (V'.whole.1 c)⟩
  · exact (tg.mine j k v e hj c).imp_right fun ⟨t, x, H, p₁, p₂, p₃, p₄⟩ => ⟨t, x, H, p₁, p₂, V'.gave.2 p₃, p₄⟩
  · exact (tg.true v j y hj c).imp (fun ⟨t, x, H, p₁, p₂, p₃, p₄, p₅⟩ => ⟨t, x, H, p₁, V'.open.2 p₂, p₃, p₄, fun n e =>
      let ⟨root, r, v⟩ := p₅ (more _ n) e; ⟨root, r, tag v⟩⟩) fun ⟨v₀, t, x, th, H, a, ts, msg, X, p₁, p₂⟩ => ⟨v₀, t, x, th, H, a, ts, msg, X, V'.began.2 p₁, p₂⟩
  · obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈⟩ := ph.opened j v₀ t x th H a ts msg (V'.began.1 bg) sd
    exact ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, fun l => ⟨(p₈ l).1, fun v₀' t' x' th' H' a' ts' m' b' => (p₈ l).2 v₀' t' x' th' H' a' ts' m' (V'.began.1 b')⟩⟩
  · obtain ⟨t, x, th, H, a, ts, msg, root, p₁, p₂⟩ := ph.begun v₀ j n hj c
    exact ⟨t, x, th, H, a, ts, msg, root, V'.began.2 p₁, p₂⟩
  · obtain ⟨t, root, x, v, H, p₁, p₂, p₃, p₄, p₅, p₆⟩ := rn.base rid j p hj c
    refine ⟨t, root, x, v, H, p₁, p₂, p₃, p₄, p₅, fun n => ?_⟩
    obtain ⟨q₁, q₂, q₃, q₄⟩ := p₆ (more _ n)
    refine ⟨V'.open.2 q₁, q₂, fun v' t' x' H' a e₁ e₂ e₃ e₄ => q₃ v' t' x' H' a e₁ e₂ e₃ (V'.whole.1 e₄), ?_⟩
    split_ifs at q₄ ⊢
    · obtain ⟨r, list, th, s₁, s₂, s₃, s₄, s₅⟩ := q₄
      exact ⟨r, list, th, s₁, s₂, fun v₀ t' x' th' H' a ts msg bg => s₃ v₀ t' x' th' H' a ts msg (V'.began.1 bg), mirror p₁ p₂ n s₄, s₅⟩
    · exact ⟨fun v₀ t' x' th' H' a ts msg bg => q₄.1 v₀ t' x' th' H' a ts msg (V'.began.1 bg), mirror p₁ p₂ n q₄.2⟩
  · obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈⟩ := rn.roots rid t root c
    refine ⟨p₁, p₂, p₃, fun j e v => (p₄ j e v).trans_eq len.symm, fun j mj sh => ?_, fun T v a c l => p₆ T (tables ▸ v) a c (gr'.lists.1 l),
      by rw [Lists, gr'.listed]; exact p₇, tables ▸ p₈⟩
    obtain ⟨e, v₁, v₂⟩ := p₅ j mj sh
    refine ⟨e, v₁, fun n => (same c v₁ (.inl ?_)).trans (v₂ n)⟩
    exact Option.not_isSome_iff_eq_none.1 fun v => by have := (rn.dealt _).2 v; rw [show w.B.dealt.lookup (rid, j) = none from n] at this; cases this
  · refine (pr i hi p).imp_right fun ⟨a, a', p₁, p₂, p₃, p₄, p₅, p₆⟩ => ⟨a, a', p₁, p₂, p₃, p₄, p₅, fun l => (p₆ l).imp_right
      fun ⟨H, q₁, q₂, q₃, q₄, q₅, q₆⟩ => ⟨H, q₁, V'.passed.2 q₂, q₃, q₄, q₅, q₆.imp_left fun ⟨r₁, r₂, r₃, r₄, r₅, r₆⟩ =>
        ⟨r₁, r₂, r₃, r₄, fun n => V'.gave.2 (r₅ n), r₆⟩⟩⟩
end Both
end MoulinMajority.Adaptive.Sealed.OnBytes.Core
