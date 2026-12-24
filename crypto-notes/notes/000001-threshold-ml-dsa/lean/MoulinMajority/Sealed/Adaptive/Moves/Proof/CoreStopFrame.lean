import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreRel
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (answers batchAt spend phaseAt commons Like Shade rooted Late lastOf spent Stocked Grown)
variable {G : Setup} {α β : Type} {W : Gear G}
variable {w : Both W} {m : ℕ}

namespace Both
/-- The tables of seals, the failed sessions, the early runs and the released names change. -/
def failing (w : Both W) (s : Mid G) (b : Books W) (E : World G) (u : Shelf G) : Both W := { w with
  s := { w.s with formed := s.formed, fresh := s.fresh, held := s.held }
  B := { w.B with formed := b.formed, fresh := b.fresh, left := b.left, pads := b.pads, failed := b.failed }
  z := (E, w.z.2)
  u := { u with sown := w.u.sown } }
variable {s : Mid G} {b : Books W} {E : World G} {u : Shelf G}
/-- Nothing changes under the label view. -/
structure Views (w : Both W) (s : Mid G) (b : Books W) : Prop where
  (formed : ∀ v j, s.formed.lookup (.view, v, j) = w.s.formed.lookup (.view, v, j)) (held : ∀ v j, s.held.lookup (.view, v, j) = w.s.held.lookup (.view, v, j))
  (books : ∀ v j, b.formed.lookup (.view, v, j) = w.B.formed.lookup (.view, v, j))
variable (V' : w.Views s b)
include V'
theorem Views.gave {v j} : (w.failing s b E u).B.Gave .view v j ↔ w.B.Gave .view v j := by rw [Books.Gave, Books.Gave, ← V'.books]; rfl
theorem Views.out {v S j κ} : (w.failing s b E u).B.Out .view v S j κ ↔ w.B.Out .view v S j κ :=
  forall₂_congr fun k _ => by rw [Books.Met, Books.Met, ← V'.books]; rfl
theorem Views.open {j o v H} : (w.failing s b E u).Open j o v H ↔ w.Open j o v H := or_congr_right (and_congr V'.gave V'.out)
theorem Views.passed {j o H} : (w.failing s b E u).Passed j o H ↔ w.Passed j o H :=
  forall₃_congr fun _ _ _ => and_congr_right' (and_congr_right' (and_congr_right' (and_congr_left' V'.open)))
theorem Views.began {j v₀ o th H a ts msg} : (w.failing s b E u).Began j v₀ o th H a ts msg ↔ w.Began j v₀ o th H a ts msg :=
  and_congr_right' (and_congr_left' V'.passed)
theorem Views.held' {v j S κ m} (h : w.Held .view v j S κ m) : (w.failing s b E u).Held .view v j S κ m :=
  ⟨(V'.formed ..).trans h.1, h.2.imp (fun e => (V'.held ..).trans e) fun e => ⟨(V'.held ..).trans e.1, fun k mk => by
    have := e.2 k mk; rwa [Mid.Met, ← V'.formed] at this⟩⟩
theorem Views.pad {v j S κ} : (w.failing s b E u).pad .view v j S κ = w.pad .view v j S κ := congrArg (Option.elim · _ _) (V'.held v j)
theorem Inv.failing (h : w.Inv m) (sl : (w.failing s b E u).Seals) (gr : OnBytes.Core.Grown (narrow w.g) w.u u)
    (fail : ∀ rid j f, j ∉ G.corrupt → b.formed.lookup (.failed, rid, j) = some f → (w.failing s b E u).FailRec rid j f)
    (failed : ∀ rid j κ, b.failed.lookup (rid, j) = some κ → (w.failing s b E u).Failed rid j κ)
    (shape : ∀ l v j x, s.formed.lookup (l, v, j) = some x → w.Shaped v x.1 x.2.new l)
    (more : ∀ c, b.failed.lookup c = none → w.B.failed.lookup c = none) (good : Tidy w.d (E, w.z.2)) (len : E.runs.length = w.z.1.runs.length)
    (ld : ∀ k, leaders E k ≤ leaders w.z.1 k) (tags : w.z.1.tags ⊆ E.tags) (tables : E.tables = w.z.1.tables)
    (runs : ∀ e, E.runs[e]? = w.z.1.runs[e]? ∨ ∃ c p, w.B.base.lookup c = some p ∧ p.no = e ∧ (b.failed.lookup c).isSome) : (w.failing s b E u).Inv m := by
  obtain ⟨st, nm, so, -, rc, tg, ph, rn, pr⟩ := id h
  have gr' : OnBytes.Core.Grown (narrow w.g) w.u (w.failing s b E u).u := ⟨gr.1, gr.2, gr.3, gr.4⟩
  have tag {r₁ mem j y} (v : tagAt w.z r₁ mem j y) : tagAt (E, w.z.2) r₁ mem j y := by
    unfold tagAt OnBytes.Core.tagAt at v ⊢; split
    all_goals simp_all only
    exact tags v
  have same {rid t root j c} (r : w.B.roots.lookup rid = some (t, root)) (e : root j = .inl c)
      (n : w.B.base.lookup (rid, j) = none ∨ b.failed.lookup (rid, j) = none) : E.runs[c]? = w.z.1.runs[c]? := by
    refine (runs c).resolve_right fun ⟨⟨rid', j'⟩, p, e₁, e₂, e₃⟩ => ?_
    obtain ⟨t', root', r', e'⟩ := rn.based rid' j' p e₁
    obtain ⟨rfl, rfl⟩ := rn.once _ _ _ _ _ _ _ _ _ r r' e (e₂ ▸ e')
    rcases n with n | n
    · cases n.symm.trans e₁
    · rw [n] at e₃; cases e₃
  have mirror {rid t root j p r₁ sp mem} (r : w.B.roots.lookup rid = some (t, root)) (e : root j = .inl p.no) (n : b.failed.lookup (rid, j) = none)
      (v : Mirror w.z r₁ sp p mem) : Mirror (E, w.z.2) r₁ sp p mem := by
    have := same r e (.inr n)
    unfold Mirror OnBytes.Core.Mirror at v ⊢; split
    all_goals simp only [*] at v ⊢
    · simpa only [World.own, tables, this] using v
    · exact v
  refine ⟨{ st with
      tidy := good, room := ⟨len ▸ st.room.1, (Nat.add_le_add_right (ld 1) m).trans st.room.2.1, st.room.2.2⟩
      caps := ⟨(ld 0).trans st.caps.1, (ld 2).trans st.caps.2⟩, stock := st.stock.grown gr'
      fits := ⟨st.fits.1, st.fits.2, st.fits.3, st.fits.4, st.fits.5, st.fits.6⟩ }, { nm with },
    { so with made := fun i hi y my => ?_, began := fun rid c => ?_ }, sl,
    ⟨fun v j f hj e => ?_, fail, fun j v o H v' o' H' l g g' => rc.line j v o H v' o' H' l (V'.gave.1 g) (V'.gave.1 g'), failed,
      fun v j f o H e a => rc.hist v j f o H ((V'.books v j).symm.trans e) a, shape⟩,
    { tg with mine := fun h j k v e hj c => ?_, said := fun h j k v e hj c => ?_, true := fun v j y hj c => ?_,
              given := fun j o v H a c => tg.given j o v H a (V'.gave.1 c) },
    { ph with opened := fun j v₀ o th H a ts msg bg sd => ?_, begun := fun v₀ j n hj c => ?_,
              tagged := fun j v₀ o th H a ts msg X v y s bg => ph.tagged j v₀ o th H a ts msg X v y s (V'.began.1 bg) },
    { rn with base := fun rid j p hj c => ?_, roots := fun rid t root c => ?_, unlisted := fun rid c => gr'.listed ▸ rn.unlisted rid c }, fun i hi p => ?_⟩
  · obtain ⟨p₁, o, v, H, p₂, p₃, p₄⟩ := so.made i hi y my
    exact ⟨p₁, o, v, H, p₂, V'.passed.2 p₃, p₄⟩
  · obtain ⟨t, root, p₁, p₂, p₃⟩ := so.began rid c
    exact ⟨t, root, p₁, p₂, fun j mj => let ⟨o, v, H, q₁, q₂, q₃, q₄⟩ := p₃ j mj; ⟨o, v, H, q₁, q₂, V'.open.2 q₃, q₄⟩⟩
  · obtain ⟨o, r, H, p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, q₁, q₂, q₃, q₄, q₅, q₆, q₇, q₈⟩ := rc.view v j f hj ((V'.books v j).symm.trans e)
    refine ⟨o, r, H, p₁, V'.passed.2 p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, q₁, q₂, q₃, q₄, V'.held' q₅, by rw [V'.pad]; exact q₆, q₇, ?_⟩
    split_ifs with c
    · rw [if_pos (V'.out.1 c)] at q₈; exact q₈
    · rw [if_neg fun v => c (V'.out.2 v)] at q₈; exact q₈
  · exact (tg.mine h j k v e hj c).imp_right fun ⟨o, H, p₁, p₂, p₃, p₄⟩ => ⟨o, H, p₁, p₂, V'.gave.2 p₃, p₄⟩
  · exact (tg.said h j k v e hj c).imp_right fun ⟨o, x, p₁, p₂, p₃, p₄⟩ => ⟨o, x, p₁, p₂, V'.gave.2 p₃, p₄⟩
  · exact (tg.true v j y hj c).imp (fun ⟨o, H, p₁, p₂, p₃, p₄, p₅⟩ => ⟨o, H, p₁, V'.open.2 p₂, p₃, p₄, fun n e k =>
      let ⟨root, r, v⟩ := p₅ (more _ n) e k; ⟨root, r, tag v⟩⟩) fun ⟨v₀, o, th, H, a, ts, msg, X, p₁, p₂⟩ => ⟨v₀, o, th, H, a, ts, msg, X, V'.began.2 p₁, p₂⟩
  · obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈⟩ := ph.opened j v₀ o th H a ts msg (V'.began.1 bg) sd
    exact ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, fun l => ⟨(p₈ l).1, fun v₀' o' th' H' a' ts' m' b' => (p₈ l).2 v₀' o' th' H' a' ts' m' (V'.began.1 b')⟩⟩
  · obtain ⟨o, th, H, a, ts, msg, root, p₁, p₂⟩ := ph.begun v₀ j n hj c
    exact ⟨o, th, H, a, ts, msg, root, V'.began.2 p₁, p₂⟩
  · obtain ⟨o, root, v, H, p₁, p₂, p₃, p₄, p₅, p₅', p₆⟩ := rn.base rid j p hj c
    refine ⟨o, root, v, H, p₁, p₂, p₃, p₄, p₅, p₅', fun n => ?_⟩
    obtain ⟨q₁, q₂, q₀, q₃, q₄⟩ := p₆ (more _ n)
    refine ⟨V'.open.2 q₁, q₂, q₀, fun v' o' H' a e₁ e₂ e₃ => q₃ v' o' H' a e₁ e₂ (V'.open.1 e₃), ?_⟩
    by_cases c₁ : ¬ isBatch o.t
    · rw [if_pos c₁] at q₄ ⊢
      refine ⟨q₄.1, ?_⟩
      replace q₄ := q₄.2
      by_cases c₂ : H = []
      · rw [if_pos c₂] at q₄ ⊢
        exact mirror p₁ p₂ n q₄
      rw [if_neg c₂] at q₄ ⊢
      by_cases c₃ : rid ∈ w.B.stored ∧ Writes o.t j
      · rw [if_pos c₃] at q₄; rw [if_pos (show rid ∈ (w.failing s b E u).B.stored ∧ Writes o.t j from c₃)]
        obtain ⟨r, v', y, s₁, s₂, s₃, s₄⟩ := q₄
        exact ⟨r, v', y, s₁, s₂, s₃, mirror p₁ p₂ n s₄⟩
      · rw [if_neg c₃] at q₄; rw [if_neg (show ¬ (rid ∈ (w.failing s b E u).B.stored ∧ Writes o.t j) from c₃)]
        exact mirror p₁ p₂ n q₄
    rw [if_neg c₁] at q₄ ⊢
    split_ifs at q₄ ⊢
    · obtain ⟨r, list, th, s₁, s₂, s₃, s₄, s₅⟩ := q₄
      exact ⟨r, list, th, s₁, s₂, fun v₀ o' th' H' a ts msg bg => s₃ v₀ o' th' H' a ts msg (V'.began.1 bg), mirror p₁ p₂ n s₄, s₅⟩
    · exact ⟨fun v₀ o' th' H' a ts msg bg => q₄.1 v₀ o' th' H' a ts msg (V'.began.1 bg), mirror p₁ p₂ n q₄.2⟩
  · obtain ⟨p₁, p₂, p₃, p₄, p₅, ⟨T, p₆, p₇⟩, p₈⟩ := rn.roots rid t root c
    refine ⟨p₁, p₂, p₃, fun j e v => (p₄ j e v).trans_eq len.symm, fun j mj => ?_, ⟨T, tables ▸ p₆, fun a c l => p₇ a c (gr'.lists.1 l)⟩,
      let ⟨S, e, v⟩ := p₈; ⟨S, gr'.listed ▸ e, v⟩⟩
    obtain ⟨e, v₁, v₂⟩ := p₅ j mj
    refine ⟨e, v₁, fun n => (same c v₁ (.inl ?_)).trans (v₂ n)⟩
    exact Option.not_isSome_iff_eq_none.1 fun v => by have := (rn.dealt _).2 v; rw [show w.B.dealt.lookup (rid, j) = none from n] at this; cases this
  · refine (pr i hi p).imp_right fun ⟨a, a', p₁, p₂, p₃, p₄, p₅, p₅', p₅'', p₆⟩ => ⟨a, a', p₁, p₂, p₃, p₄, p₅, p₅', p₅'', fun l => (p₆ l).imp_right
      fun ⟨o, H, q₀, q₀', q₀'', q₁, q₂, q₃, q₄, q₅, q₆⟩ => ⟨o, H, q₀, q₀', q₀'', q₁, V'.passed.2 q₂, q₃, q₄, q₅, q₆.imp_left fun ⟨r₁, r₂, r₃, r₄, r₅, r₆⟩ =>
        ⟨r₁, r₂, r₃, r₄, fun n => V'.gave.2 (r₅ n), r₆⟩⟩⟩
end Both
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
