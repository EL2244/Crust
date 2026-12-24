import MoulinMajority.Sealed.Adaptive.Proof.CoreRel
import MoulinMajority.Sealed.Adaptive.Proof.CoreGame
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Sealed.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : Both D} {m : ℕ} {i : Party G} {run p : ℕ}

namespace Both
/-- The log of hashes and the log of the game grow, the shadows of i take the open messages, and process p of i leaves both desks. -/
def grown (w : Both D) (i : Party G) (p : ℕ) (new : Seen G) (e : Event (layered D)) : Both D := { w with
  S := ⟨w.S.log.add e, w.S.recs, update w.S.desk i { w.S.desk i with procs := update (w.S.desk i).procs p none }⟩
  s := { w.s with seen := new ++ w.s.seen }
  B := { w.B with
    log := w.B.log.add e
    desk := update w.B.desk i { w.B.desk i with procs := update (fun q => ((w.B.desk i).procs q).map (w.B.mended i)) p none } } }
/-- Process p of i joins both desks. -/
def seated (w : Both D) (i : Party G) (p : ℕ) (a a' : Proc G) : Both D := { w with
  S := { w.S with desk := update w.S.desk i { w.S.desk i with procs := update (w.S.desk i).procs p (some a) } }
  B := { w.B with desk := update w.B.desk i { w.B.desk i with procs := update (w.B.desk i).procs p (some a') } } }
theorem Inv.mono {m'} (h : w.Inv m) (u : m' ≤ m) : w.Inv m' :=
  { h with static := { h.static with room := by have := h.static.room; have := Nat.mul_le_mul_left (min G.n 128) u; omega } }
theorem signers_taggers {t : Task G} {d} : t.signers ⊆ taggers t d := by
  unfold taggers; split
  exacts [fun _ u => u, signers_sub]
theorem ages_add (L : Log (layered D)) (e j rid) : ages L j rid <:+ ages (L.add e) j rid := by
  unfold ages Log.add; rw [List.filterMap_cons]; split
  exacts [List.suffix_refl _, List.suffix_cons ..]
/-- The logs grow and the desks change. -/
def ext (w : Both D) (new : Seen G) (e : Event (layered D)) (dS dB : Party G → Desk G V) : Both D := { w with
  S := ⟨w.S.log.add e, w.S.recs, dS⟩, s := { w.s with seen := new ++ w.s.seen }, B := { w.B with log := w.B.log.add e, desk := dB } }
section
variable {new : Seen G} {e : Event (layered D)} {dS dB : Party G → Desk G V} {j : Party G} {t t' : Task G} {x x' : Sown G} {v v₀ th rid : Dig} {H H' : Hist G}
theorem Shaped.mono {seen seen' : Seen G} {S l} (h : Shaped seen v S l) (u : seen ⊆ seen') : Shaped seen' v S l := by
  cases l
  exacts [let ⟨t, x, H, a, b⟩ := h; ⟨t, x, H, a.mono u, b⟩, let ⟨t, n, a, b⟩ := h; ⟨t, n, u a, b⟩]
theorem seen_sub : w.s.seen ⊆ (w.ext new e dS dB).s.seen := List.subset_append_right ..
theorem At.ext (h : w.At j t x v H) : (w.ext new e dS dB).At j t x v H := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.mono seen_sub⟩
theorem Aged.ext {n} (h : w.Aged j rid n) : (w.ext new e dS dB).Aged j rid n := fun k u => (ages_add _ e j rid).subset (h k u)
theorem Line.ext (h : (w.ext new e dS dB).Line j rid) : w.Line j rid := List.Nodup.sublist (ages_add _ e j rid).sublist h
theorem Did.ext {r} (h : w.Did j r) : (w.ext new e dS dB).Did j r := let ⟨run, o, n, u⟩ := h; ⟨run, o, n, .tail _ u⟩
theorem At.same (A : Apart w.s.seen) (h : w.At j t x v H) (h' : w.At j t' x' v H') : t = t' ∧ x = x' ∧ H = H' :=
  h.2.2.2.same A h'.2.2.2 (h.1.trans h'.1.symm)
variable (A : Apart (new ++ w.s.seen))
include A
theorem Passed.ext (a : w.At j t x v H) (h : w.Passed j t x v H) : (w.ext new e dS dB).Passed j t x v H := fun y H' u => by
  obtain ⟨p₁, p₂, p₃, p₄⟩ := h y H' u
  refine ⟨p₁, p₂, p₃, fun v' b => p₄ v' ?_⟩
  obtain ⟨u', list, -, r⟩ := (u ▸ a.2.2.2).tail
  cases Before.unique A b ⟨_, _, seen_sub (e := e) (dS := dS) (dB := dB) r⟩
  exact ⟨_, _, r⟩
theorem Began.ext {a ts msg} (h : w.Began j v₀ t x th H a ts msg) : (w.ext new e dS dB).Began j v₀ t x th H a ts msg :=
  ⟨h.1.ext, h.2.1.ext A h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, seen_sub h.2.2.2.2.2.2⟩
/-- A party that sealed on a hash stood there before the logs grew. -/
theorem Inv.at_old (h : w.Inv m) (g : w.B.Gave .view v j) (a : (w.ext new e dS dB).At j t x v H) : w.At j t x v H := by
  obtain ⟨f, u⟩ := Option.isSome_iff_exists.1 g
  obtain ⟨t₀, x₀, r, H₀, a₀, -⟩ := h.records.view v j f a.2.1 u
  obtain ⟨rfl, rfl, rfl⟩ := At.same (w := w.ext new e dS dB) A a₀.ext a
  exact a₀
theorem Inv.began_old (h : w.Inv m) {a ts msg} (s : (w.B.said.lookup (v₀, j)).isSome) (b : (w.ext new e dS dB).Began j v₀ t x th H a ts msg) :
    w.Began j v₀ t x th H a ts msg := by
  obtain ⟨y, u⟩ := Option.isSome_iff_exists.1 s
  rcases h.tags.true v₀ j y b.1.2.1 u with ⟨t₀, x₀, H₀, a₀, -⟩ | ⟨v₁, t₀, x₀, th₀, H₀, a₀, ts₀, m₀, X, b₀, -, ld, -⟩
  · exact (Led.ne_tied A b.2.2.2.2.2.2 .first (a₀.ext (e := e) (dS := dS) (dB := dB)).2.2.2).elim
  obtain ⟨rfl, rfl, rfl, rfl, -⟩ := Led.unique A (b₀.ext (e := e) (dS := dS) (dB := dB) A).2.2.2.2.2.2 b.2.2.2.2.2.2 (ld.mono (List.subset_append_right ..)) .first
  obtain ⟨rfl, rfl, rfl⟩ := At.same (w := w.ext new e dS dB) A b₀.1.ext b.1
  cases b₀.2.2.2.2.1.symm.trans b.2.2.2.2.1
  exact b₀
theorem Inv.said_old (h : w.Inv m) {y} (s : w.Spoke v j y) (a : (w.ext new e dS dB).At j t x v H) : w.At j t x v H := by
  rcases h.tags.true v j y a.2.1 s with ⟨t₀, x₀, H₀, a₀, -⟩ | ⟨v₁, t₀, x₀, th₀, H₀, a₀, ts₀, m₀, X, b₀, -, ld, -⟩
  · obtain ⟨rfl, rfl, rfl⟩ := At.same (w := w.ext new e dS dB) A a₀.ext a
    exact a₀
  · exact (Led.ne_tied A (List.mem_append_right new b₀.2.2.2.2.2.2) (ld.mono (List.subset_append_right ..)) a.2.2.2).elim
omit A in
theorem Inv.begun_said (h : w.Inv m) (hj : j ∉ G.corrupt) (b : w.Begun v₀ j) : (w.B.said.lookup (v₀, j)).isSome := by
  obtain ⟨n, u⟩ := Option.isSome_iff_exists.1 b
  obtain ⟨t, x, th, H, a, ts, msg, root, bg, -, all, -⟩ := h.phases.begun v₀ j n hj u
  exact (all j (mem_sdiff.2 ⟨bg.2.2.1, bg.1.2.1⟩)).2
theorem ProcOk.ext {a a'} (h : w.ProcOk j a a') : (w.ext new e dS dB).ProcOk j a a' := by
  refine ⟨h.1, h.2.1, seen_sub h.2.2.1, fun l => (h.2.2.2 l).imp_right fun ⟨H, p₁, p₂, p₃, p₄, p₅, p₆⟩ =>
    ⟨H, p₁.ext, p₂.ext A p₁, p₃, p₄, p₅.ext, p₆.imp_right fun ⟨q₁, q₂, q₃, b, spent, q₄, q₅, q₆⟩ => ⟨q₁, q₂, q₃, b, spent, q₄, q₅, fun k => ?_⟩⟩⟩
  exact (q₆ k).imp_right fun ⟨c, ts, msg, r₁, r₂, r₃, r₄⟩ => ⟨c, ts, msg, r₁, seen_sub r₂, r₃,
    r₄.imp_right fun ⟨X, y, s₁, s₂, s₃, s₄⟩ => ⟨X, y, s₁, s₂, s₃.mono seen_sub, s₄⟩⟩
/-- Each process on the new desks was on the old ones, perhaps under another number. -/
theorem Inv.ext (h : w.Inv m) {x y} (tr : True' w.g new)
    (arm : ∀ j, (dB j).armed = (dS j).armed ∧ ∀ r ∈ (dS j).armed, (w.ext new (.step i run x y []) dS dB).Did j r)
    (old : ∀ j ∉ G.corrupt, ∀ q, (dS j).procs q = none ∧ (dB j).procs q = none ∨ ∃ a a', (dS j).procs q = some a ∧ (dB j).procs q = some a' ∧ w.ProcOk j a a')
    (from' : ∀ j q a, (dS j).procs q = some a → ∃ q', (w.S.desk j).procs q' = some a) : (w.ext new (.step i run x y []) dS dB).Inv m := by
  obtain ⟨st, sl, rc, tg, ph, rn, pr⟩ := id h
  refine ⟨⟨congrArg (fun L : Log (layered D) => L.add _) st.log, fun j => Iff.trans ⟨fun u => (List.mem_cons.1 u).resolve_left nofun, .tail _⟩ (st.bad j), fun j run' z ⟨x', o, n, u, u'⟩ => ?_,
      st.pub, st.kept, st.keep, st.good, st.room, st.shown, st.vault, st.fallen, st.stock, st.draws, arm, fun a u => (List.mem_append.1 u).elim (tr a) (st.seen a),
      fun z u => ⟨(st.sown z u).1, let ⟨t, v⟩ := (st.sown z u).2; ⟨t, v.mono seen_sub⟩⟩,
      fun τ u S key k ts msg past a b => (st.signed τ u S key k ts msg past a b).imp_right Did.ext⟩,
    { sl with }, ⟨fun v j f hj u => ?_, fun rid j f hj u => ?_, fun j v t x H v' t' x' H' l g g' a a' => ?_, fun rid j κ u => ?_,
      fun v j f t x H u a => rc.hist v j f t x H u (h.at_old A (by rw [Books.Gave, show w.B.formed.lookup _ = _ from u]; rfl) a),
      fun l v j S u => (rc.shape l v j S u).mono seen_sub⟩,
    { tg with mine := fun j k v e hj u => ?_, true := fun v j y hj u => ?_, echo := fun j k v e u t x H a => ?_,
              given := fun j t x v H a g => tg.given j t x v H (h.at_old A g a) g }, ⟨fun j v₀ t x th H a ts msg b s => ?_, fun v₀ j n hj u => ?_, ph.apart, ph.loads, ph.below⟩,
    ⟨fun rid j p hj u => ?_, rn.dealt, fun rid t root u => ?_, rn.once, rn.based, rn.unlisted, rn.single,
      fun rid t root u => let ⟨i', r', x', y', n, o, c⟩ := rn.marked rid t root u; ⟨i', r', x', y', n, o, .tail _ c⟩⟩, fun j hj q => ?_⟩
  · rcases List.mem_cons.1 u with u | u
    · cases u; cases u'
    · exact st.mute j run' z ⟨x', o, n, u, u'⟩
  · obtain ⟨t, x, r, H, p₁, p₂, p₃, p₄, p₅, p₆, p₇⟩ := rc.view v j f hj u
    exact ⟨t, x, r, H, p₁.ext, p₂.ext A p₁, p₃, p₄, p₅, p₆.ext, p₇⟩
  · obtain ⟨t, x, v, H, p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, q₁, q₂, q₃⟩ := rc.fail rid j f hj u
    exact ⟨t, x, v, H, p₁.ext, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉.ext, q₁, fun l v' t' x' H' g a => q₂ l.ext v' t' x' H' g (h.at_old A g a), q₃⟩
  · exact rc.line j v t x H v' t' x' H' l.ext g g' (h.at_old A g a) (h.at_old A g' a')
  · obtain ⟨t, nonces, p₂, p₃⟩ := rc.failed rid j κ u
    exact ⟨t, nonces, seen_sub p₂, p₃⟩
  · exact (tg.mine j k v e hj u).imp_right fun ⟨t, x, H, p₁, p₂⟩ => ⟨t, x, H, p₁.ext, p₂⟩
  · exact (tg.true v j y hj u).imp (fun ⟨t, x, H, p₁, p₂⟩ => ⟨t, x, H, p₁.ext, p₂⟩) fun ⟨v₀, t, x, th, H, a, ts, msg, X, p₁, p₂, p₃, p₄⟩ =>
      ⟨v₀, t, x, th, H, a, ts, msg, X, p₁.ext A, p₂, p₃.mono seen_sub, p₄⟩
  · obtain ⟨y, s, -⟩ := tg.said j k v e u
    exact tg.echo j k v e u t x H (h.said_old A s a)
  · obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈⟩ := ph.opened j v₀ t x th H a ts msg (h.began_old A s b) s
    refine ⟨fun S key k u => (p₁ S key k u).ext, p₂, p₃, p₄, p₅, p₆, p₇.ext, fun l => ⟨fun q c u => ?_, fun v₀' t' x' th' H' a' ts' m' b' s' =>
      (p₈ l.ext).2 v₀' t' x' th' H' a' ts' m' (h.began_old A s' b') s'⟩⟩
    obtain ⟨q', u'⟩ := from' j q c u
    exact (p₈ l.ext).1 q' c u'
  · obtain ⟨t, x, th, H, a, ts, msg, root, p₁, p₂, p₃, p₄, p₅⟩ := ph.begun v₀ j n hj u
    exact ⟨t, x, th, H, a, ts, msg, root, p₁.ext A, p₂, p₃, p₄, fun X s => let ⟨v, y, q₁, q₂⟩ := p₅ X s; ⟨v, y, q₁.mono seen_sub, q₂⟩⟩
  · obtain ⟨t, root, x, v, H, p₁, p₂, p₃, p₄, p₅, p₆⟩ := rn.base rid j p hj u
    refine ⟨t, root, x, v, H, p₁, p₂, p₃.ext, p₄, p₅, fun f => ?_⟩
    obtain ⟨q₁, q₂, q₃, q₄⟩ := p₆ f
    refine ⟨q₁, q₂, fun v' t' x' H' a e₁ e₂ e₃ e₄ => q₃ v' t' x' H' (h.at_old A (e₄ j (mem_sdiff.2 ⟨e₃, a.2.1⟩)) a) e₁ e₂ e₃ e₄, ?_⟩
    split_ifs at q₄ ⊢
    · obtain ⟨r, list, th, s₁, s₂, s₃, s₄, v₅, ts₅, m₅, s₅, s₆⟩ := q₄
      refine ⟨r, list, th, seen_sub s₁, s₂, fun v₀ t' x' th' H' a ts msg b bg => s₃ v₀ t' x' th' H' a ts msg (h.began_old A (h.begun_said hj bg) b) bg, ?_,
        v₅, ts₅, m₅, s₅, seen_sub s₆⟩
      refine (congrArg (Twin w.z _ · p _) (funext fun τ => propext ?_)).mpr s₄
      refine ⟨fun ⟨v₀, ts, msg, bg, o, mτ⟩ => ⟨v₀, ts, msg, bg, ?_, mτ⟩, fun ⟨v₀, ts, msg, bg, o, mτ⟩ => ⟨v₀, ts, msg, bg, seen_sub o, mτ⟩⟩
      obtain ⟨n, un⟩ := Option.isSome_iff_exists.1 bg
      obtain ⟨_, _, _, _, _, _, _, _, b, -⟩ := ph.begun v₀ j n hj un
      have := A _ o _ (List.mem_append_right new b.2.2.2.2.2.2) rfl
      exact (show (Sum.inl _ : Hashed G ⊕ Party G × Source) = _ from this) ▸ b.2.2.2.2.2.2
    · exact ⟨fun v₀ t' x' th' H' a ts msg b bg => q₄.1 v₀ t' x' th' H' a ts msg (h.began_old A (h.begun_said hj bg) b) bg, q₄.2⟩
  · obtain ⟨⟨nonces, p₁⟩, p₂⟩ := rn.roots rid t root u
    exact ⟨⟨nonces, seen_sub p₁⟩, p₂⟩
  · exact (old j hj q).imp_right fun ⟨a, a', p₁, p₂, p₃⟩ => ⟨a, a', p₁, p₂, p₃.ext A⟩
end
theorem ProcOk.mended {a a'} (h : w.ProcOk i a a') (b : Books D) : w.ProcOk i a (b.mended i a') := ⟨h.1.mended b, h.2⟩
theorem Inv.grow (h : w.Inv m) {new x y} (t : True' w.g new) (A : Apart (new ++ w.s.seen)) : (w.grown i p new (.step i run x y [])).Inv m := by
  refine h.ext A t (fun j => ?_) (fun j hj q => ?_) fun j q a u => ⟨q, ?_⟩
  · have := h.static.armed j
    by_cases c : j = i
    · subst c; simp only [update_self]; exact ⟨this.1, fun r u => (this.2 r u).ext⟩
    · simp only [update_of_ne c]; exact ⟨this.1, fun r u => (this.2 r u).ext⟩
  · by_cases c : j = i
    swap; · simp only [update_of_ne c]; exact h.procs j hj q
    subst c; simp only [update_self]
    by_cases c : q = p
    · subst c; simp
    simp only [update_of_ne c]
    exact (h.procs j hj q).imp (fun u => by simp [u.1, u.2]) fun ⟨a, a', p₁, p₂, p₃⟩ => ⟨a, _, p₁, by rw [p₂]; rfl, p₃.mended _⟩
  · by_cases c : j = i
    swap; · simpa only [update_of_ne c] using u
    subst c; simp only [update_self] at u
    by_cases c : q = p
    · subst c; simp at u
    · simpa only [update_of_ne c] using u
/-- The logs grow and the shadows of i take the open messages. All processes stay. -/
def kept (w : Both D) (i : Party G) (new : Seen G) (e : Event (layered D)) : Both D := w.ext new e w.S.desk
  (update w.B.desk i { w.B.desk i with procs := fun q => ((w.B.desk i).procs q).map (w.B.mended i) })
theorem Inv.keep (h : w.Inv m) {new x y} (t : True' w.g new) (A : Apart (new ++ w.s.seen)) : (w.kept i new (.step i run x y [])).Inv m := by
  refine h.ext A t (fun j => ?_) (fun j hj q => ?_) fun j q a u => ⟨q, u⟩
  · have := h.static.armed j
    by_cases c : j = i
    · subst c; simp only [update_self]; exact ⟨this.1, fun r u => (this.2 r u).ext⟩
    · simp only [update_of_ne c]; exact ⟨this.1, fun r u => (this.2 r u).ext⟩
  · by_cases c : j = i
    swap; · simp only [update_of_ne c]; exact h.procs j hj q
    subst c; simp only [update_self]
    exact (h.procs j hj q).imp (fun u => by simp [u.1, u.2]) fun ⟨a, a', p₁, p₂, p₃⟩ => ⟨a, _, p₁, by rw [p₂]; rfl, p₃.mended _⟩
/-- The new process must descend from each phase that its party opened at a lower age. -/
theorem Inv.seat (h : w.Inv m) (hi : i ∉ G.corrupt) {a a'} (ok : w.ProcOk i a a')
    (line : ∀ v₀ t x th H b ts msg, w.Began i v₀ t x th H b ts msg → (w.B.said.lookup (v₀, i)).isSome → w.Line i x.rid → a.live → a.depth ≠ 0 →
      a.rid = x.rid → w.opened (v₀, i) < a.age → a.th = th ∧ ready a.memory ∧ ∀ τ ∈ ts, Spent a τ) : (w.seated i p a a').Inv m := by
  obtain ⟨st, sl, rc, tg, ph, rn, pr⟩ := h
  refine ⟨{ st with armed := fun j => ?_ }, { sl with }, { rc with }, { tg with }, { ph with opened := fun j v₀ t x th H b ts msg bg s => ?_ },
    { rn with }, fun j hj q => ?_⟩
  · have := st.armed j
    by_cases c : j = i
    · subst c; simp only [seated, update_self]; exact this
    · simp only [seated, update_of_ne c]; exact this
  · obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈⟩ := ph.opened j v₀ t x th H b ts msg bg s
    refine ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, fun l => ⟨fun q c u => ?_, (p₈ l).2⟩⟩
    by_cases e : j = i
    swap; · simp only [seated, update_of_ne e] at u; exact (p₈ l).1 q c u
    subst e; simp only [seated, update_self] at u
    by_cases e : q = p
    · subst e; rw [update_self] at u; cases u; exact line v₀ t x th H b ts msg bg s l
    · rw [update_of_ne e] at u; exact (p₈ l).1 q c u
  · by_cases c : j = i
    swap; · simp only [seated, update_of_ne c]; exact pr j hj q
    subst c; simp only [seated, update_self]
    by_cases c : q = p
    · subst c; exact .inr ⟨a, a', update_self .., update_self .., ok⟩
    · simp only [update_of_ne c]; exact pr j hj q
/-- A party that sealed on a hash stands there. -/
theorem Inv.gave_at (h : w.Inv m) (A : Apart w.s.seen) {g j t x v H} (a : w.At j t x v H) (hg : g ∉ G.corrupt) (u : w.B.Gave .view v g) :
    ∃ x' H', w.At g t x' v H' ∧ x'.rid = x.rid ∧ H'.length = H.length ∧ w.s.formed.lookup (.view, v, g) = some (taggers t (H.length + 1)) := by
  obtain ⟨f, u⟩ := Option.isSome_iff_exists.1 u
  obtain ⟨t₀, x₀, r, H₀, a₀, -, -, -, -, -, -, -, -, -, -, hd, -⟩ := h.records.view v g f hg u
  obtain ⟨rfl, e₂, -, e₄⟩ := a₀.2.2.2.across A a.2.2.2
  have len : ((r, f.2.1) :: H₀).length = H.length := by simpa using congrArg List.length e₄
  exact ⟨x₀, _, a₀, e₂, len, len ▸ hd.1⟩
/-- Two whole hashes of one depth in a session with a good signer are equal: part of Lemma 2. -/
theorem Inv.chain (h : w.Inv m) (A : Apart w.s.seen) {g j j' t x v H t' x' v' H'} (hg : g ∈ t.signers \ G.corrupt) (ln : w.Line g x.rid)
    (a : w.At j t x v H) (a' : w.At j' t' x' v' H') (e : x'.rid = x.rid) (len : H'.length = H.length) (ne : H ≠ [])
    (o : w.B.Whole .view v (taggers t (H.length + 1))) (o' : w.B.Whole .view v' (taggers t' (H'.length + 1))) : v' = v := by
  obtain ⟨rfl, -⟩ := a.2.2.2.rid A a'.2.2.2 e.symm
  have mem {d} : g ∈ taggers t d \ G.corrupt := mem_sdiff.2 ⟨signers_taggers (mem_sdiff.1 hg).1, (mem_sdiff.1 hg).2⟩
  obtain ⟨x₁, H₁, a₁, e₁, l₁, -⟩ := h.gave_at A a (mem_sdiff.1 hg).2 (o g mem)
  obtain ⟨x₂, H₂, a₂, e₂, l₂, -⟩ := h.gave_at A a' (mem_sdiff.1 hg).2 (o' g mem)
  exact h.records.line g v t x₁ H₁ v' t x₂ H₂ (e₁ ▸ ln) (o g mem) (o' g mem) a₁ a₂ (by rw [e₁, e₂, e]) (by omega)
/-- A session whose disclosures are open has no whole hash at the commit round or after it. -/
theorem Inv.early (h : w.Inv m) (A : Apart w.s.seen) {g j t x v H} (hg : g ∈ t.signers \ G.corrupt) (ln : w.Line g x.rid) (a : w.At j t x v H) (ne : H ≠ [])
    (o : w.B.Whole .view v (taggers t (H.length + 1))) (f : w.B.Gave .failed x.rid g) : H.length + 1 < lockAt t := by
  have mem : g ∈ taggers t (H.length + 1) \ G.corrupt := mem_sdiff.2 ⟨signers_taggers (mem_sdiff.1 hg).1, (mem_sdiff.1 hg).2⟩
  obtain ⟨x₁, H₁, a₁, e₁, l₁, -⟩ := h.gave_at A a (mem_sdiff.1 hg).2 (o g mem)
  obtain ⟨y, u⟩ := Option.isSome_iff_exists.1 f
  obtain ⟨t₀, x₀, v₀, H₀, a₀, e₀, -, s₀, p₀, c₀, -, -, -, -, bd, -⟩ := h.records.fail x.rid g y (mem_sdiff.1 hg).2 u
  obtain ⟨rfl, -⟩ := a.2.2.2.rid A a₀.2.2.2 e₀.symm
  have le := bd ln v t x₁ H₁ (o g mem) a₁ e₁
  obtain ⟨s₁, s₂, -⟩ := Core.Sent.stage (by rw [a₀.1]; exact a₀.2.2.1) s₀
  have n₁ : ¬ lockAt t < H₀.length + 1 := fun c => by have := s₁.2 c; rw [p₀] at this; cases this
  have n₂ : H₀.length + 1 ≠ lockAt t := fun c => c₀ (s₂.2 c)
  omega
/-- The marks, sums and streams that the books read are those of the service. -/
theorem Inv.mark (h : w.Inv m) (l a b v σ) : rights w.g (w.B.mark l a b v) σ = .pure (mark w.g w.K l a b v, σ) := rights_cell ..
theorem Inv.echo (h : w.Inv m) (a b v e σ) : rights w.g (w.B.echo a b v e) σ = .pure (echo w.g w.K a b v e, σ) := rights_cell ..
theorem Inv.whole (h : w.Inv m) (l v S) : w.s.Whole l v S ↔ w.B.Whole l v S := forall₂_congr fun j _ => h.seals.gave l v j
/-- All who sealed on a hash did so under one label and among one set. -/
theorem Inv.agrees (h : w.Inv m) (A : Apart w.s.seen) {j t x v H} (a : w.At j t x v H) :
    (H ≠ [] → w.s.Agrees .view v (taggers t (H.length + 1))) ∧ w.s.Agrees .failed x.rid t.parties := by
  have sh {y} (u : y ∈ w.s.formed) : Shaped w.s.seen y.1.2.1 y.2 y.1.1 := h.records.shape _ _ _ _ (h.seals.formed _ u)
  obtain ⟨n₀, -, r₀, -⟩ := a.2.2.2.named
  refine ⟨fun _ ⟨⟨l, v', j'⟩, S⟩ u e => ?_, fun ⟨⟨l, v', j'⟩, S⟩ u e => ?_⟩ <;> obtain rfl : v' = _ := e <;> cases l
  · obtain ⟨t₀, x₀, H₀, a₀, -, e⟩ := sh u
    obtain ⟨rfl, -, -, e₄⟩ := a₀.across A a.2.2.2
    have len : H₀.length = H.length := by simpa using congrArg List.length e₄
    exact ⟨rfl, len ▸ e⟩
  · obtain ⟨t₀, n, r, -⟩ := sh u
    exact (a.2.2.2.ne_rid A r).elim
  · obtain ⟨t₀, x₀, H₀, a₀, -⟩ := sh u
    exact (a₀.ne_rid A r₀).elim
  · obtain ⟨t₀, n, r, e⟩ := sh u
    cases (Hashed.rid.inj (A.eq r r₀)).1
    exact ⟨rfl, e⟩
/-- The budget names a good signer for the session of a step. -/
theorem good_signer {L : Log (layered D)} (bad : ∀ i, L.Corrupt i ↔ i ∈ G.corrupt) {x y t rid n} (b : Budget (L.add (.step i run x (y, some (t, rid, n)) []))) :
    ∃ g ∈ t.signers \ G.corrupt, (ages (L.add (.step i run x (y, some (t, rid, n)) [])) g rid).Nodup := by
  obtain ⟨g, mg, c, nd⟩ := b.2 i run x y t rid n [] (.head _)
  exact ⟨g, mem_sdiff.2 ⟨mg, fun u => c (.tail _ ((bad g).2 u))⟩, nd⟩
end Both
end MoulinMajority.Adaptive.Sealed.Core
