import MoulinHelped.Sealed.OnBytes.Proof.CoreInner
import MoulinHelped.Sealed.OnBytes.Proof.CoreRel
import MoulinHelped.Sealed.OnBytes.Proof.CoreGame
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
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
  exacts [signers_holders, fun _ u => holders_sub (signers_holders u)]
theorem Began.seen {j f v₀ t x th H a ts msg} (h : w.Began j f v₀ t x th H a ts msg) : (.inl (.opening th f ts msg), v₀) ∈ w.s.seen := h.2.2.2.2.2.2.2.2
theorem _root_.MoulinHelped.Sealed.OnBytes.Core.Summed.grow {l l' : Seen G} {v₀ v Y} (h : Summed l v₀ v Y) (u : l ⊆ l') : Summed l' v₀ v Y := by
  induction h with
  | first => exact .first
  | next s k y v' _ m ih => exact .next s k y v' ih (u m)
/-- A context follows from one first hash and one list of sums. -/
theorem _root_.MoulinHelped.Sealed.OnBytes.Core.Summed.one {l : Seen G} (A : Apart l) {v₀ v₀' v Y Y' th th' f f' ts ts' k k'} (o : (.inl (.opening th f ts k), v₀) ∈ l)
    (o' : (.inl (.opening th' f' ts' k'), v₀') ∈ l) (h : Summed l v₀ v Y) (h' : Summed l v₀' v Y') : v₀ = v₀' ∧ Y = Y' := by
  induction h generalizing Y' with
  | first => cases h' with
    | first => exact ⟨rfl, rfl⟩
    | next _ _ _ _ _ m => cases A.eq o m
  | next s k y v' _ m ih => cases h' with
    | first => cases A.eq o' m
    | next _ _ _ _ p m' => cases A.eq m m'; exact (ih p).imp_right (congrArg _)
theorem ages_add (L : Log (layered D)) (e j rid) : ages L j rid <:+ ages (L.add e) j rid := by
  unfold ages Log.add; rw [List.filterMap_cons]; split
  exacts [List.suffix_refl _, List.suffix_cons ..]
/-- The logs grow and the desks change. -/
def ext (w : Both D) (new : Seen G) (e : Event (layered D)) (dS dB : Party G → Desk G V) : Both D := { w with
  S := ⟨w.S.log.add e, w.S.recs, dS⟩, s := { w.s with seen := new ++ w.s.seen }, B := { w.B with log := w.B.log.add e, desk := dB } }
section
variable {new : Seen G} {e : Event (layered D)} {dS dB : Party G → Desk G V} {j : Party G} {t t' : Task G} {x x' : Sown G} {v v₀ th rid : Dig} {H H' : Hist G}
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
theorem Began.ext {f a ts msg} (h : w.Began j f v₀ t x th H a ts msg) : (w.ext new e dS dB).Began j f v₀ t x th H a ts msg :=
  ⟨h.1.ext, h.2.1.ext A h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, seen_sub h.seen⟩
/-- A party that sealed on a hash stood there before the logs grew. -/
theorem Inv.at_old (h : w.Inv m) (g : w.B.Gave .view v j) (a : (w.ext new e dS dB).At j t x v H) : w.At j t x v H := by
  obtain ⟨f, u⟩ := Option.isSome_iff_exists.1 g
  obtain ⟨t₀, x₀, r, H₀, a₀, -⟩ := h.records.view v j f u
  obtain ⟨rfl, rfl, rfl⟩ := At.same (w := w.ext new e dS dB) A a₀.ext a
  exact a₀
/-- Two records of one first hash agree. -/
theorem Began.back {f f' a a' ts ts' msg msg' th'} (b₀ : w.Began j f' v₀ t' x' th' H' a' ts' msg') (b : (w.ext new e dS dB).Began j f v₀ t x th H a ts msg) :
    w.Began j f v₀ t x th H a ts msg := by
  cases Heard.Apart.eq A (List.mem_append_right new b₀.seen) b.seen
  obtain ⟨rfl, rfl, rfl⟩ := At.same (w := w.ext new e dS dB) A b₀.1.ext b.1
  cases b₀.2.2.2.2.1.symm.trans b.2.2.2.2.1
  exact b₀
theorem Inv.began_old (h : w.Inv m) {f a ts msg} (s : w.Opened f v₀ j) (b : (w.ext new e dS dB).Began j f v₀ t x th H a ts msg) :
    w.Began j f v₀ t x th H a ts msg := by
  cases f
  · obtain ⟨y, u⟩ := Option.isSome_iff_exists.1 (show (w.B.said.lookup (v₀, j)).isSome from s)
    rcases h.tags.true v₀ j y u with ⟨t₀, x₀, H₀, a₀, -⟩ | ⟨v₁, t₀, x₀, th₀, H₀, a₀, ts₀, m₀, X, b₀, -, ld, -⟩
    · exact (Led.ne_tied A b.seen .first (a₀.ext (e := e) (dS := dS) (dB := dB)).2.2.2).elim
    obtain ⟨rfl, -⟩ := Led.unique A (List.mem_append_right new b₀.seen) b.seen (ld.mono (List.subset_append_right ..)) .first
    exact b₀.back A b
  · obtain ⟨y, u⟩ := Option.isSome_iff_exists.1 (show (w.B.spoke.lookup (v₀, j)).isSome from s)
    obtain ⟨v₁, t₀, x₀, th₀, H₀, a₀, ts₀, m₀, Y, c, b₀, -, sm, -⟩ := h.pads.record v₀ j y u
    obtain ⟨rfl, -⟩ := Summed.one A (List.mem_append_right new b₀.seen) b.seen (sm.grow (List.subset_append_right ..)) .first
    exact b₀.back A b
/-- A context on which a party spoke stood before the logs grew. -/
theorem Inv.summed_old (h : w.Inv m) {f ts msg Y} (o : (.inl (.opening th f ts msg), v₀) ∈ new ++ w.s.seen) (s : (w.B.spoke.lookup (v, j)).isSome)
    (sm : Summed (new ++ w.s.seen) v₀ v Y) : Summed w.s.seen v₀ v Y := by
  obtain ⟨y, u⟩ := Option.isSome_iff_exists.1 s
  obtain ⟨v₁, t₀, x₀, th₀, H₀, a₀, ts₀, m₀, Y₀, c, b₀, -, sm₀, -⟩ := h.pads.record v j y u
  obtain ⟨rfl, rfl⟩ := Summed.one A (List.mem_append_right new b₀.seen) o (sm₀.grow (List.subset_append_right ..)) sm
  exact sm₀
theorem Inv.said_old (h : w.Inv m) {y} (s : w.Spoke v j y) (a : (w.ext new e dS dB).At j t x v H) : w.At j t x v H := by
  rcases h.tags.true v j y s with ⟨t₀, x₀, H₀, a₀, -⟩ | ⟨v₁, t₀, x₀, th₀, H₀, a₀, ts₀, m₀, X, b₀, -, ld, -⟩
  · obtain ⟨rfl, rfl, rfl⟩ := At.same (w := w.ext new e dS dB) A a₀.ext a
    exact a₀
  · exact (Led.ne_tied A (List.mem_append_right new b₀.seen) (ld.mono (List.subset_append_right ..)) a.2.2.2).elim
omit A in
theorem Inv.begun_began (h : w.Inv m) (b : w.Begun v₀ j) : ∃ f t x th H a ts msg, w.Began j f v₀ t x th H a ts msg ∧ w.Opened f v₀ j := by
  obtain ⟨n, u⟩ := Option.isSome_iff_exists.1 b
  obtain ⟨-, f, t, x, th, H, a, ts, msg, root, bg, -, all, -⟩ := h.phases.begun v₀ j n u
  refine ⟨f, t, x, th, H, a, ts, msg, bg, (all j (mem_sdiff.2 ⟨?_, bg.1.2.1⟩)).2⟩
  split
  exacts [bg.2.2.2.2.2.2.2.1 ‹_›, bg.2.2.1]
theorem Inv.begun_old (h : w.Inv m) {f a ts msg} (bg : w.Begun v₀ j) (b : (w.ext new e dS dB).Began j f v₀ t x th H a ts msg) :
    w.Began j f v₀ t x th H a ts msg := let ⟨_, _, _, _, _, _, _, _, b₀, _⟩ := h.begun_began bg; b₀.back A b
theorem ProcOk.ext {a a'} (h : w.ProcOk j a a') : (w.ext new e dS dB).ProcOk j a a' := by
  refine ⟨h.1, h.2.1, seen_sub h.2.2.1, fun l => (h.2.2.2 l).imp_right fun ⟨H, p₁, p₂, p₃, p₄, p₅, p₆⟩ =>
    ⟨H, p₁.ext, p₂.ext A p₁, p₃, p₄, p₅.ext, p₆.imp_right fun ⟨q₁, q₂, q₀, q₃, b, spent, q₄, q₅, q₆⟩ => ⟨q₁, q₂, q₀, q₃, b, spent, q₄, q₅, fun k => ?_⟩⟩⟩
  exact (q₆ k).imp_right fun ⟨c, f, ts, msg, r₁, r₂, r₃, r₄, r₅, r₆, r₇, r₈⟩ => ⟨c, f, ts, msg, r₁, seen_sub r₂, r₃, r₄, r₅, r₆, r₇,
    r₈.imp_right (Or.imp (fun ⟨u, Y, s₁, s₂, s₃, s₄⟩ => ⟨u, Y, s₁, s₂, s₃.grow seen_sub, s₄⟩)
      fun ⟨u, X, y, s₁, s₂, s₃, s₄⟩ => ⟨u, X, y, s₁, s₂, s₃.mono seen_sub, s₄⟩)⟩
/-- Each process on the new desks was on the old ones, perhaps under another number. -/
theorem Inv.ext (h : w.Inv m) {x y} (tr : True' w.g new)
    (arm : ∀ j, (dB j).armed = (dS j).armed ∧ ∀ r ∈ (dS j).armed, (w.ext new (.step i run x y []) dS dB).Did j r)
    (old : ∀ j ∉ G.corrupt, ∀ q, (dS j).procs q = none ∧ (dB j).procs q = none ∨ ∃ a a', (dS j).procs q = some a ∧ (dB j).procs q = some a' ∧ w.ProcOk j a a')
    (from' : ∀ j q a, (dS j).procs q = some a → ∃ q', (w.S.desk j).procs q' = some a) : (w.ext new (.step i run x y []) dS dB).Inv m := by
  obtain ⟨st, sl, rc, tg, ph, rn, pd, pr⟩ := id h
  refine ⟨⟨congrArg (fun L : Log (layered D) => L.add _) st.log, fun j => Iff.trans ⟨fun u => (List.mem_cons.1 u).resolve_left nofun, .tail _⟩ (st.bad j), fun j run' z ⟨x', o, n, u, u'⟩ => ?_,
      st.pub, st.kept, st.keep, st.good, st.room, st.shown, arm, fun a u => (List.mem_append.1 u).elim (tr a) (st.seen a),
      fun z u => ⟨(st.sown z u).1, let ⟨t, v⟩ := (st.sown z u).2; ⟨t, v.mono seen_sub⟩⟩,
      fun τ u S key k ts msg f past a b => (st.signed τ u S key k ts msg f past a b).imp_right fun d c => (d c).ext, st.pads, st.waits⟩,
    { sl with }, ⟨fun v j f u => ?_, fun rid j f u => ?_, fun j v t x H v' t' x' H' l g g' a a' => ?_, fun rid j κ u => ?_⟩,
    { tg with mine := fun j k v e u => ?_, true := fun v j y u => ?_, echo := fun j k v e u t x H a => ?_,
              given := fun j t x v H a g => tg.given j t x v H (h.at_old A g a) g }, ⟨fun j f v₀ t x th H a ts msg b s => ?_, fun v₀ j n u => ?_, ph.apart, ph.loads⟩,
    ⟨fun rid j p u => ?_, rn.dealt, fun rid t root u => ?_, rn.once⟩,
    ⟨pd.spoke, fun v j f u => ?_, pd.gap, pd.closed, pd.passed, fun y u => ?_, fun rid v u => ?_⟩, fun j hj q => ?_⟩
  · rcases List.mem_cons.1 u with u | u
    · cases u; cases u'
    · exact st.mute j run' z ⟨x', o, n, u, u'⟩
  · obtain ⟨t, x, r, H, p₁, p₂, p₃, p₄, p₅, p₆, p₇⟩ := rc.view v j f u
    exact ⟨t, x, r, H, p₁.ext, p₂.ext A p₁, p₃, p₄, p₅, p₆.ext, p₇⟩
  · obtain ⟨t, x, v, H, p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, q₁, q₂, q₃⟩ := rc.fail rid j f u
    exact ⟨t, x, v, H, p₁.ext, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉.ext, q₁, fun l v' t' x' H' g a => q₂ l.ext v' t' x' H' g (h.at_old A g a), q₃⟩
  · exact rc.line j v t x H v' t' x' H' l.ext g g' (h.at_old A g a) (h.at_old A g' a')
  · obtain ⟨p₁, t, nonces, p₂, p₃⟩ := rc.failed rid j κ u
    exact ⟨p₁, t, nonces, seen_sub p₂, p₃⟩
  · exact (tg.mine j k v e u).imp_right fun ⟨t, x, H, p₁, p₂⟩ => ⟨t, x, H, p₁.ext, p₂⟩
  · exact (tg.true v j y u).imp (fun ⟨t, x, H, p₁, p₂⟩ => ⟨t, x, H, p₁.ext, p₂⟩) fun ⟨v₀, t, x, th, H, a, ts, msg, X, p₁, p₂, p₃, p₄⟩ =>
      ⟨v₀, t, x, th, H, a, ts, msg, X, p₁.ext A, p₂, p₃.mono seen_sub, p₄⟩
  · obtain ⟨y, s, -⟩ := tg.said j k v e u
    exact tg.echo j k v e u t x H (h.said_old A s a)
  · obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈⟩ := ph.opened j f v₀ t x th H a ts msg (h.began_old A s b) s
    refine ⟨fun c S key k u => (p₁ c S key k u).ext, p₂, p₃, p₄, p₅, p₆, p₇.ext, fun l => ⟨fun q c u => ?_, fun f' v₀' t' x' th' H' a' ts' m' b' s' =>
      (p₈ l.ext).2 f' v₀' t' x' th' H' a' ts' m' (h.began_old A s' b') s'⟩⟩
    obtain ⟨q', u'⟩ := from' j q c u
    exact (p₈ l.ext).1 q' c u'
  · obtain ⟨p₀, f, t, x, th, H, a, ts, msg, root, p₁, p₂, p₃, p₄⟩ := ph.begun v₀ j n u
    refine ⟨p₀, f, t, x, th, H, a, ts, msg, root, p₁.ext A, p₂, p₃, ?_⟩
    cases f
    · exact ⟨p₄.1, fun X s => let ⟨v, y, q₁, q₂⟩ := p₄.2 X s; ⟨v, y, q₁.mono seen_sub, q₂⟩⟩
    obtain ⟨⟨v, b, q₁, q₂⟩, q₃, q₄⟩ : w.Quick v₀ j t x a ts msg root n := p₄
    exact ⟨⟨v, b, q₁.grow seen_sub, q₂⟩, fun y Y s => let ⟨v, r₁, r₂⟩ := q₃ y Y s; ⟨v, r₁.grow seen_sub, r₂⟩, fun v Y sm c => q₄ v Y (h.summed_old A
      (List.mem_append_right new p₁.seen) ((pd.spoke _).1 (c j (mem_sdiff.2 ⟨p₁.2.2.2.2.2.2.2.1 rfl, p₁.1.2.1⟩))) sm) c⟩
  · obtain ⟨t, root, x, v, H, p₁, p₂, p₃, p₄, p₅, p₆⟩ := rn.base rid j p u
    refine ⟨t, root, x, v, H, p₁, p₂, p₃.ext, p₄, p₅, fun f => ?_⟩
    obtain ⟨q₁, q₂, q₃, q₄⟩ := p₆ f
    refine ⟨q₁, q₂, fun v' t' x' H' a e₁ e₂ e₃ e₄ => q₃ v' t' x' H' (h.at_old A (e₄ j (mem_sdiff.2 ⟨e₃, a.2.1⟩)) a) e₁ e₂ e₃ e₄, ?_⟩
    split_ifs at q₄ ⊢
    · obtain ⟨r, list, th, s₁, s₂, s₀, s₃, s₄⟩ := q₄
      refine ⟨r, list, th, seen_sub s₁, s₂, s₀, fun f v₀ t' x' th' H' a ts msg b bg => s₃ f v₀ t' x' th' H' a ts msg (h.begun_old A bg b) bg, ?_⟩
      refine (congrArg (Mirror w.z _ _ _ · p _) (funext fun τ => propext ?_)).mpr s₄
      refine ⟨fun ⟨f, v₀, ts, msg, bg, o, mτ⟩ => ⟨f, v₀, ts, msg, bg, ?_, mτ⟩, fun ⟨f, v₀, ts, msg, bg, o, mτ⟩ => ⟨f, v₀, ts, msg, bg, seen_sub o, mτ⟩⟩
      obtain ⟨_, _, _, _, _, _, _, _, b, -⟩ := h.begun_began bg
      exact Heard.Apart.eq A o (List.mem_append_right new b.seen) ▸ b.seen
    · exact ⟨fun f v₀ t' x' th' H' a ts msg b bg => q₄.1 f v₀ t' x' th' H' a ts msg (h.begun_old A bg b) bg, q₄.2⟩
  · obtain ⟨⟨nonces, p₁⟩, p₂⟩ := rn.roots rid t root u
    exact ⟨⟨nonces, seen_sub p₁⟩, p₂⟩
  · obtain ⟨v₀, t, x, th, H, a, ts, msg, Y, b, p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, q₁, q₂, q₃, q₄, q₅, q₆, q₇⟩ := pd.record v j f u
    refine ⟨v₀, t, x, th, H, a, ts, msg, Y, b, p₁.ext A, p₂, p₃.grow seen_sub, p₄, p₅, p₆, p₇, p₈, p₉, q₁, q₂, q₃, q₄,
      fun y Y' e => ⟨seen_sub (q₅ y Y' e).1, (q₅ y Y' e).2⟩, q₆.ext, fun l => ⟨fun q c u => ?_, fun v' Y' sm s =>
        (q₇ l.ext).2 v' Y' (h.summed_old A (List.mem_append_right new p₁.seen) s sm) s⟩⟩
    obtain ⟨q', u'⟩ := from' j q c u
    exact (q₇ l.ext).1 q' c u'
  · exact (pd.uses y u).imp_left fun ⟨rid, k, p₁, p₂⟩ => ⟨rid, k, p₁, seen_sub p₂⟩
  · obtain ⟨j, t, x, th, H, a, p₁, p₂, p₃⟩ := pd.named rid v u
    exact ⟨j, t, x, th, H, a, p₁.ext, p₂.ext A p₁, p₃⟩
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
/-- The new process must descend from each phase that its party opened, and from each message of four rounds that it sent, at a lower age. -/
theorem Inv.seat (h : w.Inv m) (hi : i ∉ G.corrupt) {a a'} (ok : w.ProcOk i a a')
    (line : ∀ f v₀ t x th H b ts msg, w.Began i f v₀ t x th H b ts msg → w.Opened f v₀ i → w.Line i x.rid → a.live → a.depth ≠ 0 →
      a.rid = x.rid → w.opened (v₀, i) < a.age → a.th = th ∧ ready a.memory ∧ ∀ τ ∈ ts, Spent a τ)
    (told : ∀ v v₀ t x th H b ts msg Y, (w.B.spoke.lookup (v, i)).isSome → w.Began i true v₀ t x th H b ts msg → Summed w.s.seen v₀ v Y → w.Line i x.rid →
      a.live → a.depth ≠ 0 → a.rid = x.rid → w.told (v, i) < a.age → Beyond a v₀ Y.length) : (w.seated i p a a').Inv m := by
  obtain ⟨st, sl, rc, tg, ph, rn, pd, pr⟩ := h
  refine ⟨{ st with armed := fun j => ?_ }, { sl with }, { rc with }, { tg with }, { ph with opened := fun j f v₀ t x th H b ts msg bg s => ?_ },
    { rn with }, { pd with record := fun v j f u => ?_ }, fun j hj q => ?_⟩
  · have := st.armed j
    by_cases c : j = i
    · subst c; simp only [seated, update_self]; exact this
    · simp only [seated, update_of_ne c]; exact this
  · obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈⟩ := ph.opened j f v₀ t x th H b ts msg bg s
    refine ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, fun l => ⟨fun q c u => ?_, (p₈ l).2⟩⟩
    by_cases e : j = i
    swap; · simp only [seated, update_of_ne e] at u; exact (p₈ l).1 q c u
    subst e; simp only [seated, update_self] at u
    by_cases e : q = p
    · subst e; rw [update_self] at u; cases u; exact line f v₀ t x th H b ts msg bg s l
    · rw [update_of_ne e] at u; exact (p₈ l).1 q c u
  · obtain ⟨v₀, t, x, th, H, b, ts, msg, Y, c₀, p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, q₁, q₂, q₃, q₄, q₅, q₆, q₇⟩ := pd.record v j f u
    refine ⟨v₀, t, x, th, H, b, ts, msg, Y, c₀, p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, q₁, q₂, q₃, q₄, q₅, q₆, fun l => ⟨fun q c u' => ?_, (q₇ l).2⟩⟩
    by_cases e : j = i
    swap; · simp only [seated, update_of_ne e] at u'; exact (q₇ l).1 q c u'
    subst e; simp only [seated, update_self] at u'
    by_cases e : q = p
    · subst e; rw [update_self] at u'; cases u'
      exact told v v₀ t x th H b ts msg Y (by rw [show w.B.spoke.lookup (v, j) = _ from u]; rfl) p₁ p₃ l
    · rw [update_of_ne e] at u'; exact (q₇ l).1 q c u'
  · by_cases c : j = i
    swap; · simp only [seated, update_of_ne c]; exact pr j hj q
    subst c; simp only [seated, update_self]
    by_cases c : q = p
    · subst c; exact .inr ⟨a, a', update_self .., update_self .., ok⟩
    · simp only [update_of_ne c]; exact pr j hj q
/-- A party that sealed on a hash stands there. -/
theorem Inv.gave_at (h : w.Inv m) (A : Apart w.s.seen) {g j t x v H} (a : w.At j t x v H) (u : w.B.Gave .view v g) :
    ∃ x' H', w.At g t x' v H' ∧ x'.rid = x.rid ∧ H'.length = H.length ∧ w.s.formed.lookup (.view, v, g) = some (taggers t (H.length + 1)) := by
  obtain ⟨f, u⟩ := Option.isSome_iff_exists.1 u
  obtain ⟨t₀, x₀, r, H₀, a₀, -, -, -, -, -, -, -, -, -, -, hd, -⟩ := h.records.view v g f u
  obtain ⟨rfl, e₂, -, e₄⟩ := a₀.2.2.2.across A a.2.2.2
  have len : ((r, f.2) :: H₀).length = H.length := by simpa using congrArg List.length e₄
  exact ⟨x₀, _, a₀, e₂, len, len ▸ hd.1⟩
/-- Two whole hashes of one depth in a session with a good signer are equal: part of Lemma 2. -/
theorem Inv.chain (h : w.Inv m) (A : Apart w.s.seen) {g j j' t x v H t' x' v' H'} (hg : g ∈ t.signers \ G.corrupt) (ln : w.Line g x.rid)
    (a : w.At j t x v H) (a' : w.At j' t' x' v' H') (e : x'.rid = x.rid) (len : H'.length = H.length) (ne : H ≠ [])
    (o : w.B.Whole .view v (taggers t (H.length + 1))) (o' : w.B.Whole .view v' (taggers t' (H'.length + 1))) : v' = v := by
  obtain ⟨rfl, -⟩ := a.2.2.2.rid A a'.2.2.2 e.symm
  have mem {d} : g ∈ taggers t d \ G.corrupt := mem_sdiff.2 ⟨signers_taggers (mem_sdiff.1 hg).1, (mem_sdiff.1 hg).2⟩
  obtain ⟨x₁, H₁, a₁, e₁, l₁, -⟩ := h.gave_at A a (o g mem)
  obtain ⟨x₂, H₂, a₂, e₂, l₂, -⟩ := h.gave_at A a' (o' g mem)
  exact h.records.line g v t x₁ H₁ v' t x₂ H₂ (e₁ ▸ ln) (o g mem) (o' g mem) a₁ a₂ (by rw [e₁, e₂, e]) (by omega)
/-- A session whose disclosures are open has no whole hash at the commit round or after it. -/
theorem Inv.early (h : w.Inv m) (A : Apart w.s.seen) {g j t x v H} (hg : g ∈ t.signers \ G.corrupt) (ln : w.Line g x.rid) (a : w.At j t x v H) (ne : H ≠ [])
    (o : w.B.Whole .view v (taggers t (H.length + 1))) (f : w.B.Gave .failed x.rid g) : H.length + 1 < lockAt t := by
  have mem : g ∈ taggers t (H.length + 1) \ G.corrupt := mem_sdiff.2 ⟨signers_taggers (mem_sdiff.1 hg).1, (mem_sdiff.1 hg).2⟩
  obtain ⟨x₁, H₁, a₁, e₁, l₁, -⟩ := h.gave_at A a (o g mem)
  obtain ⟨y, u⟩ := Option.isSome_iff_exists.1 f
  obtain ⟨t₀, x₀, v₀, H₀, a₀, e₀, -, s₀, p₀, c₀, -, -, -, -, bd, -⟩ := h.records.fail x.rid g y u
  obtain ⟨rfl, -⟩ := a.2.2.2.rid A a₀.2.2.2 e₀.symm
  have le := bd ln v t x₁ H₁ (o g mem) a₁ e₁
  obtain ⟨s₁, s₂, -⟩ := Core.Sent.stage (by rw [a₀.1]; exact a₀.2.2.1) s₀
  have n₁ : ¬ lockAt t < H₀.length + 1 := fun c => by have := s₁.2 c; rw [p₀] at this; cases this
  have n₂ : H₀.length + 1 ≠ lockAt t := fun c => c₀ (s₂.2 c)
  omega
/-- The marks, sums and streams that the books read are those of the service. -/
theorem Inv.mark (h : w.Inv m) (l a b v σ) : rights w.g (w.B.mark l a b v) σ = .pure (mark w.g w.K l a b v, σ) := by
  unfold Books.mark Core.mark; split_ifs with c
  · rw [h.static.shown a b c]; exact rights_cell ..
  · exact rights_cell ..
theorem Inv.echo (h : w.Inv m) (a b v e σ) : rights w.g (w.B.echo a b v e) σ = .pure (echo w.g w.K a b v e, σ) := by
  unfold Books.echo Core.echo; split_ifs with c
  · rw [h.static.shown a b c]; exact rights_cell ..
  · exact rights_cell ..
theorem Inv.whole (h : w.Inv m) (l v S) : w.s.Whole l v S ↔ w.B.Whole l v S := forall₂_congr fun j _ => h.seals.gave l v j
/-- All who sealed on a hash did so under one label and among one set. -/
theorem Inv.agrees (h : w.Inv m) (A : Apart w.s.seen) {j t x v H} (a : w.At j t x v H) :
    (H ≠ [] → w.s.Agrees .view v (taggers t (H.length + 1))) ∧ w.s.Agrees .failed x.rid t.parties := by
  have gave {l v j S} (u : ((l, v, j), S) ∈ w.s.formed) : w.B.Gave l v j := (h.seals.gave l v j).1 (by
    rw [Mid.Gave, h.seals.formed _ u]; rfl)
  have fail {rid j S} (u : ((.failed, rid, j), S) ∈ w.s.formed) : ∃ t x v H, w.At j t x v H ∧ x.rid = rid ∧ S = t.parties := by
    obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (gave u)
    obtain ⟨t₀, x₀, v₀, H₀, a₀, e₀, -, -, -, -, -, -, -, hd, -⟩ := h.records.fail rid j y e
    exact ⟨t₀, x₀, v₀, H₀, a₀, e₀, Option.some.inj ((h.seals.formed _ u).symm.trans hd.1)⟩
  refine ⟨fun _ ⟨⟨l, v', j'⟩, S⟩ u e => ?_, fun ⟨⟨l, v', j'⟩, S⟩ u e => ?_⟩ <;> obtain rfl : v' = _ := e <;> cases l
  · obtain ⟨-, -, -, -, -, e⟩ := h.gave_at A a (gave u)
    exact ⟨rfl, Option.some.inj ((h.seals.formed _ u).symm.trans e)⟩
  · obtain ⟨t₀, x₀, v₀, H₀, a₀, e₀, -⟩ := fail u
    obtain ⟨_, -, r, -⟩ := a₀.2.2.2.named
    exact (a.2.2.2.ne_rid A (e₀ ▸ r)).elim
  · obtain ⟨f, e⟩ := Option.isSome_iff_exists.1 (gave u)
    obtain ⟨t₀, x₀, r, H₀, a₀, -⟩ := h.records.view _ j' f e
    obtain ⟨_, -, r, -⟩ := a.2.2.2.named
    exact (a₀.2.2.2.ne_rid A r).elim
  · obtain ⟨t₀, x₀, v₀, H₀, a₀, e₀, rfl⟩ := fail u
    exact ⟨rfl, by rw [(a₀.2.2.2.rid A a.2.2.2 e₀).1]⟩
/-- The budget names a good signer for the session of a step. -/
theorem good_signer {L : Log (layered D)} (bad : ∀ i, L.Corrupt i ↔ i ∈ G.corrupt) {x y t rid n} (b : Budget (L.add (.step i run x (y, some (t, rid, n)) []))) :
    ∃ g ∈ t.signers \ G.corrupt, (ages (L.add (.step i run x (y, some (t, rid, n)) [])) g rid).Nodup := by
  obtain ⟨g, mg, c, nd⟩ := b i run x y t rid n [] (.head _)
  exact ⟨g, mem_sdiff.2 ⟨mg, fun u => c (.tail _ ((bad g).2 u))⟩, nd⟩
end Both
end MoulinHelped.Sealed.OnBytes.Core
