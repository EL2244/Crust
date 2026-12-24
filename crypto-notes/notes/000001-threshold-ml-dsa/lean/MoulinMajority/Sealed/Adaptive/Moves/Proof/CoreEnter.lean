import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreTip
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreMark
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
variable {w : Both W} {m : ℕ} {i j : Party G} {o : Origin G} {v : Dig} {r : Broadcast G} {H : Path G} {f : Formed G} {E : Party G → Prop}
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (lockAt lookup_ne lookup_at lookup_mem mem_others)
namespace Both
/-- Party i has sent its tags on v among S. -/
def gaveOn (w : Both W) (i : Party G) (v : Dig) (S : Finset (Party G)) (f : Formed G) (made extra : Mades G)
    (fresh fresh' : List (Dig × Party G × Party G)) (held : List ((Label × Dig × Party G) × Mark × Stream)) (left : List (Dig × Party G × Party G × Mark)) :
    Both W := { w with
  s := { w.s with made := made ++ w.s.made, formed := ((.view, v, i), S, f.seat.ring) :: w.s.formed, fresh := fresh, held := held }
  B := { w.B with formed := ((.view, v, i), f) :: w.B.formed, fresh := fresh', left := left, made := extra ++ w.B.made } }
section
variable {S : Finset (Party G)} {made extra : Mades G} {fresh fresh' : List (Dig × Party G × Party G)} {κ : Ring G}
  {held : List ((Label × Dig × Party G) × Mark × Stream)} {left : List (Dig × Party G × Party G × Mark)} {l : Label} {v' v₀ th : Dig} {T : Finset (Party G)}
theorem on_gave : (w.gaveOn i v S f made extra fresh fresh' held left).B.Gave l v' j ↔ (l, v', j) = (.view, v, i) ∨ w.B.Gave l v' j := gave_cons
theorem on_gave' : (w.gaveOn i v S f made extra fresh fresh' held left).s.Gave l v' j ↔ (l, v', j) = (.view, v, i) ∨ w.s.Gave l v' j := gave_cons
theorem out_back (n : (l, v') ≠ (.view, v)) (h : (w.gaveOn i v S f made extra fresh fresh' held left).B.Out l v' T j κ) : w.B.Out l v' T j κ := fun k u =>
  let ⟨x, a, b⟩ := h k u; ⟨x, (lookup_ne fun e => n (by cases e; rfl)).symm.trans a, b⟩
theorem Open.back (n : v' ≠ v) (h : (w.gaveOn i v S f made extra fresh fresh' held left).Open j o v' H) : w.Open j o v' H :=
  h.imp_right fun ⟨a, b⟩ => ⟨(on_gave.1 a).resolve_left fun e => n (by cases e; rfl), out_back (fun e => n (by cases e; rfl)) b⟩
theorem whole_back {rid} (h : (w.gaveOn i v S f made extra fresh fresh' held left).B.Whole .failed rid T) : w.B.Whole .failed rid T := fun k u =>
  let ⟨x, a, b⟩ := h k u; ⟨x, (lookup_ne (a := (Label.failed, rid, k)) (by nofun)).symm.trans a, out_back (by nofun) b⟩
theorem Inv.began_gave (h : w.Inv m) (A : w.s.seen.Apart) {a ts msg} (s : (w.B.said.lookup (v₀, j)).isSome)
    (b : (w.gaveOn i v S f made extra fresh fresh' held left).Began j v₀ o th H a ts msg) : w.Began j v₀ o th H a ts msg := by
  obtain ⟨y, u⟩ := Option.isSome_iff_exists.1 s
  have a₁ : w.At j o th H := b.1
  have o₁ : (.inl (.opening th ts msg), v₀) ∈ w.s.seen := b.2.2.2.2.2.2.2
  rcases h.tags.true v₀ j y a₁.2.1 u with ⟨o₀, H₀, a₀, -⟩ | ⟨v₁, o₀, th₀, H₀, a₀, ts₀, m₀, X, b₀, -, ld, -⟩
  · exact (a₀.ne_led A o₁ .first).elim
  obtain ⟨rfl, rfl, rfl, rfl, -⟩ := Led.unique A b₀.2.2.2.2.2.2.2 o₁ ld .first
  obtain ⟨rfl, rfl⟩ := At.same A h.static.seen b₀.1 a₁
  exact ⟨a₁, b₀.2.1, b.2.2⟩
theorem pad_on (n : (l, v', j) ≠ (.view, v, i)) (e : ∀ k ≠ (.view, v, i), held.lookup k = w.s.held.lookup k) :
    (w.gaveOn i v S f made extra fresh fresh' held left).pad l v' j T κ = w.pad l v' j T κ := congrArg (Option.elim · _ _) (e _ n)
variable (c : ¬ w.B.Gave .view v i)
include c
theorem out_on (h : w.B.Out l v' T j κ) : (w.gaveOn i v S f made extra fresh fresh' held left).B.Out l v' T j κ := fun k u =>
  let ⟨x, a, b⟩ := h k u; ⟨x, (lookup_ne fun e => c (by rw [Books.Gave, ← e, show List.lookup _ _ = _ from a]; rfl)).trans a, b⟩
theorem whole_on (h : w.B.Whole l v' T) : (w.gaveOn i v S f made extra fresh fresh' held left).B.Whole l v' T := fun k u =>
  let ⟨x, a, b⟩ := h k u; ⟨x, (lookup_ne fun e => c (by rw [Books.Gave, ← e, show List.lookup _ _ = _ from a]; rfl)).trans a, out_on c b⟩
theorem Open.on (h : w.Open j o v' H) : (w.gaveOn i v S f made extra fresh fresh' held left).Open j o v' H :=
  h.imp_right fun ⟨a, b⟩ => ⟨on_gave.2 (.inr a), out_on c b⟩
theorem Passed.on (h : w.Passed j o H) : (w.gaveOn i v S f made extra fresh fresh' held left).Passed j o H := fun e H' u =>
  let ⟨p₁, p₂, p₃, p₄, p₅⟩ := h e H' u
  ⟨p₁, p₂, p₃, p₄.on c, fun y my => ⟨(p₅ y my).1, fun k mk hk => List.mem_append_right _ ((p₅ y my).2 k mk hk)⟩⟩
theorem Began.on {a ts msg} (h : w.Began j v₀ o th H a ts msg) : (w.gaveOn i v S f made extra fresh fresh' held left).Began j v₀ o th H a ts msg :=
  ⟨h.1, h.2.1.on c, h.2.2⟩
theorem ProcOk.on {a a'} (h : w.ProcOk j a a') : (w.gaveOn i v S f made extra fresh fresh' held left).ProcOk j a a' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun l => (h.2.2.2.2.2 l).imp_right fun ⟨o, H, p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉⟩ =>
    ⟨o, H, p₁, p₂, p₃, p₄, p₅.on c, p₆, p₇, p₈, p₉.imp_left fun ⟨q₁, q₂, q₃, q₄, q₅, q₆⟩ => ⟨q₁, q₂, q₃, q₄, fun u => on_gave.2 (.inr (q₅ u)), q₆⟩⟩⟩
omit c in
theorem Held.on (c : ¬ w.s.Gave .view v i) {b} (h : w.Held l v' j T κ b) (n : (l, v', j) ≠ (.view, v, i)) (e : ∀ k ≠ (.view, v, i), held.lookup k = w.s.held.lookup k) :
    (w.gaveOn i v S f made extra fresh fresh' held left).Held l v' j T κ b :=
  ⟨(lookup_ne n).trans h.1, h.2.imp (fun u => (e _ n).trans u) fun u => ⟨(e _ n).trans u.1, fun k mk =>
    let ⟨x, a, b⟩ := u.2 k mk; ⟨x, (lookup_ne fun e => c (by rw [Mid.Gave, ← e, show List.lookup _ _ = _ from a]; rfl)).trans a, b⟩⟩⟩
omit c in
theorem Tip.on {e} (h : w.Tip j o v e H) : (w.gaveOn i v S f made extra fresh fresh' held left).Tip j o v e H :=
  ⟨h.1, h.2.1, h.2.2.1, fun nf nw => let ⟨a, root, b, mx, d⟩ := h.2.2.2 nf nw
    ⟨a, root, b, fun v' o' H' n a' e' ne op => mx v' o' H' n a' e' ne (op.back n), d⟩⟩
end
/-- The process that sends has taken one reply more than H holds, and the reply to round 1. -/
theorem Sending.depth {new} (s : w.Sending i o v r H f new) : f.seat.proc.depth = H.length + 2 := by
  have : (w.A o ((r, f.handed, v) :: H)).2.batch.isSome := by
    by_cases b : isBatch o.t
    · rw [on_batch b]; exact (OnBytes.Core.Sent.stage (s.at'.admits b) (s.sent.batch b)).2.2.2.2.1
    · rw [(run_keyed b).1]; exact (Goes.stage b s.at'.2.2.1 s.at'.mem (s.sent.goes b)).2.2.2.2.1
  have b : f.seat.proc.memory.batch.isSome := by
    rcases s.shade.batch with ⟨e, -⟩ | ⟨_, _, -, e, -⟩
    · rw [e] at this; cases this
    · rw [e]; rfl
  simp [Proc.depth, b, s.past]
theorem Inv.enter (hG : G.Ok) (h : w.Inv m) (A : w.s.Good) (cl : w.s.Clean) {new} (s : w.Sending i o v r H f new) : (w.tagged' i o v r H f new).Half m v i fun _ => True := by
  have A₀ : w.s.seen.Apart := A.seen
  let S := tagging o.t (H.length + 2); let H₁ : Path G := (r, f.handed, v) :: H; let b := bytesAt W w.g w.K o H₁ v
  let w₁ : Both W := { w with s := { w.s with made := new ++ w.s.made } }
  have er : f.seat.ring = o.ring := s.follows.2.2
  have sl₁ : w₁.Seals := { h.seals with }
  have c := s.fresh
  have c' : ¬ w₁.s.Gave .view v i := fun u => c ((h.seals.gave ..).1 u)
  have ag : w₁.s.Agrees .view v S i o.ring := (h.agrees hG A₀ s.at').1 s.mem
  let s' := w₁.s.closed W w.g true i o.ring .view v S b; let B' := w.marked i v S f
  let extra : Mades G := if ¬ f.seat.proc.t matches .batch .. ∧ f.seat.proc.depth = 2 then (List.finRange G.n).map fun j => (f.seat.ring j, i, j, v, W.said (faceOf f.seat.proc.memory 0) i 0) else []
  have eq : w.tagged' i o v r H f new = w.gaveOn i v S f new extra s'.fresh B'.fresh s'.held B'.left := by
    show ({ w with s := s', B := B' } : Both W) = _
    have e₁ : s' = _ := if_neg c'
    rw [e₁, gaveOn, er]; rfl
  have ex {y} : y ∈ extra ↔ (¬ isBatch o.t ∧ H = []) ∧ ∃ k, y = (o.ring k, i, k, v, W.said (faceOf (w.A o H₁).2 0) i 0) := by
    have : (¬ f.seat.proc.t matches .batch .. ∧ f.seat.proc.depth = 2) ↔ ¬ isBatch o.t ∧ H = [] := by
      rw [s.depth, s.follows.1]
      exact and_congr (by cases o.t <;> simp [isBatch]) (by simp)
    simp only [extra, s.shade.face 0]; split_ifs with u
    · rw [er]
      exact ⟨fun m => let ⟨k, _, e⟩ := List.mem_map.1 m; ⟨this.1 u, k, e.symm⟩, fun ⟨_, k, e⟩ => List.mem_map.2 ⟨k, List.mem_finRange k, e.symm⟩⟩
    · exact ⟨nofun, fun y => (u (this.2 y.1)).elim⟩
  have zero (kb : ¬ isBatch o.t) (e : H = []) : i ∈ echoOf (w.A o H₁).2 ∧ ∀ k, (w.msg o H₁).entry k = 0 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, u, -⟩ := Goes.stage kb s.at'.2.2.1 s.at'.mem (s.sent.goes kb)
    obtain ⟨u₁, u₂, -⟩ := u (by rw [e]; rfl)
    have := (run_keyed (w := w) (H := H₁) kb).1
    exact ⟨by rw [this, u₁]; exact s.at'.2.2.2.1, fun k => by rw [Both.msg, msgAt, show runAt W w.g w.K o H₁ = _ from this, u₂]; rfl⟩
  have hd : ∀ k ≠ (Label.view, v, i), s'.held.lookup k = w.s.held.lookup k := fun k n => closed_held (s := w₁.s) (.inl n)
  have nw := closed_new (g := w.g) (s := w₁.s) (κ := o.ring) (S := S) (m := b) (h.static.fits.congr ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, List.Subset.refl _, List.Subset.refl _⟩) s.at'.uses
    (Option.not_isSome_iff_eq_none.1 fun u => c' (sl₁.held _ _ _ u)) c'
  have fs : s'.formed = ((.view, v, i), S, o.ring) :: w.s.formed := congrArg Mid.formed (if_neg c')
  have mk : marks w₁.B w₁.g w₁.K i .view v S f = _ := if_neg c
  have seals (pads) (hp : (w.gaveOn i v S f new extra s'.fresh B'.fresh s'.held B'.left).Padded pads) :
      Seals { w.gaveOn i v S f new extra s'.fresh B'.fresh s'.held B'.left with
        B := { (w.gaveOn i v S f new extra s'.fresh B'.fresh s'.held B'.left).B with pads := pads } } :=
    Seals.marked (w := w₁) (x := f) (m := b) sl₁ (fun a ha c hc => h.static.hides h.names a ha c hc) s.at'.uses ag s.mem s.at'.2.1 er (by rw [Moves.among, s.follows.1, s.depth]) rfl rfl rfl (by rw [show (w₁.s.closed W w₁.g true i o.ring .view v S b).formed = _ from fs, ← er]; rfl) rfl rfl
      (by rw [mk]; rfl) (by rw [mk]; rfl) (by rw [mk]; rfl) hp
  rw [eq]
  obtain ⟨st, nm, so, sl, rc, tg, ph, rn, pr⟩ := id h
  have all {j κ} (g : j = i ∨ w.B.Gave .view v j) (op : (w.gaveOn i v S f new extra s'.fresh B'.fresh s'.held B'.left).B.Out .view v S j κ) :
      ∀ k ∈ S \ G.corrupt, k = i ∨ w.B.Gave .view v k := fun k u => by
    by_cases e : k = j
    · exact e ▸ g
    obtain ⟨x, a, -⟩ := op k (mem_sdiff.2 ⟨mem_erase.2 ⟨e, (mem_sdiff.1 u).1⟩, (mem_sdiff.1 u).2⟩)
    exact (on_gave.1 (show Books.Gave _ .view v k by rw [Books.Gave, show List.lookup _ _ = _ from a]; rfl)).imp_left fun e => by cases e; rfl
  have met (l v' j k y) : (w.gaveOn i v S f new extra s'.fresh B'.fresh s'.held B'.left).s.Met l v' j k y ↔
      (w.gaveOn i v S f new extra s'.fresh B'.fresh s'.held B'.left).B.Met l v' j k y := by
    by_cases n : (l, v', j) = (.view, v, i)
    · cases n
      exact ⟨fun ⟨x, a, b⟩ => ⟨f, lookup_at, by cases lookup_at.symm.trans a; exact b⟩, fun ⟨x, a, b⟩ => ⟨_, lookup_at, by cases lookup_at.symm.trans a; exact b⟩⟩
    · exact ⟨fun ⟨x, a, b⟩ => let ⟨x', a', b'⟩ := (h.met l v' j k y).1 ⟨x, (lookup_ne n).symm.trans a, b⟩; ⟨x', (lookup_ne n).trans a', b'⟩,
        fun ⟨x, a, b⟩ => let ⟨x', a', b'⟩ := (h.met l v' j k y).2 ⟨x, (lookup_ne n).symm.trans a, b⟩; ⟨x', (lookup_ne n).trans a', b'⟩⟩
  refine ⟨{ st with fits := st.fits.congr ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, List.Subset.refl _, List.Subset.refl _⟩ }, { nm with }, { so with made := fun j hj y my => ?_, began := fun rid u => ?_ },
    ⟨fun y j k v' e hj u => ?_, fun y u => ?_, fun y j k v' e hj u => ?_, fun v' j y hj u => ?_, fun y j k v' e u o' H' a => ?_, fun j o' v' H' a g e k => ?_⟩,
    ⟨fun j v₀ o' th H' a ts msg bg sd => ?_, fun v₀ j n hj u => ?_, fun j v₀ o' th H' a ts msg X v' y z bg ld sp hd' y' k e u => ?_, ph.apart, ph.loads, ph.below⟩, A, cl, seals,
    fun l v' T j κ => forall₂_congr fun _ _ => met .., fun l v' j => on_gave'.trans ((or_congr_right (sl.gave ..)).trans on_gave.symm), fun v' j f' hj u => ?_,
    fun rid j f' hj u => ?_, fun j v₁ o₁ H₁' v₂ o₂ H₂ ln g₁ g₂ a₁ a₂ e len => ?_, fun rid j κ u => ?_, fun v' j f' o' H' u a => ?_, fun l v' j x u => ?_, fun rid j p hj u => ?_,
    rn.dealt, rn.roots, rn.sids, rn.once, rn.based, rn.unlisted, rn.single, fun _ _ _ _ _ _ _ _ e₁ e₂ _ _ _ _ _ => e₂.1.trans e₁.1.symm,
    fun j hj q => (pr j hj q).imp_right fun ⟨a, a', p₁, p₂, p₃⟩ => ⟨a, a', p₁, p₂, p₃.on c⟩⟩
  · obtain ⟨p₀, o', v', H', p₁, p₂, p₃⟩ := so.made j hj y my
    exact ⟨p₀, o', v', H', p₁, p₂.on c, p₃⟩
  · obtain ⟨t, root, p₁, p₂, p₃⟩ := so.began rid u
    exact ⟨t, root, p₁, p₂, fun j mj => let ⟨o', v', H', q₁, q₂, q₃, q₄⟩ := p₃ j mj; ⟨o', v', H', q₁, q₂, q₃.on c, q₄⟩⟩
  · rcases List.mem_append.1 u with u | u
    · obtain ⟨ec, k', u⟩ := (s.made _).1 u
      cases u
      exact .inr ⟨o, H₁, s.at', nofun, on_gave.2 (.inl rfl), ec, rfl, rfl⟩
    · exact (tg.mine y j k v' e hj u).imp (List.mem_append_right _) fun ⟨o', H', p₁, p₂, p₃, p₄⟩ => ⟨o', H', p₁, p₂, on_gave.2 (.inr p₃), p₄⟩
  · rcases List.mem_append.1 u with u | u
    · obtain ⟨⟨kb, e⟩, k, rfl⟩ := ex.1 u
      exact List.mem_append_left _ ((s.made _).2 ⟨(zero kb e).1, k, by rw [(zero kb e).2 k]⟩)
    · exact List.mem_append_right _ (tg.theirs u)
  · rcases List.mem_append.1 u with u | u
    · obtain ⟨⟨kb, rfl⟩, k', u⟩ := ex.1 u
      cases u
      exact .inr ⟨o, _, s.at', kb, on_gave.2 (.inl rfl), OnBytes.Core.back_said ..⟩
    · exact (tg.said y j k v' e hj u).imp_right fun ⟨o', x, p₁, p₂, p₃, p₄⟩ => ⟨o', x, p₁, p₂, on_gave.2 (.inr p₃), p₄⟩
  · exact (tg.true v' j y hj u).imp (fun ⟨o', H', p₁, p₂, p₃⟩ => ⟨o', H', p₁, p₂.on c, p₃⟩)
      fun ⟨v₀, o', th, H', a, ts, msg, X, p₁, p₂⟩ => ⟨v₀, o', th, H', a, ts, msg, X, p₁.on c, p₂⟩
  · rcases List.mem_append.1 u with u | u
    · obtain ⟨⟨kb, e'⟩, k', u⟩ := ex.1 u
      cases u
      obtain ⟨rfl, rfl⟩ := At.same A₀ st.seen s.at' a
      exact ⟨(zero kb e').1, rfl⟩
    · exact tg.echo y j k v' e u o' H' a
  · rcases on_gave.1 g with g | g
    · cases g
      obtain ⟨rfl, rfl⟩ := At.same A₀ st.seen s.at' a
      exact List.mem_append_left _ ((s.made _).2 ⟨e, k, rfl⟩)
    · exact List.mem_append_right _ (tg.given j o' v' H' a g e k)
  · obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈⟩ := ph.opened j v₀ o' th H' a ts msg (h.began_gave A₀ sd bg) sd
    exact ⟨p₁, p₂, p₃, p₄, p₅, fun k => List.mem_append_right _ (p₆ k), p₇, fun l => ⟨(p₈ l).1, fun v₀' o'' th' H'' a' ts' m' b' s' =>
      (p₈ l).2 v₀' o'' th' H'' a' ts' m' (h.began_gave A₀ s' b') s'⟩⟩
  · obtain ⟨o', th, H', a, ts, msg, root, p₁, p₂⟩ := ph.begun v₀ j n hj u
    exact ⟨o', th, H', a, ts, msg, root, p₁.on c, p₂⟩
  · have o₁ : (.inl (.opening th ts msg), v₀) ∈ w.s.seen := bg.2.2.2.2.2.2.2
    rcases List.mem_append.1 u with u | u
    · obtain ⟨-, k', u⟩ := ex.1 u
      cases u
      exact (s.at'.ne_led A₀ o₁ ld).elim
    rcases tg.true v' j y bg.1.2.1 sp with ⟨o₀, H₀, a₀, -⟩ | ⟨v₁, o₀, th₀, H₀, a₀, ts₀, m₀, X₀, b₀, sd, ld₀, -⟩
    · exact (a₀.ne_led A₀ o₁ ld).elim
    obtain ⟨rfl, -⟩ := Led.unique A₀ b₀.2.2.2.2.2.2.2 o₁ ld₀ ld
    exact ph.tagged j v₁ o' th H' a ts msg X v' y z (h.began_gave A₀ sd bg) ld sp hd' y' k e u
  · by_cases n : (Label.view, v', j) = (.view, v, i)
    · cases n
      cases (lookup_at.symm.trans u : some f = some f')
      refine ⟨o, r, H, s.at', s.passed.on c, s.known, s.sent, s.mem, s.aged, s.follows, s.shifted, s.th, s.past, s.shade, s.wrote, s.stored,
        ⟨lookup_at.trans (by rw [er]; rfl), nw.2.elim (fun u => .inl u.2) fun u => .inr ⟨u.2, fun k mk' => ?_⟩⟩, fun n => (n rfl).elim,
        fun kb e k => List.mem_append_left _ (ex.2 ⟨⟨kb, e⟩, k, rfl⟩), fun _ => h.unsaid A₀ s s.at', fun _ n => (n ⟨rfl, trivial⟩).elim,
        fun op _ => (h.tip A₀ s (all (.inl rfl) op) hG s.at' s.passed s.sent s.known).on⟩
      obtain ⟨x, a, b⟩ := u.1 k mk'
      exact ⟨x, (lookup_ne fun e => (mem_erase.1 (mem_sdiff.1 mk').1).1 (by cases e; rfl)).trans a, b⟩
    have u' : w.B.formed.lookup (.view, v', j) = some f' := (lookup_ne n).symm.trans u
    obtain ⟨o', r', H', p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, q₁, q₂, q₃, q₄, q₅, q₆, q₇, q₈⟩ := rc.view v' j f' hj u'
    refine ⟨o', r', H', p₁, p₂.on c, p₃, p₄, p₅, p₆, p₇, p₈, p₉, q₁, q₂, q₃, q₄, q₅.on (w := w) c' n hd, fun _ => by rw [pad_on n hd]; exact q₆,
      fun kb e k => List.mem_append_right _ (q₇ kb e k), fun no => ?_, fun op k => ?_, fun op e => ?_⟩
    · rw [if_neg fun u => no (out_on c u)] at q₈; exact q₈
    · rw [if_pos (out_back (fun e => k ⟨by cases e; rfl, trivial⟩) op)] at q₈
      exact ⟨q₈.1, fun ec k => List.mem_append_right _ (q₈.2.1 ec k), q₈.2.2⟩
    · obtain ⟨rfl, -⟩ := e
      obtain ⟨et, -, -, -, len, -⟩ := p₁.across A₀ s.at'
      rw [et, len] at op
      exact (h.tip A₀ s (all (.inr (by rw [Books.Gave, u']; rfl)) op) hG p₁ p₂ p₄ p₃).on
  · have u' : w.B.formed.lookup (.failed, rid, j) = some f' := (lookup_ne (by nofun)).symm.trans u
    obtain ⟨o', v', H', p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, q₁, q₂, q₃⟩ := rc.fail rid j f' hj u'
    refine ⟨o', v', H', p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, q₁.on (w := w) c' (by nofun) hd, fun l v₂ o₂ H₂ g a e => ?_, fun o => q₃ (whole_back o)⟩
    rcases on_gave.1 g with g | g
    · cases g
      obtain ⟨rfl, -⟩ := At.same A₀ st.seen s.at' a
      subst e
      exact ((s.top l).1 (by rw [Books.Gave, u']; rfl)).elim
    · exact q₂ l v₂ o₂ H₂ g a e
  · rcases on_gave.1 g₁ with g₁ | g₁ <;> rcases on_gave.1 g₂ with g₂ | g₂
    · cases g₁; cases g₂; rfl
    · cases g₁
      obtain ⟨rfl, rfl⟩ := At.same A₀ st.seen s.at' a₁
      have := (s.top ln).2 v₂ o₂ H₂ g₂ a₂ e
      simp at len; omega
    · cases g₂
      obtain ⟨rfl, rfl⟩ := At.same A₀ st.seen s.at' a₂
      have := (s.top (e ▸ ln)).2 v₁ o₁ H₁' g₁ a₁ e.symm
      simp at len; omega
    · exact rc.line j v₁ o₁ H₁' v₂ o₂ H₂ ln g₁ g₂ a₁ a₂ e len
  · obtain ⟨⟨t, n, p₁, p₂, p₃, p₄, p₅⟩, p₆⟩ := rc.failed rid j κ u
    exact ⟨⟨t, n, p₁, p₂, p₃, p₄, whole_on c p₅⟩, p₆⟩
  · by_cases n : (Label.view, v', j) = (.view, v, i)
    · cases n
      cases (lookup_at.symm.trans u : some f = some f')
      obtain ⟨-, rfl⟩ := At.same A₀ st.seen s.at' a
      exact s.hist
    · exact rc.hist v' j f' o' H' ((lookup_ne n).symm.trans u) a
  · by_cases n : (l, v', j) = (.view, v, i)
    · cases n
      cases (lookup_at.symm.trans u : some (S, f.seat.ring) = some x)
      obtain ⟨κ₀, -, td⟩ := s.at'.2.2.2.2.1
      exact ⟨κ₀, o, H₁, td, nofun, rfl, er ▸ s.at'.new⟩
    · have := rc.shape l v' j x ((lookup_ne n).symm.trans u)
      cases l <;> exact this
  · obtain ⟨o', root, v', H', p₁, p₂, p₃, p₄, p₅, p₆, p₇⟩ := rn.base rid j p hj u
    refine ⟨o', root, v', H', p₁, p₂, p₃, p₄, p₅, p₆, fun nf => ?_⟩
    obtain ⟨q₁, q₂, q₃, q₄, q₅⟩ := p₇ nf
    refine ⟨q₁.on c, q₂, q₃, fun v₂ o₂ H₂ n a e ne op => q₄ v₂ o₂ H₂ a e ne (op.back fun e => n ⟨e, trivial⟩), ?_⟩
    by_cases kb : ¬ isBatch o'.t
    · rw [if_pos kb] at q₅ ⊢; exact q₅
    rw [if_neg kb] at q₅ ⊢
    split_ifs at q₅ ⊢
    · obtain ⟨r', list, th, s₁, s₂, s₃, s₄⟩ := q₅
      exact ⟨r', list, th, s₁, s₂, fun v₀ o₂ th' H₂ a ts msg bg be => s₃ v₀ o₂ th' H₂ a ts msg (h.began_gave A₀ (h.begun_said hj be) bg) be, s₄⟩
    · exact ⟨fun v₀ o₂ th' H₂ a ts msg bg be => q₅.1 v₀ o₂ th' H₂ a ts msg (h.began_gave A₀ (h.begun_said hj be) bg) be, q₅.2⟩
/-- Each message whose key is out has opened. -/
theorem Half.close (h : w.Half m v i E) {pads body S κ} (fi : w.s.formed.lookup (.view, v, i) = some (S, κ))
    (hi : i ∉ G.corrupt) (done : ∀ j f, j ∉ G.corrupt → w.B.formed.lookup (.view, v, j) = some f → w.B.Out .view v S j f.seat.ring → ¬ E j) (hp : w.Padded pads)
    (hb : ∀ o H, w.At i o v H → body = under (w.pad .view v i S κ) (List.replicate 48 0 ++ bytesAt W w.g w.K o H v)) :
    Inv { w with B := { w.B with pads := pads, sent := ((v, i), body) :: w.B.sent } } m := by
  have A := h.apart.seen
  obtain ⟨y, u⟩ := Option.isSome_iff_exists.1 ((h.gave .view v i).1 (by rw [Mid.Gave, fi]; rfl))
  obtain ⟨o₀, r, H₀, a₀, -, -, -, -, -, -, -, -, -, -, -, -, hd, -⟩ := h.view v i y hi u
  obtain ⟨eS, eκ⟩ := Prod.mk.inj (Option.some.inj (hd.1.symm.trans fi))
  have same {j o H} (a : w.At j o v H) : tagging o.t (H.length + 1) = S := by
    obtain ⟨et, -, -, -, len, -⟩ := a₀.across A a
    rw [← et, ← len]; exact eS
  refine ⟨{ h.static with }, { h.names with }, { h.stores with }, { h.seals pads hp with }, ⟨fun v' j f' hj u => ?_, h.fail, h.line, h.failed, h.hist, h.shape⟩, { h.tags with },
    { h.phases with }, ⟨fun rid j p hj u => ?_, h.dealt, h.roots, h.sids, h.once, h.based, h.unlisted, h.single⟩, h.procs⟩
  · obtain ⟨o', r', H', p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, q₁, q₂, q₃, q₄, q₅, q₆, q₇, q₈, q₉, -⟩ := h.view v' j f' hj u
    refine ⟨o', r', H', p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, q₁, q₂, q₃, q₄, q₅, ?_, q₇, ?_⟩
    · by_cases n : (v', j) = (v, i)
      · cases n
        obtain ⟨rfl, -⟩ := At.same A h.static.seen a₀ p₁
        rw [hb _ _ p₁, ← same p₁, ← eκ]; exact lookup_at
      · exact (lookup_ne n).trans (q₆ n)
    · split_ifs with op
      · exact q₉ op fun ⟨e, k⟩ => by subst e; exact done j f' hj u (same p₁ ▸ p₇.2.2 ▸ op) k
      · exact q₈ op
  · obtain ⟨o', root, v', H', p₁, p₂, p₃, p₄, p₅, p₆, p₇⟩ := h.base rid j p hj u
    refine ⟨o', root, v', H', p₁, p₂, p₃, p₄, p₅, p₆, fun nf => ?_⟩
    obtain ⟨q₁, q₂, q₃, q₄, q₅⟩ := p₇ nf
    refine ⟨q₁, q₂, q₃, fun v₂ o₂ H₂ a e ne op => q₄ v₂ o₂ H₂ (fun ⟨e', k⟩ => ?_) a e ne op, q₅⟩
    subst e'
    obtain ⟨g, out⟩ := op.resolve_left ne
    obtain ⟨f', u'⟩ := Option.isSome_iff_exists.1 g
    obtain ⟨o₃, _, _, a₃, -, -, -, -, -, fo, -⟩ := h.view _ j f' hj u'
    obtain ⟨rfl, -⟩ := At.same A h.static.seen a a₃
    exact done j f' hj u' (same a ▸ fo.2.2 ▸ out) k
end Both
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
