import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreTied
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreSignA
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
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (answers batchAt spend phaseAt commons Like Shade rooted lastOf Loaded lookup_at lookup_ne phase_nil phase_form commons_length)
variable {G : Setup} {α β : Type} {W : Gear G}
variable {w : Both W} {m : ℕ} {i : Party G} {run p : ℕ}

theorem recs_admits {o : Origin G} (ok : o.t.Ok) (b : isBatch o.t) (u : o.x.i ∈ everyone o.t) : mine o.recs o.x.i = o.recs ∧ Admits o.x.i (mine o.recs o.x.i) o.t := by
  obtain ⟨t, x, κ, sh, su, pt⟩ := o
  cases t with
  | batch S key K =>
    have e : mine (Origin.recs ⟨.batch S key K, x, κ, sh, su, pt⟩) x.i = Origin.recs ⟨.batch S key K, x, κ, sh, su, pt⟩ := by simp [mine, Origin.recs, keyIn]
    refine ⟨e, ok, rfl, by simpa [everyone, Task.receivers] using u, ?_⟩
    rw [e]; simp [share, State.share, Origin.recs, keyIn]; split <;> rfl
  | _ => cases b
theorem batch_at {g : Fix G} {K} {o : Origin G} (b : isBatch o.t) (H) :
    runAt W g K o H = batchAt (formOf W) (seenBy g K o.x.i o.ring) noKeys o.recs o.t o.x (flat H) := by
  obtain ⟨t, _⟩ := o; cases t <;> first | rfl | cases b
namespace Both
theorem Inv.said_of_begun (h : w.Inv m) {v₀ j} (hj : j ∉ G.corrupt) (b : w.Begun v₀ j) : (w.B.said.lookup (v₀, j)).isSome := by
  obtain ⟨n, e⟩ := Option.isSome_iff_exists.1 b
  obtain ⟨o, th, H, a, ts, msg, root, p₁, -, p₃, -⟩ := h.phases.begun v₀ j n hj e
  exact (p₃ j (mem_sdiff.2 ⟨p₁.2.2.2.1, p₁.1.2.1⟩)).2
/-- A phase whose first hash its party has tagged was opened from the one ready state on that hash. -/
theorem Inv.began_of (h : w.Inv m) (A : w.s.seen.Apart) {j v₀ o th H a ts msg} (s : (w.B.said.lookup (v₀, j)).isSome) (at' : w.At j o th H)
    (e : (w.A o H).2.phases 0 = some a) (op : (.inl (.opening th ts msg), v₀) ∈ w.s.seen) : w.Began j v₀ o th H a ts msg := by
  obtain ⟨y, u⟩ := Option.isSome_iff_exists.1 s
  rcases h.tags.true v₀ j y at'.2.1 u with ⟨o₀, H₀, a₀, -⟩ | ⟨v₁, o₀, th₀, H₀, a₀, ts₀, m₀, X, b₀, -, ld, -⟩
  · exact (a₀.ne_led A op .first).elim
  obtain ⟨rfl, rfl, rfl, rfl, -⟩ := Led.unique A b₀.2.2.2.2.2.2.2 op ld .first
  obtain ⟨rfl, rfl⟩ := At.same A h.static.seen b₀.1 at'
  cases b₀.2.2.2.2.2.1.symm.trans e
  exact b₀
theorem loaded_of {j o th H a} (at' : w.At j o th H) (ps : w.Passed j o H) (b : isBatch o.t) (sg : j ∈ o.t.signers) (e : (w.A o H).2.phases 0 = some a)
    (rd : ready (w.A o H).2) : Loaded o.t j a ∧ Sessions.Rooted a.transcript.past ∧ a.wait = none := by
  obtain ⟨rfl, -, ok, mem, -⟩ := at'
  have ad := (recs_admits ok b mem).2
  simp only [A, batch_at b] at e rd
  rcases H with _ | ⟨y, H⟩
  · exact ((OnBytes.Core.Sent.stage ad (OnBytes.Core.sent_nil ad)).2.2.2.1 rd).elim
  have s : OnBytes.Core.Sent (formOf W) (seenBy w.g w.K o.x.i o.ring) noKeys o.recs o.t o.x (flat H) := by
    have := (ps y H rfl).2.2.1; simp only [Sent, Core.Sent, batch_at b] at this; exact this
  obtain ⟨-, -, -, -, -, a', pool, S, key, k, e₁, e₂, e₃, e₄, e₅, e₆, -, e₈⟩ := OnBytes.Core.ready_stage (e := (y.1, y.2.1)) ad s rd
  cases e₁.symm.trans e
  exact ⟨⟨e₄, e₅.trans e₆.symm, ok, (OnBytes.Core.Both.admits_ok ad).2, sg, pool, e₂⟩, e₈, e₃⟩
theorem Began.loaded {j v₀ o th H a ts msg} (b : w.Began j v₀ o th H a ts msg) : Loaded o.t j a ∧ Sessions.Rooted a.transcript.past ∧ a.wait = none :=
  loaded_of b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2.2.1 b.2.2.2.2.2.2.1
/-- Party i, which holds the names κ, tags the first hash v of a phase at the age n. -/
def signed (w : Both W) (i : Party G) (κ : Ring G) (v : Dig) (n : ℕ) (f : Face G) : Both W := { w with
  s := { w.s with made := ((List.finRange G.n).map fun j => (κ j, i, j, v, W.said f i 0)).reverse ++ w.s.made }
  B := { w.B with said := ((v, i), {}) :: w.B.said, made := ((List.finRange G.n).map fun j => (κ j, i, j, v, W.said f i 0)) ++ w.B.made }
  opened := update w.opened (v, i) n }
section
variable {f : Face G} {v : Dig} {n : ℕ} {j : Party G} {o : Origin G} {κ : Ring G} {th : Dig} {H : Path G} {b : Phase G} {ts : List ℕ} {msg : Bytes}
theorem Passed.signed (h : w.Passed j o H) : (w.signed i κ v n f).Passed j o H := fun y H' e =>
  let ⟨p₁, p₂, p₃, p₄, p₅⟩ := h y H' e
  ⟨p₁, p₂, p₃, p₄, fun z mz => ⟨(p₅ z mz).1, fun k mk c => List.mem_append_right _ ((p₅ z mz).2 k mk c)⟩⟩
theorem Began.signed {v₀} (h : w.Began j v₀ o th H b ts msg) : (w.signed i κ v n f).Began j v₀ o th H b ts msg := ⟨h.1, h.2.1.signed, h.2.2⟩
theorem Inv.signed (h : w.Inv m) (A : w.s.seen.Apart) (bg : w.Began i v o th H b ts msg) (ef : f = faceAt (w.P o.t b ts msg []).2)
    (did : ∀ S key k, o.t.afterCommit = .batch S key k → w.Did i (asks (W := W) key S msg ts))
    (f₁ : ts ≠ []) (f₂ : ts.length ≤ 32) (f₃ : ts.Pairwise (· < ·)) (f₄ : ∀ pool ∈ b.result.join, ∀ τ ∈ ts, pool.image τ ≠ none) (ag : w.Aged i o.x.rid (n + 1))
    (far : w.Line i o.x.rid → ∀ q c, (w.S.desk i).procs q = some c → c.proc.live → c.proc.depth ≠ 0 → c.proc.rid = o.x.rid → ¬ n < c.proc.age)
    (pair : w.Line i o.x.rid → ∀ v' o' th' H' b' ts' m', w.Began i v' o' th' H' b' ts' m' → (w.B.said.lookup (v', i)).isSome → o'.x.rid = o.x.rid →
      th' = th ∧ ts.Disjoint ts') : (w.signed i o.ring v n f).Inv m ∧ ∀ u j y, w.Spoke u j y → (w.signed i o.ring v n f).Spoke u j y := by
  obtain ⟨st, nm, so, sl, rc, tg, ph, rn, pr⟩ := id h
  have op := bg.2.2.2.2.2.2.2
  have nil := (phase_nil (D := formOf W) (o := ora w.g) (ts := ts) (msg := msg) bg.loaded.1).1
  have here : (w.signed i o.ring v n f).Spoke v i {} := lookup_at
  have up (u j y) (s : w.Spoke u j y) : (w.signed i o.ring v n f).Spoke u j y := by
    by_cases c : (u, j) = (v, i)
    swap; · exact (lookup_ne c).trans s
    cases c
    rcases tg.true v i y bg.1.2.1 s with ⟨o₀, H₀, a₀, -⟩ | ⟨v₁, o₀, th₀, H₀, a₀, ts₀, m₀, X, b₀, -, ld, e, -⟩
    · exact (a₀.ne_led A op .first).elim
    obtain ⟨rfl, rfl, rfl, rfl, e'⟩ := Led.unique A b₀.2.2.2.2.2.2.2 op ld .first
    obtain ⟨rfl, rfl⟩ := At.same A st.seen b₀.1 bg.1
    cases b₀.2.2.2.2.2.1.symm.trans bg.2.2.2.2.2.1
    obtain rfl : X = [] := List.length_eq_zero_iff.1 (commons_length.symm.trans (congrArg List.length e'))
    cases nil.symm.trans e; exact here
  have up' (u j) (s : (w.B.said.lookup (u, j)).isSome) : ((w.signed i o.ring v n f).B.said.lookup (u, j)).isSome := by
    obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 s; rw [show _ = _ from up u j y e]; rfl
  have down {u j} (c : (u, j) ≠ (v, i)) (s : ((w.signed i o.ring v n f).B.said.lookup (u, j)).isSome) : (w.B.said.lookup (u, j)).isSome := (lookup_ne c ▸ s :)
  have back {j v₀ o' th H a ts msg} (s : (w.B.said.lookup (v₀, j)).isSome) (b : (w.signed i o.ring v n f).Began j v₀ o' th H a ts msg) : w.Began j v₀ o' th H a ts msg :=
    h.began_of A s b.1 b.2.2.2.2.2.1 b.2.2.2.2.2.2.2
  have same {o' th' H' a' ts' m'} (b' : (w.signed i o.ring v n f).Began i v o' th' H' a' ts' m') : o' = o ∧ th' = th ∧ H' = H ∧ a' = b ∧ ts' = ts ∧ m' = msg := by
    obtain ⟨-, rfl, rfl, rfl, -⟩ := Led.unique A b'.2.2.2.2.2.2.2 op .first .first
    obtain ⟨rfl, rfl⟩ := At.same (w := w) A st.seen b'.1 bg.1
    exact ⟨rfl, rfl, rfl, Option.some.inj (b'.2.2.2.2.2.1.symm.trans bg.2.2.2.2.2.1), rfl, rfl⟩
  have new {x j k u e} (c : (x, j, k, u, e) ∈ (List.finRange G.n).map fun j => (o.ring j, i, j, v, W.said f i 0)) : j = i ∧ u = v ∧ e = W.said f i 0 ∧ x = o.ring k := by
    obtain ⟨_, -, c⟩ := List.mem_map.1 c; cases c; exact ⟨rfl, rfl, rfl, rfl⟩
  have less {j o' u H'} (a : w.At j o' u H') (ps : (w.signed i o.ring v n f).Passed j o' H') : w.Passed j o' H' := fun y H₁ e => by
    obtain ⟨p₁, p₂, p₃, p₄, p₅⟩ := ps y H₁ e
    refine ⟨p₁, p₂, p₃, p₄, fun z mz => ⟨(p₅ z mz).1, fun k mk c => (List.mem_append.1 ((p₅ z mz).2 k mk c)).resolve_left fun c => ?_⟩⟩
    subst e; exact ((new c).2.1 ▸ a.tail.1 : w.At j o' v H₁).ne_led A op .first
  refine ⟨⟨{ st with fits := { st.fits with } }, { nm with used := fun y c => (nm.used y c).imp_right (up' _ _) }, { so with made := fun j hj y c => ?_ },
    { sl with }, { rc with view := fun u j f₀ hj e => ?_ }, ⟨fun x j k u e hj c => ?_, fun y c => ?_, fun x j k u e hj c => ?_, fun u j y hj s => ?_, fun x j k u e c => ?_,
      fun j o u H a c d k => List.mem_append_right _ (tg.given j o u H a c d k)⟩,
    { ph with opened := fun j v₀ o' th' H' a' ts' m' b' s => ?_, begun := fun v₀ j c hj e => ?_, tagged := fun j v₀ o' th' H' a' ts' m' X u y s b' ld sp hd x k e c => ?_ },
    { rn with base := fun rid j q hj e => ?_ }, fun j hj q => ?_⟩, up⟩
  · obtain ⟨p₀, o', u, H', p₁, p₂, p₃⟩ := so.made j hj y c; exact ⟨p₀, o', u, H', p₁, p₂.signed, p₃⟩
  · obtain ⟨o', r, H', p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, q₁, q₂, q₃, q₄, q₅, q₆, q₇, q₈⟩ := rc.view u j f₀ hj e
    refine ⟨o', r, H', p₁, p₂.signed, p₃, p₄, p₅, p₆, p₇, p₈, p₉, q₁, q₂, q₃, q₄, q₅, q₆, fun c d k => List.mem_append_right _ (q₇ c d k), ?_⟩
    split_ifs at q₈ with c
    · exact (if_pos c).mpr ⟨up _ _ _ q₈.1, fun d k => List.mem_append_right _ (q₈.2.1 d k), q₈.2.2⟩
    · exact (if_neg c).mpr ((lookup_ne fun e => by cases e; exact p₁.ne_led A op .first).trans q₈)
  · rcases List.mem_append.1 c with c | c
    · exact .inl (List.mem_append_left _ (List.mem_reverse.1 c))
    · exact (tg.mine x j k u e hj c).imp_left (List.mem_append_right _)
  · exact (List.mem_append.1 c).elim (fun c => List.mem_append_left _ (List.mem_reverse.2 c)) fun c => List.mem_append_right _ (tg.theirs c)
  · rcases List.mem_append.1 c with c | c
    · obtain ⟨rfl, rfl, rfl, -⟩ := new c; exact .inl ⟨_, here, OnBytes.Core.back_said ..⟩
    · exact (tg.said x j k u e hj c).imp_left fun ⟨y, s, e⟩ => ⟨y, up _ _ _ s, e⟩
  · by_cases c : (u, j) = (v, i)
    · cases c; cases here.symm.trans s
      exact .inr ⟨v, o, th, H, b, ts, msg, [], bg.signed, by rw [show _ = _ from here]; rfl, .first, nil, fun c => (c rfl).elim⟩
    · exact (tg.true u j y hj ((lookup_ne c).symm.trans s)).imp_right fun ⟨v₀, o, th, H, a, ts, msg, X, p₁, p₂, p₃⟩ =>
        ⟨v₀, o, th, H, a, ts, msg, X, p₁.signed, up' _ _ p₂, p₃⟩
  · rcases List.mem_append.1 c with c | c
    · obtain ⟨rfl, rfl, rfl, -⟩ := new c; exact fun _ _ a => (At.ne_led (w := w) A a op .first).elim
    · exact tg.echo x j k u e c
  · by_cases c : (v₀, j) = (v, i)
    · cases c
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := same b'
      refine ⟨did, f₁, f₂, f₃, f₄, fun k => List.mem_append_left _ (List.mem_map.2 ⟨k, List.mem_finRange k, by rw [ef]; rfl⟩),
        by rw [show (w.signed i o'.ring v n f).opened (v, i) = n from update_self ..]; exact ag,
        fun l => ⟨fun q c e₁ e₂ e₃ e₄ e₅ => (far l q c e₁ e₂ e₃ e₄ (by simpa only [signed, update_self] using e₅)).elim, fun v' o₂ th₂ H₂ a₂ ts₂ m₂ b'' s' e => ?_⟩⟩
      by_cases c : (v', i) = (v, i)
      · cases c; exact ⟨(same b'').2.1, .inl rfl⟩
      · exact (pair l v' o₂ th₂ H₂ a₂ ts₂ m₂ (back (down c s') b'') (down c s') e).imp_right .inr
    obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈⟩ := ph.opened j v₀ o' th' H' a' ts' m' (back (down c s) b') (down c s)
    have q : (w.signed i o.ring v n f).opened (v₀, j) = w.opened (v₀, j) := update_of_ne c ..
    refine ⟨p₁, p₂, p₃, p₄, p₅, fun k => List.mem_append_right _ (p₆ k), q ▸ p₇, fun l => ⟨q ▸ (p₈ l).1, fun v' o₂ th₂ H₂ a₂ ts₂ m₂ b₂ s₂ e => ?_⟩⟩
    by_cases c' : (v', j) = (v, i)
    · cases c'
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := same b₂
      have := pair (e ▸ l) v₀ o' th' H' a' ts' m' (back (down c s) b') (down c s) e.symm
      exact ⟨this.1.symm, .inr this.2.symm⟩
    · exact (p₈ l).2 v' o₂ th₂ H₂ a₂ ts₂ m₂ (back (down c' s₂) b₂) (down c' s₂) e
  · obtain ⟨o, th, H, a, ts, msg, root, p₁, p₂, p₃, p₄, p₅⟩ := ph.begun v₀ j c hj e
    exact ⟨o, th, H, a, ts, msg, root, p₁.signed, p₂, fun k mk => ⟨(p₃ k mk).1, up' _ _ (p₃ k mk).2⟩, p₄, fun X s =>
      let ⟨u, y, q₁, q₂, q₃, q₄, q₅⟩ := p₅ X s
      ⟨u, y, q₁, up _ _ _ q₂, q₃, q₄, fun e s' => ⟨(q₅ e s').1, (q₅ e s').2.1, fun ne k mk => let ⟨y', r₁, r₂⟩ := (q₅ e s').2.2 ne k mk; ⟨y', up _ _ _ r₁, r₂⟩⟩⟩⟩
  · have fin (d : (u, j) = (v, i)) : o' = o := by
      cases d
      obtain ⟨rfl, -⟩ := Led.unique A b'.2.2.2.2.2.2.2 op ld .first
      exact (same b').1
    rcases List.mem_append.1 c with c | c
    · obtain ⟨rfl, rfl, -, rfl⟩ := new c; rw [fin rfl]
    have b₀ : w.Began j v₀ o' th' H' a' ts' m' := ⟨b'.1, less b'.1 b'.2.1, b'.2.2⟩
    by_cases d : (u, j) = (v, i)
    swap; · exact ph.tagged j v₀ o' th' H' a' ts' m' X u y s b₀ ld ((lookup_ne d).symm.trans sp) hd x k e c
    cases d
    rcases tg.said x i k v e bg.1.2.1 c with ⟨y', sp', -⟩ | ⟨_, _, a, -⟩
    exacts [ph.tagged i v₀ o' th' H' a' ts' m' X v y' s b₀ ld sp' hd x k e c, (a.ne_led A op .first).elim]
  · obtain ⟨o, root, u, H, p₁, p₂, p₃, p₄, p₅, p₅', p₆⟩ := rn.base rid j q hj e
    refine ⟨o, root, u, H, p₁, p₂, p₃, p₄, p₅, p₅', fun f₀ => ?_⟩
    obtain ⟨q₁, q₂, q₀, q₃, q₄⟩ := p₆ f₀
    refine ⟨q₁, q₂, q₀, q₃, ?_⟩
    by_cases c : isBatch o.t
    swap
    · rw [if_pos c] at q₄ ⊢
      refine ⟨q₄.1, ?_⟩; have q := q₄.2
      by_cases d : H = []
      · rw [if_pos d] at q ⊢; exact q
      rw [if_neg d] at q ⊢
      by_cases e : rid ∈ w.B.stored ∧ Writes o.t j
      swap; · exact (if_neg e).mpr ((if_neg e).mp q)
      obtain ⟨r, v', y, a, b, c, d⟩ := (if_pos e).mp q
      exact (if_pos e).mpr ⟨r, v', y, a, b, fun k u => let ⟨x, s, e⟩ := c k u; ⟨x, up _ _ _ s, e⟩, d⟩
    rw [if_neg (not_not.2 c)] at q₄ ⊢
    split_ifs at q₄ ⊢
    · obtain ⟨r, list, th, s₁, s₂, s₃, s₄⟩ := q₄
      exact ⟨r, list, th, s₁, s₂, fun v₀ o' th' H' a ts msg b bg => s₃ v₀ o' th' H' a ts msg (back (h.said_of_begun hj bg) b) bg, s₄⟩
    · exact ⟨fun v₀ o' th' H' a ts msg b bg => q₄.1 v₀ o' th' H' a ts msg (back (h.said_of_begun hj bg) b) bg, q₄.2⟩
  · refine (pr j hj q).imp_right fun ⟨a, a', p₁, p₂, p₃⟩ => ⟨a, a', p₁, p₂, p₃.1, p₃.2.1, p₃.2.2.1, p₃.2.2.2.1, p₃.2.2.2.2.1, fun l => (p₃.2.2.2.2.2 l).imp_right
      fun ⟨o, H, r₀, r₀', r₀'', r₁, r₂, r₃, r₄, r₅, r₆⟩ =>
      ⟨o, H, r₀, r₀', r₀'', r₁, r₂.signed, r₃, r₄, r₅, r₆.imp (fun ⟨s₁, s₂, s₃, s₄, s₅⟩ => ⟨s₁, s₂, s₃, fun e => up _ _ _ (s₄ e), s₅⟩)
        fun ⟨q₀, q₁, q₂, q₃, b, spent, q₄, q₅, q₆⟩ => ⟨q₀, q₁, q₂, q₃, b, spent, q₄, q₅, fun k => ?_⟩⟩⟩
    exact (q₆ k).imp_right fun ⟨c, ts, msg, r₁, r₂, r₃, r₄⟩ => ⟨c, ts, msg, r₁, r₂, up' _ _ r₃,
      r₄.imp_right fun ⟨X, y, s₁, s₂, s₃, s₄, s₅⟩ => ⟨X, y, s₁, s₂, s₃, up _ _ _ s₄, s₅⟩⟩
end
end Both
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
