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
variable {w : Both D} {m : ℕ} {i : Party G} {run p : ℕ}

namespace Both
/-- A phase whose first hash its party has tagged was opened from the one ready state on that hash. -/
theorem Inv.began_of (h : w.Inv m) (A : Apart w.s.seen) {j v₀ t x th H a ts msg} (s : (w.B.said.lookup (v₀, j)).isSome) (at' : w.At j t x th H)
    (e : (w.A t x H).2.phases 0 = some a) (o : (.inl (.opening th ts msg), v₀) ∈ w.s.seen) : w.Began j v₀ t x th H a ts msg := by
  obtain ⟨y, u⟩ := Option.isSome_iff_exists.1 s
  rcases h.tags.true v₀ j y at'.2.1 u with ⟨t₀, x₀, H₀, a₀, -⟩ | ⟨v₁, t₀, x₀, th₀, H₀, a₀, ts₀, m₀, X, b₀, -, ld, -⟩
  · exact (Led.ne_tied A o .first a₀.2.2.2).elim
  obtain ⟨rfl, rfl, rfl, rfl, -⟩ := Led.unique A b₀.2.2.2.2.2.2 o ld .first
  obtain ⟨rfl, rfl, rfl⟩ := At.same A b₀.1 at'
  cases b₀.2.2.2.2.1.symm.trans e
  exact b₀
theorem admits_ok {j : Party G} {l t} (h : Admits j l t) : t.Ok ∧ Batched t := ⟨h.1, by
  cases t with
  | batch S key K => exact ⟨S, key, K, rfl⟩
  | _ => cases h.2.1⟩
theorem loaded_of {j t x th H a} (at' : w.At j t x th H) (ps : w.Passed j t x th H) (sg : j ∈ t.signers) (e : (w.A t x H).2.phases 0 = some a)
    (rd : ready (w.A t x H).2) : Loaded t j a ∧ Sessions.Rooted a.transcript.past ∧ a.wait = none := by
  obtain ⟨rfl, -, ad, -⟩ := at'
  rcases H with _ | ⟨y, H⟩
  · exact ((Core.Sent.stage ad (sent_nil ad)).2.2.2.1 rd).elim
  obtain ⟨-, -, -, -, -, a', pool, S, key, k, e₁, e₂, e₃, e₄, e₅, e₆, -, e₈⟩ := ready_stage ad (ps y H rfl).2.2.1 rd
  cases e₁.symm.trans e
  exact ⟨⟨e₄, e₅.trans e₆.symm, ad.1, (admits_ok ad).2, sg, pool, e₂⟩, e₈, e₃⟩
theorem Began.loaded {j v₀ t x th H a ts msg} (b : w.Began j v₀ t x th H a ts msg) : Loaded t j a ∧ Sessions.Rooted a.transcript.past ∧ a.wait = none :=
  loaded_of b.1 b.2.1 b.2.2.1 b.2.2.2.2.1 b.2.2.2.2.2.1
/-- Party i tags the first hash v of a phase at the age n. -/
def signed (w : Both D) (i : Party G) (v : Dig) (n : ℕ) (f : Face G) : Both D := { w with
  s := { w.s with made := ((List.finRange G.n).map fun j => (i, j, v, D.wire.said f i 0)).reverse ++ w.s.made }
  B := { w.B with said := ((v, i), {}) :: w.B.said, made := ((List.finRange G.n).map fun j => (i, j, v, D.wire.said f i 0)) ++ w.B.made }
  opened := update w.opened (v, i) n }
section
variable {f : Face G} {v : Dig} {n : ℕ} {j : Party G} {t : Task G} {x : Sown G} {th : Dig} {H : Hist G} {b : Phase G} {ts : List ℕ} {msg : Bytes}
theorem Passed.signed {u} (h : w.Passed j t x u H) : (w.signed i v n f).Passed j t x u H := fun y H' e =>
  let ⟨p₁, p₂, p₃, p₄⟩ := h y H' e
  ⟨p₁, p₂, p₃, fun v' bf => ⟨(p₄ v' bf).1, fun z mz => ⟨((p₄ v' bf).2 z mz).1, fun k mk c => List.mem_append_right _ (((p₄ v' bf).2 z mz).2 k mk c)⟩⟩⟩
theorem Began.signed {v₀} (h : w.Began j v₀ t x th H b ts msg) : (w.signed i v n f).Began j v₀ t x th H b ts msg := ⟨h.1, h.2.1.signed, h.2.2⟩
theorem Inv.signed (h : w.Inv m) (A : Apart w.s.seen) (bg : w.Began i v t x th H b ts msg) (ef : f = faceAt (w.P t b ts msg []).2)
    (did : ∀ S key k, t.afterCommit = .batch S key k → w.Did i ⟨holding G V D.level (w.B.kept.map (·.2)) key, S, msg, .attempts ts⟩)
    (f₁ : ts ≠ []) (f₂ : ts.length ≤ 32) (f₃ : ts.Pairwise (· < ·)) (f₄ : ∀ pool ∈ b.result.join, ∀ τ ∈ ts, pool.image τ ≠ none) (ag : w.Aged i x.rid (n + 1))
    (far : w.Line i x.rid → ∀ q c, (w.S.desk i).procs q = some c → c.live → c.depth ≠ 0 → c.rid = x.rid → ¬ n < c.age)
    (pair : w.Line i x.rid → ∀ v' t' x' th' H' b' ts' m', w.Began i v' t' x' th' H' b' ts' m' → (w.B.said.lookup (v', i)).isSome → x'.rid = x.rid →
      th' = th ∧ ts.Disjoint ts') : (w.signed i v n f).Inv m ∧ ∀ u j y, w.Spoke u j y → (w.signed i v n f).Spoke u j y := by
  obtain ⟨st, sl, rc, tg, ph, rn, pr⟩ := id h
  have told {j v₀} (hj : j ∉ G.corrupt) (b : w.Begun v₀ j) : (w.B.said.lookup (v₀, j)).isSome := by
    obtain ⟨n, u⟩ := Option.isSome_iff_exists.1 b
    obtain ⟨_, _, _, _, _, _, _, _, c, -, all, -⟩ := ph.begun _ _ _ hj u
    exact (all j (mem_sdiff.2 ⟨c.2.2.1, hj⟩)).2
  have nil := (phase_nil (D := D) (o := ora w.g) (ts := ts) (msg := msg) bg.loaded.1).1
  have here : (w.signed i v n f).Spoke v i {} := lookup_at
  have up (u j y) (s : w.Spoke u j y) : (w.signed i v n f).Spoke u j y := by
    by_cases c : (u, j) = (v, i)
    swap; · exact (lookup_ne c).trans s
    cases c
    rcases tg.true v i y bg.1.2.1 s with ⟨t₀, x₀, H₀, a₀, -⟩ | ⟨v₁, t₀, x₀, th₀, H₀, a₀, ts₀, m₀, X, b₀, -, ld, e, -⟩
    · exact (Led.ne_tied A bg.2.2.2.2.2.2 .first a₀.2.2.2).elim
    obtain ⟨rfl, rfl, rfl, rfl, e'⟩ := Led.unique A b₀.2.2.2.2.2.2 bg.2.2.2.2.2.2 ld .first
    obtain ⟨rfl, rfl, rfl⟩ := At.same A b₀.1 bg.1
    cases b₀.2.2.2.2.1.symm.trans bg.2.2.2.2.1
    obtain rfl : X = [] := List.length_eq_zero_iff.1 (commons_length.symm.trans (congrArg List.length e'))
    cases nil.symm.trans e; exact here
  have up' (u j) (s : (w.B.said.lookup (u, j)).isSome) : ((w.signed i v n f).B.said.lookup (u, j)).isSome := by
    obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 s; rw [show _ = _ from up u j y e]; rfl
  have down {u j} (c : (u, j) ≠ (v, i)) (s : ((w.signed i v n f).B.said.lookup (u, j)).isSome) : (w.B.said.lookup (u, j)).isSome := (lookup_ne c ▸ s :)
  have back {j v₀ t x th H a ts msg} (s : (w.B.said.lookup (v₀, j)).isSome) (b : (w.signed i v n f).Began j v₀ t x th H a ts msg) : w.Began j v₀ t x th H a ts msg :=
    h.began_of A s b.1 b.2.2.2.2.1 b.2.2.2.2.2.2
  have same {t' x' th' H' a' ts' m'} (b' : (w.signed i v n f).Began i v t' x' th' H' a' ts' m') : t' = t ∧ x' = x ∧ th' = th ∧ H' = H ∧ a' = b ∧ ts' = ts ∧ m' = msg := by
    obtain ⟨-, rfl, rfl, rfl, -⟩ := Led.unique A b'.2.2.2.2.2.2 bg.2.2.2.2.2.2 .first .first
    obtain ⟨rfl, rfl, rfl⟩ := At.same (w := w) A b'.1 bg.1
    exact ⟨rfl, rfl, rfl, rfl, Option.some.inj (b'.2.2.2.2.1.symm.trans bg.2.2.2.2.1), rfl, rfl⟩
  have new {j k u e} (c : (j, k, u, e) ∈ (List.finRange G.n).map fun j => (i, j, v, D.wire.said f i 0)) : j = i ∧ u = v ∧ e = D.wire.said f i 0 := by
    obtain ⟨_, -, c⟩ := List.mem_map.1 c; cases c; exact ⟨rfl, rfl, rfl⟩
  refine ⟨⟨{ st with }, { sl with }, { rc with view := fun u j f₀ hj e => ?_ }, ⟨fun j k u e hj c => ?_, fun y c => ?_, fun j k u e c => ?_, fun u j y hj s => ?_, fun j k u e c => ?_,
      fun j t x u H a c d k => List.mem_append_right _ (tg.given j t x u H a c d k)⟩,
    { ph with opened := fun j v₀ t' x' th' H' a' ts' m' b' s => ?_, begun := fun v₀ j c hj e => ?_ }, { rn with base := fun rid j q hj e => ?_ }, fun j hj q => ?_⟩, up⟩
  · obtain ⟨t, x, r, H, p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, q₁, q₂, q₃, q₄, q₅⟩ := rc.view u j f₀ hj e
    exact ⟨t, x, r, H, p₁, p₂.signed, p₃, p₄, p₅, p₆, p₇, p₈, p₉, q₁, q₂, q₃, q₄, fun c => ⟨up _ _ _ (q₅ c).1, fun d k => List.mem_append_right _ ((q₅ c).2 d k)⟩⟩
  · rcases List.mem_append.1 c with c | c
    · exact .inl (List.mem_append_left _ (List.mem_reverse.1 c))
    · exact (tg.mine j k u e hj c).imp_left (List.mem_append_right _)
  · exact (List.mem_append.1 c).elim (fun c => List.mem_append_left _ (List.mem_reverse.2 c)) fun c => List.mem_append_right _ (tg.theirs c)
  · rcases List.mem_append.1 c with c | c
    · obtain ⟨rfl, rfl, rfl⟩ := new c; exact ⟨_, here, back_said ..⟩
    · obtain ⟨y, s, e⟩ := tg.said j k u e c; exact ⟨y, up _ _ _ s, e⟩
  · by_cases c : (u, j) = (v, i)
    · cases c; cases here.symm.trans s
      exact .inr ⟨v, t, x, th, H, b, ts, msg, [], bg.signed, by rw [show _ = _ from here]; rfl, .first, nil, fun c => (c rfl).elim⟩
    · exact (tg.true u j y hj ((lookup_ne c).symm.trans s)).imp_right fun ⟨v₀, t, x, th, H, a, ts, msg, X, p₁, p₂, p₃⟩ =>
        ⟨v₀, t, x, th, H, a, ts, msg, X, p₁.signed, up' _ _ p₂, p₃⟩
  · rcases List.mem_append.1 c with c | c
    · obtain ⟨rfl, rfl, rfl⟩ := new c; exact fun _ _ _ a => (Led.ne_tied A bg.2.2.2.2.2.2 .first a.2.2.2).elim
    · exact tg.echo j k u e c
  · by_cases c : (v₀, j) = (v, i)
    · cases c
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := same b'
      refine ⟨did, f₁, f₂, f₃, f₄, fun k => List.mem_append_left _ (List.mem_map.2 ⟨k, List.mem_finRange k, by rw [ef]; rfl⟩), by rw [show (w.signed i v n f).opened (v, i) = n from update_self ..]; exact ag,
        fun l => ⟨fun q c e₁ e₂ e₃ e₄ e₅ => (far l q c e₁ e₂ e₃ e₄ (by simpa only [signed, update_self] using e₅)).elim, fun v' t' x' th' H' a' ts' m' b'' s' e => ?_⟩⟩
      by_cases c : (v', i) = (v, i)
      · cases c; exact ⟨(same b'').2.2.1, .inl rfl⟩
      · exact (pair l v' t' x' th' H' a' ts' m' (back (down c s') b'') (down c s') e).imp_right .inr
    obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈⟩ := ph.opened j v₀ t' x' th' H' a' ts' m' (back (down c s) b') (down c s)
    have o : (w.signed i v n f).opened (v₀, j) = w.opened (v₀, j) := update_of_ne c ..
    refine ⟨p₁, p₂, p₃, p₄, p₅, fun k => List.mem_append_right _ (p₆ k), o ▸ p₇, fun l => ⟨o ▸ (p₈ l).1, fun v' t₂ x₂ th₂ H₂ a₂ ts₂ m₂ b₂ s₂ e => ?_⟩⟩
    by_cases c' : (v', j) = (v, i)
    · cases c'
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := same b₂
      have := pair (e ▸ l) v₀ t' x' th' H' a' ts' m' (back (down c s) b') (down c s) e.symm
      exact ⟨this.1.symm, .inr this.2.symm⟩
    · exact (p₈ l).2 v' t₂ x₂ th₂ H₂ a₂ ts₂ m₂ (back (down c' s₂) b₂) (down c' s₂) e
  · obtain ⟨t, x, th, H, a, ts, msg, root, p₁, p₂, p₃, p₄, p₅⟩ := ph.begun v₀ j c hj e
    exact ⟨t, x, th, H, a, ts, msg, root, p₁.signed, p₂, fun k mk => ⟨(p₃ k mk).1, up' _ _ (p₃ k mk).2⟩, p₄, fun X s =>
      let ⟨u, y, q₁, q₂, q₃, q₄, q₅⟩ := p₅ X s
      ⟨u, y, q₁, up _ _ _ q₂, q₃, q₄, fun e s' => ⟨(q₅ e s').1, (q₅ e s').2.1, fun ne k mk => let ⟨y', r₁, r₂⟩ := (q₅ e s').2.2 ne k mk; ⟨y', up _ _ _ r₁, r₂⟩⟩⟩⟩
  · obtain ⟨t, root, x, u, H, p₁, p₂, p₃, p₄, p₅, p₆⟩ := rn.base rid j q hj e
    refine ⟨t, root, x, u, H, p₁, p₂, p₃, p₄, p₅, fun f => ?_⟩
    obtain ⟨q₁, q₂, q₃, q₄⟩ := p₆ f
    refine ⟨q₁, q₂, q₃, ?_⟩
    split_ifs at q₄ ⊢
    · obtain ⟨r, list, th, s₁, s₂, s₃, s₄⟩ := q₄
      exact ⟨r, list, th, s₁, s₂, fun v₀ t' x' th' H' a ts msg b bg => s₃ v₀ t' x' th' H' a ts msg (back (told hj bg) b) bg, s₄⟩
    · exact ⟨fun v₀ t' x' th' H' a ts msg b bg => q₄.1 v₀ t' x' th' H' a ts msg (back (told hj bg) b) bg, q₄.2⟩
  · refine (pr j hj q).imp_right fun ⟨a, a', p₁, p₂, p₃⟩ => ⟨a, a', p₁, p₂, p₃.1, p₃.2.1, p₃.2.2.1, fun l => (p₃.2.2.2 l).imp_right fun ⟨H, r₁, r₂, r₃, r₄, r₅, r₆⟩ =>
      ⟨H, r₁, r₂.signed, r₃, r₄, r₅, r₆.imp (fun ⟨s₁, s₂, s₃, s₄, s₅⟩ => ⟨s₁, s₂, s₃, fun e => up _ _ _ (s₄ e), s₅⟩)
        fun ⟨q₁, q₂, q₃, b, spent, q₄, q₅, q₆⟩ => ⟨q₁, q₂, q₃, b, spent, q₄, q₅, fun k => ?_⟩⟩⟩
    exact (q₆ k).imp_right fun ⟨c, ts, msg, r₁, r₂, r₃, r₄⟩ => ⟨c, ts, msg, r₁, r₂, up' _ _ r₃,
      r₄.imp_right fun ⟨X, y, s₁, s₂, s₃, s₄, s₅⟩ => ⟨X, y, s₁, s₂, s₃, up _ _ _ s₄, s₅⟩⟩
end
end Both
end MoulinMajority.Adaptive.Sealed.OnBytes.Core
