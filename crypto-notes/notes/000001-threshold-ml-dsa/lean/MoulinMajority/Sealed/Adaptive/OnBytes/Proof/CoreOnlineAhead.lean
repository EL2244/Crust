import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreFrame
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreOnlineLoop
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
variable {w : Both D} {m : ℕ} {i j g : Party G} {t t' : Task G} {x x' : Sown G} {v₀ th th' : Dig} {H H' : Hist G} {a a' : Phase G} {ts ts' : List ℕ}
  {msg msg' : Bytes}

theorem kept_of {recs : Shares G} {S key k} (h : Admits j (mine recs j) t) (e : t.afterCommit = .batch S key k) : (j, key) ∈ recs.map fun y => (y.1, y.2.1) := by
  obtain ⟨-, b, mj, sh⟩ := h
  cases t with
  | batch S₀ key₀ k₀ =>
    obtain rfl : key₀ = key := by rcases k₀ with ⟨_, _ | _, _⟩ <;> cases e <;> rfl
    simp only [share, State.share, if_pos mj, Option.isSome_map, List.find?_isSome, mine, List.mem_map, decide_eq_true_eq] at sh
    obtain ⟨_, ⟨y, my, rfl⟩, u⟩ := sh
    refine List.mem_map.2 ⟨y, my, ?_⟩
    split_ifs at u <;> exact Prod.ext u.1 u.2
  | _ => cases b
theorem batched_of (h : t matches .batch ..) : Batched t := by
  cases t with
  | batch => exact ⟨_, _, _, rfl⟩
  | _ => cases h
theorem tagAt.scripted {z : GameState G} {r₁ y} {m m' : Memory G} (h : tagAt z r₁ m j y) (e : scriptOf m' = scriptOf m) (s : (m.phases 0).isSome)
    (s' : (m'.phases 0).isSome) : tagAt z r₁ m' j y := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 s
  obtain ⟨a', ha'⟩ := Option.isSome_iff_exists.1 s'
  simp only [tagAt, scriptOf, ha, ha', Option.some.injEq] at h e ⊢
  rwa [e]
theorem sent_quiet {g : Fix G} {K recs} (ad : Admits x.i (mine recs x.i) t) (s : Sent D g K recs t x H) : ∀ e ∈ H, e.1.request.1 = [] := by
  induction H with
  | nil => nofun
  | cons e H ih => exact fun y m => (List.mem_cons.1 m).elim (· ▸ s.plain') (ih (s.tail ad) y)
theorem script_quiet {rs : List (Broadcast G)} (h : ∀ r ∈ rs, r.request.1 = []) : ∀ r ∈ (script t rs).past, r.request.1 = [] := by
  have base {l : List (Broadcast G)} (s : l ⊆ rs) : ∀ r ∈ l ++ [({} : Broadcast G)], r.request.1 = [] := fun r m =>
    (List.mem_append.1 m).elim (fun m => h r (s m)) fun m => by rw [List.mem_singleton.1 m]
  unfold script; split_ifs
  · exact base (List.Subset.refl _)
  refine fun r m => (List.mem_append.1 m).elim (fun m => h r (List.take_subset _ _ m)) fun m => ?_
  have b := base (List.drop_subset (rs.length - lockAt t) rs)
  generalize rs.drop (rs.length - lockAt t) ++ [({} : Broadcast G)] = l at m b
  simp only [Transcript.afterCommit] at m; split_ifs at m
  · exact b r m
  rcases List.mem_append.1 (List.mem_reverse.1 m) with m | m
  · exact b r (List.mem_reverse.1 (List.take_subset _ _ m))
  rcases List.mem_cons.1 m with rfl | m
  · simp only [Transcript.reply, List.getD]
    cases e : l.reverse[7 - 1]? with
    | none => rfl
    | some y => exact b y (List.mem_reverse.1 (List.mem_of_getElem? e))
  · exact b r (List.mem_reverse.1 (List.drop_subset _ _ m))
namespace Both
theorem At.admit (h : w.At j t x th H) : Admits x.i (mine w.S.recs x.i) t := by rw [h.1]; exact h.2.2.1
/-- A party that opened the phase was ready on the hash before it. -/
theorem Inv.began_at (h : w.Inv m) (A : Apart w.s.seen) (o : (.inl (.opening th ts msg), v₀) ∈ w.s.seen) (hj : j ∉ G.corrupt)
    (s : (w.B.said.lookup (v₀, j)).isSome) : ∃ t x H a, w.Began j v₀ t x th H a ts msg := by
  obtain ⟨y, u⟩ := Option.isSome_iff_exists.1 s
  rcases h.tags.true v₀ j y hj u with ⟨t₀, x₀, H₀, a₀, -⟩ | ⟨v₁, t₀, x₀, th₀, H₀, a₀, ts₀, m₀, X, b₀, -, ld, -⟩
  · exact (Led.ne_tied A o .first a₀.2.2.2).elim
  obtain ⟨rfl, rfl, rfl, rfl, -⟩ := Led.unique A b₀.2.2.2.2.2.2 o ld .first
  exact ⟨_, _, _, _, b₀⟩
theorem Began.same (A : Apart w.s.seen) (b : w.Began i v₀ t x th H a ts msg) (b' : w.Began j v₀ t' x' th' H' a' ts' msg') :
    th' = th ∧ ts' = ts ∧ msg' = msg ∧ t' = t ∧ x'.rid = x.rid ∧ H'.map Prod.fst = H.map Prod.fst ∧ (j = i → x' = x ∧ H' = H ∧ a' = a) := by
  obtain ⟨-, rfl, rfl, rfl, -⟩ := Led.unique A b'.2.2.2.2.2.2 b.2.2.2.2.2.2 .first .first
  obtain ⟨rfl, e₂, -, e₄⟩ := b'.1.2.2.2.across A b.1.2.2.2
  refine ⟨rfl, rfl, rfl, rfl, e₂, e₄, fun e => ?_⟩
  subst e
  obtain ⟨-, rfl, rfl⟩ := At.same A b'.1 b.1
  exact ⟨rfl, rfl, Option.some.inj (b'.2.2.2.2.1.symm.trans b.2.2.2.2.1)⟩
theorem Began.shape (b : w.Began j v₀ t x th H a ts msg) : Loaded t j a ∧ Sessions.Rooted a.transcript.past ∧ a.wait = none ∧
    ∃ e H₀, H = e :: H₀ ∧ w.Sent t x H₀ ∧ H₀.length + 1 = lockAt t + 2 := by
  obtain ⟨at', ps, sg, -, ph, rd, -⟩ := b
  cases H with
  | nil => exact ((Core.Sent.stage at'.admit (sent_nil at'.admit)).2.2.2.1 rd).elim
  | cons e H₀ =>
    have s := (ps e H₀ rfl).2.2.1
    obtain ⟨len, -, -, -, -, b, pool, S, key, k, r₁, r₂, r₃, r₄, r₅, r₆, -, r₈⟩ := ready_stage at'.admit s rd
    cases ph.symm.trans r₁
    obtain ⟨ok, bt, -⟩ := at'.2.2.1
    exact ⟨⟨r₄.trans at'.1, r₅.trans r₆.symm, ok, batched_of bt, sg, pool, r₂⟩, r₈, r₃, e, H₀, rfl, s, len⟩
theorem Began.quiet (b : w.Began j v₀ t x th H a ts msg) : ∀ r ∈ a.transcript.past, r.request.1 = [] := by
  obtain ⟨-, -, -, e, H₀, rfl, s, -⟩ := b.shape
  obtain ⟨-, -, -, c, pool, p, tr, -⟩ := ready_cases b.1.admit b.2.2.2.2.2.1
  cases b.2.2.2.2.1.symm.trans p
  rw [tr]
  refine script_quiet fun r m => ?_
  obtain ⟨y, my, rfl⟩ := List.mem_map.1 (List.drop_subset _ _ m)
  exact (List.mem_cons.1 my).elim (· ▸ (b.2.1 e H₀ rfl).2.1) (sent_quiet b.1.admit s y)
theorem Inv.told (h : w.Inv m) (hj : j ∉ G.corrupt) (b : w.Begun v₀ j) : (w.B.said.lookup (v₀, j)).isSome := by
  obtain ⟨n, u⟩ := Option.isSome_iff_exists.1 b
  obtain ⟨_, _, _, _, _, _, _, _, c, -, all, -⟩ := h.phases.begun _ _ _ hj u
  exact (all j (mem_sdiff.2 ⟨c.2.2.1, hj⟩)).2
variable (h : w.Inv m) (A : Apart w.s.seen)
include h A
theorem Inv.none_begun (b : w.Began i v₀ t x th H a ts msg) (nb : ¬ w.Begun v₀ i) (j) (hj : j ∉ G.corrupt) : ¬ w.Begun v₀ j := fun u => by
  obtain ⟨n, u⟩ := Option.isSome_iff_exists.1 u
  obtain ⟨t', x', th', H', a', ts', m', root, b', -, all, -⟩ := h.phases.begun v₀ j n hj u
  obtain ⟨-, -, -, rfl, -⟩ := b.same A b'
  exact nb (all i (mem_sdiff.2 ⟨b.2.2.1, b.1.2.1⟩)).1
/-- A session with a ready party has not failed. -/
theorem Inv.no_fail (b : w.Began i v₀ t x th H a ts msg) (hg : g ∈ t.signers \ G.corrupt) (ln : w.Line g x.rid) (k) : w.B.failed.lookup (x.rid, k) = none := by
  by_contra c
  obtain ⟨κ, u⟩ := Option.ne_none_iff_exists'.1 c
  obtain ⟨t', nonces, rc, -, -, -, wh, -⟩ := h.records.failed _ k κ u
  obtain ⟨-, -, -, e, H₀, rfl, -, len⟩ := b.shape
  obtain ⟨n, -, rc', -⟩ := b.1.2.2.2.named
  obtain rfl : t' = t := by have := Heard.Apart.eq A rc rc'; cases this; rfl
  obtain ⟨u, list, td, vw⟩ := b.1.2.2.2.tail
  have ne : H₀ ≠ [] := by rintro rfl; revert len; unfold lockAt; split <;> simp
  have := h.early A hg ln ⟨b.1.1, b.1.2.1, b.1.2.2.1, td⟩ ne (((b.2.1 e H₀ rfl).2.2.2 u ⟨_, _, vw⟩).1.resolve_left ne)
    (wh g (mem_sdiff.2 ⟨signers_sub (mem_sdiff.1 hg).1, (mem_sdiff.1 hg).2⟩))
  omega
/-- The attempts that the game's load of j has spent on the hash th. -/
def Gone (w : Both D) (j : Party G) (th : Dig) (τ : ℕ) : Prop := ∃ v₀ ts m, w.Begun v₀ j ∧ (.inl (.opening th ts m), v₀) ∈ w.s.seen ∧ τ ∈ ts
/-- What the books hold of signer j before the phase begins. -/
def Ahead (w : Both D) (t : Task G) (root : Root G) (rid v₀ th : Dig) (r : Broadcast G) (ts : List ℕ) (msg : Bytes) (j : Party G) (p : Base G) (c : ℕ)
    (a : Phase G) (spent : ℕ → Prop) : Prop := w.B.base.lookup (rid, j) = some p ∧ Set' D w.g w.K w.S.recs t root rid r ts w.z j p c a spent ∧
  (∀ τ, spent τ ↔ w.Gone j th τ) ∧ ∃ x h H v list, w.Began j v₀ t x th ((r, h) :: H) a ts msg ∧ x.rid = rid ∧ root j = .inl p.no ∧ w.At j t x v H ∧
    w.B.dealt.lookup (rid, j) = some (w.msg t x []) ∧ w.Open t v H ∧ w.Sent t x H ∧ (.inl (.view v r list), th) ∈ w.s.seen ∧
    w.A t x ((r, 0) :: H) = w.A t x ((r, h) :: H) ∧
    (∀ v' t' x' H', w.At j t' x' v' H' → x'.rid = rid → H' ≠ [] → j ∈ taggers t' (H'.length + 1) →
      w.B.Whole .view v' (taggers t' (H'.length + 1)) → H' <:+ H ∧ x' = x) ∧
    (∀ v₁ t' x' th' H' a ts m, w.Began j v₁ t' x' th' H' a ts m → w.Begun v₁ j → x'.rid = rid → th' = th) ∧
    Stayed w.z.1 (firstReply root rid) p.no (w.A t x ((r, 0) :: H)).2.batch
theorem Inv.ahead (b : w.Began i v₀ t x th H a ts msg) (all : ∀ k ∈ t.signers \ G.corrupt, (w.B.said.lookup (v₀, k)).isSome)
    (hg : g ∈ t.signers \ G.corrupt) (ln : w.Line g x.rid) (nb : ¬ w.Begun v₀ i) {root} (rt : w.B.roots.lookup x.rid = some (t, root))
    (hj : j ∈ t.signers \ G.corrupt) : ∃ p c a spent, w.Ahead t root x.rid v₀ th ((H.map Prod.fst).headD {}) ts msg j p c a spent := by
  have o := b.2.2.2.2.2.2
  have hj' := (mem_sdiff.1 hj).2
  have hg' := (mem_sdiff.1 hg).2
  obtain ⟨t₁, x₁, H₁, a₁, b₁⟩ := h.began_at A o hj' (all j hj)
  have qt := b₁.quiet
  obtain ⟨-, -, -, rfl, e₅, e₆, -⟩ := b.same A b₁
  obtain ⟨ld, rt₁, wt, ⟨r, hd⟩, H₀, rfl, s₀, len⟩ := b₁.shape
  rw [← e₆, ← e₅, List.map_cons, List.headD_cons]
  rw [← e₅] at ln rt
  have nf := h.no_fail A b₁ hg ln
  have ad := b₁.1.admit
  obtain ⟨u, list, td, vw⟩ := b₁.1.2.2.2.tail
  have at₀ : w.At j t₁ x₁ u H₀ := ⟨b₁.1.1, b₁.1.2.1, b₁.1.2.2.1, td⟩
  have ne : H₀ ≠ [] := by rintro rfl; revert len; unfold lockAt; split <;> simp
  obtain ⟨tg, rq, -, ps⟩ := b₁.2.1 _ H₀ rfl
  obtain ⟨op, tests⟩ := ps u ⟨_, _, vw⟩
  have wh := op.resolve_left ne
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 ((h.runs.dealt _).1 (b₁.1.1 ▸ b₁.2.2.2.1.1))
  obtain ⟨t₂, root₂, x₂, v₂, H₂, r₁, r₂, r₃, r₄, r₅, r₆⟩ := h.runs.base _ j p hj' hp
  cases rt.symm.trans r₁
  obtain ⟨q₁, q₂, q₃, q₄⟩ := r₆ (nf j)
  obtain ⟨sf, rfl⟩ := q₃ u t₁ x₁ H₀ at₀ rfl ne tg wh
  obtain ⟨-, stop, flat, -⟩ := ready_stage ad s₀ b₁.2.2.2.2.2.1
  obtain rfl : H₀ = H₂ := by
    obtain ⟨P, rfl⟩ := sf
    induction P using List.reverseRecOn with
    | nil => rfl
    | append_singleton P e _ =>
      refine (stop e ?_).elim
      rw [List.append_assoc] at q₂
      clear * - q₂ ad
      induction P with
      | nil => exact q₂
      | cons _ P ih => exact ih (Core.Sent.tail ad q₂)
  obtain rfl : v₂ = u := h.chain A hg ln at₀ r₃ rfl rfl ne wh (q₁.resolve_left ne)
  obtain ⟨-, -, -, -, fr, -, -, -⟩ := h.phases.opened j v₀ _ _ _ _ _ _ _ b₁ (all j hj)
  have late : ((w.A t₁ x₁ H₀).2.phases 0).isSome := (Core.Sent.stage ad s₀).1.2 (by omega)
  -- the phases that the good signer opened
  obtain ⟨tg', xg, Hg, ag, bg⟩ := h.began_at A o hg' (all g hg)
  obtain ⟨-, -, -, et, eg, -⟩ := b₁.same A bg
  obtain rfl := et.symm
  have pairs := ((h.phases.opened g v₀ _ _ _ _ _ _ _ bg (all g hg)).2.2.2.2.2.2.2 (eg ▸ ln)).2
  have old {v₁ th₁ ts₁ m₁} (bn : w.Begun v₁ j) (o₁ : (.inl (.opening th₁ ts₁ m₁), v₁) ∈ w.s.seen) {x' H'} (td' : Tied w.s.seen t₁ x' th₁ H') (e : x'.rid = x₁.rid) :
      th₁ = th ∧ ts.Disjoint ts₁ := by
    obtain ⟨n, un⟩ := Option.isSome_iff_exists.1 bn
    obtain ⟨t₃, x₃, th₃, H₃, a₃, ts₃, m₃, _, b₃, -, al, -⟩ := h.phases.begun v₁ j n hj' un
    obtain ⟨-, rfl, rfl, rfl, -⟩ := Led.unique A b₃.2.2.2.2.2.2 o₁ .first .first
    obtain ⟨rfl, e₃, -⟩ := b₃.1.2.2.2.across A td'
    obtain ⟨_, x₄, H₄, a₄, b₄⟩ := h.began_at A o₁ hg' (al g hg).2
    obtain ⟨-, -, -, rfl, e₄, -⟩ := b₃.same A b₄
    obtain ⟨y₁, y₂⟩ := pairs v₁ _ _ _ _ _ _ _ b₄ (al g hg).2 (by rw [e₄, e₃, e, eg])
    exact ⟨y₁, y₂.resolve_left fun c => h.none_begun A b nb j hj' (c ▸ bn)⟩
  split_ifs at q₄ with rd
  · obtain ⟨r₀, list₀, th₀, s₁, s₂, s₃, s₄, v₅, ts₅, m₅, s₅, s₆⟩ := q₄
    obtain ⟨n₅, u₅⟩ := Option.isSome_iff_exists.1 s₅
    obtain ⟨t₅, x₅, th₅, H₅, a₅, ts₆, m₆, _, b₅, -⟩ := h.phases.begun v₅ j n₅ hj' u₅
    obtain ⟨-, rfl, rfl, rfl, -⟩ := Led.unique A b₅.2.2.2.2.2.2 s₆ .first .first
    obtain ⟨-, -, -, e₅', H₆, rfl, -⟩ := b₅.shape
    obtain ⟨u₆, l₆, td₆, vw₆⟩ := b₅.1.2.2.2.tail
    cases Before.unique A ⟨_, _, vw₆⟩ ⟨_, _, s₁⟩
    obtain ⟨rfl, e₇, -⟩ := td₆.across A td
    obtain ⟨rfl, -⟩ := old s₅ s₆ b₅.1.2.2.2 e₇
    obtain rfl : r₀ = r := by have := Heard.Apart.eq A s₁ vw; cases this; rfl
    have ph : (w.A t₅ x₁ ((r₀, 0) :: H₀)).2.phases 0 = some a₁ := (congrArg (·.2.phases 0) flat).trans b₁.2.2.2.2.1
    have sty := s₄.2 (by rw [ph]; rfl)
    replace s₄ := s₄.1
    simp only [Mirror, ph] at s₄
    obtain ⟨c, hc, a', r₇, r₈⟩ := s₄
    exact ⟨p, c, a₁, _, hp, ⟨hc, (List.getElem?_eq_some_iff.1 r₇).1, ld, rt₁, wt, qt, fun n mn => ⟨fun ⟨v₁, ts₁, m₁, y₁, y₂, y₃⟩ =>
      (old y₁ y₂ b₁.1.2.2.2 rfl).2 mn y₃, fun pool mp => fr pool mp n mn⟩, .inl ⟨rd, a', r₇, r₈⟩⟩, fun _ => Iff.rfl,
      x₁, hd, H₀, _, list, b₁, rfl, r₂, at₀, r₅, q₁, s₀, vw, flat, q₃, s₃, sty⟩
  · obtain ⟨a₀, ha₀⟩ := Option.isSome_iff_exists.1 late
    have mi := q₄.2.1
    simp only [Mirror, ha₀] at mi
    obtain ⟨c, hc, a', r₇, -⟩ := mi
    refine ⟨p, c, a₁, fun _ => False, hp, ⟨hc, (List.getElem?_eq_some_iff.1 r₇).1, ld, rt₁, wt, qt, fun n mn => ⟨id, fun pool mp => fr pool mp n mn⟩,
      .inr ⟨rd, rfl, x₁, H₀, b₁.1.1, rfl, b₁.1.2.1, b₁.1.2.2.1, q₄.2.1, late, s₀, (congrArg (ready ·.2) flat).trans b₁.2.2.2.2.2.1,
        (congrArg (·.2.phases 0) flat).trans b₁.2.2.2.2.1, fun y my => ?_⟩⟩, fun τ => ⟨False.elim, fun ⟨v₁, ts₁, m₁, y₁, y₂, _⟩ => ?_⟩,
      x₁, hd, H₀, _, list, b₁, rfl, r₂, at₀, r₅, q₁, s₀, vw, flat, q₃, fun v₁ t' x' th' H' a ts m y₁ y₂ y₃ => (q₄.1 v₁ t' x' th' H' a ts m y₁ y₂ y₃).elim,
      (batch_stays (e := (r, 0)) ad s₀ rq late).symm ▸ q₄.2.2 late⟩
    · have fl := ready_flat ad s₀ b₁.2.2.2.2.2.1 y my
      have := tests y my
      simp only [fl, Bool.false_eq_true, if_false] at this ⊢
      refine ⟨this.1, fun k mk hk => ?_⟩
      obtain ⟨yk, sk, ek⟩ := h.tags.said _ _ _ _ (this.2 k mk hk)
      rcases h.tags.true _ k yk hk sk with ⟨t₃, x₃, H₃, a₃, -, s₃, -, tg₃⟩ | ⟨v₁, _, _, _, _, _, _, _, X, b₃, -, ld₃, -⟩
      swap; · exact (Led.ne_tied A b₃.2.2.2.2.2.2 ld₃ td).elim
      obtain ⟨rfl, e₃, -, e₄⟩ := a₃.2.2.2.across A td
      obtain ⟨root₃, rt₃, tg₄⟩ := tg₃ (e₃ ▸ nf k) (h.tags.echo _ _ _ _ (this.2 k mk hk) _ _ _ a₃)
      rw [e₃] at rt₃ tg₄
      cases rt.symm.trans rt₃
      have l₃ : H₃.length = H₀.length := by simpa using congrArg List.length e₄
      exact ⟨yk, tg₄.scripted (script_eq a₃.admit ad e₄.symm (.inl s₃) (.inl s₀)) ((Core.Sent.stage a₃.admit s₃).1.2 (by omega)) late, ek.symm.trans (back_said ..)⟩
    · obtain ⟨n, un⟩ := Option.isSome_iff_exists.1 y₁
      obtain ⟨t₃, x₃, th₃, H₃, a₃, ts₃, m₃, _, b₃, -⟩ := h.phases.begun v₁ j n hj' un
      obtain ⟨-, rfl, -⟩ := Led.unique A b₃.2.2.2.2.2.2 y₂ .first .first
      exact q₄.1 _ _ _ _ _ _ _ _ b₃ y₁ (b₃.1.2.2.2.across A b₁.1.2.2.2).2.1
end Both
end MoulinMajority.Adaptive.Sealed.OnBytes.Core
