import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreHalf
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
variable {w : Both D} {m : ℕ} {i j : Party G} {t : Task G} {x : Sown G} {v : Dig} {r : Broadcast G} {H : Hist G} {f : Formed G} {N E : Dig → Party G → Prop}
namespace Both
/-- The state after party j has spoken y on v. -/
abbrev after (w : Both D) (v : Dig) (j : Party G) (y : Message G) (made : List (Party G × Party G × Dig × Tagged)) (base : List ((Dig × Party G) × Base G)) (z : GameState G) (u : Shelf G) : Both D :=
  { w with B := { w.B with said := ((v, j), y) :: w.B.said, made := made ++ w.B.made, base := base }, z := z, u := u }
variable {y : Message G} {made : List (Party G × Party G × Dig × Tagged)} {base : List ((Dig × Party G) × Base G)} {z : GameState G} {u : Shelf G}
section
variable (no : w.B.said.lookup (v, j) = none)
include no
theorem Spoke.after {v' k y'} (h : w.Spoke v' k y') : (w.after v j y made base z u).Spoke v' k y' :=
  (lookup_ne fun e => by rw [Spoke, e, no] at h; cases h).trans h
theorem said_after {c} (h : (w.B.said.lookup c).isSome) : ((w.after v j y made base z u).B.said.lookup c).isSome :=
  (congrArg _ (lookup_ne fun e => by rw [e, no] at h; cases h)).trans h
end
theorem Spoke.back {v' k y'} (h : (w.after v j y made base z u).Spoke v' k y') : (v', k) = (v, j) ∧ y' = y ∨ w.Spoke v' k y' := by
  by_cases e : (v', k) = (v, j)
  · cases e; exact .inl ⟨rfl, (Option.some.inj (lookup_at.symm.trans h)).symm⟩
  · exact .inr ((lookup_ne e).symm.trans h)
theorem Passed.after {k t x v' H} (h : w.Passed k t x v' H) : (w.after v j y made base z u).Passed k t x v' H := fun e H' q =>
  let ⟨p₁, p₂, p₃, p₄⟩ := h e H' q
  ⟨p₁, p₂, p₃, fun u b => ⟨(p₄ u b).1, fun s ms => ⟨((p₄ u b).2 s ms).1, fun k mk hk => List.mem_append_right _ (((p₄ u b).2 s ms).2 k mk hk)⟩⟩⟩
variable (sw : ∀ x, (w.u.sown.lookup x).isSome → (u.sown.lookup x).isSome)
include sw
theorem Known.after {t x} (h : w.Known t x) : (w.after v j y made base z u).Known t x := ⟨h.1, fun c => sw x (h.2 c)⟩
theorem Began.after {k v₀ t x th H a ts msg} (h : w.Began k v₀ t x th H a ts msg) : (w.after v j y made base z u).Began k v₀ t x th H a ts msg :=
  ⟨h.1, h.2.1.after, h.2.2.1, h.2.2.2.1.after sw, h.2.2.2.2⟩
omit sw in
theorem Wide.began_back (h : w.Wide m N E) (a : w.At j t x v H) {k v₀ t' x' th H' b ts msg} (g : (w.after v j y made base z u).Began k v₀ t' x' th H' b ts msg)
    (s : ((w.after v j y made base z u).B.said.lookup (v₀, k)).isSome) : (w.B.said.lookup (v₀, k)).isSome ∧ w.Began k v₀ t' x' th H' b ts msg := by
  have A := h.apart
  obtain ⟨y', s⟩ := Option.isSome_iff_exists.1 s
  rcases Spoke.back s with ⟨e, -⟩ | s
  · cases e; exact (Led.ne_tied A g.2.2.2.2.2.2 .first a.2.2.2).elim
  refine ⟨Option.isSome_iff_exists.2 ⟨_, s⟩, ?_⟩
  rcases h.tags.true v₀ k y' g.1.2.1 s with ⟨t₀, x₀, H₀, a₀, -⟩ | ⟨v₁, t₀, x₀, th₀, H₀, a₀, ts₀, m₀, X, b₀, -, ld, -⟩
  · exact (Led.ne_tied A g.2.2.2.2.2.2 .first a₀.2.2.2).elim
  obtain ⟨rfl, rfl, rfl, rfl, -⟩ := Led.unique A b₀.2.2.2.2.2.2 g.2.2.2.2.2.2 ld .first
  obtain ⟨rfl, rfl, rfl⟩ := At.same A b₀.1 g.1
  cases b₀.2.2.2.2.1.symm.trans g.2.2.2.2.1
  exact b₀
omit sw in
theorem Wide.begun_said (h : w.Wide m N E) {v₀ k} (hk : k ∉ G.corrupt) (b : w.Begun v₀ k) : (w.B.said.lookup (v₀, k)).isSome := by
  obtain ⟨n, u⟩ := Option.isSome_iff_exists.1 b
  obtain ⟨t, x, th, H, a, ts, msg, root, bg, -, all, -⟩ := h.phases.begun v₀ k n hk u
  exact (all k (mem_sdiff.2 ⟨bg.2.2.1, bg.1.2.1⟩)).2
theorem ProcOk.after (no : w.B.said.lookup (v, j) = none) {k a a'} (h : w.ProcOk k a a') : (w.after v j y made base z u).ProcOk k a a' := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun l => (h.2.2.2 l).imp_right fun ⟨H, p₁, p₂, p₃, p₄, p₅, p₆⟩ =>
    ⟨H, p₁, p₂.after, p₃.after sw, p₄, p₅, p₆.imp (fun ⟨q₁, q₂, q₃, q₄, q₅⟩ => ⟨q₁, q₂, q₃, fun e => (q₄ e).after no, q₅⟩)
      fun ⟨q₁, q₂, q₃, b, spent, q₄, q₅, q₆⟩ => ⟨q₁, q₂, q₃, b, spent, q₄, q₅, fun k => ?_⟩⟩⟩
  exact (q₆ k).imp_right fun ⟨c, ts, msg, r₁, r₂, r₃, r₄⟩ => ⟨c, ts, msg, r₁, r₂, said_after no r₃,
    r₄.imp_right fun ⟨X, y, s₁, s₂, s₃, s₄, s₅⟩ => ⟨X, y, s₁, s₂, s₃, s₄.after no, s₅⟩⟩
/-- What the game and the runs in the books do when j speaks. -/
def Fed (w : Both D) (j : Party G) (t : Task G) (x : Sown G) (H : Hist G) (base : List ((Dig × Party G) × Base G)) (z : GameState G) : Prop :=
  (w.B.failed.lookup (x.rid, j)).isSome ∧ base = w.B.base ∧ z = w.z ∨
  w.B.failed.lookup (x.rid, j) = none ∧ ∃ p p' root c, w.B.base.lookup (x.rid, j) = some p ∧ w.B.roots.lookup x.rid = some (t, root) ∧
    (∀ k, base.lookup k = if k = (x.rid, j) then some p' else w.B.base.lookup k) ∧ p'.no = p.no ∧ p'.ready = false ∧
    (c = none ∨ c = some p.no) ∧ Moved c p.load w.z z ∧ Plain w.z z ∧ z.1.tables = w.z.1.tables ∧
    (p'.load = p.load ∨ p'.load = some w.z.2.runs.length ∧ w.z.2.runs.length < z.2.runs.length) ∧
    Twin z (firstReply root x.rid) (fun _ => False) p' (w.A t x H).2 ∧
    (j ∈ echoOf (w.A t x H).2 → tagAt z (firstReply root x.rid) (w.A t x H).2 j (w.msg t x H))
omit sw in
theorem Fed.moved (gd : Sessions.Good w.z) (h : w.Fed j t x H base z) : ∃ c c', Moved c c' w.z z ∧ Plain w.z z ∧ z.1.tables = w.z.1.tables ∧
    (∀ n ∈ c, ∃ p, w.B.base.lookup (x.rid, j) = some p ∧ p.no = n) ∧ (∀ n ∈ c', ∃ p, w.B.base.lookup (x.rid, j) = some p ∧ p.load = some n) := by
  rcases h with ⟨-, -, rfl⟩ | ⟨-, p, p', root, c, e, -, -, -, -, hc, mv, pl, tb, -⟩
  · exact ⟨none, none, ⟨gd, rfl, rfl, le_rfl, fun _ _ => rfl, fun _ _ _ => rfl, le_rfl, List.Subset.refl _, List.Subset.refl _, fun _ _ u => u⟩,
      ⟨fun _ => le_rfl, fun _ u => .inl u⟩, rfl, nofun, nofun⟩
  · refine ⟨c, p.load, mv, pl, tb, fun n u => ⟨p, e, ?_⟩, fun n u => ⟨p, e, u⟩⟩
    rcases hc with rfl | rfl
    · cases u
    · exact Option.some.inj u
theorem Wide.after (h : w.Wide m N E) (e : E v j) (fj : w.B.formed.lookup (.view, v, j) = some f) (a : w.At j t x v H)
    (o : w.B.Whole .view v (taggers t (H.length + 1))) (ey : y = w.msg t x H)
    (em : made = if j ∈ echoOf (w.A t x H).2 then (List.finRange G.n).map fun k => (j, k, v, D.wire.said (faceOf (w.A t x H).2 0) j (y.entry k)) else [])
    (su : ∀ y ∈ u.sown, y.2 = seeds w.g y.1 ∧ ∃ t, Tied w.s.seen t y.1 y.1.th []) (fd : w.Fed j t x H base z)
    (gr : Grown w.g w.u u) : (w.after v j y made base z u).Wide m N fun v' k => E v' k ∧ (v', k) ≠ (v, j) := by
  have A := h.apart
  obtain ⟨t₀, x₀, r, H₀, a₀, ps, kn, sn, mj, -, -, -, -, -, -, -, -, -, tip⟩ := h.view v j f a.2.1 fj
  obtain ⟨rfl, rfl, rfl⟩ := At.same A a a₀
  obtain ⟨no, -, tip⟩ := tip o e
  obtain ⟨c, c', mv, pl, tb, hc, hc'⟩ := fd.moved h.static.good
  have new {k l v' e'} (u : (k, l, v', e') ∈ made) : k = j ∧ v' = v ∧ e' = D.wire.said (faceOf (w.A t x ((r, f.2.1) :: H₀)).2 0) j (y.entry l) ∧ j ∈ echoOf (w.A t x ((r, f.2.1) :: H₀)).2 := by
    rw [em] at u; split_ifs at u with q
    · obtain ⟨l', -, u⟩ := List.mem_map.1 u; cases u; exact ⟨rfl, rfl, rfl, q⟩
    · cases u
  have gj : w.B.Gave .view v j := Option.isSome_iff_exists.2 ⟨_, fj⟩
  have other {k : Dig × Party G} (n : k ≠ (x.rid, j)) : base.lookup k = w.B.base.lookup k := by
    rcases fd with ⟨-, rfl, -⟩ | ⟨-, p, p', root, c, -, -, u, -⟩
    exacts [rfl, (u k).trans (if_neg n)]
  have some' (k : Dig × Party G) : (base.lookup k).isSome ↔ (w.B.base.lookup k).isSome := by
    by_cases n : k = (x.rid, j)
    swap; · rw [other n]
    rcases fd with ⟨-, rfl, -⟩ | ⟨-, p, p', root, c, u₁, -, u, -⟩
    · rfl
    · rw [u k, if_pos n, n, u₁]; rfl
  have kept {rid k p r₁ spent mm} (n : (rid, k) ≠ (x.rid, j)) (u : w.B.base.lookup (rid, k) = some p) (mi : Twin w.z r₁ spent p mm) : Twin z r₁ spent p mm := by
    refine mi.moved mv (fun q => ?_) fun l ml q => ?_
    · obtain ⟨p₀, u₀, e₀⟩ := hc _ q.symm
      obtain ⟨t₁, root₁, r₁, r₂⟩ := h.based _ _ _ u
      obtain ⟨t₂, root₂, s₁, s₂⟩ := h.based _ _ _ u₀
      obtain ⟨e₁, e₂⟩ := h.once _ _ _ _ _ _ _ _ _ r₁ s₁ r₂ (e₀ ▸ s₂)
      exact n (by rw [e₁, e₂])
    · obtain ⟨p₀, u₀, e₀⟩ := hc' _ q.symm
      exact n ((h.phases.loads _ _ _ u₀ e₀).2.2 _ _ u ml)
  have lt {k n} (u : w.B.phases.lookup k = some n) : n < w.z.2.runs.length := h.phases.below k n u
  obtain ⟨st, tg, ph, -, sl, gv, vw, fl, ln, fa, hi, sp, bs, dl, rt, oc, bd, ul, sg, mk, pr⟩ := id h
  refine ⟨{ st with keep := by rw [show (w.after v j y made base z u).z.2.stored = _ from mv.stored]; exact st.keep
                    good := mv.good, room := ?_, sown := su, stock := st.stock.grown gr, signed := fun τ mτ S key k ts msg past q ne => ?_ },
    ⟨fun k l v' e' hk q => (tg.mine k l v' e' hk q).imp_left (List.mem_append_right _), fun q mq => ?_, fun k l v' e' q => ?_, fun v' k y' hk s => ?_,
      fun k l v' e' q t' x' H' a' => ?_, tg.given⟩,
    ⟨fun k v₀ t' x' th H' b ts msg g s => ?_, fun v₀ k n hk q => ?_, ph.apart, fun k p n q ld => ?_, fun k n q => (lt q).trans_le mv.grow⟩, A,
    fun pads q => { sl pads q with }, gv, fun v' k f' hk q => ?_, fun rid k f' hk q => ?_, ln, fa, hi, sp, fun rid k p hk q => ?_, fun k => (dl k).trans (some' k).symm,
    fun rid t' root q => ?_, oc, fun rid k p q => ?_, fun rid q => gr.listed ▸ ul rid q, sg, mk, fun k hk p => (pr k hk p).imp_right fun ⟨b, b', q₁, q₂, q₃⟩ => ⟨b, b', q₁, q₂, q₃.after sw no⟩⟩
  · have := st.room; have := mv.len; have := mv.leads; have : spent z.2 ≤ spent w.z.2 := Finset.sup_mono_fun fun F _ => pl.1 F
    dsimp only at *; omega
  · refine (pl.2 τ mτ).elim (fun u => st.signed τ u S key k ts msg past q ne) fun u => (ne ?_).elim
    exact u ⟨S, key, k, by rw [q]⟩ _ (by rw [q]; rfl)
  · obtain ⟨k, l, v', e'⟩ := q
    refine (List.mem_append.1 mq).elim (fun u => ?_) (tg.theirs ·)
    obtain ⟨rfl, rfl, rfl, ec⟩ := new u
    rw [ey]; exact tg.given _ _ _ _ _ a gj ec l
  · refine (List.mem_append.1 q).elim (fun u => ?_) fun u => let ⟨y', s, e⟩ := tg.said k l v' e' u; ⟨y', s.after no, e⟩
    obtain ⟨rfl, rfl, rfl, -⟩ := new u
    exact ⟨y, lookup_at, back_said ..⟩
  · rcases s.back with ⟨q, rfl⟩ | s
    · cases q
      refine .inl ⟨t, x, _, a, .inr o, sn, ey, fun q ec => ?_⟩
      rcases fd with ⟨u, -⟩ | ⟨-, p, p', root, c, -, u, -, -, -, -, -, -, -, -, -, u'⟩
      · rw [show w.B.failed.lookup (x.rid, j) = none from q] at u; cases u
      · exact ⟨root, u, ey ▸ u' ec⟩
    · exact (tg.true v' k y' hk s).imp (fun ⟨t, x, H, p₁, p₂, p₃, p₄, p₅⟩ => ⟨t, x, H, p₁, p₂, p₃, p₄, fun q ec =>
          let ⟨root, u, u'⟩ := p₅ q ec; ⟨root, u, u'.moved mv⟩⟩)
        fun ⟨v₀, t, x, th, H, a, ts, msg, X, p₁, p₂, p₃⟩ => ⟨v₀, t, x, th, H, a, ts, msg, X, p₁.after sw, said_after no p₂, p₃⟩
  · refine (List.mem_append.1 q).elim (fun u => ?_) fun u => tg.echo k l v' e' u t' x' H' a'
    obtain ⟨rfl, rfl, -, u⟩ := new u
    obtain ⟨rfl, rfl, rfl⟩ := At.same A a a'
    exact u
  · obtain ⟨s, g⟩ := h.began_back a g s
    obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈⟩ := ph.opened k v₀ t' x' th H' b ts msg g s
    exact ⟨p₁, p₂, p₃, p₄, p₅, fun l => List.mem_append_right _ (p₆ l), p₇, fun l => ⟨(p₈ l).1, fun v₀' t' x' th' H' a' ts' m' b' s' =>
      (p₈ l).2 v₀' t' x' th' H' a' ts' m' (h.began_back a b' s').2 (h.began_back a b' s').1⟩⟩
  · obtain ⟨t', x', th, H', b, ts, msg, root, p₁, p₂, p₃, ⟨a', ha, p₄⟩, p₅⟩ := ph.begun v₀ k n hk q
    refine ⟨t', x', th, H', b, ts, msg, root, p₁.after sw, p₂, fun l ml => ⟨(p₃ l ml).1, said_after no (p₃ l ml).2⟩, ⟨a', (mv.late n (lt q) fun u => ?_).trans ha, p₄⟩,
      fun X s => ?_⟩
    · obtain ⟨p₀, u₀, e₀⟩ := hc' _ u.symm
      exact (ph.loads _ _ _ u₀ e₀).2.1 _ q
    · obtain ⟨v₁, y₁, q₁, q₂, q₃, q₄, q₅⟩ := p₅ X s
      exact ⟨v₁, y₁, q₁, q₂.after no, q₃, fun s ms ec => mv.tags' (q₄ s ms ec), fun e' s' => ⟨(q₅ e' s').1, (q₅ e' s').2.1, fun ne l ml =>
        let ⟨y', u, u'⟩ := (q₅ e' s').2.2 ne l ml; ⟨y', u.after no, u'⟩⟩⟩
  · have old {k p n} (q : base.lookup k = some p) (ld : p.load = some n) : (∃ p₀, w.B.base.lookup k = some p₀ ∧ p₀.load = some n) ∨
        k = (x.rid, j) ∧ n = w.z.2.runs.length ∧ n < z.2.runs.length := by
      by_cases nk : k = (x.rid, j)
      swap; · exact .inl ⟨p, (other nk).symm.trans q, ld⟩
      rcases fd with ⟨-, rfl, -⟩ | ⟨-, p₀, p', root, c, u₁, -, u, -, -, -, -, -, -, l, -⟩
      · exact .inl ⟨p, q, ld⟩
      rw [u k, if_pos nk] at q; cases q
      rcases l with l | ⟨l, l'⟩
      · exact .inl ⟨p₀, nk ▸ u₁, l.symm.trans ld⟩
      · cases l.symm.trans ld; exact .inr ⟨nk, rfl, l'⟩
    rcases old q ld with ⟨p₀, q₀, l₀⟩ | ⟨nk, rfl, l⟩
    · obtain ⟨r₁, r₂, r₃⟩ := ph.loads _ _ _ q₀ l₀
      refine ⟨r₁.trans_le mv.grow, r₂, fun k' p' q' l' => ?_⟩
      rcases old q' l' with ⟨p₁, q₁, l₁⟩ | ⟨-, u, -⟩
      exacts [r₃ _ _ q₁ l₁, (r₁.ne u).elim]
    · refine ⟨l, fun k' u => (lt u).ne rfl, fun k' p' q' l' => ?_⟩
      rcases old q' l' with ⟨p₁, q₁, l₁⟩ | ⟨u, -⟩
      exacts [((ph.loads _ _ _ q₁ l₁).1.ne rfl).elim, u.trans nk.symm]
  · obtain ⟨t', x', r', H', p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, q₁, q₂, q₃, q₄, q₅, q₆⟩ := vw v' k f' hk q
    refine ⟨t', x', r', H', p₁, p₂.after, p₃.after sw, p₄, p₅, p₆, p₇, p₈, p₉, q₁, q₂, q₃, q₄, fun wh n => ?_, fun wh ⟨ek, nk⟩ => ?_⟩
    · by_cases c : (v', k) = (v, j)
      · cases c
        obtain ⟨rfl, rfl, eH⟩ := At.same A a p₁
        rw [← eH, ← ey]
        exact ⟨lookup_at, fun ec l => List.mem_append_left _ (by rw [em, if_pos ec]; exact List.mem_map.2 ⟨l, List.mem_finRange l, rfl⟩)⟩
      · obtain ⟨u, u'⟩ := q₅ wh fun ek => n ⟨ek, c⟩
        exact ⟨u.after no, fun ec l => List.mem_append_right _ (u' ec l)⟩
    · obtain ⟨u₁, u₂, u₃⟩ := q₆ wh ek
      refine ⟨(lookup_ne nk).trans u₁, u₂, fun nf p bp => ?_⟩
      have nk' : (x'.rid, k) ≠ (x.rid, j) := fun u => by
        obtain ⟨er, rfl⟩ := Prod.mk.inj u
        obtain ⟨p₀, b₀⟩ := Option.isSome_iff_exists.1 ((some' _).1 (by rw [show base.lookup (x'.rid, k) = some p from bp]; rfl))
        have nv : v' ≠ v := fun c => nk (by rw [c])
        obtain ⟨-, -, -, -, s₄⟩ := u₃ nf p₀ b₀
        obtain ⟨-, -, -, -, s₅⟩ := tip (er ▸ nf) p₀ (er ▸ b₀)
        have l₁ := (s₄ v t x _ nv.symm a er.symm (List.cons_ne_nil _ _) mj o).1.length_le
        have l₂ := (s₅ v' t' x' _ nv p₁ er (List.cons_ne_nil _ _) p₅ wh).1.length_le
        simp only [List.length_cons] at l₁ l₂; omega
      have bp' := (other nk').symm.trans bp
      obtain ⟨root, s₁, s₂, s₃, s₄⟩ := u₃ nf p bp'
      exact ⟨root, s₁, s₂, kept nk' bp' s₃, s₄⟩
  · obtain ⟨t', x', v', H', p₁, p₂, p₃, p₄⟩ := fl rid k f' hk q
    exact ⟨t', x', v', H', p₁, p₂, p₃.after sw, p₄⟩
  · have back {v₀ t' x' th' H' b ts msg} (g : (w.after v j y made base z u).Began k v₀ t' x' th' H' b ts msg) (bg : w.Begun v₀ k) :
        w.Began k v₀ t' x' th' H' b ts msg := (h.began_back a g (said_after no (h.begun_said hk bg))).2
    by_cases nk : (rid, k) = (x.rid, j)
    · cases nk
      rcases fd with ⟨u₀, rfl, -⟩ | ⟨nf, p₀, p', root, c, u₁, u₂, u₃, u₄, u₅, -, -, -, -, -, mi, -⟩
      · obtain ⟨t', root, x', v', H', p₁, p₂, p₃, p₄, p₅, -⟩ := bs _ _ _ hk q
        exact ⟨t', root, x', v', H', p₁, p₂, p₃, p₄, p₅, fun nf => by rw [show w.B.failed.lookup (x.rid, j) = none from nf] at u₀; cases u₀⟩
      cases (u₃ _).symm.trans q |>.symm.trans (if_pos rfl) |>.symm
      obtain ⟨t', root', x', v', H', p₁, p₂, p₃, p₄, p₅, p₆⟩ := bs _ _ _ hk u₁
      cases u₂.symm.trans p₁
      obtain ⟨root'', s₁, s₂, -, s₄⟩ := tip nf p₀ u₁
      obtain ⟨-, -, -, p₇⟩ := p₆ nf
      rw [if_neg (by simp [s₂])] at p₇
      refine ⟨t, root, x, v, _, u₂, u₄ ▸ p₂, a, rfl, ?_, fun _ => ⟨.inr o, sn, fun v'' t'' x'' H'' _ a'' e₁ e₂ e₃ e₄ => ?_, ?_⟩⟩
      · refine p₅.trans (congrArg some (congrArg (fun z : Sessions.Out G × Memory G => bodyOf z.1.1) ?_))
        exact batch_nil (a.1.symm ▸ a.2.2.1) (p₃.1.trans a.1.symm) p₄
      · by_cases c : v'' = v
        · subst c
          obtain ⟨rfl, rfl, rfl⟩ := At.same A a a''
          exact ⟨List.suffix_refl _, rfl⟩
        · exact (s₄ v'' t'' x'' H'' c a'' e₁ e₂ e₃ e₄).imp_left fun u => u.trans (List.suffix_cons _ _)
      · rw [if_neg (by simp [u₅])]
        exact ⟨fun v₀ t' x' th' H' b ts msg g bg => p₇.1 v₀ t' x' th' H' b ts msg (back g bg) bg, mi⟩
    have q' := (other nk).symm.trans q
    obtain ⟨t', root, x', v', H', p₁, p₂, p₃, p₄, p₅, p₆⟩ := bs _ _ _ hk q'
    refine ⟨t', root, x', v', H', p₁, p₂, p₃, p₄, p₅, fun nf => ?_⟩
    obtain ⟨q₁, q₂, q₃, q₄⟩ := p₆ nf
    refine ⟨q₁, q₂, fun v'' t'' x'' H'' n a'' e₁ => q₃ v'' t'' x'' H'' (fun ek => n ⟨ek, fun ej => nk ?_⟩) a'' e₁, ?_⟩
    · cases ej
      obtain ⟨-, rfl, -⟩ := At.same A a a''
      rw [e₁]
    · split_ifs at q₄ ⊢
      · obtain ⟨r', list, th, s₁, s₂, s₃, s₄, s₅⟩ := q₄
        exact ⟨r', list, th, s₁, s₂, fun v₀ t' x' th' H' b ts msg g bg => s₃ v₀ t' x' th' H' b ts msg (back g bg) bg, kept nk q' s₄, s₅⟩
      · exact ⟨fun v₀ t' x' th' H' b ts msg g bg => q₄.1 v₀ t' x' th' H' b ts msg (back g bg) bg, kept nk q' q₄.2⟩
  · obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈⟩ := rt rid t' root q
    have tb' : (w.after v j y made base z u).z.1.tables = w.z.1.tables := tb
    refine ⟨p₁, p₂, p₃, fun k n u => (p₄ k n u).trans_eq mv.len.symm, fun k mk sh => ?_, fun T mT a b l => p₆ T (tb' ▸ mT) a b (gr.lists.1 l),
      by obtain ⟨S, e₁, e₂⟩ := p₇; exact ⟨S, gr.listed ▸ e₁, e₂⟩, tb' ▸ p₈⟩
    obtain ⟨n, s₁, s₂⟩ := p₅ k mk (by simpa only [State.share, mv.stored] using sh)
    refine ⟨n, s₁, fun nd => (mv.early n fun u => ?_).trans (s₂ nd)⟩
    obtain ⟨p₀, u₀, e₀⟩ := hc _ u.symm
    obtain ⟨t₂, root₂, r₁, r₂⟩ := bd _ _ _ u₀
    obtain ⟨rfl, rfl⟩ := oc _ _ _ _ _ _ _ _ _ q r₁ s₁ (e₀ ▸ r₂)
    have := (dl _).2 (by rw [u₀]; rfl)
    rw [show w.B.dealt.lookup (x.rid, k) = none from nd] at this; cases this
  · by_cases nk : (rid, k) = (x.rid, j)
    swap; · exact bd rid k p ((other nk).symm.trans q)
    cases nk
    rcases fd with ⟨-, rfl, -⟩ | ⟨-, p₀, p', root, c, u₁, -, u₃, u₄, -⟩
    · exact bd _ _ p q
    cases (u₃ _).symm.trans q |>.symm.trans (if_pos rfl) |>.symm
    exact u₄ ▸ bd _ _ p₀ u₁
end Both
end MoulinMajority.Adaptive.Sealed.OnBytes.Core
