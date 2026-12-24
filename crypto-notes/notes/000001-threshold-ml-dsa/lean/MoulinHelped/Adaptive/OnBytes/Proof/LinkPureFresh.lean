-- Counterpart under static corruption: `MoulinHelped.Proof.LinkPureFresh`.
import MoulinHelped.Adaptive.OnBytes.Proof.LinkPureKeys
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Pure
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Byte MoulinHelped.Adaptive.OnBytes.Byte MoulinHelped.Adaptive.OnBytes.Linking.Keep
attribute [local instance] noBad
variable {G : Setup} {k : Kit G} {g : Fix'} {s : Wires G} {σ : Mach G} (ok : k.Ok) (F : Firm k g s σ) (ne : ¬ Excused σ)
variable {l l' : Link G} {i i' j j' : Party G} {r r' : Broadcast G} {c : ℕ}

theorem stat_stat (h : l ∈ origins s) : stat l = l := by obtain ⟨l, -, rfl⟩ := List.mem_map.1 h; rfl
include F in
theorem honest_of (h : Ready g s σ l r) (m : j ∈ others l) (e : pairOf (sh σ) l j = some (.inl c)) (hid : c ∉ (sh σ).shownKems) :
    (j ∉ fl σ ∧ l.party ∉ fl σ) ∧ Belongs s σ c l.party j ∧ (j ∈ targets l → KeyedBy s σ l j (r.nonces j) c) ∧ (j ∉ targets l → j ∉ l.apart) := by
  rcases h.keys.2 j m with ⟨u, -, ⟨x, v, w⟩, -⟩ | ⟨c', v, w, w1, w2, -⟩
  · rw [e] at v; cases v; exact (hid (((w c rfl).shown F).2 (.inr u))).elim
  · rw [e] at v; cases v
    exact ⟨⟨fun u => hid ((w.shown F).2 (.inr u)), fun u => hid ((w.shown F).2 (.inl u))⟩, w, w1, w2⟩
theorem partner_symm (ht : l.task.Ok) (hi : l.party ∈ l.task.parties ∪ l.task.receivers) (m : j ∈ others l) : j ∈ l.task.partners l.party ↔ l.party ∈ l.task.partners j := by
  obtain ⟨a, b⟩ := (mem_others ht).1 m
  unfold Task.partners
  rw [List.mem_erase_of_ne b, List.mem_erase_of_ne b.symm]
  have a' := mem_all.2 a; have hi' := mem_all.2 hi
  split_ifs <;> tauto
include F
theorem belongs_fun (h : Belongs s σ c i j) (h' : Belongs s σ c i' j') : i = i' ∧ j = j' ∨ i = j' ∧ j = i' := by
  obtain ⟨o, m, x, n, e, u⟩ := h; obtain ⟨o', m', x', n', e', u'⟩ := h'
  obtain ⟨v, rfl⟩ := kem_same F ((stat_stat m).symm ▸ m) ((stat_stat m').symm ▸ m') n n' e e'
  have := (stat_eq v).1
  rcases u with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases u' with ⟨rfl, rfl⟩ | ⟨rfl, u'⟩ <;> simp_all
theorem edge_eq {e e'} (h : e ∈ (sh σ).edges) (h' : e' ∈ (sh σ).edges) (u : e.1.1 = e'.1.1) : e = e' :=
  List.inj_on_of_nodup_map F.edges.1 h h' u
include ok ne
theorem same_pair (h : Ready g s σ l r) (h' : Ready g s σ l' r') (m : j ∈ others l) (m' : j' ∈ others l')
    (e : pairOf (sh σ) l j = some (.inl c)) (e' : pairOf (sh σ) l' j' = some (.inl c)) (rid : l.sid = l'.sid)
    (n : (l'.first, j') ≠ (l.first, j)) (hid : c ∉ (sh σ).shownKems) : Placed (fl σ) l j ∧ Placed (fl σ) l' j' ∧ ridOf l'.task r' = ridOf l.task r ∧ l'.party = j ∧ j' = l.party := by
  have M := made_stat F h.origin; have M' := made_stat F h'.origin
  obtain ⟨t, pp, I⟩ := ready_rid F ne h h' rid
  obtain ⟨a1, a2, a3, a4⟩ := honest_of F h m e hid; obtain ⟨b1, b2, b3, b4⟩ := honest_of F h' m' e' hid
  rcases belongs_fun F a2 b2 with ⟨u, rfl⟩ | ⟨rfl, rfl⟩
  · exact absurd (by rw [same_first F h h' I u]) n
  suffices u : l'.party ∉ l.apart ∧ l.party ∉ l'.apart from ⟨⟨u.1, a1⟩, ⟨u.2, b1⟩, I.symm, rfl, rfl⟩
  by_cases q : l'.party ∈ targets l
  swap; · exact ⟨a4 q, b4 fun u => q (target_symm M'.ok t u)⟩
  have q' := target_symm M.ok t.symm q
  obtain ⟨y, ct, a, x1, x2, x3, x4, x5⟩ := a3 q; obtain ⟨y', ct', a', z1, z2, z3, z4, z5⟩ := b3 q'
  have nn := (ridOf_inj F h h' I).2.2
  have na : a ≠ a' := fun u => ((mem_others M.ok).1 m).2 (stat_eq (kem_same F h.origin h'.origin q q' x3 (u ▸ z3)).1).1.symm
  have fin (u : ct = (l'.sent l.party).1) (v : ct' = (l.sent l'.party).1) : l'.party ∉ l.apart ∧ l.party ∉ l'.apart :=
    ⟨fun w => x5.1 w ⟨_, h'.origin, (nn _ ((mem_others M.ok).1 m).1).trans h'.own, rfl, pp.symm, u.symm⟩,
      fun w => z5.1 w ⟨_, h.origin, (nn _ M.seat).symm.trans h.own, rfl, pp, v.symm⟩⟩
  rcases x4 with ⟨rfl, b, x4, -⟩ | x4 <;> rcases z4 with ⟨u, b', z4, -⟩ | z4
  · exact absurd u na
  · obtain ⟨-, -, -, u, v, -⟩ := xy_eq ok F ne M M' q q' x1 z1 x2 (congrArg (·.1.2) (edge_eq F x4 z4 rfl)); exact fin u v
  · obtain ⟨-, -, -, u, v, -⟩ := xy_eq ok F ne M' M q' q z1 x1 z2 (congrArg (·.1.2) (edge_eq F z4 x4 u.symm)); exact fin v u
  · exact absurd (Sum.inl.inj (congrArg (·.2.1) (edge_eq F x4 z4 rfl))) na
theorem unnamed (h : Snap σ l) (m : j ∈ others l) (hj : j ∉ fl σ) (hl : l.party ∉ fl σ) (u : Mate σ l j) : ¬ σ.2.Names l.first j ∧
    ∀ a ∈ (wd σ).runs[l.first]?, ∀ (e : ℕ), ∀ b ∈ (wd σ).runs[e]?, b.party = j → b.transcript.sid = a.transcript.sid → ¬ σ.2.Names e l.party := by
  obtain ⟨y, my, rfl, u2, u3⟩ := u
  obtain ⟨c, e, bl⟩ := keys_of F h m hj
  obtain ⟨y₀, m₀, a1, a2, a3, a4, r₀, a5, R₀⟩ := snap_ready F h
  obtain ⟨b1, -, ⟨r, b2, R⟩, -⟩ := F.firsts.1 y my
  have e1 := a2.1
  have o₀ : y.2.2.party ∈ others y₀.2.2 := a2.2.2.others e1 m
  have t := (ready_rid F ne R₀ R (a3.trans u2.symm)).1
  have M₀ := made_stat F R₀.origin
  obtain ⟨p1, p2, I, -⟩ := same_pair ok F ne R₀ R o₀ (other_symm M₀ t.symm o₀) (c := c) (by unfold pairOf at e ⊢; rwa [a4])
    (by rw [e1, ← u3, e]) (a3.trans u2.symm) (fun w => ((mem_others M₀.ok).1 o₀).2 (congrArg (·.2) w).symm) fun z => ((bl.shown F).1 z).elim hl hj
  refine ⟨fun ⟨y₁, m₁, v1, _, v2⟩ => ?_, fun a ha e b hb s1 s2 ⟨y₂, m₂, v1, _, v2⟩ => ?_⟩
  · obtain rfl := F.firsts.2 y₁ m₁ y₀ m₀ (v1.trans a1.symm); exact p1.1 v2
  · obtain ⟨c1, -, ⟨r₂, -, R₂⟩, a₂, c2, c3⟩ := F.firsts.1 y₂ m₂
    obtain ⟨-, -, -, a₀, d2, d3⟩ := F.firsts.1 y₀ m₀
    obtain ⟨b', f1, f2, -⟩ := (made_stat F R₂.origin).run
    rw [a1, ha] at d2; rw [v1, hb] at c2; rw [c1, v1, hb] at f1; cases c2; cases d2; cases f1
    obtain rfl := first_eq F m₂ my (Option.some.inj (c3.symm.trans (s2.trans d3)) |>.trans (a5.trans (I.symm.trans b2.symm))) (f2.symm.trans s1)
    exact p2.1 (e1 ▸ v2)
theorem freshly (h : Ready g s σ l r) (new : ∀ y ∈ σ.2.firsts, y.1 ≠ l.first) (up : l.party ∉ fl σ)
    (lost : ∀ j ∈ others l, j ∈ fl σ → KeysLost s σ l j) : σ.2.Fresh σ.1.1 (sh σ) l.first (ridOf l.task r) l := by
  have M := made_stat F h.origin
  have len {l r} (h : Ready g s σ l r) : l.sid.length = 64 := let ⟨_, _, c⟩ := h.chain; hashed_length F (chain_base c).2
  have all (y) (m : y ∈ (l.first, ridOf l.task r, l) :: σ.2.firsts) : y.2.2.first = y.1 ∧ ∃ r', y.2.1 = ridOf y.2.2.task r' ∧ Ready g s σ y.2.2 r' :=
    (List.mem_cons.1 m).elim (fun e => e ▸ ⟨rfl, r, rfl, h⟩) fun m => ⟨(F.firsts.1 y m).1, (F.firsts.1 y m).2.2.1⟩
  have run {l r j c'} (h : Ready g s σ l r) (m : j ∈ others l) (e : runOf (sh σ) l j = some (.inl c')) : ∃ c,
      pairOf (sh σ) l j = some (.inl c) ∧ ((c, encode (l.sid :: (l.ends j).map l.task.part)), c') ∈ (sh σ).made ∧ Belongs s σ c l.party j := by
    have p : j ∈ l.task.partners l.party := by by_contra u; simp [runOf, u] at e
    rcases h.keys.2 j m with this | ⟨c, v, bl, -, -, w⟩
    · obtain ⟨b, v⟩ := this.2.2.2 p; rw [e] at v; cases v
    · obtain ⟨_, w1, w2⟩ := w p; rw [e] at w1; cases w1; exact ⟨c, v, w2, bl⟩
  have shut {j c c'} (m : j ∈ others l) (e : runOf (sh σ) l j = some (.inl c')) (bl : Belongs s σ c l.party j) : c ∉ (sh σ).shownKems := fun z => by
    have p : j ∈ l.task.partners l.party := by by_contra u; simp [runOf, u] at e
    obtain ⟨b, v⟩ := (lost j m (((bl.shown F).1 z).resolve_left up)).2.2.2 p
    rw [e] at v; cases v
  have hid {l r j} (h : Ready g s σ l r) (m : j ∈ others l) (p : Placed (fl σ) l j) := (h.keys.2 j m).resolve_left fun u => p.2.1 u.1
  have dark {l : Link G} {j c} (p : Placed (fl σ) l j) (bl : Belongs s σ c l.party j) : c ∉ (sh σ).shownKems := fun z => ((bl.shown F).1 z).elim p.2.2 p.2.1
  refine ⟨⟨len h, fun y my e => let ⟨_, _, c⟩ := h.chain; wave_not_rid ne (F.pads y my).2.1 (F.pads y my).2.2.2.1 (e ▸ (chain_base c).2),
      fun l' m e => let ⟨_, _, c⟩ := h.chain; seal_not_rid ne (F.seals l' m) (e ▸ (chain_base c).2)⟩,
    new, M.seeds.1, fun c mc => ⟨M.seeds.2.1 mc, fun u => ?_, fun y my => ?_, fun w mw e => ?_⟩,
    fun j m => ⟨?_, fun p => ?_, ⟨fun c mc e => ?_, fun c mc e => ?_⟩, fun p => ?_, fun y my j' m' n => ?_⟩⟩
  · obtain ⟨x, mx, e⟩ := (F.fell.out c u).2.1 (M.seeds.2.1 mc)
    rw [M.owner c mc] at e; cases e
    exact up ((F.fell.down _).1 mx)
  · obtain ⟨a, -, ⟨r', -, R⟩, -⟩ := F.firsts.1 y my
    exact (origin_unlike F h.origin R.origin fun e => new y my (a.symm.trans e.symm)).2.1 mc
  · exact (F.fell.wides w mw).2.1 _ h.origin (e ▸ mc)
  · rcases h.keys.2 j m with ⟨-, -, ⟨_, v, -⟩, -⟩ | ⟨_, v, -⟩ <;> exact (List.getElem?_eq_some_iff.1 v).1
  · rcases h.keys.2 j m with ⟨-, -, -, w⟩ | ⟨_, -, -, -, -, w⟩
    · obtain ⟨_, v⟩ := w p; unfold runOf at v; rw [if_pos p] at v; exact (List.getElem?_eq_some_iff.1 v).1
    · obtain ⟨_, v, -⟩ := w p; unfold runOf at v; rw [if_pos p] at v; exact (List.getElem?_eq_some_iff.1 v).1
  · obtain ⟨_, -, v, -⟩ := run h m e; exact (F.names.1 _ v).2.1 mc
  · obtain ⟨_, -, v, bl⟩ := run h m e; exact shut m e bl ((F.fell.out c mc).2.2 _ v rfl)
  · obtain ⟨c, v, bl, -, -, w⟩ := hid h m p; exact ⟨⟨c, v, dark p bl⟩, fun q => (w q).imp fun _ x => x.1⟩
  obtain ⟨f, r', I, R⟩ := all y my
  rw [← f] at n; rw [I]
  split_ifs with q
  · obtain ⟨p, p', e, rfl, rfl⟩ := q
    have e1 := mutual_pair ok F ne h R e.symm m p p'
    obtain ⟨t, rid, -⟩ := ridOf_inj F h R e.symm
    refine ⟨e1, ?_, rid⟩
    have sy := partner_symm M.ok M.seat m
    by_cases u : y.2.2.party ∈ l.task.partners l.party
    · obtain ⟨c, v, -, -, -, w⟩ := hid h m p; obtain ⟨c', v', -, -, -, w'⟩ := hid R m' p'
      obtain ⟨a, w1, w2⟩ := w u; obtain ⟨a', w1', w2'⟩ := w' (t ▸ sy.1 u)
      have nu : l.task.number l.party ≠ l.task.number y.2.2.party := fun u => ((mem_others M.ok).1 m).2
        (number_inj ok.1 M.ok M.seat ((mem_others M.ok).1 m).1 u).symm
      have en : y.2.2.ends l.party = l.ends y.2.2.party := by unfold Link.ends; rw [← t]; split_ifs <;> first | omega | rfl
      rw [v, v'] at e1; cases e1
      rw [w1, w1', show a = a' from ((F.names.1 _ w2).2.2 _ w2').1 (by rw [en, ← t, rid])]
    · unfold runOf; rw [if_neg u, if_neg (fun w => u (sy.2 (t ▸ w)))]
  · refine ⟨fun a e e' => ?_, fun p => ?_, fun u w => u (f.symm.trans (same_first F R h w.1 w.2))⟩
    · obtain ⟨c, v, w, bl⟩ := run h m e; obtain ⟨c', v', w', -⟩ := run R m' e'
      have u := ((F.names.1 _ w).2.2 _ w').2 rfl
      obtain rfl : c = c' := congrArg (·.1) u
      exact q (same_pair ok F ne h R m m' v v' (enc_cons (small_of (len h)) (small_of (len R)) (congrArg (·.2) u)).1 n (shut m e bl))
    · by_contra u; rw [not_or, not_not, not_not] at u
      rcases p with p | p
      · obtain ⟨c, v, bl, -⟩ := hid h m p; exact q (same_pair ok F ne h R m m' v (u.1 ▸ v) u.2 n (dark p bl))
      · obtain ⟨c, v, bl, -⟩ := hid R m' p; exact q (same_pair ok F ne h R m m' (u.1 ▸ v) v u.2 n (dark p bl))
end MoulinHelped.Adaptive.OnBytes.Linking.Pure
