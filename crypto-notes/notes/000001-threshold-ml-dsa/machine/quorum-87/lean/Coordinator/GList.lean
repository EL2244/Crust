import Coordinator.GPost
import Coordinator.LListA
/-! A failed test in the rounds 19 and 20 has a name. -/
namespace Threshold.Moulin.Out.G
open E2E hiding Head PartySlot
open E2E.RO Fields Spec Hon L Classical
variable {o : Ops} {x : Mixed} {n : Nat} {i j : Place} {t : Text}

theorem gl_enc {G : List Place} {p : Post} {len : Nat × Nat} (hp : p ≠ .sum) (h : (postForm G (p, len) i).Fits t) :
    ∃ tg : Bytes, tg.length = 32 * (G.filter (· ≠ i)).length ∧ t.enc = body t.m.ent ++ tg := by
  unfold postForm at h
  rw [if_neg hp] at h
  obtain ⟨a1, -, a3, -, a5, a6, a7, -, -, a8, a9⟩ := h
  have w : ids.flatMap (fun j => body (t.m.plain j) ++ body (t.m.kept j)) = [] := List.flatMap_eq_nil_iff.2 fun j _ => by
    rw [JPf.nil_of_len (a7 j).1, JPf.nil_of_len (a7 j).2]; rfl
  refine ⟨_, (fc_tags a9).trans (by rw [a8]), ?_⟩
  rw [Text.enc, List.eq_nil_of_length_eq_zero a1, encM, w]
  dsimp only
  rw [JPf.nil_of_len a3, JPf.nil_of_len a5, JPf.nil_of_len a6, show body Vec.nil = [] from rfl]
  simp only [List.flatten_nil, List.nil_append, List.append_nil]
/-- The bytes of a message after the engine. -/
theorem gl_post (g : Ctx o x) (h : n = 19 ∨ n = 20) (r : Read o x n) (a : i ∈ x.c.R.S) : let w := x.c.R.S.length - 1; let e := body (x.text o n i).m.ent
    (sums o x n i).length = 64 ∧ (x.msg o n i).length = 96 * w + 64 + e.length ∧ ∃ tg : Bytes, tg.length = 32 * w ∧
      (x.msg o n i).drop (64 * w) = L.strip o (sums o x n i) (x.rs o n).th i false (zeros 64 ++ (e ++ tg)) := by
  intro w e
  have s : Speaks x.c.R n i := (g.speaks n i).2 (by rw [if_pos (by omega)]; exact a)
  have l := (g.len s).1
  rw [if_pos (by omega)] at l
  have k : skip x n i = 64 * w := by rw [skip, if_neg fun z => by have := ((g.goes n i).1 z).1; omega, l]
  obtain ⟨-, p1, p2⟩ := r.shut (by omega) i s
  have f := r.fit i s
  rw [g.form (by omega), Lot.form, if_neg (by omega)] at f
  have np : (post x.c.R (n - 19)).1 ≠ .sum := by
    unfold post; rw [g.par.2.1]
    rcases h with rfl | rfl <;> exact nofun
  obtain ⟨tg, t1, t2⟩ := gl_enc np f
  rw [fa_ne (g.ok.S_sorted.imp Fin.ne_of_lt) a] at t1
  have u := (r.sum i).1
  rw [if_neg (by omega)] at u
  rw [k, t2] at p1 p2
  refine ⟨u, ?_, tg, t1, by rw [← p2, strip_strip]⟩
  rw [p1, List.length_append, t1]
  show 64 * w + 64 + (e.length + 32 * w) = _
  omega
theorem unloaded (g : Ctx o x) (r : Read o x 19) (e : x.Test o 19) (r' : Read o x 20) (a : i ∈ x.c.R.S) :
    (x.text o 20 i).m.ent ≠ syms x.c.R.f (valV x.c.R.S (fun j => (x.text o 19 j).m.ent) (3840, 65536)) i ↔ Unloaded o x.c (x.ledger o 20) i
    ((x.run o 19).2.2.2 i) (x.got o 20 i).2.1 (x.msg o 20 i) (body (syms x.c.R.f (x.text o 19 i).m.ent i)) := by
  obtain ⟨p1, p2, tg, -, p3⟩ := gl_post g (.inr rfl) r' a
  have l := (post_len g a).2 r'
  have lb : (body (x.text o 20 i).m.ent).length = lenP x.c.lens.1 + 3 * x.c.lens.2 := by rw [length_body, l.1, l.2]
  obtain ⟨s1, s2⟩ := syms_of g r e a
  obtain ⟨f1, f2⟩ := spread_fits g r a
  have t : L.strip o (x.got o 20 i).2.1 ((x.ledger o 20).ths 20) i false
      (cut (x.msg o 20 i) (64 * (x.c.R.S.length - 1)) (64 + (lenP x.c.lens.1 + 3 * x.c.lens.2))) = zeros 64 ++ body (x.text o 20 i).m.ent := by
    rw [cut, p3, strip_take _ _ _ _ (by simp only [List.length_append, lb, zeros, List.length_replicate]; omega), ← List.append_assoc,
      List.take_left' (by simp only [List.length_append, lb, zeros, List.length_replicate])]
    exact strip_strip ..
  unfold Unloaded
  dsimp only
  rw [t]
  have rd : (x.c.spread i).read ((x.run o 19).2.2.2 i) = some (x.got o 19 i) := by
    rw [g.reply (pl := x.c.spread i) (by decide) rfl]; exact read_wire f1 f2
  have sl := syms_len x.c.R.f ((post_len g a).1 r) i
  refine ⟨fun ne => ⟨rfl, a, p1, p2.trans (by rw [lb]), List.take_left' List.length_replicate, x.got o 19 i, _, rd,
    g.bound (by decide) ((g.speaks 19 i).2 (by rw [if_pos (by decide)]; exact a)) 20, sl, rfl, s1, fun q => ne ?_⟩,
    fun ⟨_, _, _, _, _, y, v, u1, _, u2, u3, _, u4⟩ q => u4 ?_⟩
  · rw [s2, zeros, List.drop_left' List.length_replicate] at q
    exact (vec_pre (r := []) (r' := []) l (syms_len _ (len := (3840, 65536)) ⟨SF.ltab .., SF.ltab ..⟩ i) (by rw [q])).1
  · cases rd.symm.trans u1
    rw [(vec_pre (r := []) (r' := []) u2 sl (by rw [u3])).1, s2, zeros, List.drop_left' List.length_replicate, q]
theorem gl_cut {m : Nat} {S : List Place} {f : Place → Bytes} (h : ∀ j ∈ S, (f j).length = m) :
    (S.flatMap f).length = m * S.length ∧ ∀ j ∈ S, cut (S.flatMap f) (m * S.idxOf j) m = f j := by
  have k : ∀ a ∈ S.map f, a.length = m := fun a z => by obtain ⟨j, b, rfl⟩ := List.mem_map.1 z; exact h j b
  rw [List.flatMap_def]
  exact ⟨by rw [fa_flat k, List.length_map], fun j b => by rw [← List.append_nil (List.flatten _)]; exact fa_cut [] (map_idxOf f b) k⟩
theorem gl_off {F : Type} [Lean.Grind.Field F] {pt : Place → F} {m : Nat} {e : Place → Option (List F)}
    (ok : x.c.R.S.length ≤ (x.c.R.S.filter (x.hon ·)).length + x.c.R.f) (hd : MM.Distinct pt x.c.R.S)
    (l : 2 * x.c.R.f < (x.c.R.S.filter (x.hon ·)).length) {v : Nat → Place → F} (fit : ∀ t, t < m → MM.Cons pt x.c.R.f (x.c.R.S.filter (x.hon ·)) (v t))
    (he : ∀ i ∈ x.c.R.S, e i = some (tab m (v · i))) : (∀ i ∈ x.c.R.S.filter (x.hon ·), (offs' x.c pt m e).getD (x.c.R.S.idxOf i) 0 = 0) ∧
    ∀ u, u < m → (MM.Cons pt x.c.R.f x.c.R.S (v u) ∨ 1 ∈ offs' x.c pt m e) ∧
      ∀ i ∈ x.c.R.S, MM.Cons pt x.c.R.f (i :: x.c.R.S.filter (x.hon ·)) (v u) ∨ (offs' x.c pt m e).getD (x.c.R.S.idxOf i) 0 = 1 := by
  obtain ⟨p, q⟩ := axiomOfChoice (r := fun t (u : F → F) => MM.IsPoly (x.c.R.f + 1) u ∧ (t < m → ∀ i ∈ x.c.R.S.filter (x.hon ·), v t i = u (pt i))) fun t =>
    if z : t < m then let ⟨u, a, b⟩ := fit t z; ⟨u, a, fun _ => b⟩ else ⟨_, MM.IsPoly.zero _, fun c => absurd c z⟩
  have few : (x.c.R.S.filter fun j => !decide (x.hon j)).length ≤ x.c.R.f := by
    have := count_meet (fun j => decide (x.hon j)) (fun j => !decide (x.hon j)) x.c.R.S
    rw [(List.filter_eq_nil_iff (p := fun a => decide (x.hon a) && !decide (x.hon a))).2 fun _ _ => by simp, List.length_nil] at this
    omega
  unfold offs'
  rw [decode_good (e := fun i => (e i).getD []) (H := x.c.R.S.filter (x.hon ·)) hd (fun t => (q t).1) _ few (fun j a z => by
      rw [he j a]; exact tab_ext.2 fun t b => (q t).2 b j (List.mem_filter.2 ⟨a, by simpa using z⟩)) (hd.nodup.sublist List.filter_sublist)
    (fun j a => ⟨(List.mem_filter.1 a).1, by simpa using (List.mem_filter.1 a).2⟩) l]
  dsimp only
  rw [if_pos fun j a => by rw [he j a]; rfl]
  have tr : ∀ u, u < m → ∀ j ∈ x.c.R.S, e j = some (tab m (p · (pt j))) → v u j = p u (pt j) := fun u hu j a y => by
    rw [he j a] at y
    exact tab_ext.1 (Option.some.inj y) u hu
  refine ⟨fun j a => ?_, fun u hu => ⟨Classical.or_iff_not_imp_right.2 fun z =>
    ⟨p u, (q u).1, fun j a => Classical.byContradiction fun w => z (List.mem_map.2 ⟨j, a, if_pos fun y => w (tr u hu j a y)⟩)⟩,
    fun j a => Classical.or_iff_not_imp_left.2 fun z => ?_⟩⟩
  · rw [List.getD_eq_getElem?_getD, map_idxOf _ (List.mem_filter.1 a).1]
    exact if_neg (not_not_intro ((he j (List.mem_filter.1 a).1).trans (congrArg some (tab_ext.2 fun t b => (q t).2 b j a))))
  · rw [List.getD_eq_getElem?_getD, map_idxOf _ a]
    exact if_pos fun y => z ⟨p u, (q u).1, List.forall_mem_cons.2 ⟨tr u hu j a y, (q u).2 hu⟩⟩
theorem gl_list (g : Ctx o x) (r : Read o x 19) {u : Nat} (hu : u < 23766) :
    let part := fun y l => x.c.R.S.flatMap fun i => cut (x.msg o 19 i) (64 * (x.c.R.S.length - 1) + y) l
    ∃ t : Place → Bytes, (∀ j ∈ x.c.R.S, ∃ z, t j = cut (encP (x.text o 19 j).m.ent.p ++ (encQ (x.text o 19 j).m.ent.q ++ z)) (9 * u - 6 * (u / 23765)) 9) ∧
      listed19 o x.c (x.ledger o 19) u (x.c.R.S.flatMap fun i => (x.got o 19 i).2.1) (part 0 64) (part (64 + (9 * u - 6 * (u / 23765))) 9) =
        if u < 1920 then offs' x.c ptP 2 fun i => valsRead 2 (t i) else offs' x.c ptQ 3 fun i => readQ 3 (t i) := by
  intro part
  have lb : ∀ j ∈ x.c.R.S, (body (x.text o 19 j).m.ent).length = 213888 := fun j a => by
    have l := (post_len g a).1 r; rw [length_body, l.1, l.2]; rfl
  have lc : ∀ y l, y + l ≤ 213952 → ∀ j ∈ x.c.R.S, (cut (x.msg o 19 j) (64 * (x.c.R.S.length - 1) + y) l).length = l := fun y l h j a => by
    have := (gl_post g (.inl rfl) r a).2.1
    rw [cut, List.length_take, List.length_drop, this, lb j a]; omega
  have c1 := gl_cut (f := fun i => (x.got o 19 i).2.1) fun j a => (gl_post g (.inl rfl) r a).1
  have c2 := gl_cut (lc 0 64 (by omega))
  have c3 := gl_cut (lc (64 + (9 * u - 6 * (u / 23765))) 9 (by omega))
  unfold listed19
  dsimp only
  refine ⟨_, fun j a => ?_, if_neg (not_not_intro ⟨rfl, hu, c1.1, c2.1, c3.1, fun j a => ?_⟩)⟩
  · obtain ⟨-, -, tg, -, p⟩ := gl_post g (.inl rfl) r a
    refine ⟨tg, ?_⟩
    dsimp only [part]
    rw [c1.2 j a, c3.2 j a, cut, ← List.drop_drop, ← cut, p, show 73 + (9 * u - 6 * (u / 23765)) = 64 + (9 * u - 6 * (u / 23765)) + 9 by omega, L.strip]
    refine (ll_cell _ (by simp only [List.length_append, lb j a, zeros, List.length_replicate]; omega)).trans ?_
    rw [zeros, fa_cut_add _ _ List.length_replicate, body, List.append_assoc]
  · obtain ⟨-, -, tg, -, p⟩ := gl_post g (.inl rfl) r a
    dsimp only [part]
    rw [c1.2 j a, c2.2 j a, cut, Nat.add_zero, p, strip_head _ _ _ _ (List.take_left' List.length_replicate), fa_take _ (by omega)]
    rfl
theorem offlist (g : Ctx o x) (r : Read o x 19) : x.Named o 19 := by
  unfold Mixed.Named
  extract_lets R B e sum H part v
  rw [if_neg (by decide), if_pos rfl]
  intro l w f
  have G := grp_S g.ok
  have p : ∀ u, u < 1920 → (∀ i ∈ H, (v u).getD (R.S.idxOf i) 0 = 0) ∧
      ∀ s, s < 2 → (MM.Cons ptP R.f R.S (fun i => (e 19 i).p.getD (2 * u + s) 0) ∨ 1 ∈ v u) ∧
        ∀ i ∈ R.S, MM.Cons ptP R.f (i :: H) (fun i => (e 19 i).p.getD (2 * u + s) 0) ∨ (v u).getD (R.S.idxOf i) 0 = 1 := fun u b => by
    obtain ⟨t, k, q⟩ := gl_list g r (u := u) (by omega)
    rw [show v u = _ from q, if_pos b]
    refine gl_off w G.dp l (fun t a => f.1 (2 * u + t) (by omega) (by omega)) fun j a => ?_
    obtain ⟨z, w⟩ := k j a
    rw [w, show (9 * u - 6 * (u / 23765)) = 9 * u by omega, ll_encP _ _ _ (by rw [((post_len g a).1 r).1]; omega)]; exact valsRead_enc rfl
  have q : ∀ u, u < 21846 → (∀ i ∈ H, (v (1920 + u)).getD (R.S.idxOf i) 0 = 0) ∧
      ∀ s, s < 3 → (MM.Cons ptQ R.f R.S (fun i => (e 19 i).q.getD (3 * u - 2 * (u / 21845) + s) 0) ∨ 1 ∈ v (1920 + u)) ∧
        ∀ i ∈ R.S, MM.Cons ptQ R.f (i :: H) (fun i => (e 19 i).q.getD (3 * u - 2 * (u / 21845) + s) 0) ∨ (v (1920 + u)).getD (R.S.idxOf i) 0 = 1 := fun u b => by
    obtain ⟨t, k, q⟩ := gl_list g r (u := 1920 + u) (by omega)
    rw [show v (1920 + u) = _ from q, if_neg (by omega)]
    refine gl_off w G.dq l (fun t a => f.2 (3 * u - 2 * (u / 21845) + t) (by omega) (by omega)) fun j a => ?_
    obtain ⟨z, w⟩ := k j a
    have n := (post_len g a).1 r
    rw [w, show (9 * (1920 + u) - 6 * ((1920 + u) / 23765)) = 17280 + 3 * (3 * u - 2 * (u / 21845)) by omega, fa_cut_add _ _ (by rw [length_encP, n.1]; rfl), ll_encQ _ 3 _ _ (by rw [n.2]; omega)]
    exact fb_readQ rfl
  have p' := fun m (b : m < 3840) => (p (m / 2) (by omega)).2 (m % 2) (by omega)
  have q' := fun m (b : m < 65536) => (q (m / 3) (by omega)).2 (m % 3 + 2 * (m / 65535)) (by omega)
  have dm : ∀ m, 3 * (m / 3) - 2 * (m / 3 / 21845) + (m % 3 + 2 * (m / 65535)) = m := fun m => by omega
  simp only [Nat.div_add_mod, dm] at p' q'
  refine ⟨Classical.or_iff_not_imp_right.2 fun z => ?_, fun m i a => ⟨fun h => ?_, fun b => ((p' m b).2 i a).imp_left fun z u c d => ?_,
    fun b => ((q' m b).2 i a).imp_left fun z u c d => ?_⟩⟩
  · unfold Mixed.Test
    dsimp only
    rw [if_pos rfl]
    exact ⟨fun m _ b => (p' m b).1.resolve_right fun w => z ⟨_, w⟩, fun m _ b => (q' m b).1.resolve_right fun w => z ⟨_, w⟩⟩
  · have h : i ∈ H := List.mem_filter.2 ⟨a, decide_eq_true h⟩
    by_cases a : m < 1920
    · exact (p m a).1 i h
    by_cases b : m < 23766
    · rw [show m = 1920 + (m - 1920) by omega]; exact (q _ (by omega)).1 i h
    · show (v m).getD _ 0 = 0
      rw [show v m = [] from if_pos fun z => b z.2.1]; rfl
  all_goals rwa [show m = u by omega] at z
end Threshold.Moulin.Out.G
