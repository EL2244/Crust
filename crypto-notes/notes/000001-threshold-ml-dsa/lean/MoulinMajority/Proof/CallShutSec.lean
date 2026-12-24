import MoulinMajority.Proof.CallShutBase
open Common.Hop
noncomputable section
namespace MoulinMajority.ByteBlame.Road.Cells
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.Linking MoulinMajority.Linking.Keep MoulinMajority.Linking.Mch MoulinMajority.Byte
open Moulin.Engine (nth)
variable {G : Setup} {g : Fix'} {s s' s'' : HiddenStore G} {k : Kit G}

theorem later_refl (s : HiddenStore G) : Later g s s := ⟨List.prefix_rfl, List.prefix_rfl, List.Subset.refl _, fun _ _ h => h, fun _ _ _ _ h => h⟩
theorem later_trans (h : Later g s s') (h' : Later g s' s'') : Later g s s'' :=
  ⟨h.names.trans h'.names, h.pairs.trans h'.pairs, List.Subset.trans h.tagged h'.tagged, fun n x u => h'.shows n x (h.shows n x u),
    fun n w y u v => h'.stands n w y u (h.stands n w y u v)⟩
structure Up (g : Fix') (s s' : HiddenStore G) : Prop where (shown : s'.disclosed = s.disclosed) (clean : Clean s') (later : Later g s s')
theorem Up.refl (C : Clean s) : Up g s s := ⟨rfl, C, later_refl s⟩
theorem Up.trans (h : Up g s s') (h' : Up g s' s'') : Up g s s'' := ⟨h'.shown.trans h.shown, h'.clean, later_trans h.later h'.later⟩
theorem later_of (names : s.names <+: s'.names) (pairs : s.pairs <+: s'.pairs) (tagged : s.tagged ⊆ s'.tagged) (shown : s'.disclosed = s.disclosed)
    {extra} (fixed : s'.fixed = s.fixed ++ extra) (new : ∀ p ∈ extra, s.fixed.lookup p.1 = none ∧
      (p.1.1 = 2 → p.1.2.1 ∉ s.disclosed.map (·.1) ∧ p.1.2.2.1 ≠ label "key" ∧ p.1.2.2.1 ≠ label "seed")) : Later g s s' := by
  refine ⟨names, pairs, tagged, fun n x u => ⟨u.1, u.2.imp (get_of_prefix names) fun ⟨c, a, b⟩ => ⟨c, get_of_prefix names a, shown ▸ b⟩⟩, ?_⟩
  rintro n w y u ⟨e, hn, rfl, hc⟩
  refine ⟨e, get_of_prefix names hn, congrArg _ ?_, fun c he => (hc c he).imp_right (·.imp_right (·.imp (shown ▸ ·) fun h => ?_))⟩
  · rcases e with c | b
    · refine own_congr (fixed ▸ lookup_off fun p m e => ?_)
      obtain ⟨n1, n2⟩ := new p m; rw [e] at n1 n2
      rcases hc c rfl with rfl | rfl | h | h
      exacts [(n2 rfl).2.1 rfl, (n2 rfl).2.2 rfl, (n2 rfl).1 h, by rw [n1] at h; cases h]
    · simp only [HiddenStore.gAt, Sum.elim_inr, HiddenStore.ask, shown]; split
      · rename_i x hx
        refine own_congr (fixed ▸ lookup_off fun p m e => ((new p m).2 (by rw [e])).1 ?_)
        rw [e]; exact List.mem_map_of_mem (List.mem_of_find?_eq_some hx)
      · rfl
  · rw [fixed, lookup_left h]; exact h
theorem up_plain (C : Clean s) (fixed : s'.fixed = s.fixed := by rfl) (shown : s'.disclosed = s.disclosed := by rfl)
    (names : s.names <+: s'.names := by exact List.prefix_rfl) (long : ∀ b, .inr b ∈ s'.names → .inr b ∈ s.names ∨ b.length = 64 := by exact fun _ m => .inl m)
    (pairs : s.pairs <+: s'.pairs := by exact List.prefix_rfl) (tagged : s.tagged ⊆ s'.tagged := by exact List.Subset.refl _) : Up g s s' :=
  ⟨shown, ⟨fun b m => (long b m).elim (C.long b) id, shown ▸ C.shown, fixed ▸ C.fixed⟩,
    later_of names pairs tagged shown (extra := []) (fixed.trans (List.append_nil _).symm) nofun⟩
theorem clean_group (C : Clean s) {c : ℕ} {y : List Bytes} {j : ℕ} (hj : j < 8)
    (h : (s.fixed.lookup (2, c, label "dither", encode (y ++ [le 2 j]))).isSome) {i : ℕ} (hi : i < 8) :
    (s.fixed.lookup (2, c, label "dither", encode (y ++ [le 2 i]))).isSome := by
  obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 h
  rcases C.fixed _ (lookup_mem e) with ⟨m, v, -, -, n, -⟩ | ⟨c', y', r, d, -, m, all⟩
  · exact (n (by simp)).elim
  · obtain ⟨j', hj', e'⟩ := mem_points.1 m
    simp only [Prod.mk.injEq, true_and] at e'
    obtain ⟨⟨rfl, e1⟩, -⟩ := e'
    have := all _ (mem_points.2 ⟨i, hi, rfl⟩)
    rw [encode_append, ← (last_inj hj hj' e1).1, ← encode_append] at this
    rw [this]; rfl
theorem clean_draws (C : Clean s) {x : Place} (n : x.2.2.1 ≠ label "dither") {v} (e : s.fixed.lookup x = some v) :
    ∃ m w, v = (.draws m w, 0) ∧ (∀ (u : Stream) (n : Fin (2 ^ 21)), (u.fill m w).draw m n = w n) ∧
      ∀ (z : StreamId) y, z.input = some y → x.1 = 2 → x.2.2 = (label y.1, encode y.2) → m = modulus z.2.1 := by
  rcases C.fixed _ (lookup_mem e) with ⟨m, w, a, b, -, c⟩ | ⟨c', y', r, d, -, m, -⟩
  · exact ⟨m, w, a, b, c⟩
  · obtain ⟨j, -, e'⟩ := mem_points.1 m
    exact (n (congrArg (·.1.2.2.1) e')).elim
theorem clean_keep (C : Clean s) {extra} (fixed : s'.fixed = s.fixed ++ extra) : ∀ x ∈ s.fixed,
    (∃ m v, x.2 = (.draws m v, 0) ∧ (∀ (u : Stream) (n : Fin (2 ^ 21)), (u.fill m v).draw m n = v n) ∧
      x.1.2.2.1 ∉ ["key", "seed", "dither"].map label ∧
      ∀ (z : StreamId) y, z.input = some y → x.1.1 = 2 → x.1.2.2 = (label y.1, encode y.2) → m = modulus z.2.1) ∨
    ∃ c y r d, (∃ u : Fin 8 → Stream, ditherOf r (nth u) = d) ∧ x ∈ (Disclosure.dither y r d).points c ∧
      ∀ x' ∈ (Disclosure.dither y r d).points c, s'.fixed.lookup x'.1 = some x'.2 := fun x m =>
  (C.fixed x m).imp_right fun ⟨c, y, r, d, a, b, all⟩ => ⟨c, y, r, d, a, b, fun x' m' => by
    rw [fixed, lookup_left (by rw [all x' m']; rfl), all x' m']⟩
variable (L : Lawful g) (C : Clean s)
include L C
theorem at_draws' (x : Place) (h : Bool) (lab : x.2.2.1 ∉ ["key", "seed", "dither"].map label)
    (md : ∀ (z : StreamId) y, z.input = some y → x.1 = 2 → x.2.2 = (label y.1, encode y.2) → h = z.2.1) :
    At (onCells g) (fun r => Up g s r.2 ∧ r.2.names = s.names ∧ (x.1 = 2 → (∃ z : StreamId, ∃ y, z.input = some y ∧ x.2.2 = (label y.1, encode y.2)) →
      (x.2.1 ∈ r.2.disclosed.map (·.1) ∨ (r.2.fixed.lookup x).isSome) ∧
        ∀ i : Fin (2 ^ 21), r.1 i = Stream.draw (eval (onCells g) (r.2.own x)) (modulus h) i)) (s.draws x h) := by
  have nd : x.2.2.1 ≠ label "dither" := fun e => lab (by simp [e])
  rcases e : s.fixed.lookup x with _ | v
  · have e' : s.draws x h = if x.1 = 2 ∧ x.2.1 ∈ s.disclosed.map (·.1) then s.drawn h (s.own x)
        else (fun v => (v, { s with fixed := s.fixed ++ [(x, .draws (modulus h) v, 0)] })) <$> sample (HiddenStore.flat h) := by
      unfold HiddenStore.draws; rw [e]
    rw [e']; split_ifs with c
    · exact at_map (at_eval (noDraw_own _) ⟨.refl C, rfl, fun _ _ => ⟨.inl c.2, fun _ => by dsimp only⟩⟩)
    · refine at_map (at_sample fun v hv => ?_)
      have look : (s.fixed ++ [(x, Stated.draws (modulus h) v, 0)]).lookup x = some (.draws (modulus h) v, 0) := by
        rw [lookup_right e]; simp
      refine ⟨⟨rfl, ⟨C.long, C.shown, fun p m => (List.mem_append.1 m).elim (clean_keep C rfl p) fun m => .inl ?_⟩,
        later_of List.prefix_rfl List.prefix_rfl (List.Subset.refl _) rfl rfl fun p m => ?_⟩, rfl, fun _ _ => ⟨.inr (by rw [look]; rfl), fun i => ?_⟩⟩
      · rw [List.mem_singleton.1 m]; exact ⟨_, v, rfl, flat_stream hv, lab, fun z y a b c => by rw [md z y a b c]⟩
      · rw [List.mem_singleton.1 m]
        exact ⟨e, fun two => ⟨fun n => c ⟨two, n⟩, fun n => lab (by simp [show x.2.2.1 = _ from n]), fun n => lab (by simp [show x.2.2.1 = _ from n])⟩⟩
      · simp only [HiddenStore.own, look, eval_map, eval_call]
        exact (flat_stream hv _ i).symm
  · obtain ⟨m, w, rfl, u, md'⟩ := clean_draws C nd e
    have e' : s.draws x h = pure (w, s) := by unfold HiddenStore.draws; rw [e]
    rw [e']
    refine at_pure ⟨.refl C, rfl, fun two ⟨z, y, a, b⟩ => ⟨.inr (by rw [e]; rfl), fun i => ?_⟩⟩
    simp only [HiddenStore.own, e, eval_map, eval_call]
    rw [md z y a two b, ← md' z y a two b]
    exact (u _ i).symm
omit L C in
theorem getD_of {n : ℕ} (h : n < s.names.length) : s.names[n]? = some (s.names.getD n (.inr [])) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl
theorem at_spot (n : ℕ) (x : StreamId) : At (onCells g) (fun r => Up g s r.2 ∧ (n < s.names.length → ∃ v : Stream,
    x.input.elim (v = 0) (fun y => Stands g r.2 n y.1 y.2 v) ∧ ∀ i : Fin (2 ^ 21), r.1 i = v.draw (modulus x.2.1) i)) (s.answer k (.draws n x)) := by
  simp only [HiddenStore.answer]
  rcases hx : x.input with _ | y
  · exact at_pure ⟨.refl C, fun _ => ⟨0, rfl, fun i => (draw_zero ..).symm⟩⟩
  · rcases he : s.names.getD n (.inr []) with c | b
    · refine (at_draws' L C (2, c, label y.1, encode y.2) x.2.1 (spot_label hx) fun z y' a _ e => ?_).mono fun r u => ⟨u.1, fun hn => ?_⟩
      · rw [inputs_apart x z y y' hx a (congrArg (·.1) e) (congrArg (·.2) e)]
      · obtain ⟨u1, u2⟩ := u.2.2 rfl ⟨x, y, hx, rfl⟩
        exact ⟨_, ⟨.inl c, (congrArg (·[n]?) u.2.1).trans (by rw [getD_of hn, he]), rfl, fun c' e => by cases e; exact .inr (.inr u1)⟩, u2⟩
    · exact at_map (at_eval (noDraw_gAt ..) ⟨.refl C, fun hn => ⟨_, ⟨.inr b, by rw [getD_of hn, he], rfl, nofun⟩, fun _ => by dsimp only⟩⟩)
theorem at_dith (n : ℕ) (y : List Bytes) (r : Row) : At (onCells g) (fun o => Up g s o.2 ∧ (n < s.names.length → ∃ u : Fin 8 → Stream,
    o.1 = ditherOf r (nth u) ∧ ∀ j : Fin 8, Stands g o.2 n "dither" (y ++ [le 2 j]) (u j))) (s.answer k (.dither n y r)) := by
  simp only [HiddenStore.answer]
  split_ifs with c
  · obtain ⟨c, he, ns, none0⟩ := c
    rw [he]
    refine at_map (at_sample fun d hd => ?_)
    obtain ⟨v, -, hv⟩ := (PMF.mem_support_map_iff ..).1 hd
    have free (p) (m : p ∈ (Disclosure.dither y r d).points c) : s.fixed.lookup p.1 = none := by
      obtain ⟨j, hj, rfl⟩ := mem_points.1 m
      exact Option.not_isSome_iff_eq_none.1 fun h => by have := clean_group C hj h (i := 0) (by decide); rw [none0] at this; cases this
    have look (p) (m : p ∈ (Disclosure.dither y r d).points c) : (s.fixed ++ (Disclosure.dither y r d).points c).lookup p.1 = some p.2 := by
      rw [lookup_right (free p m)]; exact lookup_nodup (points_nodup ..) m
    refine ⟨⟨rfl, ⟨C.long, C.shown, fun p m => (List.mem_append.1 m).elim (clean_keep C rfl p) fun m => .inr ⟨c, y, r, d, ⟨v, hv⟩, m, look⟩⟩,
      later_of List.prefix_rfl List.prefix_rfl (List.Subset.refl _) rfl rfl fun p m => ⟨free p m, fun _ => ?_⟩⟩,
      fun hn => ⟨onCells g (.dither (c, encode y) r d), (lawful_dith L _ r d ⟨v, hv⟩).symm, fun j => ?_⟩⟩
    · obtain ⟨j, -, rfl⟩ := mem_points.1 m
      exact ⟨ns, (by decide : label "dither" ≠ label "key"), (by decide : label "dither" ≠ label "seed")⟩
    · have := look _ (mem_points.2 ⟨j, j.2, rfl⟩)
      refine ⟨.inl c, by rw [← he]; exact getD_of hn, ?_, fun c' e => by cases e; exact .inr (.inr (.inr (by erw [this]; rfl)))⟩
      simp only [HiddenStore.gAt, Sum.elim_inl, HiddenStore.own, Sum.getLeft?_inl, Option.getD_some, this, eval_map, eval_call]
      exact dif_pos j.2
  · refine at_map (at_eval (noDraw_each fun _ => noDraw_gAt ..) ⟨.refl C, fun hn => ⟨_, rfl, fun j => ⟨_, getD_of hn, ?_, fun c' e => ?_⟩⟩⟩)
    · rw [eval_each]
    · refine .inr (.inr (by_contra fun no => c ⟨c', e, fun m => no (.inl m), ?_⟩))
      exact Option.not_isSome_iff_eq_none.1 fun h => no (.inr (clean_group C (by decide) h j.2))
theorem at_up (x : SecretCall G) (hx : ∀ n l, x ≠ .disclose n l) : At (onCells g) (fun r => Up g s r.2) (s.answer k x) := by
  rcases x with f | y | ⟨y, n⟩ | _ | _ | _ | (h | key) | ⟨h, ct, n, x, y⟩ | ⟨h, ct, y⟩ | ⟨n, y⟩ | ⟨n, y⟩ | ⟨n, y, τ⟩ | ⟨n, key, y⟩ |
    ⟨n, y, h⟩ | ⟨n, x⟩ | ⟨n, y, r⟩ | _ | ⟨n, l⟩ | ⟨n, x | ⟨y, h⟩⟩
  iterate 2 exact at_map (at_any fun _ => .refl C)
  iterate 2 exact at_pure (.refl C)
  · exact at_map (at_any fun _ => .refl C)
  · exact at_pure (up_plain C (names := List.prefix_append ..) (long := fun _ m => .inl (by simpa using m)))
  · show At _ _ (if _ then _ else _)
    split_ifs
    exacts [at_map (at_any fun _ => up_plain C), at_pure (.refl C)]
  · exact at_map (at_any fun _ => up_plain C)
  · simp only [HiddenStore.answer]
    refine at_map ?_
    rcases s.kems.getD n (.inr []) with a | a
    · refine at_pure ?_
      dsimp only
      split_ifs <;> exact up_plain C (pairs := List.prefix_append ..)
    · exact at_bind (at_true _) fun _ _ => at_bind (at_true _) fun _ _ => at_pure (up_plain C (pairs := List.prefix_append ..))
  · exact at_map (at_any fun _ => .refl C)
  · simp only [HiddenStore.answer]
    refine at_map ?_
    rcases s.pairs.getD n (.inr []) with a | a
    · exact at_pure (up_plain C (names := List.prefix_append ..) (long := fun _ m => .inl (by simpa using m)))
    · refine at_map (at_any fun u => up_plain C (names := List.prefix_append ..) (long := fun _ m => (List.mem_append.1 m).imp_right fun m => ?_))
      cases List.mem_singleton.1 m; exact read_length ..
  · exact at_map (at_any fun _ => up_plain C (tagged := List.subset_append_left ..))
  · show At _ _ (if _ then _ else _)
    split_ifs
    exacts [at_pure (.refl C), at_map (at_any fun _ => .refl C)]
  · exact at_map (at_any fun _ => .refl C)
  · show At _ _ (Sum.elim _ _ _)
    rcases s.pairs.getD n (.inr []) with a | a
    · exact (at_draws' L C (1, a, _, _) h pad_label fun _ _ _ e => by cases e).mono fun _ u => u.1
    · exact at_map (at_any fun _ => .refl C)
  · exact (at_spot L C n x).mono fun _ u => u.1
  · exact (at_dith L C n y r).mono fun _ u => u.1
  · exact at_map (at_any fun _ => .refl C)
  · exact (hx n l rfl).elim
  · show At _ _ (Option.elim _ _ _)
    rcases x.input with _ | y
    exacts [at_pure (.refl C), at_map (at_any fun _ => .refl C)]
  · exact at_map (at_any fun _ => .refl C)
end MoulinMajority.ByteBlame.Road.Cells
