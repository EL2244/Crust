import MoulinHelped.Adaptive.OnBytes.Proof.LinkPlaceFallTold
/-! # The points that are stated at a fall -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Place
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Common.Hop (val)
open Common (Game)
open Common.Hop (val_ret val_draw val_ask avg_le_avg fixed_bind fixed_map fixed_pure)
open Common.Hop.Key (avg_bind' avg_comm avg_const avg_mono avg_map)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
open Common.Hop (leaves_bind leaves_map leaves_true)
variable {G : Setup} {W : Watch G} {z : Stand G} {s : HiddenStore G} {P : List (Party G)} {links rounds : List (Link G)} {h : Party G}

def keyN (s : HiddenStore G) (x : ℕ × Disclosure) : List Place := ((s.names.getD x.1 (.inr [])).getLeft?.elim [] x.2.points).map (·.1)
def keyP (s : HiddenStore G) (x : Pad) : List Place := (s.pairs.getD x.1 (.inr [])).getLeft?.toList.map fun c =>
  ((1 : Fin 4), c, label "pad", encode (x.2.1 ++ [le 8 (modulus x.2.2.1)]))
theorem told_eq (F Y) : (told s F links Y).map (·.1) =
    links.flatMap (fun l => (l.fixes F Y).1.flatMap (keyN s)) ++ links.flatMap fun l => ((l.fixes F Y).2.filter (!·.2.2.2.2)).flatMap (keyP s) := by
  simp only [told, HiddenStore.stated, List.map_append, List.map_flatMap, List.flatMap_map, List.flatMap_assoc, List.map_map, List.filter_flatMap]
  rfl
theorem flat_keys {A B C : Type} {R R' : List (A × B)} (e : R.map (·.1) = R'.map (·.1)) {f : A × B → List C}
    (hf : ∀ a b b', f (a, b) = f (a, b')) : R.flatMap f = R'.flatMap f := by
  induction R generalizing R' with
  | nil => rw [List.map_nil, eq_comm, List.map_eq_nil_iff] at e; rw [e]
  | cons x R ih =>
    obtain _ | ⟨x', R'⟩ := R'
    · cases e
    simp only [List.map_cons, List.cons.injEq] at e
    obtain ⟨a, b⟩ := x; obtain ⟨a', b'⟩ := x'
    obtain rfl : a = a' := e.1
    rw [List.flatMap_cons, List.flatMap_cons, ih e.2, hf a b b']
theorem filter_keys {A B : Type} {R R' : List (A × B)} (e : R.map (·.1) = R'.map (·.1)) (p : A → Bool) :
    (R.filter fun x => p x.1).map (·.1) = (R'.filter fun x => p x.1).map (·.1) := by
  have u (R : List (A × B)) : (R.filter fun x => p x.1).map (·.1) = (R.map (·.1)).filter p := by rw [List.filter_map]; rfl
  rw [u, u, e]
theorem lookup_some {A B : Type} [BEq A] [LawfulBEq A] (Y : List (A × B)) (a : A) : (Y.lookup a).isSome ↔ a ∈ Y.map (·.1) :=
  ⟨fun h => let ⟨_, e⟩ := Option.isSome_iff_exists.1 h; List.mem_map_of_mem (mem_of_lookup e), fun m => let ⟨_, _, e⟩ := lookup_mem m; e ▸ rfl⟩
theorem rows_eq (l : Link G) (I F) (Y : List (Party G × Held G)) : (l.rows I F Y).map (·.1) =
    (l.others.filter fun o => o ∉ l.apart ∧ o ∉ F ∧ l.party ∉ F).filter fun o => l.party ∈ Y.map (·.1) ∨ o ∈ Y.map (·.1) := by
  have u {A B : Type} (L : List A) (f : A → Option B) : (L.filterMap fun o => (f o).map (o, ·)).map (·.1) = L.filter fun o => (f o).isSome := by
    induction L with
    | nil => rfl
    | cons o L ih => rw [List.filterMap_cons, List.filter_cons]; cases f o <;> simp [ih]
  unfold Link.rows
  rw [u]
  refine List.filter_congr fun o _ => ?_
  simp only [← lookup_some]
  cases Y.lookup l.party <;> cases Y.lookup o <;> simp
theorem keyN_told (l : Link G) (n i j a b) : ((l.told i j a).map (n, ·)).flatMap (keyN s) = ((l.told i j b).map (n, ·)).flatMap (keyN s) := by
  simp only [Link.told, List.flatMap_map, List.flatMap_assoc, List.flatMap_cons, List.flatMap_nil, keyN]
  cases (s.names.getD n (.inr [])).getLeft? <;> simp only [Option.elim, Disclosure.points, List.map_map, comp_def]
theorem fixes_keys (l : Link G) {F} {Y Y' : List (Party G × Held G)} (e : Y.map (·.1) = Y'.map (·.1)) :
    (l.fixes F Y).1.flatMap (keyN s) = (l.fixes F Y').1.flatMap (keyN s) ∧ ((l.fixes F Y).2.filter (!·.2.2.2.2)).flatMap (keyP s) = ((l.fixes F Y').2.filter (!·.2.2.2.2)).flatMap (keyP s) := by
  unfold Link.fixes
  cases l.rid with
  | none => exact ⟨rfl, rfl⟩
  | some I =>
  have r : (Link.rows { l with task := I.1 } I F Y).map (·.1) = (Link.rows { l with task := I.1 } I F Y').map (·.1) := by rw [rows_eq, rows_eq, e]
  simp only [Option.elim, List.flatMap_append, List.flatMap_assoc]
  refine ⟨congrArg₂ _ (flat_keys (filter_keys r fun o => decide (o ∈ I.1.partners l.party)) fun o x y => ?_) ?_, ?_⟩
  · simp only [List.map_append, List.flatMap_append]
    exact congrArg₂ _ (keyN_told ..) (keyN_told ..)
  have q : (Y.lookup l.party).isSome = (Y'.lookup l.party).isSome := by
    rw [Bool.eq_iff_iff, lookup_some, lookup_some, e]
  cases u : Y.lookup l.party <;> cases u' : Y'.lookup l.party <;> rw [u, u'] at q <;> try cases q
  simp only [List.flatMap_append]
  congr 1
  · split_ifs
    · rfl
    · simp only [List.flatMap_map, keyN]
      refine List.flatMap_congr fun x _ => ?_
      cases (s.names.getD x.1 (.inr [])).getLeft? <;> simp only [Option.elim, Disclosure.points, List.map_map, comp_def]
  · cases l.wide with
    | none => rfl
    | some x =>
      cases l.runBelow with
      | inl _ => rfl
      | inr e' =>
        simp only [Option.bind_some, Sum.getRight?_inr, Option.map_some, Option.toList_some, List.flatMap_cons, List.flatMap_nil, keyN]
        cases (s.names.getD x (.inr [])).getLeft? <;> simp only [Option.elim, Disclosure.points, List.map_map, comp_def]
  · simp only [List.filter_flatMap, List.flatMap_assoc]
    refine flat_keys r fun o x y => ?_
    simp only [Link.padsAt, List.filter_append]
    split_ifs <;> rfl
/-- The points do not depend on the values. -/
theorem told_keys {F} {Y Y' : List (Party G × Held G)} (e : Y.map (·.1) = Y'.map (·.1)) :
    (told s F links Y).map (·.1) = (told s F links Y').map (·.1) := by
  rw [told_eq, told_eq]
  exact congrArg₂ _ (List.flatMap_congr fun l _ => (fixes_keys l e).1) (List.flatMap_congr fun l _ => (fixes_keys l e).2)
theorem key_left {F Y l x p} (m : l ∈ links) (a : p ∈ (l.fixes F Y).1) (b : x ∈ keyN s p) : x ∈ (told s F links Y).map (·.1) := by
  rw [told_eq]; exact List.mem_append_left _ (List.mem_flatMap.2 ⟨l, m, List.mem_flatMap.2 ⟨p, a, b⟩⟩)
theorem key_right {F Y l x p} (m : l ∈ links) (a : p ∈ (l.fixes F Y).2) (fl : p.2.2.2.2 = false) (b : x ∈ keyP s p) : x ∈ (told s F links Y).map (·.1) := by
  rw [told_eq]; exact List.mem_append_right _ (List.mem_flatMap.2 ⟨l, m, List.mem_flatMap.2 ⟨p, List.mem_filter.2 ⟨a, by simp [fl]⟩, b⟩⟩)
theorem keyN_of {n c : ℕ} {D : Disclosure} (e : s.names[n]? = some (.inl c)) : keyN s (n, D) = (D.points c).map (·.1) := by
  simp only [keyN, getD_of e, Sum.getLeft?_inl, Option.elim]
theorem owned_key {F : Finset (Party G)} {Y : List (Party G × Held G)} {y : First G} {l : Link G} (m : l ∈ links) (lt : W.Later y l) {j a b u f x}
    (mj : j ∈ others y.2.2) (pl : Placed F y.2.2 j) (d : Dir y.2.2 j a b) (w : pt s y.2.2 j a b u f = some x)
    (fell : y.2.2.party ∈ Y.map (·.1) ∨ j ∈ Y.map (·.1)) : x ∈ (told s F links Y).map (·.1) := by
  obtain ⟨-, rid, tk, pa, sd, ks, rs, -, ap, -⟩ := lt
  let l₀ : Link G := { l with task := y.2.1.1, rid := some y.2.1 }
  have row : j ∈ (l₀.rows y.2.1 F Y).map (·.1) := by
    rw [rows_eq]
    refine List.mem_filter.2 ⟨List.mem_filter.2 ⟨?_, ?_⟩, ?_⟩
    · simpa only [l₀, Link.others, tk, pa, others] using mj
    · simpa only [l₀, ap, pa, decide_eq_true_eq, Placed] using pl
    · simpa only [l₀, pa, decide_eq_true_eq] using fell
  obtain ⟨⟨j', A, B⟩, mem, q⟩ := List.mem_map.1 row
  obtain rfl : j = j' := Eq.symm q
  rcases pt_cases w with ⟨rfl, c, pc, rfl⟩ | ⟨-, c, v, rc, iv, rfl⟩
  · have pc' : s.pairs[l.keys j]? = some (.inl c) := by rw [ks]; exact pc
    have key (X : Drawn) : ((1 : Fin 4), c, label "pad", encode ([y.2.2.sid, y.2.2.task.part a, y.2.2.task.part b] ++ [le 8 (modulus f)])) ∈
        keyP s (l.keys j, [l.sid, y.2.1.1.part a, y.2.1.1.part b], f, X, false) := by
      simp only [keyP, getD_of pc', Sum.getLeft?_inl, Option.toList_some, List.map_cons, List.map_nil, sd, tk]; exact List.mem_singleton_self _
    have : ∃ X, (l.keys j, [l.sid, y.2.1.1.part a, y.2.1.1.part b], f, X, false) ∈ (l.fixes F Y).2 := by
      simp only [Link.fixes, rid, Option.elim]
      rcases d with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [← pa] <;> cases f
      exacts [⟨fun n => (A .online n).1.val, List.mem_flatMap.2 ⟨_, mem, by simp [Link.padsAt]⟩⟩,
        ⟨fun n => (A .online n).2.val, List.mem_flatMap.2 ⟨_, mem, by simp [Link.padsAt]⟩⟩,
        ⟨fun n => (B .online n).1.val, List.mem_flatMap.2 ⟨_, mem, by simp [Link.padsAt]⟩⟩,
        ⟨fun n => (B .online n).2.val, List.mem_flatMap.2 ⟨_, mem, by simp [Link.padsAt]⟩⟩]
    obtain ⟨X, hX⟩ := this
    exact key_right m hX rfl (key X)
  · unfold runOf at rc
    split_ifs at rc with pr
    have rc' : s.names[l.runs j]? = some (.inl c) := by rw [rs]; exact rc
    have iv' : (l₀.streamId a b u f).input = some v := by simpa only [l₀, Link.streamId, tk] using iv
    have key (X : PairStreams) : ∃ D ∈ l₀.told a b X, ((2 : Fin 4), c, label v.1, encode v.2) ∈ keyN s (l.runs j, D) := by
      obtain ⟨D, mD, q⟩ := List.mem_flatMap.1 ((mem_toldPts (l := l₀) (i := a) (j := b) (a := X) (c := c)).2 ⟨u, f, v, iv', rfl⟩)
      exact ⟨D, mD, keyN_of rc' ▸ List.mem_map_of_mem (f := (·.1)) q⟩
    have row' : (j, A, B) ∈ (l₀.rows y.2.1 F Y).filter (·.1 ∈ y.2.1.1.partners l.party) :=
      List.mem_filter.2 ⟨mem, by simpa only [tk, pa, decide_eq_true_eq] using pr⟩
    have into {D} (q : D ∈ l₀.told l.party j A ++ l₀.told j l.party B) : (l.runs j, D) ∈ (l.fixes F Y).1 := by
      simp only [Link.fixes, rid, Option.elim]
      exact List.mem_append_left _ (List.mem_flatMap.2 ⟨_, row', List.mem_map_of_mem q⟩)
    rcases d with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [← pa] at key
    · obtain ⟨D, mD, q⟩ := key A; exact key_left m (into (List.mem_append_left _ mD)) q
    · obtain ⟨D, mD, q⟩ := key B; exact key_left m (into (List.mem_append_right _ mD)) q
/-- Each point that is owned or pending before the fall, and not after it, is stated. -/
theorem told_covers (i : Inv W z s) {y} (pl : W.Places z s (.fall h P z.fallen links rounds) y) (st : W.Steps z (.fall h P z.fallen links rounds))
    {Y : List (Party G × Held G)} (e : Y.map (·.1) = P) {x} (o : (∃ e, Owns z.fallen s W.firsts x e) ∨ Pend z.fallen W x) :
    x ∈ (told s z.fallen links Y).map (·.1) ∨
      (x.1 = 2 → x.2.1 ∉ s.naming h) ∧ (x.1 = 1 → x.2.1 ∉ s.falling h) ∧
        ((∃ e, Owns (z.fallen ∪ P.toFinset) s W.firsts x e) ∨ Pend (z.fallen ∪ P.toFinset) W x) := by
  obtain ⟨-, -, all, -, off⟩ := pl
  have inP {j} (a : j ∉ z.fallen) (b : j ∈ z.fallen ∪ P.toFinset) : j ∈ Y.map (·.1) := e ▸ List.mem_toFinset.1 ((mem_union.1 b).resolve_left a)
  rcases o with ⟨n, y, hy, j, mj, p, d, eI, w⟩ | ⟨n, l₂, w, up, c, sd, m, j, lt, rfl⟩ | ⟨w, mw, rt, ⟨y, hy, ey, up⟩, j, lt, rfl⟩
  · by_cases p' : Placed (z.fallen ∪ P.toFinset) y.2.2 j
    · obtain ⟨q₁, q₂⟩ := (off y hy).1 j mj p'
      refine .inr ⟨fun two m => ?_, fun one m => ?_, .inl ⟨n, y, hy, j, mj, p', d, eI, w⟩⟩
      · exact q₂ _ m (pt_two w two).2.1
      · rcases pt_cases w with ⟨-, c, pc, rfl⟩ | ⟨-, c, v, -, -, rfl⟩
        exacts [q₁ _ m pc, absurd one (show (2 : Fin 4) ≠ 1 by decide)]
    · obtain ⟨l, m, lt⟩ := all y hy
      refine .inl (owned_key m lt mj p d w ?_)
      by_cases a : y.2.2.party ∈ z.fallen ∪ P.toFinset
      · exact .inl (inP p.2.2 a)
      · exact .inr (inP p.2.1 (by_contra fun b => p' ⟨p.1, b, a⟩))
  · obtain ⟨⟨y, hy, rfl, b1, b2, b3, b4⟩, salt, -⟩ := i.dith _ _ w
    by_cases a : l₂.party ∈ z.fallen ∪ P.toFinset
    swap
    · refine .inr ⟨fun _ q => (((off y hy).2 (b1 ▸ a)) _ q).1 (b4 ▸ List.mem_of_getElem? m), fun one => absurd one (show (2 : Fin 4) ≠ 1 by decide),
        .inr (.inl ⟨_, l₂, w, a, c, sd, m, j, lt, rfl⟩)⟩
    obtain ⟨l, ml, -, rid, tk, pa, si, -, -, se, -, ds, -⟩ := all y hy
    obtain ⟨H, -, hH⟩ := lookup_mem (inP up a)
    have ds' : l.ditherSalt = l₂.ditherSalt := by rw [ds, w]; rfl
    have ne : l.ditherSalt ≠ [] := ds' ▸ salt (List.ne_nil_of_mem (List.mem_of_getElem? m))
    let l₀ : Link G := { l with task := y.2.1.1, rid := some y.2.1 }
    have di : l₀.dither c = l₂.dither c := by simp only [l₀, Link.dither, si, ds', tk, pa, b1, b2, b3]
    refine .inl (key_left (p := (sd, .dither (l₀.dither c) y.2.1.1.roundingRow (H.dither l.first c))) ml ?_ ?_)
    · rw [← b1, ← pa] at hH
      simp only [Link.fixes, rid, Option.elim, hH, if_neg ne]
      exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨(sd, c), List.mem_zipIdx_iff_getElem?.2 (by rw [se, b4]; exact m), rfl⟩))
    · rw [keyN_of (seed_name i hy (b4 ▸ m)).2, di]
      exact List.mem_map.2 ⟨_, List.mem_map.2 ⟨j, List.mem_range.2 lt, rfl⟩, rfl⟩
  · obtain ⟨lk, sd, -⟩ := i.wides w mw
    rw [← ey] at lk
    by_cases a : y.2.2.party ∈ z.fallen ∪ P.toFinset
    swap
    · exact .inr ⟨fun _ q => (((off y hy).2 a) _ q).2 _ lk rfl, fun one => absurd one (show (2 : Fin 4) ≠ 1 by decide),
        .inr (.inr ⟨w, mw, rt, ⟨y, hy, ey, a⟩, j, lt, rfl⟩)⟩
    obtain ⟨l, ml, -, rid, -, pa, -, -, -, -, -, -, wi, rb⟩ := all y hy
    obtain ⟨H, -, hH⟩ := lookup_mem (inP up a)
    obtain ⟨e', he⟩ := Sum.isRight_iff.1 rt
    have rb' : l.runBelow = .inr e' := (rb.1 _ lk).trans he
    rw [lk] at wi
    refine .inl (key_left (p := (w.2.1, .wide (H.wide e'))) ml ?_ ?_)
    · simp only [Link.fixes, rid, Option.elim, pa, hH, wi, rb']
      exact List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _))
    · rw [keyN_of (i.seeded _ sd)]
      exact List.mem_map.2 ⟨_, List.mem_map.2 ⟨j, List.mem_range.2 lt, rfl⟩, rfl⟩
end MoulinHelped.Adaptive.OnBytes.Linking.Place
