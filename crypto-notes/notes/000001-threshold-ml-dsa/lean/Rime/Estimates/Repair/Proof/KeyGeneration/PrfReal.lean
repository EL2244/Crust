import Common.Hops.Proof.Eval
import Rime.Estimates.Repair.Proof.KeyGeneration.PrfSpare
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Prf
open Classical Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Still.Keygen.Kem
variable {G : Setting} {T : Signer G} {α β Z : Type} {V : Z → Type} (C' : PieceSet G) (ld : Party G)
def keyLaw (ι : Type) [Fintype ι] : PMF (ι → Key) := unif (ι → Key)
def keyHost {ι : Type} (F : Prf) (c : ι × Use) (K : ι → Key) : Closed (c.2.Ans × (ι → Key)) := pure (F.use (K c.1) c.2, K)
theorem prfs_true (ι : Type) [Fintype ι] (F : Prf) : prfs ι F true = .on (Z := Empty) (V := Nothing) (fun e => e.elim)
    (((), ·) <$> sample (keyLaw ι)) (keyHost F) fun b _ => pure b := rfl
theorem mix_keys {ι : Type} (ν : (z : Z) → PMF (V z)) [Fintype ι] (idx : Z → Option ι)
    (N : Key → (z : Z) → V z → V z) (inj : ∀ z z' i, idx z = some i → idx z' = some i → z = z')
    (law : ∀ z i, idx z = some i → ((unif Key).bind fun y => (ν z).map (N y z)) = ν z) (p : Prog Z V α) :
    ((keyLaw ι).bind fun x => lazy ν (p.via fun z => (fun v => (idx z).elim v fun i => N (x i) z v) <$> call z) fun _ => none) =
      lazy ν p fun _ => none := mix ν idx N inj law p
def cellOf : HiddenKey G → Cell G
  | .inl a => spareKey {a.1, a.1} | .inr (.inl x) => spareKey {x.1.1.1, x.1.2.1} | .inr (.inr _) => sparePiece
def keyAt (z : Ora T ⊕ Cell G) : Option (HiddenKey G) := if h : ∃ i, .inr (cellOf i) = z then some h.choose else none
def keyPut (y : Key) : (z : Ora T ⊕ Cell G) → Below T z → Below T z
  | .inr (.hid (.key ..) _), _ => y | _, v => v
def keyMix (K : HiddenKey G → Key) (z : Ora T ⊕ Cell G) (v : Below T z) : Below T z := (keyAt z).elim v fun i => keyPut (K i) z v
omit C' ld in
theorem cellOf_inj : Injective (cellOf (G := G)) := by
  have key {P Q : Finset (Party G)} (h : spareKey P = spareKey Q) : P = Q := by cases h; rfl
  have mem {P Q : Finset (Party G)} (h : P = Q) {a : Party G} (m : a ∈ P) : a ∈ Q := h ▸ m
  have ne {P : Finset (Party G)} {a b : Party G} (h : spareKey P = sparePiece) (e : P = {a, b}) : False := by
    cases h; exact Finset.insert_ne_empty _ _ e.symm
  intro i j e
  rcases i with ⟨a, ha⟩ | ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, p, ab⟩ | ⟨⟩ <;> rcases j with ⟨c, hc⟩ | ⟨⟨⟨c, hc⟩, ⟨d, hd⟩⟩, q, cd⟩ | ⟨⟩ <;>
    simp only [cellOf] at e
  · obtain rfl : a = c := by simpa using mem (key e) (a := a) (by simp)
    rfl
  · have h1 := mem (key e).symm (a := c) (by simp); have h2 := mem (key e).symm (a := d) (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton, or_self] at h1 h2
    subst h1; subst h2; exact absurd cd (lt_irrefl _)
  · exact (ne e rfl).elim
  · have h1 := mem (key e) (a := a) (by simp); have h2 := mem (key e) (a := b) (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton, or_self] at h1 h2
    subst h1; subst h2; exact absurd ab (lt_irrefl _)
  · have h1 := mem (key e) (a := a) (by simp); have h2 := mem (key e) (a := b) (by simp)
    have h3 := mem (key e).symm (a := c) (by simp); have h4 := mem (key e).symm (a := d) (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at h1 h2 h3 h4
    have l1 : a.val < b.val := ab; have l2 : c.val < d.val := cd
    obtain rfl : a = c := Fin.ext (by omega)
    obtain rfl : b = d := Fin.ext (by omega)
    rfl
  · exact (ne e rfl).elim
  · exact (ne e.symm rfl).elim
  · exact (ne e.symm rfl).elim
  · rfl
theorem keyAt_cellOf (i : HiddenKey G) : keyAt (T := T) (.inr (cellOf i)) = some i := by
  have h : ∃ j, (.inr (cellOf j) : Ora T ⊕ Cell G) = .inr (cellOf i) := ⟨i, rfl⟩
  unfold keyAt; rw [dif_pos h]; exact congrArg some (cellOf_inj (Sum.inr.inj h.choose_spec))
theorem keyAt_none {z : Ora T ⊕ Cell G} (h : ∀ i, (.inr (cellOf i) : Ora T ⊕ Cell G) ≠ z) : keyAt z = none := by
  unfold keyAt; rw [dif_neg fun ⟨i, e⟩ => h i e]
theorem keys_mix [Fintype (HiddenKey G)] (p : Low T Bool) :
    ((keyLaw (HiddenKey G)).bind fun K => lazy (lawBelow T) (p.via fun z => keyMix K z <$> call z) fun _ => none) =
      lazy (lawBelow T) p fun _ => none := by
  have f {z : Ora T ⊕ Cell G} {i} (h : keyAt z = some i) : z = .inr (cellOf i) := by
    unfold keyAt at h; split_ifs at h with c
    cases h; exact c.choose_spec.symm
  refine mix_keys _ keyAt keyPut (fun z z' i h h' => (f h).trans (f h').symm) (fun z i h => ?_) p
  obtain rfl := f h
  have c : ((unif Key).bind fun y => (unif Key).map fun _ => y) = unif Key :=
    (congrArg _ (funext fun y => PMF.map_const _ y)).trans (PMF.bind_pure _)
  rcases i with _ | _ | _ <;> exact c
def keyed (K : HiddenKey G → Key) : (y : HiddenKey G × Use ⊕ Ora T ⊕ Cell G) → Low T (Two (fun c : HiddenKey G × Use => c.2.Ans) (Below T) y)
  | .inl c => pure (G.W.prf.use (K c.1) c.2) | .inr z => call z
theorem serve_keyed (K : HiddenKey G → Key) (p : PrfLow T α) :
    p.serve (beneath (Below T) (keyHost G.W.prf)) K = (·, K) <$> p.via (keyed K) := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask y k ih =>
    rcases y with c | z
    · exact ih _
    · exact congrArg (Prog.ask z) (funext ih)
def withKeys (g : Whole T) (K : HiddenKey G → Key) : Whole T
  | .inl z => g (.inl z)
  | .inr c => keyMix K (.inr c) (g (.inr c))
def underF (g : Whole T) (K : HiddenKey G → Key) : Whole T
  | .inr (.own a u) => if h : Honest a then G.W.prf.use (K (.inl ⟨a, h⟩)) u else g (.inr (.own a u))
  | .inr (.both a j u) => if h : Honest a ∧ Honest j ∧ G.pairs ∧ a < j then
      G.W.prf.use (K (.inr (.inl ⟨(⟨a, h.1⟩, ⟨j, h.2.1⟩), h.2.2⟩))) u else g (.inr (.both a j u))
  | z => g z
theorem fixed_random (g : Whole T) (K : HiddenKey G → Key) (p : Low T α) :
    fixed g ((p.via toRandom).via (keyed K)) = fixed (underF g K) p := by
  rw [Kem.via_via]
  refine fixed_via g _ (fun z => ?_) p
  rcases z with z | z
  · rfl
  · cases z
    case own => simp only [toRandom, underF]; split_ifs <;> rfl
    case both => simp only [toRandom, underF]; split_ifs <;> rfl
    all_goals rfl
variable (g : Whole T) (K : HiddenKey G → Key)
theorem withKeys_off {c : Cell G} (h : ∀ i, cellOf i ≠ c) : withKeys g K (.inr c) = g (.inr c) := by
  simp only [withKeys, keyMix, keyAt_none (fun i q => h i (Sum.inr.inj q))]; rfl
theorem keyMix_cellOf (i : HiddenKey G) (v : Below T (Sum.inr (cellOf i))) :
    keyMix (T := T) K (Sum.inr (cellOf i)) v = keyPut (T := T) (K i) (Sum.inr (cellOf i)) v := by
  simp only [keyMix, keyAt_cellOf]; rfl
theorem withKeys_seat {a : Party G} (ha : Honest a) : withKeys g K (.inr (spareKey {a, a})) = K (.inl ⟨a, ha⟩) :=
  (keyMix_cellOf K (.inl ⟨a, ha⟩) _).trans rfl
theorem withKeys_pair {a j : Party G} (ha : Honest a) (hj : Honest j) (p : G.pairs) (l : a < j) :
    withKeys g K (.inr (spareKey {a, j})) = K (.inr (.inl ⟨(⟨a, ha⟩, ⟨j, hj⟩), p, l⟩)) :=
  (keyMix_cellOf K (.inr (.inl ⟨(⟨a, ha⟩, ⟨j, hj⟩), p, l⟩)) _).trans rfl
theorem withKeys_piece : withKeys g K (.inr sparePiece) = K (.inr (.inr ())) := (keyMix_cellOf K (.inr (.inr ())) _).trans rfl
omit g K in
theorem via_table_eval {α : Type} {g : Whole T} {p : Low T α} (h : NoDraw p) : p.via (byTable g) = pure (Hop.eval g p) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact h.elim
  | ask z k ih => exact ih (g z) (h (g z))
def spareBy (s : Box' T) : Route T Nothing := fun z => (spare C' ld s z).via (byTable (withKeys g K))
theorem near_keys (s : Box' T) (v : Valid s) : Near' C' (spareBy C' ld g K s) (byTable (underF g K)) 9 10 s := by
  have off {c : Cell G} (e : spare C' ld s (.inr c) = cell c) (h : ∀ i, cellOf i ≠ c) (u : underF g K (.inr c) = g (.inr c)) :
      spareBy C' ld g K s (.inr c) = byTable (underF g K) (.inr c) := by
    simp only [spareBy, e, via_cell1, byTable, withKeys_off g K h, u]
  refine ⟨fun z => ?_, fun c h => ?_, fun st x h => ?_, by decide, fun _ _ _ => by omega⟩
  · have e : spare C' ld s (.inl z) = base z := rfl
    simp only [spareBy, e, via_base1, byTable] <;> rfl
  · have e : spare C' ld s (.inr c) = cell c := by
      cases c with
      | hid st x =>
        cases st with
        | key => exact (h (.inl trivial)).elim
        | piece sid C =>
          have : C ≠ C' := fun q => h (.inl q)
          simp only [spare, this, false_and, ↓reduceIte] <;> rfl
        | dealt => rfl
      | _ => rfl
    refine off e (fun i q => h (q ▸ ?_)) ?_
    · rcases i with _ | _ | _ <;> exact .inr rfl
    · cases c <;> first | rfl | exact (h trivial).elim
  · obtain ⟨y, hy, hr⟩ := h
    obtain ⟨m, rfl⟩ : ∃ m, y = .inr m := by cases y <;> simp_all
    have hm := marks_shown hy
    have bad {ms : Party G → ℕ} (hms : ms ∈ s.star) {a : Party G} (ha : Honest a) (e : ms a = m) : False := v.1 ms hms a ha (e ▸ hm)
    refine off ?_ (fun i e => ?_) rfl
    · cases st with
      | key sid P =>
        simp only [spare]
        by_cases h1 : KeyCanon C' s sid P (marks s (Stem.key sid P) x)
        · obtain ⟨-, -, -, -, -, w⟩ := h1; obtain ⟨ms, hms, a, ha, e⟩ := w m hy; exact (bad hms ha e).elim
        · exact if_neg h1
      | piece sid C =>
        simp only [spare]
        by_cases h1 : C = C' ∧ PieceCanon ld s sid (marks s (Stem.piece sid C) x)
        · obtain ⟨hl, -, ms, hms, e⟩ := h1.2
          rw [e] at hy; simp only [List.mem_singleton, Sum.inr.injEq] at hy; exact (bad hms hl hy.symm).elim
        · exact if_neg h1
      | dealt => rfl
    · rcases i with _ | _ | _ <;> (simp only [cellOf, spareKey, sparePiece] at e; have e' := (Cell.hid.inj e).2; rw [← e'] at hy; simp at hy)
theorem helps_keys {s : Box' T} (v : Valid s) (cov : Cov C' ld) : Helps C' (spareBy C' ld g K s) (byTable (underF g K)) 9 10 s s.sent := by
  have ups {α β : Type} {f : α → β} {p : Low T α} : (f <$> up p).run = (fun a => some (f a)) <$> p := by
    rw [OptionT.run_map]; simp only [up]; rw [OptionT.run_lift, ← map_eq_pure_bind, Functor.map_map]; rfl
  refine ⟨fun a u ha hr => ?_, fun a j u ha hj l hr => ?_, fun sid m hx hm => ?_⟩
  · obtain ⟨sid, L, e, kc⟩ := keyOf_ready C' ld cov v hr ha ha
    obtain ⟨m, em⟩ := starOf_ready hr ha
    have l9 : ownF C' 9 s a u = (fun k => G.W.prf.use k u) <$> up (cell (.hid (.key sid {a, a}) L)) := by
      simp only [ownF, show ¬ 10 ≤ 9 by decide, ↓reduceIte, e]
    have l10 : ownF C' 10 (put s.sent s) a u = up (cell (.own a u)) := by
      simp only [ownF, le_refl, ↓reduceIte, show put s.sent s = s from rfl, em, discard, pure_bind]; rfl
    rw [l9, l10]
    have L' : ((fun k => G.W.prf.use k u) <$> up (cell (.hid (.key sid {a, a}) L))).run.via (spareBy C' ld g K s) =
        pure (some (G.W.prf.use (K (.inl ⟨a, ha⟩)) u)) := by
      rw [ups, Hop.via_map, via_cell1]
      simp only [spareBy]
      rw [show spare C' ld s (.inr (.hid (.key sid {a, a}) L)) = cell (spareKey {a, a}) from if_pos kc]
      exact congrArg (fun k => (pure (some (G.W.prf.use k u)) : Prog Empty Nothing _)) (withKeys_seat g K ha)
    have R' : (up (cell (.own a u))).run.via (byTable (underF g K)) = pure (some (G.W.prf.use (K (.inl ⟨a, ha⟩)) u)) := by
      simp only [up, OptionT.run_lift]; rw [Hop.via_bind, via_cell1]; simp only [byTable, underF, dif_pos ha, pure_bind]; rfl
    unfold Like; rw [L', R']; rfl
  · obtain ⟨m, em⟩ := starOf_ready hr ha
    have l9 : bothF C' 9 s a j u = Keygen.must (G.pairs ∧ a ≠ j) >>= fun _ => (fun k => G.W.prf.use k u) <$> keyOf C' 9 s a j := by
      simp only [bothF, show ¬ 10 ≤ 9 by decide, ↓reduceIte]
    have l10 : bothF C' 10 (put s.sent s) a j u = Keygen.must (G.pairs ∧ a ≠ j) >>= fun _ => up (cell (.both a j u)) := by
      simp only [bothF, le_refl, ↓reduceIte, show put s.sent s = s from rfl, em, discard, pure_bind]; rfl
    rw [l9, l10]
    refine Like.must' .rfl fun h => ?_
    obtain ⟨p, ne⟩ := h
    have lt : a < j := lt_of_le_of_ne l ne
    obtain ⟨sid, L, e, kc⟩ := keyOf_ready C' ld cov v hr ha hj
    rw [e]
    have L' : ((fun k => G.W.prf.use k u) <$> up (cell (.hid (.key sid {a, j}) L))).run.via (spareBy C' ld g K s) =
        pure (some (G.W.prf.use (K (.inr (.inl ⟨(⟨a, ha⟩, ⟨j, hj⟩), p, lt⟩))) u)) := by
      rw [ups, Hop.via_map, via_cell1]
      simp only [spareBy]
      rw [show spare C' ld s (.inr (.hid (.key sid {a, j}) L)) = cell (spareKey {a, j}) from if_pos kc]
      exact congrArg (fun k => (pure (some (G.W.prf.use k u)) : Prog Empty Nothing _)) (withKeys_pair g K ha hj p lt)
    have R' : (up (cell (.both a j u))).run.via (byTable (underF g K)) =
        pure (some (G.W.prf.use (K (.inr (.inl ⟨(⟨a, ha⟩, ⟨j, hj⟩), p, lt⟩))) u)) := by
      simp only [up, OptionT.run_lift]; rw [Hop.via_bind, via_cell1]
      simp only [byTable, underF, dif_pos (show Honest a ∧ Honest j ∧ G.pairs ∧ a < j from ⟨ha, hj, p, lt⟩), pure_bind]; rfl
    unfold Like; rw [L', R']; rfl
  · obtain ⟨x, hx, rfl⟩ := hx
    obtain ⟨ms, hms, b, hb, rfl⟩ := hm
    have hb' : ld = b := Option.some.inj (cov.lc.symm.trans hb)
    subst hb'
    have hl : [C'].map (fun C => if C ∈ cover C' then (Sum.inr (ms ld) : Key ⊕ ℕ) else .inl 0) = [.inr (ms ld)] := by simp [cov.hc]
    have pc : C' = C' ∧ PieceCanon ld s x.2.2.1 ([C'].map fun C => if C ∈ cover C' then (Sum.inr (ms ld) : Key ⊕ ℕ) else .inl 0) :=
      ⟨rfl, cov.hl, ⟨x, hx, rfl⟩, ms, hms, hl⟩
    have e (lv : ℕ) (l : 8 ≤ lv) (s' : Box' T) : hidAt C' lv s' (.piece x.2.2.1 C') (fun _ => ms ld) 0 =
        Keygen.must ((s'.made (ms ld)).isSome = true) >>= fun _ => up (cell (.hid (.piece x.2.2.1 C') ([C'].map fun C => if C ∈ cover C' then (Sum.inr (ms ld) : Key ⊕ ℕ) else .inl 0))) := by
      simp [hidAt, Stem.places, cov.hc, l]
    rw [e 9 (by decide), e 10 (by decide), _root_.map_bind, _root_.map_bind]
    refine Like.must' .rfl fun _ => ?_
    unfold Like; rw [ups]
    have wk : withKeys g K (.inr (.hid (.piece x.2.2.1 C') ([C'].map fun C => if C ∈ cover C' then (Sum.inr (ms ld) : Key ⊕ ℕ) else .inl 0))) = g (.inr (.hid (.piece x.2.2.1 C') ([C'].map fun C => if C ∈ cover C' then (Sum.inr (ms ld) : Key ⊕ ℕ) else .inl 0))) :=
      withKeys_off g K (fun i q => by rcases i with _ | _ | _ <;> cases q)
    rw [Hop.via_map, Hop.via_map, via_cell1, via_cell1]
    simp only [spareBy]
    rw [show spare C' ld s (.inr (.hid (.piece x.2.2.1 C') ([C'].map fun C => if C ∈ cover C' then (Sum.inr (ms ld) : Key ⊕ ℕ) else .inl 0))) = (do
      let k ← cell (sparePiece (G := G)); let w ← cell (.hid (.piece x.2.2.1 C') ([C'].map fun C => if C ∈ cover C' then (Sum.inr (ms ld) : Key ⊕ ℕ) else .inl 0)); pure (k, w.2)) from if_pos pc]
    have nd : NoDraw (do let k ← cell (sparePiece (G := G)); let w ← cell (.hid (.piece x.2.2.1 C') ([C'].map fun C => if C ∈ cover C' then (Sum.inr (ms ld) : Key ⊕ ℕ) else .inl 0)); pure (k, w.2) :
        Low T (Key × Dig)) := noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_call _) fun _ => trivial
    rw [via_table_eval nd]
    simp only [cell, eval_bind, eval_call, eval_pure, map_pure, byTable]
    rw [wk]; rfl
end Rime.Estimates.Repair.Still.Keygen.Prf
