import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreStopFrame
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
variable {g : Fix G} {K : Keys G} {recs : Shares G} {t : Task G} {x x₀ : Sown G} {i : Party G} {z : GameState G} {u : Shelf G} {b : Books D} {rid : Dig}

/-! ## Bytes -/
theorem xor_disclosure {A C : Type} (l : List A) (f f' : A → Dig) (k : List C) (h : C → Dig) :
    List.zipWith (· ^^^ ·) (List.replicate 48 0 ++ disclosure (l.map f) (k.map h)) (List.replicate 48 0 ++ disclosure (l.map f') (k.map h)) =
      List.replicate 48 0 ++ disclosure (l.map fun a n => f a n ^^^ f' a n) (k.map fun _ => 0) := by
  have flat {A : Type} (l : List A) (f f' : A → Dig) : List.zipWith (· ^^^ ·) ((l.map f).flatMap List.ofFn) ((l.map f').flatMap List.ofFn) =
      (l.map fun a n => f a n ^^^ f' a n).flatMap List.ofFn := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.map_cons, List.flatMap_cons]
      rw [List.zipWith_append (by simp), ih]
      exact congrArg (· ++ _) (List.ext_getElem (by simp) fun n _ _ => by simp)
  have self (a : Fin 256) : a ^^^ a = 0 := Fin.ext (by simp [Fin.xor_val])
  rw [List.zipWith_append (by simp), disclosure, disclosure, disclosure, List.flatMap_append, List.flatMap_append, List.flatMap_append,
    List.zipWith_append (by simp [List.length_flatMap, Function.comp_def]), flat, flat]
  simp only [self, List.zipWith_replicate, Nat.min_self]; rfl
theorem length_disclosure (s k : List Dig) : (disclosure s k).length = 64 * (s.length + k.length) := by
  simp [disclosure, List.length_flatMap, Function.comp_def, mul_add, mul_comm]
theorem parties_le (hG : G.Ok) (ok : t.Ok) : #t.parties ≤ 128 := by
  have := card_le_card_of_injOn (s := t.parties) (t := Icc 1 128) G.point (fun j _ => mem_coe.2 (mem_Icc.2 (hG.1 j)))
    fun a ma c mc e => (hG.2 t.committee).1.injOn (ok.1 ma) (ok.1 mc) e
  simpa using this
theorem disclosed_le (hG : G.Ok) (ok : t.Ok) : (List.replicate 48 0 ++ disclosed g K t x).length ≤ 2 ^ 25 := by
  have a : (places t x.i).length ≤ 64 := by
    unfold places; split
    · exact (List.length_filter_le ..).trans (by simp)
    · simp
  have c : (partners t x.i).length ≤ 128 := (List.length_filter_le ..).trans (by
    rw [others, length_sort]; exact card_erase_le.trans (parties_le hG ok))
  simp only [List.length_append, List.length_replicate, disclosed, length_disclosure, List.length_map]; omega
theorem disclosed_length (e : x₀.i = x.i) : (List.replicate 48 0 ++ disclosed g K t x).length = (List.replicate 48 (0 : Fin 256) ++ disclosed g K t x₀).length := by
  simp only [List.length_append, disclosed, length_disclosure, List.length_map, e]

/-! ## Names -/
theorem places_round {c} (h : c ∈ places t i) : i ∈ t.rounders := by
  unfold places at h; split at h
  · rename_i c; exact c
  · cases h
theorem rights_show {y} (h : u.sown.lookup x = some y) (c) : rights g (aid (.showSeed x c)) (z, u) =
    .pure (y c, z, { u with released := (x.i, x.rid, c) :: u.released }) := by
  show fixed g ((_ <$> up ((Aid.showSeed x c).serve u)) >>= _) = _
  simp only [Aid.serve, h]; rfl
theorem rights_add {y y₀} (h : u.sown.lookup x = some y) (h₀ : u.sown.lookup x₀ = some y₀) (e : (x.i, x.rid) = (x₀.i, x₀.rid)) (c) :
    rights g (aid (.addSeeds x x₀ c)) (z, u) = .pure (fun n => y c n ^^^ y₀ c n, z, u) := by
  show fixed g ((_ <$> up ((Aid.addSeeds x x₀ c).serve u)) >>= _) = _
  simp only [Aid.serve, h, h₀, if_pos e]; rfl
theorem pair_le (i j : Party G) : (pairOf i j).1 ≤ (pairOf i j).2 := min_le_max
theorem pair_mem {i j : Party G} {P : Party G → Prop} : P (pairOf i j).1 ∧ P (pairOf i j).2 ↔ P i ∧ P j := by
  rcases le_total i j with c | c <;> simp [pairOf, c, and_comm]
theorem pair_opened' {i j : Party G} {F} : Opened F (pairOf i j) ↔ i ∈ F ∨ j ∈ F := by
  rcases le_total i j with c | c <;> simp [Opened, pairOf, c, or_comm]
/-- A run key with a fallen end. -/
theorem rights_opened {F q} (st : Stocked g F u) (le : q.1 ≤ q.2) (op : Opened F q) :
    rights g (aid (.runKey rid q)) (z, u) = .pure (g (.inl (.key rid q)), z, u) := by
  show fixed g ((_ <$> up ((Aid.runKey rid q).serve u)) >>= _) = _
  by_cases c : u.Listed rid q
  · obtain ⟨y, my, ey⟩ := st.out rid q c le op
    rcases e : u.keys.find? (fun z => (z.1, z.2.1) = (rid, q)) with _ | y'
    · exact absurd (List.find?_eq_none.1 e y my) (by simpa using Prod.mk.inj ey)
    have e₁ : (y'.1, y'.2.1) = (rid, q) := by simpa using List.find?_some e
    have e₂ := st.keys y' (List.mem_of_find?_eq_some e)
    rw [(Prod.mk.inj e₁).1, (Prod.mk.inj e₁).2] at e₂
    simp only [Aid.serve, if_pos c, e, Option.elim_some, e₂]; rfl
  · simp only [Aid.serve, if_neg c, if_pos (st.fallen ▸ op)]; rfl
/-- The shelf serves the run keys of the task t under rid. -/
structure Stores (g : Fix G) (u : Shelf G) (t : Task G) (rid : Dig) : Prop where
  (stock : Stocked g u.fallen u) (bad : ∀ i, i ∈ u.fallen ↔ i ∈ G.corrupt) (lists : Lists u t rid)
theorem Stores.grown {u'} (h : Stores g u t rid) (e : Grown g u u') : Stores g u' t rid :=
  ⟨e.fallen ▸ h.stock.grown e, e.fallen ▸ h.bad, by rw [Lists, e.listed]; exact h.lists⟩
theorem rights_runKey (st : Stores g u t rid) (hi : i ∉ G.corrupt) (mi : i ∈ t.parties) (f : (b.failed.lookup (rid, i)).isSome) {j} (mj : j ∈ t.parties) :
    ∃ u', (u'.sown = u.sown ∧ Grown g u u') ∧ rights g (b.runKey i j rid) (z, u) = .pure (runKey g K i j rid, z, u') := by
  unfold Books.runKey runKey
  by_cases c : j ∈ G.corrupt
  · rw [if_pos (.inr c)]; exact ⟨u, ⟨rfl, .refl u⟩, rights_opened st.stock (pair_le ..) (pair_opened'.2 (.inr ((st.bad j).2 c)))⟩
  rw [if_neg (not_or.2 ⟨hi, c⟩), if_pos f]
  obtain ⟨S, e, -, sub⟩ := st.lists
  have ls : u.Listed rid (pairOf i j) := ⟨S, e, (pair_mem (P := (· ∈ S))).2 ⟨sub (mem_sdiff.2 ⟨mi, hi⟩), sub (mem_sdiff.2 ⟨mj, c⟩)⟩⟩
  refine ⟨{ u with keys := u.keys ++ [(rid, pairOf i j, g (.inl (.key rid (pairOf i j))))] }, ⟨rfl, rfl, rfl, List.subset_append_left .., fun y m =>
    (List.mem_append.1 m).imp_right fun m => by rw [List.mem_singleton.1 m]⟩, ?_⟩
  show fixed g ((_ <$> up ((Aid.showKey rid (pairOf i j)).serve u)) >>= _) = _
  simp only [Aid.serve, if_pos ls]; rfl
/-- Calls that change the shelf but for its seeds. -/
theorem acts_mapM' {f : α → Calls G β} {v : α → β} (b : Books D) (l : List α) (u₀ : Shelf G)
    (h : ∀ a ∈ l, ∀ u : Shelf G, u.sown = u₀.sown ∧ Grown g u₀ u → ∃ u', (u'.sown = u.sown ∧ Grown g u u') ∧ rights g (f a) (z, u) = .pure (v a, z, u'))
    (u : Shelf G) (e : u.sown = u₀.sown ∧ Grown g u₀ u) :
    ∃ u', (u'.sown = u₀.sown ∧ Grown g u₀ u') ∧ acts g (l.mapM fun a => (liftM (f a) : Deed D β)) b (z, u) = .pure ((l.map v, b), z, u') := by
  induction l generalizing u with
  | nil => exact ⟨u, e, acts_pure ..⟩
  | cons a l ih =>
    obtain ⟨u₁, e₁, r₁⟩ := h a (.head _) u e
    obtain ⟨u₂, e₂, r₂⟩ := ih (fun c m => h c (.tail _ m)) u₁ ⟨e₁.1.trans e.1, e.2.trans e₁.2⟩
    rw [List.mapM_cons]
    exact ⟨u₂, e₂, (acts_then _ (acts_lift _ r₁)).trans ((acts_then _ r₂).trans (acts_pure ..))⟩
theorem partners_sub {j} (h : j ∈ partners t i) : j ∈ t.parties := (mem_others.1 (List.mem_filter.1 h).1).1
theorem acts_shownBy {a : Proc G} (st : Stores g u a.t a.rid) (hi : i ∉ G.corrupt) (mi : i ∈ a.t.parties)
    (f : (b.failed.lookup (a.rid, i)).isSome) (known : i ∈ a.t.rounders → u.sown.lookup (a.sown i) = some (seeds g (a.sown i))) :
    ∃ u', (u'.sown = u.sown ∧ Grown g u u') ∧ acts g (shownBy i a) b (z, u) = .pure ((disclosed g K a.t (a.sown i), b), z, u') := by
  obtain ⟨u₁, e₁, r₁⟩ := acts_mapM' (g := g) (z := z) (v := seeds g (a.sown i)) b (places a.t i) u
    (f := fun c => if (b.failed.lookup (a.rid, i)).isSome then aid (.showSeed (a.sown i) c) else pure 0)
    (fun c m u' e => ⟨{ u' with released := (i, a.rid, c) :: u'.released }, ⟨rfl, rfl, rfl, List.Subset.refl _, fun _ => .inl⟩, by
      rw [if_pos f]; exact rights_show (e.1 ▸ known (places_round m)) c⟩) u ⟨rfl, .refl u⟩
  obtain ⟨u₂, e₂, r₂⟩ := acts_mapM' (g := g) (z := z) (v := fun j => runKey g K i j a.rid) b (partners a.t i) u (f := fun j => b.runKey i j a.rid)
    (fun j m u' e => rights_runKey (g := g) (z := z) (st.grown e.2) hi mi f (partners_sub m)) u₁ e₁
  exact ⟨u₂, e₂, (acts_then _ (acts_get ..)).trans ((acts_then _ r₁).trans ((acts_then _ r₂).trans (acts_pure ..)))⟩

/-! ## The two loops -/
theorem acts_ending (hG : G.Ok) (sd : Sound g) (gd : Sessions.Good z) (keep : ∃ keep : KeyInfo → Bool, recs = z.2.stored.filter (keep ·.2.1))
    {root H p} (ad : Admits x.i (mine recs x.i) t) (hi : x.i ∉ G.corrupt)
    (mi : Mirror z (firstReply root x.rid) (fun _ => False) p (batchAt D g K recs t x H).2) (s : Sent D g K recs t x H) (early : H.length + 1 < lockAt t) :
    ∃ κ z', (∀ b : Books D, b.base.lookup (x.rid, x.i) = some p →
      acts g (ending x.rid x.i) b (z, u) = .pure ((⟨⟩, { b with failed := ((x.rid, x.i), κ) :: b.failed }), z', u)) ∧
      (∀ k ∈ t.parties, κ k = streams g K x.i x.rid k) ∧ Moved (some p.no) none z z' ∧ z'.2 = z.2 ∧ z'.1.tables = z.1.tables := by
  obtain ⟨κ, d, z', r, tr, mv⟩ := game_abort (u := u) hG sd gd keep ad hi mi s early
  refine ⟨κ, z', fun b e => ?_, tr, mv⟩
  unfold ending
  refine (acts_then _ (acts_get ..)).trans ?_
  simp only [e]
  refine (acts_then _ (acts_lift _ r)).trans ((acts_then _ (acts_lift (a := fun _ => ()) _ (rights_each fun k => by split <;> rfl))).trans ?_)
  refine (acts_then (σ' := (z', u)) _ (acts_lift (a := fun _ => ()) _ ?_)).trans (acts_modify ..)
  cases p.drawn.filter fun _ => p.rounds
  · rfl
  · exact rights_each fun k => rfl
/-- The runs that the list L names end in turn. -/
theorem acts_endings (hG : G.Ok) (sd : Sound g) {ι : Type} (L : List ι) (key : ι → Dig × Party G) (T : ι → Task G) (no : ι → ℕ) (nd : (L.map key).Nodup)
    (inj : ∀ a ∈ L, ∀ c ∈ L, no a = no c → key a = key c) (gd : Sessions.Good z) (keep : ∃ keep : KeyInfo → Bool, recs = z.2.stored.filter (keep ·.2.1))
    (bs : List ((Dig × Party G) × Base G)) (old : List ((Dig × Party G) × (Party G → PairStreams × PairStreams)))
    (h : ∀ a ∈ L, ∃ x H p root, (x.rid, x.i) = key a ∧ Admits x.i (mine recs x.i) (T a) ∧ x.i ∉ G.corrupt ∧ bs.lookup (key a) = some p ∧ p.no = no a ∧
      Mirror z (firstReply root x.rid) (fun _ => False) p (batchAt D g K recs (T a) x H).2 ∧ Sent D g K recs (T a) x H ∧ H.length + 1 < lockAt (T a)) :
    ∃ W fd, (∀ b : Books D, b.base = bs → b.failed = old → acts g (forIn L PUnit.unit fun a _ => do ending (key a).1 (key a).2; pure (ForInStep.yield PUnit.unit)) b (z, u) =
      .pure ((⟨⟩, { b with failed := fd }), (W, z.2), u)) ∧
      Sessions.Good (W, z.2) ∧ W.runs.length = z.1.runs.length ∧ leads W ≤ leads z.1 ∧ z.1.tags ⊆ W.tags ∧ W.tables = z.1.tables ∧
      (∀ e, W.runs[e]? = z.1.runs[e]? ∨ ∃ a ∈ L, no a = e) ∧ (∀ c, (∀ a ∈ L, key a ≠ c) → fd.lookup c = old.lookup c) ∧
      ∀ a ∈ L, ∃ κ, fd.lookup (key a) = some κ ∧ ∀ k ∈ (T a).parties, κ k = streams g K (key a).2 (key a).1 k := by
  induction L generalizing z old with
  | nil => exact ⟨z.1, old, fun b _ e => e ▸ acts_pure .., gd, rfl, le_rfl, List.Subset.refl _, rfl, fun _ => .inl rfl, fun _ _ => rfl, nofun⟩
  | cons a L ih =>
    obtain ⟨x, H, p, root, ek, ad, hi, e, n, mi, s, early⟩ := h a (.head _)
    obtain ⟨κ, ⟨W₁, Z₁⟩, r₁, tr, mv, rfl, tb⟩ := acts_ending (u := u) hG sd gd keep ad hi mi s early
    obtain ⟨na, nd⟩ := List.nodup_cons.1 (List.map_cons ▸ nd)
    have off {c} (m : c ∈ L) : key c ≠ key a := fun v => na (v ▸ List.mem_map_of_mem m)
    obtain ⟨W, fd, r, q₁, q₂, q₃, q₄, q₅, q₆, q₇, q₈⟩ := ih (z := (W₁, z.2)) nd (fun j m k m' => inj j (.tail _ m) k (.tail _ m')) mv.good keep
      ((key a, κ) :: old) fun k m => by
        obtain ⟨x', H', p', root', e₁, e₂, e₃, e₄, e₅, e₆, e₇⟩ := h k (.tail _ m)
        exact ⟨x', H', p', root', e₁, e₂, e₃, e₄, e₅, e₆.moved mv (fun _ c =>
          off m (inj k (.tail _ m) _ (.head _) (e₅.symm.trans ((Option.some.inj c).trans n)))) nofun, e₇⟩
    refine ⟨W, fd, fun b eb ef => ?_, q₁, q₂.trans mv.len, q₃.trans mv.leads, List.Subset.trans mv.tags q₄, q₅.trans tb, fun e => ?_, fun c v => ?_, fun c m => ?_⟩
    · rw [List.forIn_cons, ← ek]
      exact (acts_then (a := ForInStep.yield PUnit.unit) _ ((acts_then _ (r₁ b (by rw [eb, ek, e]))).trans (acts_pure ..))).trans
        (r { b with failed := ((x.rid, x.i), κ) :: b.failed } eb (by rw [ek, ef]))
    · rcases q₆ e with v | ⟨k, m, v⟩
      · by_cases c : e = p.no
        exacts [.inr ⟨_, .head _, n.symm.trans c.symm⟩, .inl (v.trans (mv.early e fun v => c (Option.some.inj v)))]
      · exact .inr ⟨k, .tail _ m, v⟩
    · exact (q₇ c fun k m => v k (.tail _ m)).trans (lookup_ne (v a (.head _)).symm)
    · rcases List.mem_cons.1 m with rfl | m
      · exact ⟨κ, (q₇ _ fun k m => off m).trans lookup_at, by rw [← ek]; exact tr⟩
      · exact q₈ c m
theorem acts_openings (S : Finset (Party G)) (L : List (Party G)) (f : Party G → Proc G) (shown : b.vault.keys = K)
    (h : ∀ j ∈ L, Stores g u (f j).t (f j).rid ∧ j ∉ G.corrupt ∧ j ∈ (f j).t.parties ∧ (b.failed.lookup ((f j).rid, j)).isSome ∧
      (j ∈ (f j).t.rounders → u.sown.lookup ((f j).sown j) = some (seeds g ((f j).sown j)))) :
    ∃ u', (u'.sown = u.sown ∧ Grown g u u') ∧ acts g (forIn L PUnit.unit fun j _ => do
        let m ← shownBy j (f j); opening .failed rid S j m; pure (ForInStep.yield PUnit.unit)) b (z, u) =
      .pure ((⟨⟩, { b with pads := (L.map fun j => ((Label.failed, sum g K .failed rid S j, rid, j),
        shifted (g (.inl (.cover .failed rid j))) (List.replicate 48 0 ++ disclosed g K (f j).t ((f j).sown j)))).reverse ++ b.pads }), z, u') := by
  induction L generalizing b u with
  | nil => exact ⟨u, ⟨rfl, .refl u⟩, acts_pure ..⟩
  | cons j L ih =>
    obtain ⟨h₀, h₁, h₁', h₂, h₃⟩ := h j (.head _)
    obtain ⟨u₁, e₁, r₁⟩ := acts_shownBy (K := K) (z := z) h₀ h₁ h₁' h₂ h₃
    obtain ⟨u₂, e₂, r₂⟩ := ih (u := u₁) (b := { b with pads := ((Label.failed, sum g K .failed rid S j, rid, j),
      shifted (g (.inl (.cover .failed rid j))) (List.replicate 48 0 ++ disclosed g K (f j).t ((f j).sown j))) :: b.pads }) shown
      fun k m => by rw [e₁.1]; exact ⟨(h k (.tail _ m)).1.grown e₁.2, (h k (.tail _ m)).2⟩
    refine ⟨u₂, ⟨e₂.1.trans e₁.1, e₁.2.trans e₂.2⟩, ?_⟩
    rw [List.forIn_cons]
    refine (acts_then (a := ForInStep.yield PUnit.unit) _ ((acts_then _ r₁).trans ((acts_then (fun _ => pure (ForInStep.yield PUnit.unit)) (acts_opening shown ..)).trans rfl))).trans (Eq.trans r₂ ?_)
    simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
theorem lookup_made {A C E : Type} [BEq C] [LawfulBEq C] (L : List A) (k : A → C) (v : A → E) (old : List (C × E)) (c : C) (inj : ∀ a a', k a = k a' → a = a') :
    ((L.map fun a => (k a, v a)).reverse ++ old).lookup c = if h : ∃ a ∈ L, k a = c then some (v h.choose) else old.lookup c := by
  induction L generalizing old with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.reverse_cons, List.append_assoc, ih]
    by_cases c₁ : ∃ a ∈ L, k a = c
    · have c₂ : ∃ a' ∈ a :: L, k a' = c := let ⟨a', m, e⟩ := c₁; ⟨a', .tail _ m, e⟩
      rw [dif_pos c₁, dif_pos c₂, inj _ _ (c₁.choose_spec.2.trans c₂.choose_spec.2.symm)]
    · rw [dif_neg c₁]
      by_cases c₂ : k a = c
      · have c₃ : ∃ a' ∈ a :: L, k a' = c := ⟨a, .head _, c₂⟩
        rw [dif_pos c₃, inj _ _ (c₃.choose_spec.2.trans c₂.symm), ← c₂]; exact lookup_at
      · rw [dif_neg fun ⟨a', m, e⟩ => (List.mem_cons.1 m).elim (fun v => c₂ (v ▸ e)) fun v => c₁ ⟨a', v, e⟩]
        exact lookup_ne (Ne.symm c₂)
theorem lookup_new' {A C E : Type} [BEq C] [LawfulBEq C] {L : List A} {k : A → C} {v : A → E} {old : List (C × E)} (inj : ∀ a a', k a = k a' → a = a') {a} (m : a ∈ L) :
    ((L.map fun a => (k a, v a)).reverse ++ old).lookup (k a) = some (v a) := by
  have c : ∃ a' ∈ L, k a' = k a := ⟨a, m, rfl⟩
  rw [lookup_made _ _ _ _ _ inj, dif_pos c, inj _ _ c.choose_spec.2]
theorem lookup_old' {A C E : Type} [BEq C] [LawfulBEq C] {L : List A} {k : A → C} {v : A → E} {old : List (C × E)} (inj : ∀ a a', k a = k a' → a = a') {c}
    (n : ∀ a ∈ L, k a ≠ c) : ((L.map fun a => (k a, v a)).reverse ++ old).lookup c = old.lookup c := by
  rw [lookup_made _ _ _ _ _ inj, dif_neg fun ⟨a, m, e⟩ => n a m e]
end MoulinMajority.Adaptive.Sealed.OnBytes.Core
