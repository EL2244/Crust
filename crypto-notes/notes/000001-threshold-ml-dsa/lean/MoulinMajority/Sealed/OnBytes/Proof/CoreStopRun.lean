import MoulinMajority.Sealed.OnBytes.Proof.CoreStopFrame
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Fix ora val up Rel Party Live Phased Phases Logged Signed' Good Base Seats world opening Did Ideal Sim Now start moving judged closing left moves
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
theorem shut_pair_stop {i j : Party G} : Shut (pairOf i j) ↔ ¬ (i ∈ G.corrupt ∨ j ∈ G.corrupt) := by
  rcases le_total i j with u | u <;> simp [Shut, pairOf, u, and_comm]
theorem rights_runKey (shown : ∀ i j, i ∈ G.corrupt ∨ j ∈ G.corrupt → b.key i j = K.1 (pairOf i j)) (hi : i ∉ G.corrupt)
    (f : (b.failed.lookup (rid, i)).isSome) (j) : ∃ u', u'.sown = u.sown ∧ rights g (b.runKey i j rid) (z, u) = .pure (runKey g K i j rid, z, u') := by
  unfold Books.runKey runKey
  by_cases c : j ∈ G.corrupt
  · rw [if_pos c, if_pos (.inr c), shown _ _ (.inr c)]; exact ⟨u, rfl, rights_cell ..⟩
  have n : ¬ (i ∈ G.corrupt ∨ j ∈ G.corrupt) := not_or.2 ⟨hi, c⟩
  rw [if_neg c, if_pos f, if_neg n]
  refine ⟨{ u with keys := u.keys ++ [(rid, pairOf i j, g (.inl (.key rid (pairOf i j))))] }, rfl, ?_⟩
  show fixed g ((_ <$> up ((Aid.showKey rid (pairOf i j)).serve u)) >>= _) = _
  simp only [Aid.serve, if_pos (shut_pair_stop.2 n)]; rfl
/-- Calls that change the shelf but for its seeds. -/
theorem acts_mapM' {f : α → Calls G β} {v : α → β} (b : Books D) (l : List α) (y)
    (h : ∀ a ∈ l, ∀ u : Shelf G, u.sown = y → ∃ u', u'.sown = y ∧ rights g (f a) (z, u) = .pure (v a, z, u')) (u : Shelf G) (e : u.sown = y) :
    ∃ u', u'.sown = y ∧ acts g (l.mapM fun a => (liftM (f a) : Act D β)) b (z, u) = .pure ((l.map v, b), z, u') := by
  induction l generalizing u with
  | nil => exact ⟨u, e, acts_pure ..⟩
  | cons a l ih =>
    obtain ⟨u₁, e₁, r₁⟩ := h a (.head _) u e
    obtain ⟨u₂, e₂, r₂⟩ := ih (fun c m => h c (.tail _ m)) u₁ e₁
    rw [List.mapM_cons]
    exact ⟨u₂, e₂, (acts_then _ (acts_lift _ r₁)).trans ((acts_then _ r₂).trans (acts_pure ..))⟩
theorem acts_shownBy (shown : ∀ i j, i ∈ G.corrupt ∨ j ∈ G.corrupt → b.key i j = K.1 (pairOf i j)) (hi : i ∉ G.corrupt) {a : Proc G}
    (f : (b.failed.lookup (a.rid, i)).isSome) (known : i ∈ a.t.rounders → u.sown.lookup (a.sown i) = some (seeds g (a.sown i))) :
    ∃ u', u'.sown = u.sown ∧ acts g (shownBy i a) b (z, u) = .pure ((disclosed g K a.t (a.sown i), b), z, u') := by
  obtain ⟨u₁, e₁, r₁⟩ := acts_mapM' (g := g) (z := z) (v := seeds g (a.sown i)) b (places a.t i) u.sown
    (f := fun c => if (b.failed.lookup (a.rid, i)).isSome then aid (.showSeed (a.sown i) c) else pure 0)
    (fun c m u' e => ⟨{ u' with released := (i, a.rid, c) :: u'.released }, e, by rw [if_pos f]; exact rights_show (e ▸ known (places_round m)) c⟩) u rfl
  obtain ⟨u₂, e₂, r₂⟩ := acts_mapM' (g := g) (z := z) (v := fun j => runKey g K i j a.rid) b (partners a.t i) u.sown (f := fun j => b.runKey i j a.rid)
    (fun j _ u' e => let ⟨u'', e', r⟩ := rights_runKey (g := g) (z := z) (u := u') shown hi f j; ⟨u'', e'.trans e, r⟩) u₁ e₁
  exact ⟨u₂, e₂, (acts_then _ (acts_get ..)).trans ((acts_then _ r₁).trans ((acts_then _ r₂).trans (acts_pure ..)))⟩

/-! ## The two loops -/
theorem acts_ending (hG : G.Ok) (sd : Sound g) (gd : Sessions.Good z) (keep : ∃ keep : KeyInfo → Bool, recs = z.2.stored.filter (keep ·.2.1))
    {root H p} (ad : Admits x.i (mine recs x.i) t) (hi : x.i ∉ G.corrupt) (e : b.base.lookup (x.rid, x.i) = some p)
    (mi : Mirror z (firstReply root x.rid) (fun _ => False) p (batchAt D g K recs t x H).2) (s : Sent D g K recs t x H) (early : H.length + 1 < lockAt t) :
    ∃ z', acts g (ending x.rid x.i) b (z, u) = .pure ((⟨⟩, { b with failed := ((x.rid, x.i), streams g K x.i x.rid) :: b.failed }), z', u) ∧
      Moved (some p.no) none z z' ∧ z'.2 = z.2 ∧ z'.1.tables = z.1.tables := by
  obtain ⟨d, z', r, mv⟩ := game_abort (u := u) hG sd gd keep ad hi mi s early
  refine ⟨z', ?_, mv⟩
  unfold ending
  refine (acts_then _ (acts_get ..)).trans ?_
  simp only [e]
  refine (acts_then _ (acts_lift _ r)).trans ((acts_then _ (acts_lift (a := fun _ => ()) _ (rights_each fun k => rfl))).trans ?_)
  refine (acts_then (σ' := (z', u)) _ (acts_lift (a := fun _ => ()) _ ?_)).trans (acts_modify ..)
  cases p.drawn.filter fun _ => p.rounds
  · rfl
  · exact rights_each fun k => rfl
theorem acts_endings (hG : G.Ok) (sd : Sound g) {root} (L : List (Party G)) (nd : L.Nodup) (no : Party G → ℕ) (inj : ∀ j ∈ L, ∀ k ∈ L, no j = no k → j = k)
    (gd : Sessions.Good z) (keep : ∃ keep : KeyInfo → Bool, recs = z.2.stored.filter (keep ·.2.1))
    (h : ∀ j ∈ L, ∃ x H p, x.i = j ∧ x.rid = rid ∧ Admits j (mine recs j) t ∧ j ∉ G.corrupt ∧ b.base.lookup (rid, j) = some p ∧ p.no = no j ∧
      Mirror z (firstReply root rid) (fun _ => False) p (batchAt D g K recs t x H).2 ∧ Sent D g K recs t x H ∧ H.length + 1 < lockAt t) :
    ∃ W, acts g (forIn L PUnit.unit fun j _ => do ending rid j; pure (ForInStep.yield PUnit.unit)) b (z, u) =
      .pure ((⟨⟩, { b with failed := (L.map fun j => ((rid, j), streams g K j rid)).reverse ++ b.failed }), (W, z.2), u) ∧
      Sessions.Good (W, z.2) ∧ W.runs.length = z.1.runs.length ∧ leads W ≤ leads z.1 ∧ z.1.tags ⊆ W.tags ∧ W.tables = z.1.tables ∧
      ∀ e, W.runs[e]? = z.1.runs[e]? ∨ ∃ j ∈ L, no j = e := by
  induction L generalizing z b with
  | nil => exact ⟨z.1, acts_pure .., gd, rfl, le_rfl, List.Subset.refl _, rfl, fun _ => .inl rfl⟩
  | cons j L ih =>
    obtain ⟨x, H, p, rfl, rfl, ad, hi, e, n, mi, s, early⟩ := h j (.head _)
    obtain ⟨⟨W₁, Z₁⟩, r₁, mv, rfl, tb⟩ := acts_ending (u := u) hG sd gd keep ad hi e mi s early
    obtain ⟨W, r, q₁, q₂, q₃, q₄, q₅, q₆⟩ := ih (z := (W₁, z.2)) (b := { b with failed := ((x.rid, x.i), streams g K x.i x.rid) :: b.failed })
      (List.nodup_cons.1 nd).2 (fun j m k m' => inj j (.tail _ m) k (.tail _ m')) mv.good keep fun k m => by
        obtain ⟨x', H', p', e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈⟩ := h k (.tail _ m)
        refine ⟨x', H', p', e₁, e₂, e₃, e₄, e₅, e₆, e₇.moved mv (fun _ c => ?_) nofun, e₈⟩
        exact (List.nodup_cons.1 nd).1 (inj k (.tail _ m) _ (.head _) (e₆.symm.trans ((Option.some.inj c).trans n)) ▸ m)
    refine ⟨W, ?_, q₁, q₂.trans mv.len, q₃.trans mv.leads, List.Subset.trans mv.tags q₄, q₅.trans tb, fun e => ?_⟩
    · rw [List.forIn_cons]
      refine (acts_then (a := ForInStep.yield PUnit.unit) _ ((acts_then _ r₁).trans (acts_pure ..))).trans (Eq.trans r ?_)
      simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    · rcases q₆ e with v | ⟨k, m, v⟩
      · by_cases c : e = p.no
        exacts [.inr ⟨_, .head _, n.symm.trans c.symm⟩, .inl (v.trans (mv.early e fun v => c (Option.some.inj v)))]
      · exact .inr ⟨k, .tail _ m, v⟩
theorem acts_openings (S : Finset (Party G)) (L : List (Party G)) (f : Party G → Proc G)
    (shown : ∀ i j, i ∈ G.corrupt ∨ j ∈ G.corrupt → b.key i j = K.1 (pairOf i j))
    (h : ∀ j ∈ L, j ∉ G.corrupt ∧ (b.failed.lookup ((f j).rid, j)).isSome ∧ (j ∈ (f j).t.rounders → u.sown.lookup ((f j).sown j) = some (seeds g ((f j).sown j)))) :
    ∃ u', u'.sown = u.sown ∧ acts g (forIn L PUnit.unit fun j _ => do
        let m ← shownBy j (f j); opening .failed rid S j m; pure (ForInStep.yield PUnit.unit)) b (z, u) =
      .pure ((⟨⟩, { b with pads := (L.map fun j => ((Label.failed, sum g K .failed rid S j, rid, j),
        shifted (g (.inl (.cover .failed rid j))) (List.replicate 48 0 ++ disclosed g K (f j).t ((f j).sown j)))).reverse ++ b.pads }), z, u') := by
  induction L generalizing b u with
  | nil => exact ⟨u, rfl, acts_pure ..⟩
  | cons j L ih =>
    obtain ⟨h₁, h₂, h₃⟩ := h j (.head _)
    obtain ⟨u₁, e₁, r₁⟩ := acts_shownBy (z := z) shown h₁ h₂ h₃
    obtain ⟨u₂, e₂, r₂⟩ := ih (u := u₁) (b := { b with pads := ((Label.failed, sum g K .failed rid S j, rid, j),
      shifted (g (.inl (.cover .failed rid j))) (List.replicate 48 0 ++ disclosed g K (f j).t ((f j).sown j))) :: b.pads }) shown
      fun k m => by rw [e₁]; exact h k (.tail _ m)
    refine ⟨u₂, e₂.trans e₁, ?_⟩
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
end MoulinMajority.Sealed.OnBytes.Core
