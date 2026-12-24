import SeedEngine.Setup.Proof.FeedsHosts
/-! After the first admission, both worlds give the same answers. -/
noncomputable section
namespace SeedEngine.Setup.Proof.Feed
open Finset Classical Common _root_.SeedEngine.Setup.Setting Stored
open Function hiding eval
open SeedEngine.Setting (KCall Has hiddenKeys asks)
open SeedEngine.Keyed.Proof (IsFix)
open scoped ENNReal

variable {E : SeedEngine.Setting} [E.Chosen] {K : E.Keying} {P : Setting} (T : Serves E K P) (X : E.Profile) (F : P.Dg → K.Fn) (F₀ : K.Fn)
  {B α : Type} {RB : B → Type} (opens : B → Option (P.Id × P.H × P.Terms)) (S : P.Simulator B RB) (C : Finset E.Sets)

/-- Each run of the ideal step belongs to an honest party. -/
def Clean (s : P.Func) : Prop := ∀ m i τ, s.opened m = some (i, τ) → i ∉ P.corrupt

theorem step_clean (u : Draws P) (c : P.Both) {s : P.Func} (h : Clean s) : ∀ r ∈ (fixed u (Setting.step c s)).support, Clean r.2 := by
  intro r hr
  rcases c with (⟨m, i, τ⟩ | c) | (⟨m, n⟩ | ⟨m, k, t⟩)
  · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    dsimp only
    split_ifs with c
    · intro m' j τ' e
      dsimp only at e
      by_cases d : m' = m
      · rw [d, update_self] at e; cases e; exact c.2.1
      · rw [update_of_ne d] at e; exact h m' j τ' e
    · exact h
  · rw [step_look, PMF.mem_support_pure_iff] at hr; subst hr; exact h
  · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    dsimp only
    split_ifs <;> exact h
  · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    dsimp only
    split
    · split_ifs <;> exact h
    · exact h
theorem low_clean (u : Draws P) (c) {s : S.σ × P.Func} (h : Clean s.2) : ∀ r ∈ (Stored.low opens S u c s).support, Clean r.2.2 := by
  intro r hr
  obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  rw [fixed_serve] at hx
  obtain ⟨y, hy, rfl⟩ : ∃ y ∈ (lawWith (fun x s => fixed u (Setting.step x s)) (front opens S c s.1) s.2).support, y = x := ⟨x, hx, rfl⟩
  exact lawWith_inv (Inv := Clean) (fun c _ i => step_clean u c i) _ h y hy

/-- The first world. -/
def hostL (rd : Reader E K P) (u : Draws P) := under (midL X opens S rd u) (gate₀ T)
/-- The second world. -/
def hostR (u : Draws P) (g : K.Streams) := under (midR T X F F₀ opens S C u g) (gate₀ T)
/-- Its state. -/
def embT (N : K.Named) (o : Option K.Named) (x : Gate E P × Below E S) := (x.1, emb S N o x.2)
/-- The streams of hidden keys. -/
def streams (k : K.Keys) (r : K.Streams) : K.Streams := fun l => if K.keyOf l ∈ honestPairs E then r l else F₀ (k (K.keyOf l)) l

theorem lookedL (rd : Reader E K P) (u : Draws P) (x : Below E S) (c : P.Look) :
    midL X opens S rd u (.inl (.inr c)) x = .pure (seen u x.2.2.2 c, x) := by
  rw [midL_low, low_look, PMF.pure_map]
theorem lookedR (u : Draws P) (g N o) (x : Below E S) (c : P.Look) :
    midR T X F F₀ opens S C u g (.inl (.inr c)) (emb S N o x) = .pure (seen u x.2.2.2 c, emb S N o x) := by
  rw [midR_low, low_look, PMF.pure_map]

/-! ## One value in both worlds -/
variable {C} (hC : ∀ U ∈ C, E.corrupt ⊆ U.1)
include hC in
theorem hidden_set {a} (h : setName a ∈ hiddenKeys C) (j) (k : Has j (setName a)) : j ∉ E.corrupt := fun c => by
  rcases a with U | U
  · exact k (hC U (by simpa [hiddenKeys, setName] using h) c)
  · exact disjoint_left.1 (mem_filter.1 h).2.1 k.1 c

theorem mem_members {τ} (f : T.fits τ) (a j) : T.same j ∈ P.members τ (T.set a) ↔ Has j (setName a) := by
  rw [T.has τ f, mem_map', mem_filter, and_iff_right (mem_univ _)]
theorem hidden_iff {τ} (f : T.fits τ) (a) : Hidden τ (T.set a) ↔ ∀ j, Has j (setName a) → j ∉ E.corrupt := by
  refine ⟨fun h j k c => h _ ((mem_members T f a j).2 k) ((T.corrupt j).2 c), fun h i hi c => ?_⟩
  rw [T.has τ f] at hi
  obtain ⟨j, hj, rfl⟩ := mem_map.1 hi
  exact h j (mem_filter.1 hj).2 ((T.corrupt j).1 c)

variable {n : P.Dg} (d : Sym2 P.H) (u : Draws P) (k : K.Keys) (r : K.Streams) {v : (P.S → P.K) × P.Streams}
theorem peer_mk {j l : E.H} : peer j s(j, l) = l := by
  rw [peer, dif_pos (Sym2.mem_mk_left j l)]; exact Sym2.congr_right.1 (Sym2.other_spec _)

theorem at_set (hid l a) (ha : K.keyOf l = setName a) : (Setting.naming T F n v hid).at F₀ l =
    F n (T.key (if ∀ j, Has j (setName a) → j ∉ E.corrupt then hid (T.set a) else v.1 (T.set a))) l := by
  unfold SeedEngine.Setting.Keying.Named.at
  rw [ha]; rcases a with _ | a
  · rfl
  · simp only [setName, Sum.map_inr, Setting.naming, dif_pos a.2]
theorem at_any (F₁ : K.Fn) (hid l) : (Setting.naming T F n v hid).at F₀ l = (Setting.naming T F n v hid).at F₁ l := by
  unfold SeedEngine.Setting.Keying.Named.at
  rcases K.keyOf l with _ | _ | U
  · rfl
  · rfl
  · by_cases c : U ∈ E.family <;> simp only [Setting.naming, c, dif_pos, dif_neg, not_false_eq_true]
theorem not_pair {a : E.Sets ⊕ E.family} : setName a ∉ honestPairs E := by rcases a with _ | _ <;> simp [honestPairs, setName]
theorem key_cases {j} {a : E.KeyName} (h : Has j a) : (∃ U, a = setName U) ∨ ∃ b, a = .inr (.inl b) := by
  rcases a with U | b | U
  exacts [.inl ⟨.inl U, rfl⟩, .inr ⟨b, rfl⟩, .inl ⟨.inr ⟨U, h.2⟩, rfl⟩]
theorem pair_hidden {b} : (.inr (.inl b) : E.KeyName) ∈ honestPairs E ↔ (.inr (.inl b) : E.KeyName) ∈ hiddenKeys C := by
  simp [honestPairs, hiddenKeys]

theorem value_pairs {s : P.Func} {j m τ} (l) (f : T.fits τ) (e : s.kept m = some (⟨T.same j, τ, n⟩, v)) (hj : j ∉ E.corrupt)
    (has : Has j (K.keyOf l)) : value T F (seen (putPairs T n d u r) s) j m l =
      if K.keyOf l ∈ honestPairs E then r l else (Setting.naming T F n v (u (.inl n))).at F₀ l := by
  have set (a) (ha : K.keyOf l = setName a) : ((seen (putPairs T n d u r) s (.result m)).elim (Classical.arbitrary _) fun b =>
      F b.name (T.key ((b.keys (T.set a)).getD 0)) l) =
      if K.keyOf l ∈ honestPairs E then r l else (Setting.naming T F n v (u (.inl n))).at F₀ l := by
    rw [if_neg (ha ▸ not_pair), at_set T F F₀ _ _ a ha]
    simp only [seen, e, Option.map_some, Option.elim, if_pos ((mem_members T f a j).2 (ha ▸ has)), Option.getD_some, pairs_keys,
      hidden_iff T f]
  unfold value
  rcases ha : K.keyOf l with U | a | U
  · exact (set (.inl U) ha).trans (by rw [ha])
  · rw [ha] at has
    obtain ⟨w, rfl⟩ : ∃ w, a = s(j, w) := Sym2.mem_iff_exists.1 has.1
    have ne : w ≠ j := fun c => has.2 (by simp [c])
    have mem : T.same w ∈ (P.holders τ).erase (T.same j) := by simp [T.all τ f, ne]
    unfold SeedEngine.Setting.Keying.Named.at
    simp only [ha, peer_mk, seen, e, Option.bind_some, if_pos mem, Option.map_some, Option.getD_some, Setting.naming]
    by_cases c : w ∈ E.corrupt
    · have h : ∃ i ∈ s(j, w), i ∉ E.corrupt := ⟨j, by simp, hj⟩
      have q : h.choose = j := (Sym2.mem_iff.1 h.choose_spec.1).resolve_right fun z => h.choose_spec.2 (by rwa [z])
      rw [if_pos ((T.corrupt w).2 c), if_neg, dif_pos h, q, peer_mk]
      simp only [honestPairs, hiddenKeys, mem_filter, not_and]
      exact fun z => (z.2.1 w (by simp) c).elim
    · have q : SeedEngine.Setting.Quiet s(j, w) := fun i hi => by rcases Sym2.mem_iff.1 hi with rfl | rfl <;> assumption
      have z := pairs_spot T n d u r l
      rw [if_neg fun z => c ((T.corrupt w).1 z), if_pos (by simpa [honestPairs, hiddenKeys] using ⟨q, has.2⟩)]
      have y (a b : Sym2 P.H) (e : a = b) : @id (P.Out (T.label l)) (putPairs T n d u r (.inr (n, a, T.label l))) =
        @id (P.Out (T.label l)) (putPairs T n d u r (.inr (n, b, T.label l))) := by rw [e]
      refine (T.answer l).eq_symm_apply.1 ((y _ _ ?_).trans z)
      rw [ha, peer_mk]; rfl
  · have fam : U ∈ E.family := (ha ▸ has : Has j (.inr (.inr U))).2
    exact (dif_pos fam).trans ((set (.inr ⟨U, fam⟩) ha).trans (by rw [ha]))

include hC in
theorem value_eq {s : P.Func} {j m τ} (l) (f : T.fits τ) (e : s.kept m = some (⟨T.same j, τ, n⟩, v)) (hj : j ∉ E.corrupt)
    (has : Has j (K.keyOf l)) : value T F (seen (put T C n d u k r) s) j m l =
      given F₀ C (streams (F n) k r) (Setting.naming T F n v (u (.inl n))) l := by
  refine (value_pairs T F F₀ d (putKeys T C n u k) r l f e hj has).trans ?_
  unfold given streams
  rcases key_cases has with ⟨a, ha⟩ | ⟨b, hb⟩
  · have np : K.keyOf l ∉ honestPairs E := ha ▸ not_pair
    simp only [if_neg np]
    rw [at_set T F F₀ _ _ a ha, at_set T F F₀ _ _ a ha]
    by_cases c : K.keyOf l ∈ hiddenKeys C
    · rw [if_pos c, if_pos (hidden_set hC (ha ▸ c)), putKeys_on T C n u k (ha ▸ c), Equiv.apply_symm_apply, ha]
    · rw [if_neg c, putKeys_off T C n u k fun ⟨b, hb, h⟩ => c (ha ▸ T.set.injective hb ▸ h)]
  · by_cases c : K.keyOf l ∈ honestPairs E
    · rw [if_pos c, if_pos c, if_pos (hb ▸ pair_hidden.1 (hb ▸ c))]
    · rw [if_neg c, if_neg fun z => c (hb ▸ pair_hidden.2 (hb ▸ z))]
      unfold SeedEngine.Setting.Keying.Named.at
      rw [hb]; rfl

theorem looked_near {w : Draws P} (off : ∀ z, ¬ Lock T (· ≠ n) z → w z = u z)
    (keys : ∀ U, U ∉ Set.range T.set → w (.inl n) U = u (.inl n) U) {t : Gate E P} (h : t.name = some n) (s : P.Func) (c : P.Look) :
    looked T (seen w s) t c = looked T (seen u s) t c := by
  rcases c with m | ⟨m, l, y⟩ <;> simp only [looked, seen, h] <;> rcases s.kept m with _ | ⟨a, w⟩
  · rfl
  · simp only [Option.map_some, Option.elim, Option.some.injEq]
    split_ifs with c
    · subst c
      refine congrArg (fun f => (some (Result.mk a f), t)) (funext fun U => ?_)
      split_ifs with q
      any_goals rfl
      rw [keys U q]
    · rw [off (.inl a.name) fun z => c (not_not.1 z : a.name = n).symm]
  · rfl
  · simp only [Option.map_some, Option.elim, Option.some.injEq, Option.bind_some]
    by_cases q : y ∈ Set.range T.label
    · rw [if_pos q, if_pos q]
      by_cases c : n = a.name
      · rw [if_pos c, if_pos c]
      · rw [if_neg c, if_neg c, off (.inr (a.name, _, y)) fun z => c (not_not.1 z.1 : a.name = n).symm]
    · rw [if_neg q, if_neg q, off (.inr (a.name, _, y)) fun z => q z.2]

variable (C n v) in
/-- The first world on the table `w` and the reader `rd` answers as the second on `u` and `g`. -/
structure Match (rd : Reader E K P) (w u : Draws P) (g : K.Streams) : Prop where
  off : ∀ z, ¬ Lock T (· ≠ n) z → w z = u z
  keys : ∀ U, U ∉ Set.range T.set → w (.inl n) U = u (.inl n) U
  val : ∀ s j m τ l, T.fits τ → s.kept m = some (⟨T.same j, τ, n⟩, v) → j ∉ E.corrupt → Has j (K.keyOf l) →
    rd s j m l = given F₀ C g (Setting.naming T F n v (u (.inl n))) l

include hC in
theorem match_put : Match T F F₀ C n v (fun s => value T F (seen (put T C n d u k r) s)) (put T C n d u k r) u (streams (F n) k r) :=
  ⟨fun _ => put_other T C n d u k r, fun _ q => by rw [put_keys, putKeys_off T C _ u k fun ⟨b, hb, _⟩ => q ⟨b, hb⟩],
    fun _ _ _ _ l => value_eq T F F₀ hC d u k r l⟩

/-! ## The invariant -/
variable (n v) in
/-- The state after an admission under the name `n` with the named values `v`. -/
structure After (x : Gate E P × Below E S) : Prop where
  name : x.1.name = some n
  clean : Clean x.2.2.2.2
  base : ∃ m h, x.2.2.2.2.kept m = some (h, v) ∧ h.name = n
  runs : ∀ j m, x.1.runs j = some m → ∃ τ, T.fits τ ∧ x.2.2.2.2.kept m = some (⟨T.same j, τ, n⟩, v)
  adm : Adm (fun j => (x.1.runs j).isSome) x.2.1

variable {T S}
theorem After.named {x} (h : After T S n v x) : x.2.2.2.2.named n = some v :=
  let ⟨_, _, a, b⟩ := h.base; b ▸ (kept_iff.1 a).2.2.1
theorem After.honest {x} (h : After T S n v x) {j m} (e : x.1.runs j = some m) : j ∉ E.corrupt :=
  fun c => let ⟨_, _, k⟩ := h.runs j m e; h.clean m _ _ (kept_iff.1 k).1 ((T.corrupt j).2 c)
theorem looked_same (val) (t : Gate E P) (c : P.Look) : (looked T val t c).2.name = t.name ∧ (looked T val t c).2.runs = t.runs := by
  rcases c with m | ⟨m, l, y⟩ <;> simp only [looked] <;> cases val (.result m) <;> dsimp only [Option.elim] <;> (try split_ifs) <;>
    exact ⟨rfl, rfl⟩

theorem After.keep (rd) (w : Draws P) (c x) (h : After T S n v x) :
    ∀ y ∈ (hostL T X opens S rd w c x).support, After T S n v y.2 := by
  obtain ⟨t, x⟩ := x
  intro y hy
  have pu {A : Type} {a : A} {z} {y : A × Gate E P × Below E S} (h : y ∈ (PMF.pure (a, z)).support) : y.2 = z := by
    rw [(PMF.mem_support_pure_iff _ _).1 h]
  rcases c with (c | c) | (c | ⟨i, m⟩ | ⟨i, a, z⟩) <;> unfold hostL at hy
  · rw [gate_message, midL_low, PMF.map_comp, PMF.mem_support_map_iff] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    have l := low_later opens S w _ _ z hz
    exact ⟨h.name, low_clean opens S w _ h.clean z hz, let ⟨m, a, b, c⟩ := h.base; ⟨m, a, l _ _ b, c⟩,
      fun j m e => (h.runs j m e).imp fun _ k => ⟨k.1, l _ _ k.2⟩, h.adm⟩
  · rw [gate_look T t (lookedL X opens S rd w x)] at hy
    obtain ⟨a, b⟩ := looked_same (T := T) (seen w x.2.2.2) t c
    rw [pu hy]
    exact ⟨a.trans h.name, h.clean, h.base, b ▸ h.runs, b ▸ h.adm⟩
  · by_cases q : ∀ i, c = .draw i → (t.runs i).isSome
    · rw [gate_run T t c q] at hy
      by_cases f : IsFix c
      · obtain ⟨_, rfl⟩ := f
        rw [midL_void, PMF.pure_map] at hy; rw [pu hy]; exact h
      · rw [midL_run X opens S rd w x f, PMF.map_comp, PMF.mem_support_map_iff] at hy
        obtain ⟨z, hz, rfl⟩ := hy
        exact ⟨h.name, h.clean, h.base, h.runs, mem_leaves (adm_asks h.adm c q) z hz⟩
    · push Not at q
      obtain ⟨i, rfl, q⟩ := q
      rw [gate_shut T t i q] at hy; rw [pu hy]; exact h
  · rw [gate_admit T t (lookedL X opens S rd w x)] at hy
    simp only [seen] at hy
    rcases e : x.2.2.2.kept m with _ | ⟨a, w'⟩ <;> simp only [e, Option.map_none, Option.map_some, Option.elim] at hy
    · rw [pu hy]; exact h
    split_ifs at hy with q
    swap
    · rw [pu hy]; exact h
    rw [midL_fix, PMF.pure_map] at hy
    rw [pu hy]
    obtain ⟨q₁, q₂, q₃⟩ := q
    have nm : a.name = n := by
      rcases q₃ with q | q
      · exact Option.some.inj (q.symm.trans h.name)
      · exact nomatch q.1.symm.trans h.name
    have same : w' = v := Option.some.inj ((kept_iff.1 e).2.2.1.symm.trans (nm ▸ h.named))
    refine ⟨congrArg some nm, h.clean, h.base, fun j m' z => ?_, (Adm.mono ⟨h.adm.salt, h.adm.runs, h.adm.joined⟩ fun j z => ?_)⟩ <;>
      dsimp only [admitted] at z ⊢ <;> by_cases p : j = i
    · subst p
      rw [update_self] at z; cases z
      exact ⟨_, q₂, by rw [e, same, ← nm, ← q₁]⟩
    · rw [update_of_ne p] at z; exact h.runs j m' z
    · rw [p, update_self]; rfl
    · rwa [update_of_ne p]
  · rw [gate_stream] at hy
    rcases e : t.runs i with _ | m <;> simp only [e, Option.elim] at hy
    · rw [pu hy]; exact h
    split_ifs at hy
    · rw [midL_stream, PMF.pure_map] at hy; rw [pu hy]; exact h
    · rw [pu hy]; exact h

variable {F F₀ u} in
theorem After.step {rd w g} (M : Match T F F₀ C n v rd w u g) (c x) (h : After T S n v x) :
    hostR T X F F₀ opens S C u g c (embT S (Setting.naming T F n v (u (.inl n))) (some (Setting.naming T F n v (u (.inl n)))) x) =
      (hostL T X opens S rd w c x).map fun y =>
        (y.1, embT S (Setting.naming T F n v (u (.inl n))) (some (Setting.naming T F n v (u (.inl n)))) y.2) := by
  obtain ⟨t, x⟩ := x
  rcases c with (c | c) | (c | ⟨i, m⟩ | ⟨i, a, z⟩) <;> unfold hostL hostR embT <;> dsimp only
  · rw [gate_message, gate_message, midL_low, midR_low, low_message opens S u w]
    simp only [PMF.map_comp]; rfl
  · rw [gate_look T t (lookedL X opens S rd w x), gate_look T t (lookedR T X F F₀ opens S C u _ _ _ x), looked_near T u M.off M.keys h.name,
      PMF.pure_map]
  · by_cases q : ∀ i, c = .draw i → (t.runs i).isSome
    · rw [gate_run T t c q, gate_run T t c q]
      by_cases f : IsFix c
      · obtain ⟨_, rfl⟩ := f
        simp only [midL_void, midR_void, PMF.pure_map]
      · rw [midL_run X opens S rd w x f, midR_run T X F F₀ opens S C u _ _ _ x f, beside_congr (fun y hy => ?_) (adm_reads h.adm c)]
        · simp only [PMF.map_comp]; rfl
        · simp only [decide_eq_false_iff_not, not_not] at hy
          obtain ⟨m, e⟩ := Option.isSome_iff_exists.1 hy.1
          obtain ⟨τ, f, z⟩ := h.runs _ m e
          rw [readL, readR, show t.runs y.1 = some m from e, Option.elim, M.val _ _ _ _ (.inl y.2.2) f z (h.honest e) hy.2]
          rfl
    · push Not at q
      obtain ⟨i, rfl, q⟩ := q
      rw [gate_shut T t i q, gate_shut T t i q, PMF.pure_map]
  · rw [gate_admit T t (lookedL X opens S rd w x), gate_admit T t (lookedR T X F F₀ opens S C u _ _ _ x)]
    simp only [seen]
    rcases e : x.2.2.2.kept m with _ | ⟨a, w'⟩ <;> simp only [Option.map_none, Option.map_some, Option.elim]
    · rw [PMF.pure_map]
    by_cases q : Admits T t i ⟨a, fun _ => none⟩
    swap
    · rw [if_neg (by exact q), if_neg (by exact q), PMF.pure_map]
    · rw [if_pos (by exact q), if_pos (by exact q)]
      have nm : a.name = n := by
        rcases q.2.2 with q | q
        · exact Option.some.inj (q.symm.trans h.name)
        · exact nomatch q.1.symm.trans h.name
      simp only [midL_fix, midR_fix, PMF.pure_map, nm, Feed.named, show x.2.2.2.named n = some v from h.named, Option.getD_some]
      rw [nm]
  · rw [gate_stream, gate_stream]
    rcases e : t.runs i with _ | m <;> simp only [Option.elim]
    · rw [PMF.pure_map]
    split_ifs with q
    · obtain ⟨τ, f, y⟩ := h.runs _ m e
      rw [midL_stream, midR_stream, M.val _ _ _ _ (.inr (a, z)) f y (h.honest e) q, given, given,
        at_any T F F₀ (Classical.arbitrary _)]
      simp only [PMF.pure_map]
    · rw [PMF.pure_map]

end SeedEngine.Setup.Proof.Feed
