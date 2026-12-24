import Sylvanite.Spec.Math.Nizk.RomSound
import Sylvanite.Proof.Math.Nizk.RomSoundPot
import Sylvanite.Proof.Math.Nizk.RomSoundDet
import Sylvanite.Proof.Math.Nizk.Natural
import Sylvanite.Proof.Math.Nizk.RomZkDefs
/-!
Straight-line knowledge soundness of the compiled proof in the random-oracle model.
-/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Nizk
open Privacy
variable {St Wit Coins Msg Part Leaf X D : Type} [DecidableEq (Q St Msg Leaf D)]

/-! ### Late digests, the potential, and knowledge soundness -/

/-- The digests in an entry of the log. -/
def entryDigests : (Σ q, Ans St Msg Leaf D X q) → List D
  | ⟨.inl q, d⟩ => d :: q.refs
  | ⟨.inr (.chal _ h), _⟩ => [h]
  | ⟨.inr (.query h _), _⟩ => [h]

/-- Some hash value had already occurred in the log, or occurs in its own input. -/
def Late : NLog St Msg Leaf D X → Prop
  | [] => False
  | ⟨.inl q, d⟩ :: L => Late L ∨ d ∈ q.refs ++ L.flatMap entryDigests
  | ⟨.inr _, _⟩ :: L => Late L

omit [DecidableEq (Q St Msg Leaf D)] in
theorem length_digests (L : NLog St Msg Leaf D X) :
    (L.flatMap entryDigests).length ≤ 3 * L.length := by
  induction L with
  | nil => simp
  | cons e L ih =>
    have : (entryDigests e).length ≤ 3 := by
      rcases e with ⟨q | (_ | _), d⟩
      · exact Nat.succ_le_succ (length_refs q)
      all_goals simp [entryDigests]
    rw [List.flatMap_cons, List.length_append, List.length_cons]; omega

theorem hashes_mem {L : NLog St Msg Leaf D X} {q c d} (h : hashes L q = some c)
    (hd : d ∈ c :: q.refs) : d ∈ L.flatMap entryDigests :=
  List.mem_flatMap.2 ⟨_, List.of_mem_dlookup h, hd⟩

theorem streams_chal_mem {L : NLog St Msg Leaf D X} {i h x} (e : streams L (.chal i h) = some x) :
    h ∈ L.flatMap entryDigests :=
  List.mem_flatMap.2 ⟨_, List.of_mem_dlookup e, by simp [entryDigests]⟩

theorem streams_query_mem {L : NLog St Msg Leaf D X} {i h x}
    (e : streams L (.query h i) = some x) : h ∈ L.flatMap entryDigests :=
  List.mem_flatMap.2 ⟨_, List.of_mem_dlookup e, by simp [entryDigests]⟩

theorem inj_of_not_late {L : NLog St Msg Leaf D X} (h : ¬ Late L) : (hashes L).Inj := by
  induction L with
  | nil => intro q q' d e; cases e
  | cons e L ih =>
    rcases e with ⟨q₀ | q₀, d₀⟩
    · simp only [Late, not_or, List.mem_append] at h
      intro q q' d e e'
      by_cases h1 : q = q₀ <;> by_cases h2 : q' = q₀
      · rw [h1, h2]
      · rw [h1, hashes_cons_self] at e
        rw [hashes_cons_ne _ _ h2] at e'
        cases e
        exact absurd (hashes_mem e' (by simp)) h.2.2
      · rw [h2, hashes_cons_self] at e'
        rw [hashes_cons_ne _ _ h1] at e
        cases e'
        exact absurd (hashes_mem e (by simp)) h.2.2
      · rw [hashes_cons_ne _ _ h1] at e
        rw [hashes_cons_ne _ _ h2] at e'
        exact ih h.1 _ _ _ e e'
    · rw [hashes_cons_inr]; exact ih h

theorem grows_cons {L : NLog St Msg Leaf D X} {q} {d : D} (hq : hashes L q = none)
    (hd : d ∉ q.refs ++ L.flatMap entryDigests) :
    Grows (hashes L) (hashes (⟨.inl q, d⟩ :: L)) d := by
  simp only [List.mem_append, not_or] at hd
  refine ⟨fun q' c e => ?_, fun q' c e hc => ?_, fun q' c e => ?_⟩
  · rwa [hashes_cons_ne _ _ (by rintro rfl; simp [hq] at e)]
  · by_cases h : q' = q
    · rw [h, hashes_cons_self] at e; cases e; exact absurd rfl hc
    · rwa [hashes_cons_ne _ _ h] at e
  · by_cases h : q' = q
    · rw [h]; exact hd.1
    · rw [hashes_cons_ne _ _ h] at e
      exact fun hm => hd.2 (hashes_mem e (by simp [hm]))

variable [Fintype X] [Nonempty X] [Fintype D] [Nonempty D] [DecidableEq D]
  {P : Iop St Wit Coins Msg Part Leaf X} {Rel : St → Wit → Prop} {ε : ℕ → ℝ≥0∞} {a : ℕ}

/-- The log holds an accepting run of the verifier whose extracted witness is wrong. -/
def Bad (r : Rbr P Rel ε a) (L : NLog St Msg Leaf D X) : Prop :=
  ∃ st π, L.evalLog (P.verify romOracle st π) = some true ∧ ¬ Rel st (extract r L st π)

/-- The challenge streams of the log, completed by the table `g`. -/
noncomputable def complete (n : ℕ) (S : XQ D → Option X) (g : Fin n × D → X) (i : ℕ) (h : D) : X :=
  if hi : i < n then (S (.chal i h)).getD (g (⟨i, hi⟩, h)) else Classical.arbitrary X

/-- Some transcript in the table ends in a bad challenge. -/
def WinRound (r : Rbr P Rel ε a) (H : HTab St Msg Leaf D) (xf : ℕ → D → X) (h : D) : Prop :=
  ∃ st rt ms xs, Chain H xf st rt ms xs h ∧ xs.length < P.n ∧
    r.bad st (committedIn H P.logN rt) ms xs (xf xs.length h)

/-- The query stream `x` after a full transcript hits only a set of at most `a` positions. -/
def WinQuery (P : Iop St Wit Coins Msg Part Leaf X) (a : ℕ) (H : HTab St Msg Leaf D)
    (xf : ℕ → D → X) (h : D) (x : X) : Prop :=
  ∃ st rt ms xs, Chain H xf st rt ms xs h ∧ xs.length = P.n ∧
    (P.agree st (committedIn H P.logN rt) ms xs).card ≤ a ∧ P.grind x = true ∧
    ∃ S, P.pos x = some S ∧ ∀ i ∈ S, i ∈ P.agree st (committedIn H P.logN rt) ms xs

def Win (r : Rbr P Rel ε a) (L : NLog St Msg Leaf D X) (g : Fin P.n × D → X) : Prop :=
  ∃ h, WinRound r (hashes L) (complete P.n (streams L) g) h ∨
    ∃ s x, streams L (.query h s) = some x ∧
      WinQuery P a (hashes L) (complete P.n (streams L) g) h x

/-- The potential: the chance, over the challenge streams not yet asked, that the log is lost. -/
noncomputable def pot (r : Rbr P Rel ε a) (L : NLog St Msg Leaf D X) : ℝ≥0∞ :=
  Pr (U (Fin P.n × D → X)) fun g => Late L ∨ Win r L g

theorem pot_le_one (r : Rbr P Rel ε a) (L : NLog St Msg Leaf D X) : pot r L ≤ 1 := Pr_le_one ..

theorem pot_late (r : Rbr P Rel ε a) {L : NLog St Msg Leaf D X} (h : Late L) : pot r L = 1 := by
  simp only [pot, h, true_or, Pr_true]

theorem pot_nil (r : Rbr P Rel ε a) : pot r ([] : NLog St Msg Leaf D X) = 0 := by
  rw [pot, ← Pr_false (U (Fin P.n × D → X))]
  congr 1; funext g
  refine propext ⟨?_, False.elim⟩
  rintro (h | ⟨h, ⟨_, _, _, _, c, _⟩ | ⟨_, _, e, _⟩⟩)
  · exact h
  · obtain ⟨_, e, _⟩ := c.last; cases e
  · cases e

theorem pot_bad (r : Rbr P Rel ε a) {l g : ℕ} (hp : PosOk P.grind P.pos P.logN l g)
    {L : NLog St Msg Leaf D X} (h : Bad r L) : 1 ≤ pot r L := by
  obtain ⟨st, π, hv, hr⟩ := h
  rw [← Pr_true (U (Fin P.n × D → X))]
  refine Pr_mono _ fun g _ _ => ?_
  by_cases hl : Late L
  · exact .inl hl
  right
  rw [evalLog_verify] at hv
  obtain ⟨h₀, h₁, h, xs, x, S, e0, e1, e2, e3, e4, e5, e6, e7, e8⟩ :=
    verify_opened P (H := hashes L) (Xt := streams L) (fun x S e => (hp.shape x S e).2.2) hv
  have c : Chain (hashes L) (complete P.n (streams L) g) st π.rt π.msgs xs h := by
    simpa using replay_chain (n := P.n) (fun i hi h x e => by simp [complete, hi, e])
      (.base e0 e1) (by simp [e6]) e2
  have hx : loggedChallenges L st π = xs := by simp [loggedChallenges, e0, e1, e2]
  have hlen : xs.length = P.n := c.length_eq ▸ e6
  by_cases hb : ∃ i x, xs[i]? = some x ∧
      r.bad st (committedIn (hashes L) P.logN π.rt) (π.msgs.take i) (xs.take i) x
  · obtain ⟨i, y, hy, hb⟩ := hb
    obtain ⟨h', c', rfl⟩ := c.take hy
    have hi : i < xs.length := (List.getElem?_eq_some_iff.1 hy).1
    have : (xs.take i).length = i := by simp; omega
    exact ⟨h', .inl ⟨st, π.rt, _, _, c', by omega, by rwa [this]⟩⟩
  · push Not at hb
    refine ⟨h, .inr ⟨_, x, e3, st, π.rt, _, _, c, hlen,
      r.last _ _ _ _ e6 hlen e7 hb (by rwa [extract, hx] at hr), e4, S, e5, fun i hi => ?_⟩⟩
    obtain ⟨p, ho⟩ := e8 i hi
    simp only [Iop.agree, Finset.mem_filter, Finset.mem_range]
    exact ⟨(hp.shape x S e5).2.2 i hi, p, committedIn_eq (inj_of_not_late hl) ho⟩

variable {εm : ℝ≥0∞}

theorem winRound_fresh (r : Rbr P Rel ε a) (hε : ∀ i < P.n, ε i ≤ εm) {H : HTab St Msg Leaf D}
    (hi : H.Inj) {S : XQ D → Option X} {q d} (hq : H q = some d)
    (hS : ∀ i, S (.chal i d) = none) :
    Pr (U (Fin P.n × D → X)) (fun g => WinRound r H (complete P.n S g) d) ≤ εm := by
  have depth : ∀ {xf : ℕ → D → X} {st rt ms xs}, Chain H xf st rt ms xs d →
      xs.length = q.depth := fun c => by
    obtain ⟨q', e, e'⟩ := c.last
    rw [← e', hi _ _ _ e hq]
  by_cases hn : q.depth < P.n
  · refine Pr_U_pi_le (⟨q.depth, hn⟩, d) fun g => ?_
    by_cases hex : ∃ x, WinRound r H (complete P.n S (Function.update g (⟨q.depth, hn⟩, d) x)) d
    · obtain ⟨x₀, st, rt, ms, xs, c, hl, -⟩ := hex
      refine le_trans (Pr_mono _ fun x _ hw => ?_)
        ((r.round st (committedIn H P.logN rt) ms xs c.length_eq hl).trans (hε _ hl))
      obtain ⟨st', rt', ms', xs', c', -, hb⟩ := hw
      have hd := depth c'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := c.unique hi (c'.congr fun i hi => by
        funext h
        simp only [complete]
        split
        · rw [Function.update_of_ne, Function.update_of_ne] <;>
          · intro e; simp [Fin.ext_iff] at e; omega
        · rfl)
      simpa [complete, hd, hn, hS] using hb
    · exact (Pr_mono _ fun x _ hw => hex ⟨x, hw⟩).trans (by rw [Pr_false]; simp)
  · refine (Pr_mono _ fun g _ hw => ?_).trans (by rw [Pr_false]; simp)
    obtain ⟨_, _, _, _, c, hl, -⟩ := hw
    exact hn (depth c ▸ hl)

theorem winQuery_fresh {l g : ℕ} (hp : PosOk P.grind P.pos P.logN l g) {H : HTab St Msg Leaf D}
    (hi : H.Inj) (xf : ℕ → D → X) (h : D) :
    Pr (U X) (WinQuery P a H xf h) ≤ epsQuery (2 ^ P.logN) l a g := by
  by_cases hex : ∃ x, WinQuery P a H xf h x
  · obtain ⟨_, st, rt, ms, xs, c, -, ha, -⟩ := hex
    refine le_trans (Pr_mono _ fun x _ hw => ?_) (hp.query_le ha)
    obtain ⟨_, _, _, _, c', -, -, hw⟩ := hw
    obtain ⟨rfl, rfl, rfl, rfl⟩ := c.unique hi c'
    exact hw
  · exact (Pr_mono _ fun x _ hw => hex ⟨x, hw⟩).trans (by rw [Pr_false]; simp)

/-- One fresh query raises the mean potential by at most `εm + 3 (|L| + 1) / |D|`. -/
theorem pot_step (r : Rbr P Rel ε a) {l g : ℕ} (hp : PosOk P.grind P.pos P.logN l g)
    (hε : ∀ i < P.n, ε i ≤ εm) (hq : epsQuery (2 ^ P.logN) l a g ≤ εm)
    (L : NLog St Msg Leaf D X) (q) (hf : L.get q = none) :
    Ex (unif (Ans St Msg Leaf D X) q) (fun x => pot r (⟨q, x⟩ :: L))
      ≤ pot r L + (εm + (3 * (L.length + 1) : ℕ) / (Fintype.card D : ℝ≥0∞)) := by
  classical
  by_cases hl : Late L
  · rw [pot_late r hl]
    exact ((Ex_mono _ fun _ => pot_le_one ..).trans (Ex_const _ 1).le).trans le_self_add
  rcases q with q | (⟨i, h⟩ | ⟨h, s⟩)
  · show Ex (U D) (fun d => pot r (⟨.inl q, d⟩ :: L)) ≤ _
    set B := q.refs ++ L.flatMap entryDigests with hB
    have hcard : B.toFinset.card ≤ 3 * (L.length + 1) := by
      have := List.toFinset_card_le B
      have := length_refs q
      have := length_digests L
      simp only [hB, List.length_append] at *; omega
    refine (Ex_mono _ (g := fun d => (pot r L + εm) + if d ∈ B.toFinset then 1 else 0)
      fun d => ?_).trans ?_
    · by_cases hd : d ∈ B
      · rw [if_pos (by simpa using hd)]
        exact (pot_le_one ..).trans le_add_self
      rw [if_neg (by simpa using hd), add_zero]
      have G := grows_cons (L := L) hf hd
      have hl' : ¬ Late (⟨.inl q, d⟩ :: L : NLog St Msg Leaf D X) := fun h => h.elim hl hd
      have hd' : d ∉ L.flatMap entryDigests := fun h => hd (List.mem_append_right _ h)
      refine le_trans (Pr_mono _ fun g _ hw => ?_) ((Pr_or _ _ _).trans (add_le_add le_rfl
        (winRound_fresh r hε (inj_of_not_late hl') (S := streams L) (hashes_cons_self L q d)
          fun i => Option.eq_none_iff_forall_ne_some.2 fun x e => hd' (streams_chal_mem e))))
      obtain ⟨h, hw⟩ := hw.resolve_left hl'
      rw [streams_cons_inl] at hw
      by_cases hh : h = d
      · subst hh
        rcases hw with hw | ⟨_, _, e, _⟩
        · exact .inr hw
        · exact absurd (streams_query_mem e) hd'
      · refine .inl (.inr ⟨h, ?_⟩)
        rcases hw with ⟨st, rt, ms, xs, c, hw⟩ | ⟨s, x, e, st, rt, ms, xs, c, hw⟩
        · rw [G.committed (G.root_ne c)] at hw
          exact .inl ⟨st, rt, ms, xs, G.chain c hh, hw⟩
        · rw [G.committed (G.root_ne c)] at hw
          exact .inr ⟨s, x, e, st, rt, ms, xs, G.chain c hh, hw⟩
    · rw [Ex_add, Ex_const, add_assoc]
      gcongr
      refine le_trans (le_of_eq ?_) (Pr_mem_le _ _ hcard)
      rw [Pr_eq_Ex]; congr!
  · show Ex (U X) (fun x => pot r (⟨.inr (.chal i h), x⟩ :: L)) ≤ _
    refine le_trans (le_of_eq ?_) le_self_add
    have hf' : streams L (.chal i h) = none := hf
    have hs : ∀ (x : X) h' s, streams (⟨.inr (.chal i h), x⟩ :: L) (.query h' s) =
        streams L (.query h' s) := fun x h' s => streams_cons_ne _ _ (by simp)
    by_cases hi : i < P.n
    · rw [pot, Pr_resample (⟨i, hi⟩, h)]
      congr 1; funext x
      have : ∀ g, complete P.n (streams (⟨.inr (.chal i h), x⟩ :: L)) g =
          complete P.n (streams L) (Function.update g (⟨i, hi⟩, h) x) := fun g => by
        funext j h'
        simp only [complete]
        split
        · by_cases e : j = i ∧ h' = h
          · obtain ⟨rfl, rfl⟩ := e
            simp [streams_cons_self, hf']
          · rw [streams_cons_ne _ _ (by simpa using e), Function.update_of_ne]
            simpa [Fin.ext_iff] using e
        · rfl
      simp only [pot, Win, Late, hashes_cons_inr, hs, this]
    · rw [← Ex_const (U X) (pot r L)]
      congr 1; funext x
      have : complete P.n (streams (⟨.inr (.chal i h), x⟩ :: L)) = complete P.n (streams L) := by
        funext g j h'
        simp only [complete]
        split
        · rw [streams_cons_ne _ _ (by simp; omega)]
        · rfl
      simp only [pot, Win, Late, hashes_cons_inr, hs, this]
  · show Ex (U X) (fun x => pot r (⟨.inr (.query h s), x⟩ :: L)) ≤ _
    refine (Ex_mono _ (g := fun x => pot r L + Pr (U (Fin P.n × D → X)) fun g =>
      WinQuery P a (hashes L) (complete P.n (streams L) g) h x) fun x => ?_).trans ?_
    · refine le_trans (Pr_mono _ fun g _ hw => ?_) (Pr_or _ _ _)
      have : complete P.n (streams (⟨.inr (.query h s), x⟩ :: L)) = complete P.n (streams L) := by
        funext g j h'
        simp only [complete]
        split
        · rw [streams_cons_ne _ _ (by simp)]
        · rfl
      obtain ⟨h', hw⟩ := hw.resolve_left hl
      rw [hashes_cons_inr, this] at hw
      rcases hw with hw | ⟨s', x', e, hw⟩
      · exact .inl (.inr ⟨h', .inl hw⟩)
      · by_cases e' : h' = h ∧ s' = s
        · obtain ⟨rfl, rfl⟩ := e'
          rw [streams_cons_self] at e
          cases e
          exact .inr hw
        · rw [streams_cons_ne _ _ (by simpa using e')] at e
          exact .inl (.inr ⟨h', .inr ⟨s', x', e, hw⟩⟩)
    · rw [Ex_add, Ex_const, Ex_Pr_comm]
      gcongr
      exact (((Ex_mono _ fun g => winQuery_fresh hp (inj_of_not_late hl) _ h).trans
        (Ex_const _ _).le).trans hq).trans le_self_add

/-- Knowledge soundness in the random-oracle model. After `T` queries of any program, the chance that at some
time the log held an accepting run of the verifier with a wrong extracted witness is at most
`T εm + 3 T² / |D|`, where `εm` bounds every round error and the error `epsQuery` of the query phase. -/
theorem sound_rom (r : Rbr P Rel ε a) {l g : ℕ} (hp : PosOk P.grind P.pos P.logN l g)
    (hε : ∀ i < P.n, ε i ≤ εm) (hq : epsQuery (2 ^ P.logN) l a g ≤ εm)
    {α : Type} {c : Comp (Q St Msg Leaf D) (Ans St Msg Leaf D X) α} {T : ℕ} (hc : c.QBound T) :
    Pr (c.run (ro (unif (Ans St Msg Leaf D X))) []) (fun o => ∃ L, L <:+ o.2 ∧ Bad r L)
      ≤ T * εm + 3 * T ^ 2 / (Fintype.card D : ℝ≥0∞) := by
  refine (ever_le _ (fun _ => 1) (pot r) (Bad r) T (εm + 3 * T / (Fintype.card D : ℝ≥0∞))
    (fun _ => pot_bad r hp) (pot_le_one r) (fun L q hw hf => ?_) hc [] (by simp [logWeight])
    fun L hL hb => ?_).trans (le_of_eq ?_)
  · refine (pot_step r hp hε hq L q hf).trans ?_
    have : L.length + 1 ≤ T := by simpa [logWeight] using hw
    rw [Nat.cast_one, one_mul, Nat.cast_mul, Nat.cast_ofNat]
    gcongr
  · have := pot_bad r hp hb
    rw [List.suffix_nil.1 hL, pot_nil] at this
    simp at this
  · rw [pot_nil, zero_add, mul_add, div_eq_mul_inv, div_eq_mul_inv]; ring

end Sylvanite.Nizk
