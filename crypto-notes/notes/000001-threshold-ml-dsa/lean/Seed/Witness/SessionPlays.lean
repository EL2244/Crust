import Seed.Proof.SessionTrueAlg
import Seed.Witness.SessionRun
/-! # After the session: the final table, votes and tests -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Witness.Session
open Classical Finset Common Seed.Uq Seed.Session Seed.Session.Frame
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col : Type} {A : Kinds} {k : ℕ} {Y α : Type}
  {w : Frame p Pr A K G Col k} [Fintype Pr] [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P]
  [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype Y] [Nonempty Y] {N B : ℕ} {ε η : ℝ}
  {proc : F → Pr} {g : Variant Y w} {rule : w.Rule} {real : Bool} {z : w.Draws Y} {σ : w.State} {M : Finset F} {s : S}

theorem step_free {b : w.Book} {x : w.Call} (h1 : (b.move x).seedTests = ∅) (h2 : (b.move x).tailTests = ∅) :
    b.step rule x = b.move x := if_pos (by simp [h1, h2])
theorem exposedIn_team (h : Team w proc M s) {X : Finset Pr} (hX : ∀ j ∈ M, proc j ∉ X) :
    w.exposedIn X (runOf' w proc M s) = ∅ := filter_eq_empty_iff.2 fun j _ ⟨x, hx, e⟩ => by
  simp only [joinsOf] at hx
  split_ifs at hx with hj
  · exact e ⟨proc j, hX j hj, (h.proc j hj).1, (h.proc j hj).2, (Option.some.inj hx).symm⟩
  · cases hx

/-- The root that party j signed becomes final. -/
def install (j : F) (k : w.Adversary Y α) (a : Held w) : w.Adversary Y α :=
  match a j with | some (_, .show t, _) => .ask (.fix t) fun _ => k | _ => k
theorem install_calls {mark : w.Call → Bool} (hm : ∀ t, mark (.fix t) = false) {n : ℕ} {k : w.Adversary Y α}
    (hk : k.Calls mark n) (j : F) (a : Held w) : (install j k a).Calls mark n := by
  unfold install
  split
  · exact ⟨by simp [hm], fun _ => by rw [hm]; exact hk⟩
  · exact hk
theorem install_runs (h : Team w proc M s) {t : w.τ.Root} {m} (ht : t.s = s)
    (hn : Net proc M σ (each M fun _ => (.sid s, .show t, fun _ => none, fun _ => none)) m) {j : F} (hj : j ∈ M)
    {k : w.Adversary Y α} {r} (hr : Runs (g.host rule real z) k { σ with fixed := [(t, true)] } r) :
    Runs (g.host rule real z) (install j k (each M fun _ => (.sid s, .show t, fun _ => none, fun _ => none))) σ r := by
  subst ht
  simp only [install, each, if_pos hj]
  refine Runs.ask ?_
  simp only [Variant.host, step]
  rw [if_pos (h.many.trans (card_le_card fun i hi => mem_filter.2 ⟨h.sub hi, h.sub hi,
    .inr ⟨proc i, (h.proc i hi).1, (h.proc i hi).2, hn.log i _ (if_pos hi)⟩⟩))]
  simpa [hn.book, hn.fixed] using hr

variable (r : w.τ.Run) (v : V) (κ : K)
/-- Each party of the list votes on the row v, and the adversary hashes the key that the vote shows into its pad. -/
def collect : List F → (F → p.Pair v) → ((F → p.Pair v) → w.Adversary Y α) → w.Adversary Y α
  | [], y, k => k y
  | j :: L, y, k => .ask (.vote r v j 0 (w.filed r j j).1) fun c => .ask (.hashPad r v j 0 (c.getD κ)) fun a =>
      collect L (Function.update y j a) k
theorem collect_calls {mark : w.Call → Bool} (c : ℕ) (hv : ∀ j, mark (.vote r v j 0 (w.filed r j j).1) = false)
    (hp : ∀ j κ, (mark (.hashPad r v j 0 κ)).toNat = c) {n : ℕ} {k : (F → p.Pair v) → w.Adversary Y α}
    (hk : ∀ y, (k y).Calls mark n) : ∀ (L : List F) y, (collect r v κ L y k).Calls mark (c * L.length + n)
  | [], y => by simpa [collect] using hk y
  | j :: L, y => by
    refine ⟨by simp [hv], fun r => ⟨by rw [hv, hp]; simp [mul_add]; omega, fun a => ?_⟩⟩
    rw [hv, hp]
    convert collect_calls c hv hp hk L _ using 1
    simp [mul_add]; omega
theorem collect_runs : ∀ (L : List F) (y : F → p.Pair v) (b : w.Book), b.seedTests = ∅ → b.tailTests = ∅ →
    ∃ b' : w.Book, b'.corrupt = b.corrupt ∧ b'.exposed = b.exposed ∧ b'.seedTests = ∅ ∧ b'.tailTests = ∅ ∧
      (∀ j, (r, v, j) ∈ b'.votes ↔ (r, v, j) ∈ b.votes ∨ j ∈ L) ∧ ∀ (k : (F → p.Pair v) → w.Adversary Y α) o,
        Runs (g.host rule real z) (k fun j => if j ∈ L then truePairs z r j 0 v else y j) { σ with book := b' } o →
          Runs (g.host rule real z) (collect r v κ L y k) { σ with book := b } o
  | [], y, b, h1, h2 => ⟨b, rfl, rfl, h1, h2, by simp, fun _ _ h => by simpa [collect] using h⟩
  | j :: L, y, b, h1, h2 => by
    obtain ⟨b', a1, a2, a3, a4, a5, hr⟩ := collect_runs L (Function.update y j (truePairs z r j 0 v))
      ((b.move (.vote r v j 0 (w.filed r j j).1)).move (.hashPad r v j 0 (trueKey z r v j 0))) h1 h2
    refine ⟨b', a1, a2, a3, a4, fun i => ?_, fun k o h => Runs.ask (Runs.ask ?_)⟩
    · rw [a5]
      simp only [Book.move, mem_insert, Prod.mk.injEq, true_and, List.mem_cons]
      tauto
    · have s1 : b.step rule (.vote r v j 0 (w.filed r j j).1) =
          b.move (.vote r v j 0 (w.filed r j j).1) := step_free h1 h2
      have e : ((g.host rule real z (.vote r v j 0 (w.filed r j j).1) { σ with book := b }).1 :
          Option K).getD κ = trueKey z r v j 0 := by
        simp [Variant.host, reply, step, s1, Book.move, derived, trueKey, secret]
      rw [e]
      simp only [Variant.host, step, s1]
      rw [step_free (x := .hashPad r v j 0 (trueKey z r v j 0))
        (b := b.move (.vote r v j 0 (w.filed r j j).1)) h1 h2]
      refine hr k o ?_
      convert h using 3 with i
      by_cases e : i = j
      · subst e; simp
      · simp [e]

variable {r v κ}
theorem test_step {b : w.Book} {u : U} (h1 : b.seedTests = ∅) (h2 : b.tailTests = ∅) : b.step rule (.testSeed r u) =
    if rule { b with seedTests := {(r, u)} } r (p.row u) false then { b with seedTests := {(r, u)} } else b := by
  simp [Book.step, Book.move, h1, h2]

/-- The true values after an honest session are the dealers' own. -/
theorem value_eq (hw : w.Ok N B ε η) (h : Team w proc M s) {m : F → Member p w.τ} {L}
    (h1 : ∀ j ∈ M, σ.mem (proc j) = m j) (h2 : ∀ π, (∀ j ∈ M, π ≠ proc j) → σ.mem π = {})
    (hm : ∀ j ∈ M, (m j).held = heldOf z (runOf' w proc M s) M j ∧ (m j).joins = joinsOf w proc M) (v : V) :
    value σ (runOf' w proc M s) (countedOf z (runOf' w proc M s) M, L) v 0 =
      (through (w.base.low (p.T s) M) (fun i => truePairs z (runOf' w proc M s) i 0 v) 0).1 := by
  set r := runOf' w proc M s
  have hd : dom (p := p) r.1 (countedOf z r M) = M := by
    ext j
    rw [mem_dom]
    exact ⟨fun a => by by_contra b; simp [countedOf, b] at a, fun a => ⟨h.sub a, by simp [countedOf, a]⟩⟩
  have hr : ∀ j ∈ M, ∀ i ∈ M, (σ.mem (proc j)).held i =
      some (hdealing z r i, some (hshare z r i (w.point (proc j))).1) := fun j hj i hi => by
    rw [h1 j hj, (hm j hj).1, (h.proc j hj).2]; exact if_pos hi
  have ht : ∀ i ∈ M, truth σ r (countedOf z r M, L) i 0 = (hshare z r i 0).1 := fun i hi => by
    have hp := poly_row (z := z) hw h.members.ge h.many hi
    have ex : ∃ c, ∀ π y, (w.attempt π, (σ.mem π).joins) = r → (σ.mem π).held i = some (hdealing z r i, some y) →
        y = at' (p.f r.1) c (w.point π) := by
      obtain ⟨c, hc⟩ := hp
      refine ⟨c, fun π y e1 e2 => ?_⟩
      by_cases hπ : ∀ j ∈ M, π ≠ proc j
      · rw [h2 π hπ] at e2; cases e2
      · simp only [not_forall, not_not] at hπ
        obtain ⟨j, hj, rfl⟩ := hπ
        rw [hr j hj i hi] at e2
        exact (Option.some.inj (Prod.mk.inj (Option.some.inj e2)).2).symm.trans (hc _)
    have hf : p.f r.1 + 1 ≤ #M := (hw.lt s).trans_le h.many
    simp only [truth, countedOf, if_pos hi, Option.map_some, Option.getD_some]
    rw [← through_poly hp hf 0, ← through_poly (g := at' (p.f r.1) _) ⟨_, fun _ => rfl⟩ hf 0]
    refine through_congr (fun j hj => ?_) 0
    have := family_at ex (ρ := proc j) (j := j) (if_pos hj) (h.sub hj)
      (by rw [h1 j hj, (hm j hj).2, (h.proc j hj).1]) (h.proc j hj).2 (hr j hj i hi)
    rwa [(h.proc j hj).2] at this
  rw [value, Frame.column, hd]
  exact congrArg Prod.fst ((through_map (w.base.low (p.T s) M)
    (LinearMap.proj (R := F) (φ := p.Pair) v) _ 0).symm.trans
    (through_congr (fun i hi => by
      rw [ht i ((hw.low _ _ h.many).1 hi), hshare_zero]; rfl) 0))

variable (proc M s) in
/-- The session of M, a final root, votes of the parties in L on the row of u, and then k on their pads. -/
def voted (j : F) (u : U) (κ : K) (L : Finset F) (k : (F → p.Pair (p.row u)) → w.Adversary Y α) : w.Adversary Y α :=
  session proc M s (install j (collect (runOf' w proc M s) (p.row u) κ L.toList 0 k))
theorem voted_runs (hw : w.Ok N B ε η) (hf : AllFind w) (h : Team w proc M s) {j : F} (hj : j ∈ M) (u : U) (κ : K)
    (L : Finset F) : ∃ (σ : w.State) (t : w.τ.Root) (D : w.Record), σ.fixed = [(t, true)] ∧
      σ.record (runOf' w proc M s) = some D ∧ σ.book.seedTests = ∅ ∧ σ.book.tailTests = ∅ ∧ σ.book.exposed = ∅ ∧
      σ.book.corrupt = ∅ ∧ (∀ i, (runOf' w proc M s, p.row u, i) ∈ σ.book.votes ↔ i ∈ L) ∧
      (∀ b, value { σ with book := b } (runOf' w proc M s) D (p.row u) 0 = (through (w.base.low (p.T s) M)
        (fun i => truePairs z (runOf' w proc M s) i 0 (p.row u)) 0).1) ∧
      ∀ (k : (F → p.Pair (p.row u)) → w.Adversary Y α) o, Runs (g.host rule real z)
        (k fun i => if i ∈ L then truePairs z (runOf' w proc M s) i 0 (p.row u) else 0) σ o →
        Runs (g.host rule real z) (voted proc M s j u κ L k) {} o := by
  obtain ⟨σ, t, m, Fl, hn, ht, hD, hm, r1⟩ :=
    session_runs (α := α) (g := g) (rule := rule) (real := real) (z := z) hw hf h
  obtain ⟨b, a1, a2, a3, a4, a5, r2⟩ := collect_runs (α := α) (g := g) (rule := rule) (real := real) (z := z)
    (σ := { σ with fixed := [(t, true)] }) (runOf' w proc M s) (p.row u) κ L.toList 0 σ.book (by rw [hn.book])
    (by rw [hn.book])
  refine ⟨{ σ with fixed := [(t, true)], book := b }, t, _, rfl, hD, a3, a4, a2.trans (by rw [hn.book]),
    a1.trans (by rw [hn.book]), fun i => by simp [a5, hn.book],
    fun _ => value_eq hw h hn.mem hn.rest (fun j hj => ⟨(hm j hj).1, (hm j hj).2.1⟩) _,
    fun k o e => r1 _ o (install_runs h ht hn hj (r2 k o (by simpa only [mem_toList, Pi.zero_apply] using e)))⟩
theorem voted_calls {mark : w.Call → Bool} (h1 : ∀ π x, mark (.round π x) = false) (h2 : ∀ t, mark (.fix t) = false)
    (h3 : ∀ r v j h c, mark (.vote r v j h c) = false) (c : ℕ)
    (h4 : ∀ r v j h κ, (mark (.hashPad r v j h κ)).toNat = c) {j u κ L n}
    {k : (F → p.Pair (p.row u)) → w.Adversary Y α} (hk : ∀ y, (k y).Calls mark n) :
    (voted proc M s j u κ L k).Calls mark (c * #L + n) :=
  session_calls h1 fun a => install_calls h2
    (L.length_toList ▸ collect_calls _ _ _ c (fun _ => h3 ..) (fun _ _ => h4 ..) hk _ _) _ a

/-- After an honest session and the votes of L, a table is final with the flag true, and a test of the seed is answered
exactly if L has fewer than T parties. -/
theorem test_answered (hw : w.Ok N B ε η) (hf : AllFind w) (h : Team w proc M s) {j : F} (hj : j ∈ M) (u : U) (κ : K)
    {L : Finset F} (hL : L ⊆ p.committee s) (real : Bool) :
    play (Y := Y) Safe real (voted proc M s j u κ L fun _ =>
        .ask (.testSeed (runOf' w proc M s) u) fun y => .ret y.isSome)
      (fun b _ σ => (∃ t, (t, true) ∈ σ.fixed) ∧ (b = true ↔ #L < p.T s)) = 1 := by
  rw [play_same]
  refine (chance_of_runs (G := fun _ => True) fun z => ?_).trans share_true
  obtain ⟨σ, t, D, a1, a2, a3, a4, a5, a6, a7, -, hr⟩ := voted_runs (α := Bool) (g := same Y w) (rule := Safe)
    (real := real) (z := z) hw hf h hj u κ L
  refine ⟨(_, _), hr _ _ (Runs.ask (Runs.ret ..)), iff_true_intro ⟨⟨t, by simp [Variant.host, step, a1]⟩, ?_⟩⟩
  have e : Safe { σ.book with seedTests := {(runOf' w proc M s, u)} } (runOf' w proc M s) (p.row u) false ↔
      #L < p.T s := by
    simp only [Safe, a5, a6, a7, exposedIn_team h (X := ∅) (by simp), Bool.false_eq_true, if_false, card_empty,
      Nat.zero_le, true_and, notMem_empty, false_or]
    rw [filter_mem_eq_inter, inter_eq_right.2 hL]
  simp only [Variant.host, step, reply, a2, test_step a3 a4]
  by_cases hs : #L < p.T s
  · rw [if_pos (e.2 hs)]; simp [hs]
  · rw [if_neg (mt e.1 hs)]; simp [hs, a3]

/-- Safe, but with T corrupt parties and voters allowed. -/
def OneVoteMore (b : w.Book) (r : w.τ.Run) (v : V) (tail : Bool) : Prop :=
  #(w.exposedIn (if tail then b.exposedTail else b.exposed) r) ≤ p.f r.1 ∧ #{j ∈ p.committee r.1 |
    p.party r.1 j ∈ b.corrupt ∨ j ∈ w.exposedIn b.exposed r ∨ (r, v, j) ∈ b.votes} ≤ p.T r.1
variable (proc M s) in
/-- The base votes. Its pads give P(0), whose hash the adversary compares with the tested seed. -/
def fromVotes (j : F) (u : U) (κ : K) : w.Adversary Y Bool := voted proc M s j u κ (w.base.low (p.T s) M) fun y =>
  .ask (.testSeed (runOf' w proc M s) u) fun a => .ask (.hashSeed (runOf' w proc M s) u
    (through (w.base.low (p.T s) M) y 0).1.1) fun c => .ret (decide (a = some c))
theorem fromVotes_calls (hw : w.Ok N B ε η) (h : Team w proc M s) (j : F) (u : U) (κ : K) (mark : w.Call → Bool)
    (c n : ℕ) (h1 : ∀ π x, mark (.round π x) = false) (h2 : ∀ t, mark (.fix t) = false)
    (h3 : ∀ r v j h c, mark (.vote r v j h c) = false) (h4 : ∀ r v j h κ, (mark (.hashPad r v j h κ)).toNat = c)
    (h5 : ∀ r u, mark (.testSeed r u) = false) (h6 : ∀ r u y, (mark (.hashSeed r u y)).toNat = n) :
    (fromVotes (Y := Y) proc M s j u κ).Calls mark (c * p.T s + n) :=
  (hw.low _ _ h.many).2 ▸ voted_calls h1 h2 h3 c h4 fun y => by simp [Prog.Calls, h5, h6]
theorem fromVotes_play (hw : w.Ok N B ε η) (hf : AllFind w) (h : Team w proc M s) {j : F} (hj : j ∈ M) (u : U) (κ : K)
    (real : Bool) : play (w := w) (Y := Y) OneVoteMore real (fromVotes proc M s j u κ) (fun b _ _ => b = true) =
      share fun z : w.Draws Y => real = true ∨ z.freshSeed (runOf' w proc M s) u = z.seed (runOf' w proc M s) u
        (through (w.base.low (p.T s) M) (fun i => truePairs z (runOf' w proc M s) i 0 (p.row u)) 0).1.1 := by
  set r := runOf' w proc M s
  refine (play_same OneVoteMore real _ _).trans (chance_of_runs fun z => ?_)
  obtain ⟨σ, t, D, a1, a2, a3, a4, a5, a6, a7, a8, hr⟩ := voted_runs (α := Bool) (g := same Y w)
    (rule := OneVoteMore) (real := real) (z := z) hw hf h hj u κ (w.base.low (p.T s) M)
  obtain ⟨l1, l2⟩ := hw.low _ _ h.many
  refine ⟨(_, _), hr _ _ (Runs.ask (Runs.ask (Runs.ret ..))), ?_⟩
  have e : OneVoteMore { σ.book with seedTests := {(r, u)} } r (p.row u) false := by
    simp only [OneVoteMore, r, a5, a6, a7, exposedIn_team h (X := ∅) (by simp), Bool.false_eq_true, if_false,
      card_empty, Nat.zero_le, true_and, notMem_empty, false_or]
    rw [filter_mem_eq_inter, inter_eq_right.2 (l1.trans h.sub), l2]
  have hv := a8 σ.book
  rw [through_congr (y' := fun i => truePairs z r i 0 (p.row u)) fun i hi => if_pos hi]
  have hs := (test_step (rule := OneVoteMore) (r := runOf' w proc M s) (u := u) a3 a4).trans (if_pos e)
  simp only [Variant.host, step, reply, a2, hs, decide_eq_true_eq]
  cases real <;> simp [hv, r]
theorem fromVotes_gap (hw : w.Ok N B ε η) (hf : AllFind w) (h : Team w proc M s) {j : F} (hj : j ∈ M) (u : U) (κ : K) :
    1 - 1 / Fintype.card Y ≤
      |play (w := w) (Y := Y) OneVoteMore true (fromVotes proc M s j u κ) (fun b _ _ => b = true) -
      play (w := w) (Y := Y) OneVoteMore false (fromVotes proc M s j u κ) fun b _ _ => b = true| := by
  set r := runOf' w proc M s
  let y (z : w.Draws Y) : p.Head := (through (w.base.low (p.T s) M) (fun i => truePairs z r i 0 (p.row u)) 0).1.1
  have key : ∀ real, play (w := w) (Y := Y) OneVoteMore real (fromVotes proc M s j u κ) (fun b _ _ => b = true) =
      share fun z : w.Draws Y => real = true ∨ z.freshSeed r u = z.seed r u (y z) := fromVotes_play hw hf h hj u κ
  have := Tree.card_meets_le (Ω := w.Draws Y) (fun z => z.freshSeed r u)
    (fun z g => { z with freshSeed := Function.update z.freshSeed r (Function.update (z.freshSeed r) u g) })
    (fun _ _ => by simp) (fun _ => by simp) (fun _ _ _ => by simp) univ (fun _ _ _ => mem_univ _)
    (fun z => {z.seed r u (y z)}) (fun _ _ _ => rfl) 1 (fun _ _ => by simp)
  simp only [mem_singleton, card_univ] at this
  have h2 : share (fun z : w.Draws Y => false = true ∨ z.freshSeed r u = z.seed r u (y z)) ≤ 1 / Fintype.card Y := by
    have h : (#{z : w.Draws Y | z.freshSeed r u = z.seed r u (y z)} : ℝ) * Fintype.card Y ≤
      1 * Fintype.card (w.Draws Y) := by exact_mod_cast this
    simp only [Bool.false_eq_true, false_or]
    unfold share
    rw [div_le_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos) (Nat.cast_pos.2 Fintype.card_pos)]
    convert h
  rw [key, key]
  simp only [true_or, share_true]
  exact le_trans (by linarith) (le_abs_self _)
end Seed.Witness.Session
