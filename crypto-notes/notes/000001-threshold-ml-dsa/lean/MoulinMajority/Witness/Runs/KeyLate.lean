import MoulinMajority.Witness.Runs.KeyValTop2
open MoulinMajority.Check
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (g : Oracles) (t : Task G) (S : Finset (Party G)) (own : Party G → OutputShares) (D₀ : Transcript G)

theorem lq_zero_fly (j : Party G) : ∃ m k, lq g t S own (keyQ t D₀) 0 j = .send m k ∧ m.echo = ∅ := ⟨_, _, rfl, rfl⟩

theorem lq_one_fly (j : Party G) : ∃ m k, lq g t S own (keyQ t D₀) 1 j = .send m k ∧ m.echo = t.parties ∧ m.spread = false := by
  refine ⟨_, _, rfl, rfl, rfl⟩

def walkLog {β : Type} : PostCommit G β → List (Broadcast G × (Party G → Vals)) → List Ask × PostCommit G β
  | p, [] => servedLog g p
  | p, (r, l) :: γ => match (servedLog g p).2 with
    | .send _ k => walkLog (k r l) γ
    | q => ([], q)

def heardAt (q₀ : Party G → PostCommit G (Option ReadyBatch)) (m : ℕ) (j : Party G) : Broadcast G × (Party G → Vals) :=
  ((lateView t S own (lq g t S own q₀ m)).broadcast, lateGot t S own (lq g t S own q₀ m) j)

theorem walkLog_append {β : Type} : ∀ (p : PostCommit G β) (γ : List (Broadcast G × (Party G → Vals))) (r : Broadcast G)
    (l : Party G → Vals), walkLog g p (γ ++ [(r, l)]) = match (walkLog g p γ).2 with
      | .send _ k => servedLog g (k r l)
      | q => ([], q)
  | p, [], r, l => by simp only [walkLog, List.nil_append]
  | p, (r', l') :: γ, r, l => by
    simp only [walkLog, List.cons_append]
    split
    · exact walkLog_append _ γ r l
    · rename_i h; simp

theorem lateAt_walk (q₀ : Party G → PostCommit G (Option ReadyBatch)) (j : Party G) : ∀ n,
    lateAt g t S own q₀ n j = walkLog g (q₀ j) ((List.range n).map fun m => heardAt g t S own q₀ m j)
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.map_singleton, walkLog_append, ← lateAt_walk q₀ j n]
    simp only [lateAt, heardAt]
    cases (lateAt g t S own q₀ n j).2 <;> rfl

theorem keyLate_pure {O Q : Type} {R : Q → Type} {α : Type} (a : α) : (pure a : PartySteps G O Q R α) = .done a := rfl

theorem walk_four_eq (D₀ : Transcript G) (i j : Party G) (γ0 γ1 a b γ3 : Broadcast G × (Party G → Vals)) {c1 oa ob : ℕ → Vals}
    (h1 : fit G.point t.parties t.f γ1.2 = some c1) (ha : fit G.point t.parties t.f a.2 = some oa)
    (hb : fit G.point t.parties t.f b.2 = some ob) :
    walkLog g (keyQ t D₀ i) [γ0, γ1, a, γ3] = walkLog g (keyQ t D₀ j) [γ0, γ1, b, γ3] := by
  simp only [walkLog, servedLog, keyQ, keygenFinish, openChecked, openBatched, listing, exchange, fitted, ask, PartySteps.bind_eq,
    PartySteps.bind, Functor.map, Function.comp, h1, ha, hb, Option.elim, keyLate_pure]

theorem walk_four_store (D₀ : Transcript G) (i : Party G) (γ0 γ1 a γ3 : Broadcast G × (Party G → Vals)) {c1 oa : ℕ → Vals}
    (h1 : fit G.point t.parties t.f γ1.2 = some c1) (ha : fit G.point t.parties t.f a.2 = some oa)
    (hnf : (walkLog g (keyQ t D₀ i) [γ0, γ1, a, γ3]).2 ≠ .fail) :
    ∃ key sh, (walkLog g (keyQ t D₀ i) [γ0, γ1, a, γ3]).1 = [.store key sh] ∧ key.committee = t.committee := by
  cases h3 : fit G.point t.parties t.f γ3.2 with
  | none =>
    exfalso; apply hnf
    simp only [walkLog, servedLog, keyQ, keygenFinish, openChecked, openBatched, listing, exchange, fitted, ask, PartySteps.bind_eq,
      PartySteps.bind, Functor.map, Function.comp, h1, ha, h3, Option.elim, keyLate_pure]
  | some c3 =>
    simp only [walkLog, servedLog, keyQ, keygenFinish, openChecked, openBatched, listing, exchange, fitted, ask, PartySteps.bind_eq,
      PartySteps.bind, Functor.map, Function.comp, h1, ha, h3, Option.elim, keyLate_pure] at hnf ⊢
    simp only [require] at hnf ⊢
    split_ifs at hnf ⊢
    · simp only [PartySteps.bind_eq, PartySteps.bind, storing, ask, exchange, servedLog]
      exact ⟨_, _, rfl, rfl⟩
    all_goals simp [PartySteps.bind, servedLog] at hnf

theorem walk_five_report (D₀ : Transcript G) (i : Party G) (γ0 γ1 a γ3 γ4 : Broadcast G × (Party G → Vals)) {c1 oa : ℕ → Vals}
    (h1 : fit G.point t.parties t.f γ1.2 = some c1) (ha : fit G.point t.parties t.f a.2 = some oa) {key : KeyInfo} {sh : OutputShares → Vals}
    (hs : (walkLog g (keyQ t D₀ i) [γ0, γ1, a, γ3]).1 = [.store key sh])
    (hnf : (walkLog g (keyQ t D₀ i) [γ0, γ1, a, γ3]).2 ≠ .fail) :
    (walkLog g (keyQ t D₀ i) [γ0, γ1, a, γ3, γ4]).1 = [.report key] := by
  cases h3 : fit G.point t.parties t.f γ3.2 with
  | none =>
    exfalso; apply hnf
    simp only [walkLog, servedLog, keyQ, keygenFinish, openChecked, openBatched, listing, exchange, fitted, ask, PartySteps.bind_eq,
      PartySteps.bind, Functor.map, Function.comp, h1, ha, h3, Option.elim, keyLate_pure]
  | some c3 =>
    simp only [walkLog, servedLog, keyQ, keygenFinish, openChecked, openBatched, listing, exchange, fitted, ask, PartySteps.bind_eq,
      PartySteps.bind, Functor.map, Function.comp, h1, ha, h3, Option.elim, keyLate_pure] at hnf hs ⊢
    simp only [require] at hnf hs ⊢
    split_ifs at hnf hs ⊢
    · simp only [PartySteps.bind_eq, PartySteps.bind, storing, ask, exchange, servedLog, List.cons.injEq, Ask.store.injEq,
        and_true] at hs ⊢
      obtain ⟨rfl, -⟩ := hs
      exact ⟨rfl, rfl⟩
    all_goals simp [PartySteps.bind, servedLog] at hnf

theorem fit_one_of (D₀ : Transcript G) (i : Party G) (γ0 γ1 : Broadcast G × (Party G → Vals))
    (hnf : (walkLog g (keyQ t D₀ i) [γ0, γ1]).2 ≠ .fail) : ∃ c1, fit G.point t.parties t.f γ1.2 = some c1 := by
  cases h1 : fit G.point t.parties t.f γ1.2 with
  | some c1 => exact ⟨c1, rfl⟩
  | none =>
    exfalso; apply hnf
    simp only [walkLog, servedLog, keyQ, keygenFinish, openChecked, openBatched, listing, exchange, fitted, ask, PartySteps.bind_eq,
      PartySteps.bind, Functor.map, Function.comp, h1, Option.elim, keyLate_pure]

theorem fit_two_of (D₀ : Transcript G) (i : Party G) (γ0 γ1 a : Broadcast G × (Party G → Vals)) {c1 : ℕ → Vals}
    (h1 : fit G.point t.parties t.f γ1.2 = some c1)
    (hnf : (walkLog g (keyQ t D₀ i) [γ0, γ1, a]).2 ≠ .fail) : ∃ oa, fit G.point t.parties t.f a.2 = some oa := by
  cases ha : fit G.point t.parties t.f a.2 with
  | some oa => exact ⟨oa, rfl⟩
  | none =>
    exfalso; apply hnf
    simp only [walkLog, servedLog, keyQ, keygenFinish, openChecked, openBatched, listing, exchange, fitted, ask, PartySteps.bind_eq,
      PartySteps.bind, Functor.map, Function.comp, h1, ha, Option.elim, keyLate_pure]

theorem not_spread_key (D₀ : Transcript G) (m : ℕ) (hm : ((keyKinds t).drop m).head?.map Prod.snd = some false) :
    ¬ lateSpread S (lq g t S own (keyQ t D₀) m) := by
  rintro ⟨j, -, f, k, h, hs⟩
  have hk := kinds_lq t g S own D₀ m j
  rw [h] at hk
  obtain ⟨e, s', ks', hks, -, hsp, -⟩ := hk
  rw [hks] at hm
  simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hm
  rw [hsp, hm] at hs
  exact Bool.false_ne_true hs

theorem heard_same (q₀ : Party G → PostCommit G (Option ReadyBatch)) (m : ℕ) (hm : ¬ lateSpread S (lq g t S own q₀ m)) (i j : Party G) :
    heardAt g t S own q₀ m i = heardAt g t S own q₀ m j := by
  simp only [heardAt, lateGot, if_neg hm]

theorem stores_of_nofail {T : Table (trio 1)} {δ : Row → ℕ → Pair} {r : ℕ → Broadcast (trio 1)} {N : ℕ}
    {κ : Party (trio 1) → PrepResult (trio 1)} {wd : Party (trio 1) → Vals}
    (hnofail : ∀ n < 5, ∀ j, lq g mk0 univ (keepK T δ r N κ wd) (keyQ mk0 (D mk0 T δ r N)) n j ≠ .fail) :
    ∃ key : KeyInfo, (∀ j, ∃ m ≤ 5, ∃ sh, Ask.store key sh ∈
        (lateAt g mk0 univ (keepK T δ r N κ wd) (keyQ mk0 (D mk0 T δ r N)) m j).1) ∧
      (∀ j, ∃ m ≤ 5, Ask.report key ∈ (lateAt g mk0 univ (keepK T δ r N κ wd) (keyQ mk0 (D mk0 T δ r N)) m j).1) ∧
      key.committee = 0 := by
  have hw : ∀ n j, lateAt g mk0 univ (keepK T δ r N κ wd) (keyQ mk0 (D mk0 T δ r N)) n j =
      walkLog g (keyQ mk0 (D mk0 T δ r N) j)
        ((List.range n).map fun m => heardAt g mk0 univ (keepK T δ r N κ wd) (keyQ mk0 (D mk0 T δ r N)) m j) :=
    fun n j => lateAt_walk g mk0 univ _ _ j n
  have hnf : ∀ n < 5, ∀ j, (walkLog g (keyQ mk0 (D mk0 T δ r N) j)
      ((List.range n).map fun m => heardAt g mk0 univ (keepK T δ r N κ wd) (keyQ mk0 (D mk0 T δ r N)) m j)).2 ≠ .fail :=
    fun n hn j => by rw [← hw]; exact hnofail n hn j
  set γ := fun m j => heardAt g mk0 univ (keepK T δ r N κ wd) (keyQ mk0 (D mk0 T δ r N)) m j with hγ
  have e0 : ∀ i j, γ 0 i = γ 0 j := heard_same g mk0 univ (keepK T δ r N κ wd) (keyQ mk0 (D mk0 T δ r N)) 0
    (not_spread_key g mk0 univ (keepK T δ r N κ wd) (D mk0 T δ r N) 0 rfl)
  have e1 : ∀ i j, γ 1 i = γ 1 j := heard_same g mk0 univ (keepK T δ r N κ wd) (keyQ mk0 (D mk0 T δ r N)) 1
    (not_spread_key g mk0 univ (keepK T δ r N κ wd) (D mk0 T δ r N) 1 rfl)
  have e3 : ∀ i j, γ 3 i = γ 3 j := heard_same g mk0 univ (keepK T δ r N κ wd) (keyQ mk0 (D mk0 T δ r N)) 3
    (not_spread_key g mk0 univ (keepK T δ r N κ wd) (D mk0 T δ r N) 3 rfl)
  have hfit1 : ∀ j, ∃ c1, fit (trio 1).point mk0.parties mk0.f (γ 1 j).2 = some c1 := fun j =>
    fit_one_of g mk0 _ j (γ 0 j) (γ 1 j) (by simpa [List.range_succ] using hnf 2 (by norm_num) j)
  have hfit2 : ∀ j, ∃ oa, fit (trio 1).point mk0.parties mk0.f (γ 2 j).2 = some oa := fun j => by
    obtain ⟨c1, h1⟩ := hfit1 j
    exact fit_two_of g mk0 _ j (γ 0 j) (γ 1 j) (γ 2 j) h1 (by simpa [List.range_succ] using hnf 3 (by norm_num) j)
  let i₀ : Party (trio 1) := ⟨0, by simp [trio]⟩
  obtain ⟨c1, h1⟩ := hfit1 i₀
  obtain ⟨oa, ha⟩ := hfit2 i₀
  have hnf4 : ∀ j, (walkLog g (keyQ mk0 (D mk0 T δ r N) j) [γ 0 j, γ 1 j, γ 2 j, γ 3 j]).2 ≠ .fail := fun j => by
    simpa [List.range_succ] using hnf 4 (by norm_num) j
  obtain ⟨key, sh, hlog, hhome⟩ := walk_four_store g mk0 _ i₀ (γ 0 i₀) (γ 1 i₀) (γ 2 i₀) (γ 3 i₀) h1 ha (hnf4 i₀)
  have hsame : ∀ j, walkLog g (keyQ mk0 (D mk0 T δ r N) j) [γ 0 j, γ 1 j, γ 2 j, γ 3 j] =
      walkLog g (keyQ mk0 (D mk0 T δ r N) i₀) [γ 0 i₀, γ 1 i₀, γ 2 i₀, γ 3 i₀] := fun j => by
    obtain ⟨ob, hb⟩ := hfit2 j
    rw [e0 j i₀, e1 j i₀, e3 j i₀]
    exact (walk_four_eq g mk0 _ i₀ j (γ 0 i₀) (γ 1 i₀) (γ 2 i₀) (γ 2 j) (γ 3 i₀) h1 ha hb).symm
  refine ⟨key, fun j => ⟨4, by norm_num, sh, ?_⟩, fun j => ⟨5, le_rfl, ?_⟩, hhome⟩
  · rw [hw]; simp only [List.range_succ, List.range_zero, List.map_nil, List.map_cons, List.nil_append,
      List.cons_append]
    rw [hsame j, hlog]; exact List.mem_singleton_self _
  · rw [hw]; simp only [List.range_succ, List.range_zero, List.map_nil, List.map_cons, List.nil_append,
      List.cons_append]
    obtain ⟨c1j, h1j⟩ := hfit1 j
    obtain ⟨oaj, haj⟩ := hfit2 j
    rw [walk_five_report g mk0 _ j (γ 0 j) (γ 1 j) (γ 2 j) (γ 3 j) (γ 4 j) h1j haj ((congrArg Prod.fst (hsame j)).trans hlog) (hnf4 j)]
    exact List.mem_singleton_self _

def KeyReq (D₀ : Transcript G) (c1 c3 : ℕ → Vals) (r0 : Broadcast G) : Prop :=
  let gw := g (Ora.tie (D₀.reply 1).sid fun l => (c1 0 l).1)
  let y := skip (ceilDiv 1536 (t.f + 1), ceilDiv 0 (t.f + 1)) (c3 0)
  let Tz : Vals := cut (1536, 0) fun k => c3 (k % (t.f + 1)) (k / (t.f + 1))
  ((y 0).1 = 1 ∧ (y 1).1 = 1 ∧ ∀ c < 1536, (Tz c).1.val < 2 ^ 20 * q) ∧
  ∀ l : Fin 21, ((((y (2 + l)).1 - (r0.sum (1280 + l)).1).valMinAbs - weigh gw (fun x => (r0.sum x).1.valMinAbs) l : ℤ) : Fq) =
    (y l).2 + (rowsOn gw r0.sum l).2

theorem walk_four_fly (D₀ : Transcript G) (i : Party G) (γ0 γ1 a γ3 : Broadcast G × (Party G → Vals)) {c1 oa c3 : ℕ → Vals}
    (h1 : fit G.point t.parties t.f γ1.2 = some c1) (ha : fit G.point t.parties t.f a.2 = some oa)
    (h3 : fit G.point t.parties t.f γ3.2 = some c3) (hreq : KeyReq g t D₀ c1 c3 γ0.1) :
    (walkLog g (keyQ t D₀ i) [γ0, γ1, a, γ3]).2 ≠ .fail := by
  simp only [KeyReq] at hreq
  simp only [walkLog, servedLog, keyQ, keygenFinish, openChecked, openBatched, listing, exchange, fitted, ask, PartySteps.bind_eq,
    PartySteps.bind, Functor.map, Function.comp, h1, ha, h3, Option.elim, keyLate_pure, require, if_pos hreq.1, if_pos hreq.2]
  simp [PartySteps.bind_eq, PartySteps.bind, storing, ask, exchange, servedLog]

theorem walk_two_fly (D₀ : Transcript G) (i : Party G) (γ0 γ1 : Broadcast G × (Party G → Vals)) {c1 : ℕ → Vals}
    (h1 : fit G.point t.parties t.f γ1.2 = some c1) : (walkLog g (keyQ t D₀ i) [γ0, γ1]).2 ≠ .fail := by
  simp [walkLog, servedLog, keyQ, keygenFinish, openChecked, openBatched, listing, exchange, fitted, ask, PartySteps.bind_eq,
    PartySteps.bind, Functor.map, Function.comp, h1, Option.elim, keyLate_pure]

theorem walk_three_fly (D₀ : Transcript G) (i : Party G) (γ0 γ1 a : Broadcast G × (Party G → Vals)) {c1 oa : ℕ → Vals}
    (h1 : fit G.point t.parties t.f γ1.2 = some c1) (ha : fit G.point t.parties t.f a.2 = some oa) :
    (walkLog g (keyQ t D₀ i) [γ0, γ1, a]).2 ≠ .fail := by
  simp [walkLog, servedLog, keyQ, keygenFinish, openChecked, openBatched, listing, exchange, fitted, ask, PartySteps.bind_eq,
    PartySteps.bind, Functor.map, Function.comp, h1, ha, Option.elim, keyLate_pure]

theorem nofail_of {T : Table (trio 1)} {δ : Row → ℕ → Pair} {r : ℕ → Broadcast (trio 1)} {N : ℕ}
    {κ : Party (trio 1) → PrepResult (trio 1)} {wd : Party (trio 1) → Vals}
    (hfit1 : ∀ j, ∃ c1, fit (trio 1).point mk0.parties mk0.f
      (heardAt g mk0 univ (keepK T δ r N κ wd) (keyQ mk0 (D mk0 T δ r N)) 1 j).2 = some c1)
    (hfit2 : ∀ j, ∃ oa, fit (trio 1).point mk0.parties mk0.f
      (heardAt g mk0 univ (keepK T δ r N κ wd) (keyQ mk0 (D mk0 T δ r N)) 2 j).2 = some oa)
    (hfit3 : ∀ j c1, fit (trio 1).point mk0.parties mk0.f
      (heardAt g mk0 univ (keepK T δ r N κ wd) (keyQ mk0 (D mk0 T δ r N)) 1 j).2 = some c1 →
      ∃ c3, fit (trio 1).point mk0.parties mk0.f (heardAt g mk0 univ (keepK T δ r N κ wd) (keyQ mk0 (D mk0 T δ r N)) 3 j).2 = some c3 ∧
        KeyReq g mk0 (D mk0 T δ r N) c1 c3 (heardAt g mk0 univ (keepK T δ r N κ wd) (keyQ mk0 (D mk0 T δ r N)) 0 j).1) :
    ∀ n < 5, ∀ j, lq g mk0 univ (keepK T δ r N κ wd) (keyQ mk0 (D mk0 T δ r N)) n j ≠ .fail := by
  intro n hn j
  interval_cases n
  · obtain ⟨m, k, h, -⟩ := lq_zero_fly g mk0 univ (keepK T δ r N κ wd) (D mk0 T δ r N) j
    rw [h]; simp
  · obtain ⟨m, k, h, -⟩ := lq_one_fly g mk0 univ (keepK T δ r N κ wd) (D mk0 T δ r N) j
    rw [h]; simp
  · show (lateAt g mk0 univ _ _ 2 j).2 ≠ .fail
    rw [lateAt_walk]
    obtain ⟨c1, h1⟩ := hfit1 j
    simpa [List.range_succ] using walk_two_fly g mk0 (D mk0 T δ r N) j _ _ h1
  · show (lateAt g mk0 univ _ _ 3 j).2 ≠ .fail
    rw [lateAt_walk]
    obtain ⟨c1, h1⟩ := hfit1 j
    obtain ⟨oa, ha⟩ := hfit2 j
    simpa [List.range_succ] using walk_three_fly g mk0 (D mk0 T δ r N) j _ _ _ h1 ha
  · show (lateAt g mk0 univ _ _ 4 j).2 ≠ .fail
    rw [lateAt_walk]
    obtain ⟨c1, h1⟩ := hfit1 j
    obtain ⟨oa, ha⟩ := hfit2 j
    obtain ⟨c3, h3, hreq⟩ := hfit3 j c1 h1
    simpa [List.range_succ] using walk_four_fly g mk0 (D mk0 T δ r N) j _ _ _ _ h1 ha h3 hreq

theorem key_late_nofail {T : Table (trio 1)} {δ : Row → ℕ → Pair} {r : ℕ → Broadcast (trio 1)} {N : ℕ}
    {κ : Party (trio 1) → PrepResult (trio 1)} {wd : Party (trio 1) → Vals} (hwd : ∀ j, wd j ∈ (fixed g drawWideMask).support)
    (hnofail : ∀ n < 5, ∀ j, lq g mk0 univ (keepK T δ r N κ wd) (keyQ mk0 (D mk0 T δ r N)) n j ≠ .fail) :
    ∃ key, KeyLate g T δ r N κ wd 5 key := by
  obtain ⟨key, hst, hrep, hhome⟩ := stores_of_nofail g hnofail
  exact ⟨key, key_late_of' hwd hnofail hst hrep hhome⟩

end MoulinMajority.Witness
