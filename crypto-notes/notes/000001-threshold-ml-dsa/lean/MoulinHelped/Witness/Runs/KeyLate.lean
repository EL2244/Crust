import MoulinHelped.Witness.Runs.KeyValKinds
open MoulinMajority MoulinMajority.Check
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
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

theorem not_spread_key (D₀ : Transcript G) (m : ℕ) (hm : ((keyKinds t).drop m).head?.map Prod.snd = some false)
    (hnew : t.receivers = ∅ := by first | rfl | assumption) : ¬ lateSpread S (lq g t S own (keyQ t D₀) m) := by
  rintro ⟨j, -, f, k, h, hs⟩
  have hk := kinds_lq t g S own D₀ m j hnew
  rw [h] at hk
  obtain ⟨e, s', ks', hks, -, hsp, -⟩ := hk
  rw [hks] at hm
  simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hm
  rw [hsp, hm] at hs
  exact Bool.false_ne_true hs

theorem heard_same (q₀ : Party G → PostCommit G (Option ReadyBatch)) (m : ℕ) (hm : ¬ lateSpread S (lq g t S own q₀ m)) (i j : Party G) :
    heardAt g t S own q₀ m i = heardAt g t S own q₀ m j := by
  simp only [heardAt, lateGot, if_neg hm]

def KeyReq (D₀ : Transcript G) (c1 c3 : ℕ → Vals) (r0 : Broadcast G) : Prop :=
  let gw := g (Ora.tie (D₀.reply 1).sid fun l => (c1 0 l).1)
  let y := skip (ceilDiv 1536 (t.f + 1), ceilDiv 0 (t.f + 1)) (c3 0)
  let Tz : Vals := cut (1536, 0) fun k => c3 (k % (t.f + 1)) (k / (t.f + 1))
  ((y 0).1 = 1 ∧ (y 1).1 = 1 ∧ ∀ c < 1536, (Tz c).1.val < 2 ^ 20 * q) ∧
  ∀ l : Fin 21, ((((y (2 + l)).1 - (r0.sum (1280 + l)).1).valMinAbs - weigh gw (fun x => (r0.sum x).1.valMinAbs) l : ℤ) : Fq) =
    (y l).2 + (rowsOn gw r0.sum l).2

theorem walk_four_fly (D₀ : Transcript G) (i : Party G) (γ0 γ1 a γ3 : Broadcast G × (Party G → Vals))
    {c1 oa c3 : ℕ → Vals} (h1 : fit G.point t.parties t.f γ1.2 = some c1) (ha : fit G.point t.parties t.f a.2 = some oa)
    (h3 : fit G.point t.parties t.f γ3.2 = some c3) (hreq : KeyReq g t D₀ c1 c3 γ0.1) :
    (walkLog g (keyQ t D₀ i) [γ0, γ1, a, γ3]).2 ≠ .fail := by
  simp only [KeyReq] at hreq
  simp only [walkLog, servedLog, keyQ, keygenFinish, openChecked, openBatched, listing, exchange, fitted, ask, PartySteps.bind_eq,
    PartySteps.bind, Functor.map, Function.comp, h1, ha, h3, Option.elim, keyLate_pure, require, if_pos hreq.1, if_pos hreq.2,
    tested_eq, tagList, testedKey, testedGap, testedTest]
  simp

theorem walk_five_fly (D₀ : Transcript G) (i : Party G) (γ0 γ1 a γ3 γ4 : Broadcast G × (Party G → Vals))
    {c1 oa c3 c4 : ℕ → Vals} (h1 : fit G.point t.parties t.f γ1.2 = some c1) (ha : fit G.point t.parties t.f a.2 = some oa)
    (h3 : fit G.point t.parties t.f γ3.2 = some c3) (hreq : KeyReq g t D₀ c1 c3 γ0.1)
    (h4 : fit G.point t.testers (t.degree true) γ4.2 = some c4) :
    (walkLog g (keyQ t D₀ i) [γ0, γ1, a, γ3, γ4]).2 ≠ .fail := by
  simp only [KeyReq] at hreq
  simp only [walkLog, servedLog, keyQ, keygenFinish, openChecked, openBatched, listing, exchange, fitted, ask, PartySteps.bind_eq,
    PartySteps.bind, Functor.map, Function.comp, h1, ha, h3, Option.elim, keyLate_pure, require, if_pos hreq.1, if_pos hreq.2,
    tested_eq, tagList, testedKey, testedGap, testedTest, h4]
  simp

theorem walk_six_fly (D₀ : Transcript G) (i : Party G) (γ0 γ1 a γ3 γ4 γ5 : Broadcast G × (Party G → Vals))
    {c1 oa c3 c4 c5 : ℕ → Vals} (h1 : fit G.point t.parties t.f γ1.2 = some c1) (ha : fit G.point t.parties t.f a.2 = some oa)
    (h3 : fit G.point t.parties t.f γ3.2 = some c3) (hreq : KeyReq g t D₀ c1 c3 γ0.1)
    (h4 : fit G.point t.testers (t.degree true) γ4.2 = some c4) (h5 : fit G.point t.testers (t.degree true) γ5.2 = some c5) :
    (walkLog g (keyQ t D₀ i) [γ0, γ1, a, γ3, γ4, γ5]).2 ≠ .fail := by
  simp only [KeyReq] at hreq
  simp only [walkLog, servedLog, keyQ, keygenFinish, openChecked, openBatched, listing, exchange, fitted, ask, PartySteps.bind_eq,
    PartySteps.bind, Functor.map, Function.comp, h1, ha, h3, Option.elim, keyLate_pure, require, if_pos hreq.1, if_pos hreq.2,
    tested_eq, tagList, testedKey, testedGap, testedTest, h4, h5]
  simp

theorem walk_seven_fly (D₀ : Transcript G) (i : Party G) (γ0 γ1 a γ3 γ4 γ5 γ6 : Broadcast G × (Party G → Vals))
    {c1 oa c3 c4 c5 c6 : ℕ → Vals} (h1 : fit G.point t.parties t.f γ1.2 = some c1) (ha : fit G.point t.parties t.f a.2 = some oa)
    (h3 : fit G.point t.parties t.f γ3.2 = some c3) (hreq : KeyReq g t D₀ c1 c3 γ0.1)
    (h4 : fit G.point t.testers (t.degree true) γ4.2 = some c4) (h5 : fit G.point t.testers (t.degree true) γ5.2 = some c5)
    (h6 : fit G.point t.testers (t.degree true) γ6.2 = some c6) :
    (walkLog g (keyQ t D₀ i) [γ0, γ1, a, γ3, γ4, γ5, γ6]).2 ≠ .fail := by
  simp only [KeyReq] at hreq
  simp only [walkLog, servedLog, keyQ, keygenFinish, openChecked, openBatched, listing, exchange, fitted, ask, PartySteps.bind_eq,
    PartySteps.bind, Functor.map, Function.comp, h1, ha, h3, Option.elim, keyLate_pure, require, if_pos hreq.1, if_pos hreq.2,
    tested_eq, tagList, testedKey, testedGap, testedTest, h4, h5, h6]
  simp

def keyMade (c1 c3 : ℕ → Vals) : KeyInfo :=
  ⟨0, 0, t.committee, rhoOf fun l => (c1 0 l).1, reduced fun c => ((cut (1536, 0) fun k => c3 (k % (t.f + 1)) (k / (t.f + 1))) c).1⟩

theorem walk_eight (D₀ : Transcript G) (i : Party G) (γ0 γ1 a γ3 γ4 γ5 γ6 γ7 : Broadcast G × (Party G → Vals))
    {c1 oa c3 c4 c5 c6 c7 : ℕ → Vals}
    (h1 : fit G.point t.parties t.f γ1.2 = some c1) (ha : fit G.point t.parties t.f a.2 = some oa)
    (h3 : fit G.point t.parties t.f γ3.2 = some c3) (hreq : KeyReq g t D₀ c1 c3 γ0.1)
    (h4 : fit G.point t.testers (t.degree true) γ4.2 = some c4) (h5 : fit G.point t.testers (t.degree true) γ5.2 = some c5)
    (h6 : fit G.point t.testers (t.degree true) γ6.2 = some c6) (h7 : fit G.point t.testers (t.degree true) γ7.2 = some c7)
    (hz : wide (c7 0) = 0) :
    (walkLog g (keyQ t D₀ i) [γ0, γ1, a, γ3, γ4, γ5, γ6, γ7]).1 = [.store (keyMade t c1 c3) (keyTagged γ0.1.sum)] ∧
      (walkLog g (keyQ t D₀ i) [γ0, γ1, a, γ3, γ4, γ5, γ6, γ7]).2 ≠ .fail ∧ ∀ γ8, walkLog g (keyQ t D₀ i) [γ0, γ1, a, γ3, γ4, γ5, γ6, γ7, γ8] = ([.report (keyMade t c1 c3)], .done none) := by
  simp only [KeyReq] at hreq
  simp only [walkLog, servedLog, keyQ, keygenFinish, openChecked, openBatched, listing, exchange, fitted, ask, PartySteps.bind_eq,
    PartySteps.bind, Functor.map, Function.comp, h1, ha, h3, Option.elim, keyLate_pure, require, if_pos hreq.1, if_pos hreq.2,
    tested_eq, tagList, testedKey, testedGap, testedTest, h4, h5, h6, h7, hz, if_true, storing]
  exact ⟨rfl, (fun h => by cases h), fun _ => rfl⟩

theorem walk_two_fly (D₀ : Transcript G) (i : Party G) (γ0 γ1 : Broadcast G × (Party G → Vals)) {c1 : ℕ → Vals}
    (h1 : fit G.point t.parties t.f γ1.2 = some c1) : (walkLog g (keyQ t D₀ i) [γ0, γ1]).2 ≠ .fail := by
  simp [walkLog, servedLog, keyQ, keygenFinish, openChecked, openBatched, listing, exchange, fitted, ask, PartySteps.bind_eq,
    PartySteps.bind, Functor.map, Function.comp, h1, Option.elim, keyLate_pure]

theorem walk_three_fly (D₀ : Transcript G) (i : Party G) (γ0 γ1 a : Broadcast G × (Party G → Vals)) {c1 oa : ℕ → Vals}
    (h1 : fit G.point t.parties t.f γ1.2 = some c1) (ha : fit G.point t.parties t.f a.2 = some oa) :
    (walkLog g (keyQ t D₀ i) [γ0, γ1, a]).2 ≠ .fail := by
  simp [walkLog, servedLog, keyQ, keygenFinish, openChecked, openBatched, listing, exchange, fitted, ask, PartySteps.bind_eq,
    PartySteps.bind, Functor.map, Function.comp, h1, ha, Option.elim, keyLate_pure]
end MoulinHelped.Witness
