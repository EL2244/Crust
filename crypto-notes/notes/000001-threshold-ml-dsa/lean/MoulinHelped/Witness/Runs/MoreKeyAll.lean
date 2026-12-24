import MoulinHelped.Witness.Runs.HandsLate2
import MoulinHelped.Witness.Runs.MoreKey
open Moulin.Engine
noncomputable section
namespace MoulinHelped.Witness.More
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof _root_.Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

structure Fit (t : Task G) (δ : Row → ℕ → Pair) (T : Table G) : Prop where
  apart : ∀ j c, c ∈ G.corrupt → T j c = 0 ∧ T c j = 0
  late : ∀ i j, T i j .online = 0
  signs : ∀ n < (t.plan.count t false).1, Find.totals t (own' t T δ) false n = if n < t.plan.signs then sg0 n else 0
  cubes : ∀ j < 5632, Find.totals t (own' t T δ) true (33 + j) = 1

theorem Fit.seen {t : Task G} {δ : Row → ℕ → Pair} {T : Table G} (h : Fit t δ T) (hs : t.plan.signs = 30984)
    (hc : t.plan.signs ≤ (t.plan.count t false).1) : ∀ n < 36616, Witness.seen (Find.totals t (own' t T δ)) n = sg0 n := fun n hn => by
  by_cases l : n < 30984
  · rw [seen_sign _ l, h.signs n (by omega), if_pos (by omega)]
  · obtain ⟨j, rfl⟩ : ∃ j, n = 30984 + j := ⟨n - 30984, by omega⟩
    rw [seen_cube, h.cubes j (by omega), sg0, sgTail, if_neg l]

theorem key_table (hG : G.Ok) (t : Task G) (ht : t.Ok) (hn : t.receivers = ∅) (δ : Row → ℕ → Pair)
    (hk : t.slots = 0 := by first | rfl | assumption) : ∃ T, Fit t δ T := by
  obtain ⟨T, h1, h2, hT⟩ := exists_totalsC shifts hG t ht hn (planned G hG t ht hk) δ fun n => if n < t.plan.signs then sg0 n else 0
  obtain ⟨T', a, b, -, d, e⟩ := exists_kept shifts hG t ht hn (planned G hG t ht hk) δ T h1 fun k =>
    if 33 ≤ k ∧ k < 11265 then 1 - Find.totals t (own' t T δ) true k else 0
  have hc : 5665 ≤ (t.plan.count t true).1 := by
    cases t with
    | keygen ρ => show 5665 ≤ 13171 + _; omega
    | batch S key K => have := (ht.2.2.2.1); show 5665 ≤ 6130 * K.attempts + 2816 + _ + _; omega
    | reshare S key ρ => exact absurd hn (nonempty_iff_ne_empty.1 ht.2.2.2.2.2)
  refine ⟨T', a, fun i j => (b i j .online nofun nofun).trans (h2 i j), fun n l => (d n).trans (hT n l), fun j l => ?_⟩
  rw [e _ (by omega), if_pos (by omega), add_sub_cancel]

theorem key_at (hG : G.Ok) {ρ : ℕ} (t : Task G) (htm : t = .keygen ρ) (ht : t.Ok) (hne : (hon t).Nonempty)
    (hnb : #(hon t) ≤ G.maxRuns) (hR : 0 < G.maxKeys) {T : Table G} {δ : Row → ℕ → Pair}
    (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support) (hT : Fit t δ T) :
    ∃ (z y : Play G) (x : Move G) (ys : List (Move G)) (n : ℕ) (key : KeyInfo) (w : World G) (s : State G),
      Reached Chain.table z ∧ Path Task.plan Chain.table z [x] y ∧ Path Task.plan Chain.table y ys (w, (s, false)) ∧
      z.1.committed = [] ∧ y.1.committed ≠ [] ∧
      (∃ a ∈ y.1.runs, MadeBy y.1 key a ∧ (a.transcript.task.plan.trace a.transcript).isSome ∧ y.1.Sound Task.plan a.transcript) ∧
      Keyed Chain.table t T δ n key w s := by
  have hsig : t.plan.signs = 30984 := by rw [htm]; rfl
  have hlen : t.plan.signs + t.plan.masks + 24 ≤ (t.plan.count t false).1 := by
    subst htm; show _ ≤ _ + _ + 32 + _ + _; omega
  refine key_path hG t htm ht hne hnb hR T δ hδ hT.apart hT.late (not_bad_of t ht _ (fun n hn => ?_) fun c hc => ?_)
    (fun n hn => ?_) _ fun _ _ _ _ => rfl
  · rw [hT.signs n (by omega), if_pos hn]; exact sg0_ne n
  · rw [hT.signs _ (by omega), if_neg (by omega)]
  · exact hT.seen hsig (by omega) n hn

theorem key_reached (hG : G.Ok) {ρ : ℕ} (t : Task G) (htm : t = .keygen ρ) (ht : t.Ok) (hne : (hon t).Nonempty)
    (hnb : #(hon t) ≤ G.maxRuns) (hR : 0 < G.maxKeys) {T : Table G} {δ : Row → ℕ → Pair}
    (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support) (hT : Fit t δ T) :
    ∃ n key w s, Reached Chain.table (w, (s, false)) ∧ Keyed Chain.table t T δ n key w s := by
  obtain ⟨z, y, x, ys, n, key, w, s, ⟨xs, hz⟩, hx, hy, -, -, -, hk⟩ := key_at hG t htm ht hne hnb hR hδ hT
  exact ⟨n, key, w, s, ⟨_, Path.append _ hz (Path.append _ hx hy)⟩, hk⟩

theorem trio_hon : hon mk0 = univ := by
  rw [hon, show mk0.parties = univ from trio_on_zero]; exact sdiff_empty

theorem whole_key : WholeKey := by
  obtain ⟨δ, hδ⟩ := exists_dith
  obtain ⟨T, hT⟩ := key_table (trio_ok 1) mk0 mk0_ok rfl δ
  obtain ⟨z, y, x, ys, n, key, w, s, hz, hx, hy, h0, h1, ha, hk⟩ := key_at (trio_ok 1) mk0 rfl mk0_ok
    (by rw [trio_hon]; exact ⟨⟨0, by decide⟩, mem_univ _⟩) (by rw [trio_hon]; decide) (by decide) hδ hT
  exact ⟨trio 1, _, z, y, (w, (s, false)), x, ys, key, trio_ok 1, rfl, rfl, hz, hx, hy, h0, h1, ha, hk.made, hk.holds⟩

theorem wins_at (g : Oracles) {s : State G} {no : ℕ} {j : Party G} {key : KeyInfo} {v : MoulinMajority.Vals} (h : s.stored[no]? = some (j, key, v))
    (hw : s.Consistent (g (Ora.a key.rho)) key 0) (onMu : Bool) : Gives g onMu (.key no 0) s true ∧
      Gives g onMu (.shareModP no (both fun k => (v k).1)) s true ∧ Gives g onMu (.shareModQ no fun k => (v k).2) s true := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Gives, adversaryWins, h, Option.elim_some]
    rw [Up.fixed_map]
    have hf : Box.Finds (g (Ora.a key.rho)) key.t 0 := ⟨hw.1, hw.2.2.1⟩
    show (PMF.pure (g (Ora.a key.rho))).map _ = _
    rw [PMF.pure_map, decide_eq_true hf]
  · simp only [Gives, adversaryWins, h]
    rw [decide_eq_true ⟨_, rfl, rfl⟩]; rfl
  · simp only [Gives, adversaryWins, h]
    rw [decide_eq_true ⟨_, rfl, fun _ => rfl⟩]; rfl

theorem key_wins : KeyWins := by
  obtain ⟨δ, hδ⟩ := exists_dith
  obtain ⟨T, hT⟩ := key_table (trio_ok 1) mk0 mk0_ok rfl δ
  obtain ⟨n, key, w, s, hz, hk⟩ := key_reached (trio_ok 1) mk0 rfl mk0_ok
    (by rw [trio_hon]; exact ⟨⟨0, by decide⟩, mem_univ _⟩) (by rw [trio_hon]; decide) (by decide) hδ hT
  obtain ⟨c, -, hc, -⟩ := hk.line
  obtain ⟨no, hno⟩ := List.getElem?_of_mem (hc ⟨0, by decide⟩ (by rw [trio_hon]; exact mem_univ _))
  exact ⟨trio 1, _, (w, (s, false)), no, _, key, _, trio_ok 1, hz, hk.holds, hno, wins_at _ hno hk.holds.2.2⟩

theorem key_beside : KeyBeside := by
  obtain ⟨δ, hδ⟩ := exists_dith
  obtain ⟨T, hT⟩ := key_table quad_ok mkq quad_make_ok rfl δ
  obtain ⟨n, key, w, s, hz, hk⟩ := key_reached quad_ok mkq rfl quad_make_ok (card_pos.1 (by rw [quad_hon_card]; norm_num))
    (by rw [quad_hon_card]; decide) (by decide) hδ hT
  refine ⟨quad, _, (w, (s, false)), key, quad_ok, hz, ?_, hk.made, hk.holds⟩
  rw [show key.committee = 0 from hk.home, quad_on0, univ_inter]; rfl
end MoulinHelped.Witness.More
