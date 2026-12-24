import MoulinHelped.Witness.Runs.MoreJudgeBatch
import MoulinHelped.Witness.Runs.MoreJudgeNote
import MoulinHelped.Witness.Runs.MoreKeyAll
open MoulinMajority
noncomputable section
namespace MoulinHelped.Witness.More
open Classical Finset Function MoulinHelped MoulinHelped.Witness Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Moulin.Base.Four.Wit.Walk (Walk)

def saying {G : Setup} (key : KeyInfo) (said : Party G → Response G) : CorruptReply G := ⟨said, fun _ => ∅, ∅, 0, key, 4, none, false, textSearch, ∅, false, 0, 0⟩

theorem seats4_all : seats4.toFinset = univ := eq_univ_of_forall fun j => List.mem_toFinset.2 (List.mem_finRange j)

abbrev sz4 : Size := ⟨4, 0, 0, {1, 2, 3, 4}⟩

theorem chosen_four (T : Finset (Party four)) : chosenSigners (G := four) 0 (seat0 :: seats4.tail) T = {1, 2, 3, 4} := by
  unfold chosenSigners
  split_ifs with h
  · obtain rfl : T = univ := eq_univ_of_card T (h.2.trans rfl)
    decide
  · decide

theorem four_hon {t : Task four} (h : t.parties = univ) : #(hon t) = 3 := by
  rw [hon, h]; decide

theorem life_misfit {g : Oracles} {xs : List (Move four)} {A : ℕ → CorruptReply four} {key : KeyInfo} (hkey : key.committee = 0)
    {x : Party four → Vals} {m' : CoordRuns four} {z : GameState four} {σ : ℕ × GameState four}
    (h : Goes g (listed xs A) (batch seats4 seat0 key sz4 0) {} ((2 : ℕ), z) (some { misfit := some x }, false) m' σ) :
    Goes g (listed xs A) (lifetime key 4 1 {}) {} ((1 : ℕ), z)
      (Selector.note 0 { allowed := seats4 } seats4 { misfit := some x }, [(seats4, { misfit := some x })]) m' σ := by
  simp only [lifetime]
  refine (Goes.hear xs A _ _ 0 z).bind ?_
  rw [hkey, pick_four, show seats4 = seat0 :: seats4.tail from rfl]
  simp only [chosen_four]
  exact Goes.bind h ((Goes.pure _ _ _).bind (Goes.pure _ _ _))

theorem judged : Judged := by
  obtain ⟨δ, hδ⟩ := exists_dith
  obtain ⟨t₀, ht₀⟩ : ∃ t : Task four, t = .keygen 0 := ⟨_, rfl⟩
  have hall₀ : t₀.parties = univ := by rw [ht₀]; exact four_on0
  have hok₀ : t₀.Ok := by
    rw [ht₀]
    exact ⟨subset_rfl, ⟨seat0, show seat0 ∈ four.members 0 from four_on0 ▸ mem_univ _⟩,
      by show 4 ≤ #(four.members 0); rw [four_on0]; decide, trivial⟩
  obtain ⟨T₀, hT₀⟩ := key_table four_ok t₀ hok₀ (by rw [ht₀]; rfl) δ (by rw [ht₀]; rfl)
  obtain ⟨n, key, w, s, ⟨xs, hp⟩, hk⟩ := key_reached four_ok t₀ ht₀ hok₀ (card_pos.1 (by rw [four_hon hall₀]; norm_num))
    (by rw [four_hon hall₀]; decide) (by decide) hδ hT₀
  have hkey : key.committee = 0 := by rw [hk.home, ht₀]; rfl
  have hruns : ∀ a ∈ w.runs, a.transcript.task = .keygen 0 := fun a ha => by
    obtain ⟨j, -, rfl⟩ := run_of_mem hk.half hk.count ha
    rw [runAt_dg]; exact ht₀
  obtain ⟨t, htb⟩ : ∃ t : Task four, t = .batch seats4.toFinset key sz4 := ⟨_, rfl⟩
  have hall : t.parties = univ := by rw [htb]; exact seats4_all
  have hh : hon t = hon t₀ := by rw [hon, hon, hall, hall₀]
  have hf : ∀ t : Task four, t.f = 1 := fun _ => four_f _
  have hok : t.Ok := by
    have hon : four.members t.committee = univ := by rw [htb]; show four.members key.committee = _; rw [hkey, four_on0]
    refine ⟨by rw [hon]; exact subset_univ _, by rw [hall]; exact ⟨seat0, mem_univ _⟩, ?_, ?_⟩
    · rw [htb]; refine ⟨?_, ?_, ?_⟩
      · rw [seats4_all, hkey]; decide
      · rw [hkey]; rfl
      · rw [seats4_all]; decide
    · rw [htb]; exact ⟨le_rfl, by norm_num, dvd_rfl, .inl ⟨rfl, rfl⟩⟩
  obtain ⟨u, -, hin, hon⟩ := hk.line
  have hsh : ∀ j ∈ Witness.hon t, s.share t j = some (curve t.f u (four.point j)) := fun j hj => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨_, hin j (hh ▸ hj), by simp⟩ :
      (s.stored.find? fun y => y.1 = j ∧ y.2.1 = key).isSome)
    have h1 := List.find?_some hy
    simp only [decide_eq_true_eq] at h1
    have hj' : j ∈ t.parties := (mem_sdiff.1 hj).1
    rw [hf]; subst htb
    simp only [State.share, if_pos hj', hy, Option.map_some, (hon y (List.mem_of_find?_eq_some hy)).2, h1.1, hf]
  obtain ⟨T, r, N, κ, hF, hline⟩ := follows_exist four_ok Chain.table hok hall htb rfl
    (card_pos.1 (by rw [four_hon hall]; norm_num)) hδ (slot t w.runs.length)
  obtain ⟨e, he⟩ := hline u
  let x : Party four → Vals := fun j => curve 1 e (four.point j) + if j.val = 0 then Pi.single 0 1 else 0
  have hx : OffLine x e := ⟨fun j hj => by simp [x, hj], by
    simp only [x, seat0, if_true, Pi.add_apply, Pi.single_eq_same, ne_eq, add_eq_left]
    exact fun h => one_ne_zero (congrArg Prod.fst h)⟩
  let A : ℕ → CorruptReply four := fun k => saying key
    (if k < N + 2 then fun j => .sent (sentAfter t T δ r (k - 2) j) else fun j => .sent { toCoordinator := x j })
  obtain ⟨m', z', hgo, hrep⟩ := batch_misfit htb rfl w (hF A fun k hk => ⟨rfl, rfl, rfl, by simp [A, saying, hk]⟩) xs seat0 0 s
    (fun j hj => by show (s.share t j).isSome = true; rw [hsh j hj]; rfl)
    (by rw [hk.count, four_hon hall₀]; decide)
    (by rw [List.countP_eq_zero.2 fun a ha => by simp [hruns a ha, htb, Task.cap], htb]; exact Nat.one_pos)
    hk.half.named
    (lookup_none_of fun p hp' hpe => by
      obtain ⟨a, ha, hrid⟩ := tables_runs hp p.1 (List.mem_map_of_mem hp')
      rw [hpe] at hrid
      simp only [Transcript.sid, Option.map_eq_some_iff] at hrid
      obtain ⟨_, _, hrid⟩ := hrid
      have := congrArg (·.1) hrid
      simp [rid₀, hruns a ha, htb] at this)
    (fun y hy => by rw [hk.passed, List.mem_singleton] at hy; rw [hy]) {} x rfl (fun j _ => by simp [A, saying])
    (fun j hj => by
      rw [hsh j hj, Option.getD_some, he j hj, hf, hx.on j fun h => (mem_sdiff.1 hj).2 ((four_C j).2 h)])
    (by rw [hall, hf, ← seats4_all]; exact hx.whole)
  have hU : Goes Chain.table (listed xs A) (do
      let a ← askCorrupt {}; pure (a.key, ← lifetime a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) 1 {})) {}
      ((0 : ℕ), GameState.init) (key, Selector.note 0 { allowed := seats4 } seats4 { misfit := some x }, [(seats4, { misfit := some x })]) m'
      ((N + 3 : ℕ), z') :=
    (Goes.hear0 xs A {} (path_walk _ hp rfl).2).bind ((life_misfit hkey hgo).bind (Goes.pure _ _ _))
  have hW : Walk Chain.table (((listed xs A).withCoordinator 1 ()).serve (host (μR (G := four))) GameState.init)
      ((key, Selector.note 0 { allowed := seats4 } seats4 { misfit := some x }, [(seats4, { misfit := some x })], m'.missed), z') := by
    have ha := walk_nest (listed xs A) _ _ _ _ _ _ _ hU
    unfold Cheaters.withCoordinator
    exact Moulin.Base.Four.Wit.Walk.Under.map (fun y => (y.1.1.1, y.1.1.2.1, y.1.1.2.2, y.1.2.missed)) ha
  refine ⟨four, listed xs A, 1, four_ok, ?_⟩
  unfold odds
  refine chance_pos_walk _ _ _ Chain.table_mem hW ?_
  convert Walk.pure (O := Chain.table) true using 2
  simp only [decide_eq_true_eq]
  obtain ⟨j, hj⟩ := hk.holds.1
  exact ⟨⟨_, _, rfl, rfl, rfl, rfl, rfl, seat0, (four_C _).2 rfl, hx.note⟩, j, hrep ▸ hk.holds.2.1 j hj⟩
end MoulinHelped.Witness.More
