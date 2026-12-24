import MoulinHelped.Witness.PackedCoordinator.Starts
import MoulinHelped.Witness.PhaseBesideCoordinator.Early
import MoulinHelped.Witness.PhaseBesideCoordinator.Gather
import MoulinHelped.Witness.PhaseBesideCoordinator.Late
import MoulinHelped.Witness.Spec.PhaseBesideCoordinator
open Common Shared.Gauss MoulinMajority
noncomputable section
namespace MoulinHelped.Witness.Beside
open Classical Finset Function MoulinHelped MoulinHelped.Witness MoulinHelped.Witness.More Shared.Games Moulin.Proof Common MoulinHelped.Packed.CoordinatorWitness
open Moulin.Proof.Box (Ora X)
open Moulin.Base.Four.Wit.Walk (Walk Under)

theorem sent_after {G : Setup} {O Q R β} : ∀ (p : PartySteps G O Q R β) (γ) {m k}, p.after γ = .send m k → (p.sent γ)[γ.length]? = some m
  | .send .., [], _, _, e => by cases e; rfl
  | .send _ k, r :: γ, _, _, e => sent_after (k r.1 r.2) γ e
  | .done _, _, _, _, e | .fail, _, _, _, e | .ask .., _, _, _, e => by cases e
theorem slot_eq {t : Task T3} (h : t.parties = univ) (n : ℕ) (j : Party T3) : More.slot t n j = n + j := by
  rw [More.slot, More.below, hon_all h, show (univ.filter fun i : Party T3 => i.val < j.val) = Iio j by
    ext i; simp only [mem_filter, mem_univ, true_and, mem_Iio]; exact Fin.lt_def.symm, Fin.card_Iio]
theorem kept_at {G : Setup} {t : Task G} {T δ r n j κ} (h : after t j (L t T δ r (n + 1)) = .done κ) : (runAt t T δ r (n + 1) j).result = some κ := by
  simp only [runAt, h]
theorem readyW {G : Setup} {g : Oracles} {t : Task G} {S own no D₀ q₀ n j f k p} (hf : lqW g t S own q₀ n j = .send f k)
    (h : lqW g t S own q₀ (n + 1) j = .done (some p)) : (lrunW g t S own no D₀ q₀ (n + 1) j).own = (no j, update (own j) .part (depositShare D₀.task j p (own j))) ∧
      (lrunW g t S own no D₀ q₀ (n + 1) j).result = some (some p) := by
  simp only [lrunW, h, settleRun, OnlineRun.ready, Option.elim, lrunW_own g t S own no D₀ q₀ hf, (lrunW_seat g t S own no D₀ q₀ n j).1, DlW_t]
  exact ⟨trivial, rfl⟩
theorem walk_split {Z β γ : Type} {V : Z → Type} {O : (z : Z) → V z} {p : Prog Z V β} {f : β → Prog Z V γ} {b} (h : Walk O (p >>= f) b) :
    ∃ a ∈ (fixed O p).support, Walk O (f a) b := by
  induction p with
  | ret a => exact ⟨a, (PMF.mem_support_pure_iff _ _).2 rfl, h⟩
  | draw q k ih => cases h with | draw x hx w => exact (ih x w).imp fun _ y => ⟨(PMF.mem_support_bind_iff _ _ _).2 ⟨x, hx, y.1⟩, y.2⟩
  | ask z k ih => cases h with | ask w => exact ih _ w
theorem walk_sane {G : Setup} (hG : G.Ok) {g : Oracles} {β : Type} {p : Prog (Move G) Move.Reply β} {z a z'}
    (w : Walk g (p.serve (host (μR (G := G))) z) (a, z')) (i : z.1.Sane Task.plan) : z'.1.Sane Task.plan := by
  induction p generalizing z with
  | ret b => cases w; exact i
  | draw q k ih => cases w with | draw x hx w => exact ih x w i
  | ask x k ih =>
    obtain ⟨r, h1, h2⟩ := walk_split (p := host (μR (G := G)) x z) w
    refine ih r.1 h2 (sane_path (g := g) (z := (z.1, (z.2, false))) (z' := (r.2.1, (r.2.2, false))) hG (Path.single g (r := r.1) ?_) i)
    simp only [step]
    rw [show at' Task.plan g = μL g from rfl, ← answer_φ g x z.1]
    rw [host, Hop.fixed_map] at h1
    obtain ⟨q, hq, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h1
    simp only [φ, StateT.run, PMF.map_comp]
    exact (PMF.mem_support_map_iff _ _ _).2 ⟨q, hq, rfl⟩
def seats : List (Party T3) := List.finRange T3.n
def first : Party T3 := ⟨0, by decide⟩
theorem chosen_three : chosenSigners (G := T3) 0 (first :: seats.tail) ∅ = {1, 2, 3} := by unfold chosenSigners; rw [if_neg (by decide)]; decide
theorem pick_three (p : Selector T3) (z) (h : p.blamed = [] ∧ p.disputes = [] ∧ p.queue = [] ∧ p.suspects = [] ∧ p.stuck = false ∧ p.wide = false) :
    p.pick 0 z = ({ p with matched := [], allowed := seats }, some (first :: seats.tail)) := by
  obtain ⟨a, b, c, d, e, f⟩ := h
  rw [Ablation.Judge.pickPlain T3 0 p z b c d e (by rw [a, trio_on_zero]; decide), a, f, trio_on_zero]
  simp only [List.toFinset_nil, sdiff_empty, Fin.sort_univ, Bool.false_eq_true, false_and, if_false, decide_false]
  rw [← a, ← f]; rfl
set_option maxHeartbeats 800000 in
theorem phase : Phase := by
  obtain ⟨T, δ, r, N, κ, wd, key, he, hl, hT0, Ky, hK0, hKy⟩ := key_zero_at fineTable fun _ _ _ _ => rfl
  obtain ⟨T', N', κ', x, hplain, hbe, hN', hx, hx0, ⟨K, hK, hu0, hn0, h0, hj⟩, hq0, -⟩ := batch_full key hl.home
  obtain ⟨xs₀, w', sM, hp, hlen, hruns, hst, hrep, base, hfrom⟩ := key_fits_from he hl
  set g := fineTable
  set t : Task T3 := tb key
  let δ' : Row → ℕ → Pair := fun _ => 0
  have ok : t.Ok := ⟨by show univ ⊆ T3.members key.committee; rw [hl.home, trio_on_zero], ⟨first, mem_univ _⟩, tb_enough key, le_rfl, by norm_num, dvd_rfl, .inl ⟨rfl, rfl⟩⟩
  have long := (Later.stage_length ((member_done (t := t) rfl).1 (hbe.done first))).2 rfl
  rw [List.length_map, L_length] at long
  obtain ⟨n, rfl⟩ : ∃ n, N' = n + 1 := ⟨N' - 1, by omega⟩
  have hbl := batch_late_of (batch_nofail' g key xs₀ w' sM hp.1 base T' δ' (n + 1) (fun _ => κ') hbe)
  let xs := xs₀.filter fun x => !StartsBatch x
  have hpath : Path Task.plan g Play.init xs (w', (sM, false)) := path_filter hp.1 fun b hb S key K e => by rw [(hruns b hb).1] at e; cases e
  let A : ℕ → CorruptReply T3 := fun k => ⟨fun j => .sent (sentAfter t T' δ' batchReplies (k - 2) j), fun _ => ∅, ∅, 0, key, 4, some ([0], []), true, textSearch, ∅, false, 0, 0⟩
  have all := hon_all (t := t) rfl
  have F : Follows g t key T' δ' batchReplies (More.slot t w'.runs.length) A (n + 1) κ' := by
    refine ⟨⟨trio_ok 1, ok⟩, rfl, ⟨_, _, rfl, rfl⟩, all ▸ ⟨first, mem_univ _⟩, hbe.dith, fun _ _ u => (notMem_empty _ u).elim, ?_, rfl,
      ⟨Iio 4, (show #(Iio (4 : Fin 64)) = 4 ∧ ∀ c ∈ Iio (4 : Fin 64), c.val < 2 * 4 by decide), by rw [show (Iio (4 : Fin 64)).image (·.val) = range 4 by decide]; rfl⟩, ?_, fun _ => rfl, hbe.long,
      ⟨all ▸ hbe.calm.fly, all ▸ hbe.calm.echo, all ▸ hbe.calm.entry⟩,
      fun i u j => let ⟨m, k, e, _⟩ := hbe.calm.fly i u j (mem_univ j); ⟨m, k, e⟩, hbe.done, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩
    · show ({ nonces := _ } : Broadcast T3) = _
      congr 1; funext j
      rw [if_pos (show j ∈ t.parties \ T3.corrupt from mem_sdiff.2 ⟨mem_univ j, notMem_empty j⟩), slot_eq rfl, hlen]
    · have z (i) : (sentAfter t T' δ' batchReplies 2 i).toCoordinator = 0 := by
        obtain ⟨m, k, e, -⟩ := hbe.calm.fly 2 (by omega) i (mem_univ i)
        obtain ⟨s, a, b⟩ := third_told (t := t) rfl i ((V t T' δ' batchReplies 0).broadcast, (V t T' δ' batchReplies 0).broadcast.list)
          ((V t T' δ' batchReplies 1).broadcast, (V t T' δ' batchReplies 1).broadcast.list) []
        cases (sent_after _ _ e).symm.trans a
        have e' : after t i (L t T' δ' batchReplies 2) = _ := e
        simp only [sentAfter, nextBody, e', b]; exact hplain.field (t := t) i rfl
      simp only [z, Pi.zero_apply, Prod.snd_zero, sum_const_zero]
      show ({} : Broadcast T3) = { word := _ }
      congr 1; funext k
      simp only [wordOf, imageOf, show g (.a key.rho) = (0 : Mat) from rfl, Chain.app_zero, zero_add, ofQ, Moulin.Engine.nth]
      split_ifs <;> rfl
  have sh (j) : ∃ y, sM.share t j = some y ∧ y = curve 1 Ky (T3.point j) := by
    obtain ⟨v, hv⟩ := hst j (mem_sdiff.2 ⟨show j ∈ T3.members 0 by rw [trio_on_zero]; exact mem_univ _, notMem_empty _⟩)
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨_, hv, by simp⟩ : (sM.stored.find? fun y => y.1 = j ∧ y.2.1 = key).isSome)
    have := List.find?_some hy
    exact ⟨y.2.2, by simp only [State.share, t, Task.parties, mem_univ, if_true, hy, Option.map_some],
      by rw [hfrom y (List.mem_of_find?_eq_some hy), (of_decide_eq_true this).1, hKy]⟩
  obtain ⟨h₁, v₁, c₁, m₁, w₁, g₁, ⟨st, fl⟩, hc₁, half₁, ps₁⟩ := F.early2 xs first w' sM rfl
    (fun j _ => by obtain ⟨y, e, -⟩ := sh j; show (sM.share t j).isSome = true; rw [e]; rfl) (by rw [hlen]; decide)
    (by rw [List.countP_eq_zero.2 fun a ha => by simp [(hruns a ha).1, t, Task.cap]]; exact Nat.one_pos) (fun b hb i _ => congrFun (hruns b hb).2 i)
    (lookup_none _ _ fun q hq hqe => by
      obtain ⟨a, ha, hrid⟩ := tables_runs hp.1 q.1 (List.mem_map_of_mem hq)
      rw [hqe] at hrid
      simp only [Transcript.sid, Option.map_eq_some_iff] at hrid
      obtain ⟨_, _, hrid⟩ := hrid
      have := congrArg (·.1) hrid
      simp [rid₀, (hruns a ha).1, t] at this) {}
  obtain ⟨y₂, a₂, m₂, w₂, s₂, g₂, sy₂, half₂, ps₂, rp₂, mt₂, lh₂⟩ := gather_enter xs A (n + 2) rfl rfl rfl hbe.dith hc₁ (n := n) (by omega) F.calm hbe.done half₁ sM
    st.view m₁ (by decide)
  rw [ps₁] at sy₂ lh₂ ps₂
  set own₀ := keepB T' δ' batchReplies univ key 4 w'.committed n (fun _ => κ') sM
  set D₀ := D t T' δ' batchReplies (n + 1)
  set q₀ := fun j => batchQ t key D₀ κ'.revealed j
  set no := (entryAt t T' δ' batchReplies w'.committed n first κ').runNo
  obtain ⟨_, m₃, _, g₃, p₀, s₃, rfl, hp₀, rfl, lh₃, rp₃, mt₃⟩ := hub_load xs A (fun _ => rfl) first (S := univ) (c := c₁) base hbe hbl g₂ sy₂ lh₂
  choose p hpd using hbl.ends
  obtain rfl : p₀ = p first := by cases hp₀.symm.trans (hpd first); rfl
  have calm := calmW hbl.calm
  let own (j) : OutputShares := update (own₀ j) .part (depositShare t j (p j) (own₀ j))
  let D₁ := DlW g t univ own₀ D₀ q₀ 2
  have hD₁ : D₁.task = t := rfl
  have shown (j) := pool_shown g base hbe j (hpd j)
  have fld (j) (x : Output) (a : x ≠ .key) (b : x ≠ .pad) (c : x ≠ .part) : own j x = κ'.out j (own' t T' δ' j) x :=
    (update_of_ne c _ _).trans <| keepB_field hbe base.2.2.2 sM j x a b
  have img₀ (j) : (p j).image 0 ≠ none := (shown j).2 0 (by rw [hx]; rfl)
  obtain ⟨y₄, a₄, m₄, s₄, g₄, sy₄, rp₄, lh₄⟩ := gather_open xs A (n + 6) rfl rfl (t := t) rfl hD₁ (no := fun _ => no) (own := own) (p := p)
    (c := fun j => sM.runs.length + j) (fun _ _ h => Fin.ext (by simpa using h)) [] w₂ s₃ (by rw [mt₃, mt₂, show sM.attemptsSpent = 0 from hp.met]; decide) img₀
    (fun j => by
      obtain ⟨a, -, c⟩ := lrunW_seat g t univ own₀ (fun _ => no) D₀ q₀ 2 j
      have := (congrFun (lqW_eq hbl.calm 2 le_rfl) j).trans (hpd j)
      obtain ⟨f, k, hf, -⟩ := calm.fly 1 (by omega) j (mem_univ j)
      exact ⟨_, lh₃.runs j (mem_univ j), a, c, readyW (no := fun _ => no) (D₀ := D₀) hf this⟩) {} m₃
  let K' (m : ℕ) : OutputShares := withKey (K m) (cut (2944, 1280) (Ky m))
  have onc (j) : ∀ x ∈ read4, own j x = curve 1 (K' · x) (T3.point j) := fun x hx => by
    simp only [read4, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact (fld j (.cross 0) nofun nofun nofun).trans (hK j _ (.inl rfl))
    · exact (fld j (.nonce 0) nofun nofun nofun).trans (hK j _ (.inr (.inl rfl)))
    · exact (fld j (.noise 0) nofun nofun nofun).trans (hK j _ (.inr (.inr rfl)))
    · obtain ⟨y, e, rfl⟩ := sh j
      exact (update_of_ne (show Output.key ≠ .part from nofun) _ _).trans ((update_self ..).trans ((congrArg (fun x : Option Vals => cut (2944, 1280) (x.getD 0)) e).trans (cut_line ..)))
  have card : t.f + 1 ≤ #t.parties := by rw [tb_f]; show _ ≤ #(univ : Finset (Fin 3)); decide
  have nx (j k) : (own j (.nonce 0) k).2 = 0 := by rw [fld j (.nonce 0) nofun nofun nofun]; exact hq0 j k
  have hgo (j) : WaveGo g (fun j => (no, own j)) p D₁ [0] [] j :=
    wave_fits_fine t univ own p (fun j => muAt g (p j) []) [] (fun _ => rfl) (subset_univ _) trio_point_inj (fun a _ => trio_point_le a) card
      (fun j => (shown j).1) (X := (K' · (.nonce 0))) (C := (K' · (.noise 0))) (fun j _ => by rw [tb_f]; exact onc j _ (by simp [read4]))
      (fun j _ => by rw [tb_f]; exact onc j _ (by simp [read4])) (fun j => pool_d g base hbe j first (hpd j) (hpd first))
      (fun j _ => by rw [tb_f]; exact lin_keep (lin_gvPoints ..) (gv_reads _ _) (onc j)) ((gv_at _ _ _ hu0 hn0 hK0).trans h0) hj
      (waveQ₀ g p D₁ [0] []) (fun _ => rfl) j
  obtain ⟨cz, hcz, cz0⟩ := fit_at (t := t) rfl (tb_f key) fun j => lin_keep lin_zPoints z_reads (onc j)
  obtain ⟨_, m₅, _, g₅, c₅, s₅, rfl, rfl, rp₅, lb, cb, hlb, hcb, hsent⟩ := hub_wave xs A (fun _ => rfl) first (S := univ) (c := fun j => sM.runs.length + j)
    (fun j => (no, own j)) p D₁ [] rfl (tb_f key) (fun j => (shown j).1) nx hgo hcz g₄ sy₄ lh₄
  let a := runAt t T' δ' batchReplies (n + 1) first
  have ma : a ∈ w₂.runs := List.mem_of_getElem? ((half₂.runs first (all ▸ mem_univ _)).trans (by rw [if_pos (mem_univ _)]))
  have adg : a.transcript = D₀ := runAt_dg ..
  obtain ⟨y₆, a₆, m₆, w₆, g₆, sy₆, q₆, sub₆, ps₆, tb₆⟩ := gather_capped (g := g) xs A (n + 14) rfl rfl (t := t) rfl (i := first) (le_antisymm (min_le (mem_sdiff.2 ⟨mem_univ _, notMem_empty _⟩))
      (Finset.le_min fun _ _ => WithTop.coe_le_coe.2 (Nat.zero_le _))) w₂ s₅
    ⟨a, ma, by rw [adg]; rfl, runAt_seat ..⟩ rfl {} m₅
  have rep : (first, key) ∈ s₅.reports := rp₅ (rp₄ ▸ rp₃ (rp₂ ▸ hrep first))
  have su : (first :: seats.tail).toFinset = univ := by decide
  have word₀ : h₁.rounds[3]?.elim 0 (·.2.broadcast.word) = (D₀.reply 4).word := by
    obtain ⟨y, a, b⟩ := fl 3 (by omega)
    have e := replies_get t (own' t T' δ') batchReplies (show 3 < n + 1 by omega)
    simp only [Option.mem_def.1 a, Option.elim_some, b, D₀, Transcript.reply, D, List.reverse_reverse, List.getD_eq_getElem?_getD, L, show 4 - 1 = 3 from rfl, e]; rfl
  have b₁ : Goes g (listed xs A) (batch (first :: seats.tail) first key 4 1) {} ((2 : ℕ), (w', sM)) (none, true) m₅ ((n + 14 : ℕ), (w₂, s₅)) := by
    unfold batch
    rw [su]
    refine g₁.bind ?_
    dsimp only
    rw [st.last, if_pos (show (Task.batch univ key 4 : Task T3).slots = 0 from rfl), word₀]
    refine g₃.bind ?_
    simp only [signingSessions]
    refine (Goes.hear xs A _ _ (n + 5) _).bind ?_
    rw [show (A (n + 5 + 1)).request = some ([0], []) from rfl, Option.filter_some, if_pos (by simpa using img₀ first)]
    exact g₅.bind ((Goes.hear xs A _ _ (n + 12) _).bind (Goes.pure _ _ _))
  obtain ⟨y₇, g₇, f₇⟩ : ∃ y, Goes g (listed xs A) (coordBeforeCommit t key (t.plan.party t first) {} {} 0) m₅ ((n + 15 : ℕ), (w₂, s₅)) (.inl y) m₆ ((n + 16 : ℕ), (w₆, s₅)) ∧
      y.blamed = [] ∧ y.disputes = [] ∧ y.misfit = none := by
    obtain ⟨k, e⟩ := member_first t first
    rw [e, coordBeforeCommit]
    refine ⟨sortMessages t y₆ ?due, g₆.bind ?go, List.filter_eq_nil_iff.2 fun j _ => ?names, List.filterMap_eq_nil_iff.2 fun j _ => ?pairs, rfl⟩
    case go =>
      dsimp only
      rw [if_pos (.inr (.inr (.inl (List.ne_nil_of_mem (List.mem_filter.2 ⟨(mem_sort _).2 (mem_univ first), by rw [q₆]⟩)))))]
      exact Goes.pure _ _ _
    all_goals rcases sy₆ j with e | e <;> simp [e]
  have b₂ : Goes g (listed xs A) (batch (first :: seats.tail) first key 4 0) m₅ ((n + 15 : ℕ), (w₂, s₅)) (some y₇, false) m₆ ((n + 16 : ℕ), (w₆, s₅)) := by
    unfold batch
    rw [su]
    exact g₇.bind (Goes.pure _ _ _)
  obtain ⟨P, S, l₂⟩ : ∃ P S, Goes g (listed xs A) (lifetime key 4 1 { allowed := seats }) m₅ ((n + 14 : ℕ), (w₂, s₅)) (P, [(S, y₇)]) m₆ ((n + 16 : ℕ), (w₆, s₅)) := by
    simp only [lifetime]
    refine ⟨Selector.note 0 { allowed := seats } (first :: seats.tail) y₇, if y₇.misfit.isSome then first :: seats.tail else
      (Selector.widen 0 { allowed := seats } (first :: seats.tail)).1, (Goes.hear xs A _ _ (n + 13) _).bind ?_⟩
    rw [hl.home, pick_three _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩]
    simp only [A, chosen_three]
    exact Goes.bind b₂ ((Goes.pure _ _ _).bind (Goes.pure _ _ _))
  have hU : Goes g (listed xs A) (do
      let a ← askCorrupt {}; pure (a.key, ← lifetime a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) 2 {})) {}
      ((0 : ℕ), GameState.init) (key, P, [(S, y₇)]) m₆ ((n + 16 : ℕ), (w₆, s₅)) := by
    refine (Goes.hear0 xs A {} (path_walk _ hpath rfl).2).bind (Goes.bind ?_ (Goes.pure _ _ _))
    show Goes g _ (lifetime key 4 (1 + 1) {}) _ _ _ _ _
    rw [lifetime]
    refine (Goes.hear xs A _ _ 0 _).bind ?_
    rw [hl.home, pick_three _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩]
    simp only [A, chosen_three]
    exact Goes.bind b₁ (Goes.bind l₂ (Goes.pure _ _ _))
  have hW : Walk g (((listed xs A).withCoordinator 2 ()).serve (host (μR (G := T3))) GameState.init) ((key, P, [(S, y₇)], m₆.missed), (w₆, s₅)) := by
    have ha := walk_nest (listed xs A) _ _ _ _ _ _ _ hU
    unfold Cheaters.withCoordinator
    exact Under.map (fun y => (y.1.1.1, y.1.1.2.1, y.1.1.2.2, y.1.2.missed)) ha
  obtain ⟨c0, hc0, z0⟩ := fit_at (t := t) rfl (tb_f key) (l := fun _ => 0) (c := fun _ => 0) fun _ => (curve_zero_vals ..).symm
  have nx0 (k) : (K' 0 (.nonce 0) k).2 = 0 := by
    obtain ⟨c, a, b⟩ := fit_at (t := t) rfl (tb_f key) (l := fun _ => (0 : Vals)) (c := fun m => ofQ fun k => (K' m (.nonce 0) k).2) fun j =>
      funext fun k => Prod.ext (by rw [vals_curve_fst]; simp [ofQ]) (by
        have := congrArg (fun v => (v k).2) (onc j (.nonce 0) (by simp [read4]))
        rw [vals_curve_snd] at this ⊢
        exact (nx j k).symm.trans this)
    cases hc0.symm.trans a
    exact congrArg (fun v => (v k).2) (b.symm.trans z0)
  have akept : a.result = some κ' := kept_at (hbe.done first)
  have arid : a.transcript.sid = some (rid₀ t T' δ' batchReplies) := by rw [adg]; exact D_rid ..
  let v : Correct.Phase T3 := ⟨no, key, waveDg D₁ [0] [], 0, κ'.revealed, fun _ => 0, lb, fun j => zPoints (own j), c0, cb, cz, 0⟩
  have word : (v.d.reply 4).word = 0 := by
    obtain ⟨l, e⟩ := (DlW_suffix g t univ own₀ D₀ q₀ 2).trans (List.suffix_cons ({ request := ([0], []) } : Broadcast T3) _)
    have e' : v.d.past = l ++ (L t T' δ' batchReplies (n + 1)).reverse := e.symm
    rw [Transcript.reply, e', List.reverse_append, List.reverse_reverse, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rw [L_length]; omega), List.getElem?_eq_getElem (by rw [L_length]; omega), Option.getD_some]
    exact words_zero _ _ _ _ (List.getElem_mem _)
  have img : v.image 0 0 = 0 := funext fun k => by
    simp only [Correct.Phase.image, word, show v.told 0 = some x from hx, Option.getD_some, rounded_zero _ hx0, Pi.zero_apply, Prod.snd_zero, zero_add]
    simp [Common.image, Chain.app_zero, modq]
  have H (pick) : v.Completed (w₆, s₅) 0 pick a own := ⟨⟨⟨by rw [adg]; rfl, _, _, rfl⟩, ⟨first, rep⟩, ⟨sub₆ ma, by rw [arid]; rfl, by
      rw [arid, ps₆, ps₂]
      refine List.getElem?_idxOf ?_
      unfold passedAfter; split_ifs with h
      exacts [lookup_isSome_iff.1 h, List.mem_map_of_mem (List.mem_append_right _ List.mem_cons_self)], κ', akept, rfl⟩,
    by rw [show v.τ = 0 from rfl, img, Chain.app_zero]; exact (add_zero _).symm⟩, fun j _ => hsent j, ⟨hc0, hlb, hcz⟩⟩
  have dig : v.digits 0 0 = some (enc' 14 0) := by
    show some (enc' 14 fun k => (c0 0 (1536 * 0 + k)).2 + v.image 0 0 k) = _
    rw [img, z0]; exact congrArg (some ∘ enc' 14) (funext fun k => add_zero _)
  have pk : Correct.picksAt g v 0 = some ⟨least v.d.task.row 0 (enc' 14 0) 0, take 48 Live.fineOut, Live.fineBall⟩ := by
    simp only [Correct.picksAt, Ask.ans]
    rw [if_pos (by omega), show g (.a v.key.rho) = (0 : Mat) from rfl, dig, Option.bind_some, Up.Table.pick]
    simp only [g, fine_h, Live.fine_ball, first_fine, Option.map_some]
  have tk : v.taken (Correct.picksAt g v) = [0] := by
    have l : v.attempts.filter (Correct.picksAt g v · ≠ none) = [0] := List.filter_cons_of_pos (by simp [pk])
    rw [Correct.Phase.taken, l]; exact List.filter_cons_of_pos (by simpa using hcb)
  refine ⟨T3, listed xs A, 2, g, _, _, v, trio_ok 1, noStarts_listed (filter_starts xs₀), fun x s => ?_,
    ⟨fun z => by cases z <;> first | exact PMF.mem_support_uniformOfFintype _ | exact Chain.table_mem _, hW, first, rep⟩, fun y my => ?_, rfl,
    fails_of pk dig (by rw [tk]; simp [v]) (H _) ?_ (not_not.2 ⟨trivial, Live.fine_weight,
      public_zero rfl (public_plain rfl rfl rfl hplain (walk_sane (trio_ok 1) hW (MoulinHelped.keeps _ _ (trio_ok 1) (planned _ (trio_ok 1))).1) hN'
        (fun j => sub₆ (List.mem_of_getElem? ((half₂.runs j (all ▸ mem_univ _)).trans (by rw [if_pos (mem_univ _)]))))
        (tb₆ ▸ half₂.table (.inr ⟨first, mem_univ _⟩)) adg 0) fun k => by
        rw [Correct.Phase.x, show v.d.task = tb key from rfl, tb_f, show (tb key).parties = univ from rfl, total_line fun j => onc j (.nonce 0) (by simp [read4])]
        exact hn0 k⟩)⟩
  · simp only [listed]
    split
    · refine Law.calls_bind.2 (Law.calls_iff.1 (calls_listed_moves xs fun x u => ?_) |>.imp fun _ _ _ => trivial)
      have := hp.2 x (List.mem_filter.1 u).1
      split; exacts [((this _ _ _).1 rfl).elim, ((this _ _ _).2 _ rfl).elim, rfl]
    · trivial
  · exact List.mem_singleton.1 my ▸ f₇
  · refine accepted_fine _ hT0 _ _ _ fun k => ?_
    show (cz 0 _).2 + Correct.offset _ k + 0 = _
    rw [cz0, z_at _ nx0 (show K' 0 .key = 0 from hK0), add_zero]; exact zero_add _
end MoulinHelped.Witness.Beside
