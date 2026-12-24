import MoulinHelped.Fallback.Proof.Steps
import MoulinHelped.Fallback.Witness.SixStatement
import MoulinHelped.Fallback.Witness.SixWave
import MoulinHelped.Witness.PhaseBesideCoordinator.All
/-! The run in which a six-round phase gives a signature that the coordinator counts. -/
open Common Shared.Gauss MoulinMajority
noncomputable section
namespace MoulinHelped.Witness.Beside
open Classical Finset Function MoulinHelped MoulinHelped.Witness MoulinHelped.Witness.More Shared.Games Moulin.Proof Common MoulinHelped.Packed.CoordinatorWitness Fallback
open Moulin.Proof.Box (Ora X)
open Moulin.Base.Four.Wit.Walk (Walk Under)

/-- One attempt is taken and its signature is accepted, so the coordinator counts one. -/
theorem valid_one {G : Setup} {g : Oracles} {v : ℕ → Correct.Phase G} {p wt} (hp : Correct.picksAt g (v 0) 0 = some p)
    (hw : (v 0).digits (g (.a (v 0).key.rho)) 0 = some wt) (tk : (v 0).taken (Correct.picksAt g (v 0)) = [0])
    (acc : Correct.Accepted g ((v 0).key.pk (g (.a (v 0).key.rho))) (v 0).msg
      (Correct.assemble ((v 0).key.pk (g (.a (v 0).key.rho))) wt p ((v 0).z (Correct.picksAt g (v 0)) p))) :
    fixed g (validSignatures v) = .pure 1 := by
  set A := g (.a (v 0).key.rho)
  have e : fixed g (each 32 fun τ : Fin 32 => ((v 0).digits A τ).elim (pure none)
      (pickOffset (v 0).d.task.row hash A (Up.Table.mu g ((v 0).key.pk A) (v 0).msg))) =
      PMF.pure fun τ : Fin 32 => ((v 0).digits A τ).bind (Up.Table.pick g (v 0).d.task.row A (Up.Table.mu g ((v 0).key.pk A) (v 0).msg)) :=
    Up.fixed_each_pure g fun τ => by
      cases (v 0).digits A τ with
      | none => rfl
      | some x => exact Up.fixed_steer g _ A _ x
  have pk : (fun τ => if h : τ < 32 then (fun τ : Fin 32 => ((v 0).digits A τ).bind (Up.Table.pick g (v 0).d.task.row A
      (Up.Table.mu g ((v 0).key.pk A) (v 0).msg))) ⟨τ, h⟩ else none) = Correct.picksAt g (v 0) := funext fun τ => by
    simp only [Correct.picksAt, Ask.ans, dite_eq_ite, A]
  have each' (τ : Fin 32) : ∃ b : Prop, fixed g (match Correct.picksAt g (v 0) τ, (v 0).digits A τ with
      | some p, some wt => KeyOnly.accepts hash 55 ((v 0).key.pk A) (v 0).msg (Correct.assemble ((v 0).key.pk A) wt p ((v τ).z (Correct.picksAt g (v 0)) p))
      | _, _ => (pure False : X Prop)) = .pure b ∧ (τ = 0 → b) := by
    by_cases h : τ = 0
    · subst h
      refine ⟨True, ?_, fun _ => trivial⟩
      rw [show ((0 : Fin 32) : ℕ) = 0 from rfl, hp, hw]; exact acc
    · split
      exacts [⟨_, Correct.accepts_eq .., fun e => (h e).elim⟩, ⟨_, rfl, fun e => (h e).elim⟩]
  choose b hb h0 using each'
  rw [validSignatures, Up.fixed_bind, show fixed g (call (Box.Ora.a (v 0).key.rho) : X _) = PMF.pure A from rfl, PMF.pure_bind, Up.fixed_bind,
    show fixed g (digest hash ((v 0).key.pk A) (v 0).msg) = PMF.pure (Up.Table.mu g ((v 0).key.pk A) (v 0).msg) from rfl, PMF.pure_bind,
    Up.fixed_bind, e, PMF.pure_bind]
  dsimp only
  rw [pk, Up.fixed_bind, Up.fixed_each_pure g (a := b) fun τ => by rw [congrFun pk τ]; exact hb τ, PMF.pure_bind, tk]
  refine congrArg PMF.pure ?_
  have b0 : ∃ h : 0 < 32, b ⟨0, h⟩ := ⟨by norm_num, h0 0 rfl⟩
  rw [List.countP_singleton, if_pos (decide_eq_true b0)]
set_option maxHeartbeats 800000 in
theorem signsInSix : Fallback.Witness.SignsInSix := by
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
  have z₂ (i) : (sentAfter t T' δ' batchReplies 2 i).toCoordinator = 0 := by
    obtain ⟨m, k, e, -⟩ := hbe.calm.fly 2 (by omega) i (mem_univ i)
    obtain ⟨s, a, b⟩ := third_told (t := t) rfl i ((V t T' δ' batchReplies 0).broadcast, (V t T' δ' batchReplies 0).broadcast.list)
      ((V t T' δ' batchReplies 1).broadcast, (V t T' δ' batchReplies 1).broadcast.list) []
    cases (sent_after _ _ e).symm.trans a
    have e' : after t i (L t T' δ' batchReplies 2) = _ := e
    simp only [sentAfter, nextBody, e', b]; exact hplain.field (t := t) i rfl
  have F : Follows g t key T' δ' batchReplies (More.slot t w'.runs.length) A (n + 1) κ' := by
    refine ⟨⟨trio_ok 1, ok⟩, rfl, ⟨_, _, rfl, rfl⟩, all ▸ ⟨first, mem_univ _⟩, hbe.dith, fun _ _ u => (notMem_empty _ u).elim, ?_, rfl,
      ⟨Iio 4, (show #(Iio (4 : Fin 64)) = 4 ∧ ∀ c ∈ Iio (4 : Fin 64), c.val < 2 * 4 by decide), by rw [show (Iio (4 : Fin 64)).image (·.val) = range 4 by decide]; rfl⟩, ?_, fun _ => rfl, hbe.long,
      ⟨all ▸ hbe.calm.fly, all ▸ hbe.calm.echo, all ▸ hbe.calm.entry⟩,
      fun i u j => let ⟨m, k, e, _⟩ := hbe.calm.fly i u j (mem_univ j); ⟨m, k, e⟩, hbe.done, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩
    · show ({ nonces := _ } : Broadcast T3) = _
      congr 1; funext j
      rw [if_pos (show j ∈ t.parties \ T3.corrupt from mem_sdiff.2 ⟨mem_univ j, notMem_empty j⟩), slot_eq rfl, hlen]
    · simp only [z₂, Pi.zero_apply, Prod.snd_zero, sum_const_zero]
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
  obtain ⟨_, m₅, _, g₅, c₅, s₅, r₀, r₁, r₂, r₃, r₄, r₅, rfl, rfl, rp₅, f₁, f₄, f₅, hsent⟩ := seen_wave xs A (fun _ => rfl) first (S := univ) (c := fun j => sM.runs.length + j)
    (fun j => (no, own j)) p D₁ [] rfl (tb_f key) (fun j => (shown j).1) nx hgo hcz g₄ sy₄ lh₄
  let a := runAt t T' δ' batchReplies (n + 1) first
  have ma : a ∈ w₂.runs := List.mem_of_getElem? ((half₂.runs first (all ▸ mem_univ _)).trans (by rw [if_pos (mem_univ _)]))
  have adg : a.transcript = D₀ := runAt_dg ..
  obtain ⟨y₆, a₆, m₆, w₆, g₆, sy₆, q₆, sub₆, ps₆, tb₆⟩ := gather_capped (g := g) xs A (n + 13) rfl rfl (t := t) rfl (i := first) (le_antisymm (min_le (mem_sdiff.2 ⟨mem_univ _, notMem_empty _⟩))
      (Finset.le_min fun _ _ => WithTop.coe_le_coe.2 (Nat.zero_le _))) w₂ s₅
    ⟨a, ma, by rw [adg]; rfl, runAt_seat ..⟩ rfl {} m₅
  have rep : (first, key) ∈ s₅.reports := rp₅ (rp₄ ▸ rp₃ (rp₂ ▸ hrep first))
  have su : (first :: seats.tail).toFinset = univ := by decide
  have word₀ : h₁.rounds[3]?.elim 0 (·.2.broadcast.word) = (D₀.reply 4).word := by
    obtain ⟨y, a, b⟩ := fl 3 (by omega)
    have e := replies_get t (own' t T' δ') batchReplies (show 3 < n + 1 by omega)
    simp only [Option.mem_def.1 a, Option.elim_some, b, D₀, Transcript.reply, D, List.reverse_reverse, List.getD_eq_getElem?_getD, L, show 4 - 1 = 3 from rfl, e]; rfl
  obtain ⟨c0, hc0, z0⟩ := fit_at (t := t) rfl (tb_f key) (l := fun _ => 0) (c := fun _ => 0) fun _ => (curve_zero_vals ..).symm
  have nx0 (k) : (K' 0 (.nonce 0) k).2 = 0 := by
    obtain ⟨c, a, b⟩ := fit_at (t := t) rfl (tb_f key) (l := fun _ => (0 : Vals)) (c := fun m => ofQ fun k => (K' m (.nonce 0) k).2) fun j =>
      funext fun k => Prod.ext (by rw [vals_curve_fst]; simp [ofQ]) (by
        have := congrArg (fun v => (v k).2) (onc j (.nonce 0) (by simp [read4]))
        rw [vals_curve_snd] at this ⊢
        exact (nx j k).symm.trans this)
    cases hc0.symm.trans a
    exact congrArg (fun v => (v k).2) (b.symm.trans z0)
  rw [← same_late] at g₃
  obtain ⟨y₃, e₃, g₃⟩ := goes_of_map g₃
  obtain ⟨l₀, rfl⟩ : ∃ l, y₃ = .inr (some (p first), fun j => sM.runs.length + j, l) := by
    rcases y₃ with y | ⟨b, c, l⟩ <;> cases e₃
    exact ⟨l, rfl⟩
  let bs : BatchSeen T3 := ⟨t, key, h₁, l₀, κ'.revealed⟩
  let v := bs.six [0] [] [r₀, r₁, r₂, r₃, r₄, r₅]
  have word (τ) : ((v τ).d.reply 4).word = 0 := by
    have e' : (v τ).d.past = ({ request := ([0], []) } :: (l₀.dropLast.map (·.view.broadcast)).reverse) ++ (h₁.rounds.map (·.2.broadcast)).reverse := rfl
    obtain ⟨y, a, b⟩ := fl 3 (by omega)
    have e := replies_get t (own' t T' δ') batchReplies (show 3 < n + 1 by omega)
    rw [Transcript.reply, e', List.reverse_append, List.reverse_reverse, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rw [List.length_map, st.len]; omega), List.getElem?_map, Option.mem_def.1 a, Option.map_some, Option.getD_some, b]
    exact words_zero _ _ _ _ (List.mem_of_getElem? e)
  have img : (v 0).image 0 0 = 0 := funext fun k => by
    simp only [Correct.Phase.image, word, show (v 0).told 0 = some x from hx, Option.getD_some, rounded_zero _ hx0, Pi.zero_apply, Prod.snd_zero, zero_add]
    simp [Common.image, Chain.app_zero, modq]
  have dig : (v 0).digits 0 0 = some (enc' 14 0) := by
    show some (enc' 14 fun k => (r₁.fitted.getD 0 0 (1536 * 0 + k)).2 + (v 0).image 0 0 k) = _
    rw [img, f₁]; exact congrArg (some ∘ enc' 14) (funext fun k => add_zero _)
  have pk : Correct.picksAt g (v 0) 0 = some ⟨least t.row 0 (enc' 14 0) 0, take 48 Live.fineOut, Live.fineBall⟩ := by
    simp only [Correct.picksAt, Ask.ans]
    rw [if_pos (by omega), show g (.a (v 0).key.rho) = (0 : Mat) from rfl, dig, Option.bind_some, Up.Table.pick]
    simp only [g, fine_h, Live.fine_ball, first_fine, Option.map_some]
    rfl
  have tk : (v 0).taken (Correct.picksAt g (v 0)) = [0] := by
    have l : (v 0).attempts.filter (Correct.picksAt g (v 0) · ≠ none) = [0] := List.filter_cons_of_pos (by simp [pk])
    rw [Correct.Phase.taken, l]; exact List.filter_cons_of_pos (decide_eq_true (by rw [List.idxOf_cons_self]; exact f₄))
  have pub : (v 0).pub.1 = 0 := by
    obtain ⟨v₂, e⟩ := st.third (by omega)
    have sum : h₁.roundingSum t = 0 := funext fun k => by simp only [RoundLog.roundingSum, e, Option.elim_some, z₂, Pi.zero_apply, Prod.snd_zero, sum_const_zero]
    show (bs.publicNonce 0).1 = 0
    simp only [BatchSeen.publicNonce, bs, sum, hx, Option.getD_some, rounded_zero _ hx0, show t.slots = 0 from rfl, if_true]
    funext k; simp [both, modq]
  have one : fixed g (validSignatures v) = .pure 1 := valid_one pk dig tk (accepted_fine _ hT0 _ _ _ fun k => by
    show (r₅.fitted.getD 0 0 _).2 + Correct.offset _ k + (v 0).pub.1 k = _
    rw [f₅, Option.getD_some, cz0, z_at _ nx0 (show K' 0 .key = 0 from hK0), pub]; exact (add_zero _).trans (zero_add _))
  let M₁ : Memory T3 := ⟨0, [⟨[], false, true, false, 0, 1, 1⟩], [(v, 1)], []⟩
  have b₁ : Goes g (listed xs A) (Fallback.batch (first :: seats.tail) first key 4 1 { limit := 0 }) {} ((2 : ℕ), (w', sM))
      ((none, true), M₁) m₅ ((n + 13 : ℕ), (w₂, s₅)) := by
    unfold Fallback.batch
    rw [su]
    refine g₁.bind ?_
    dsimp only
    rw [st.last, if_pos (show (Task.batch univ key 4 : Task T3).slots = 0 from rfl), word₀]
    refine g₃.bind ?_
    dsimp only
    rw [phases_succ]
    refine (Goes.hear xs A _ _ (n + 5) _).bind ?_
    rw [show (A (n + 5 + 1)).request = some ([0], []) from rfl, Option.filter_some, if_pos (by simpa using img₀ first)]
    have near : decide (Disjoint (A (n + 5 + 1)).mute (t.parties \ t.signers)) = true := decide_eq_true (disjoint_empty_left _)
    have none : #(t.parties \ t.signers) = 0 := by rw [show t.signers = t.parties from rfl, sdiff_self]; rfl
    have k0 : kind (Task.batch univ key 4 : Task T3).afterCommit { limit := 0 } (A (n + 5 + 1)) [0] [] = 0 := by
      rw [kind, allows, if_neg (Nat.not_lt_zero _)]; exact if_pos near
    dsimp only
    rw [k0, taking, if_pos rfl, onePhase, if_pos rfl, map_eq_pure_bind]
    refine Goes.bind (a := (.none, v)) (g₅.bind (Goes.pure _ _ _)) ?_
    rw [if_neg (by simp)]
    refine (goes_oracles (a := 1) (walk_of (by rw [one]; exact (PMF.mem_support_pure_iff _ _).2 rfl)) _ _).bind ?_
    rw [spent]
    erw [near, none]
    exact Goes.pure _ _ _
  obtain ⟨y₇, g₇, f₇⟩ : ∃ y, Goes g (listed xs A) (coordBeforeCommit t key (t.plan.party t first) {} {} 0) m₅ ((n + 14 : ℕ), (w₂, s₅)) (.inl y) m₆ ((n + 15 : ℕ), (w₆, s₅)) ∧
      y.blamed = [] ∧ y.disputes = [] ∧ y.misfit = none ∧ y.silent ≠ [] := by
    obtain ⟨k, e⟩ := member_first t first
    rw [e, coordBeforeCommit]
    refine ⟨sortMessages t y₆ ?dd, g₆.bind ?go, List.filter_eq_nil_iff.2 fun j _ => ?names, List.filterMap_eq_nil_iff.2 fun j _ => ?pairs, rfl,
      List.ne_nil_of_mem (List.mem_filter.2 ⟨(mem_sort _).2 (mem_univ first), by rw [q₆]⟩)⟩
    case go =>
      dsimp only
      rw [if_pos (.inr (.inr (.inl (List.ne_nil_of_mem (List.mem_filter.2 ⟨(mem_sort _).2 (mem_univ first), by rw [q₆]⟩)))))]
      exact Goes.pure _ _ _
    all_goals rcases sy₆ j with e | e <;> simp [e]
  have b₂ : Goes g (listed xs A) (Fallback.batch (first :: seats.tail) first key 4 0 M₁) m₅ ((n + 14 : ℕ), (w₂, s₅)) ((some y₇, false), M₁) m₆
      ((n + 15 : ℕ), (w₆, s₅)) := by
    unfold Fallback.batch
    rw [su]
    exact g₇.bind (Goes.pure _ _ _)
  obtain ⟨P, S, l₂⟩ : ∃ P S, Goes g (listed xs A) (Fallback.lifetime key 4 1 { allowed := seats } M₁) m₅ ((n + 13 : ℕ), (w₂, s₅))
      ((P, [(S, y₇)]), M₁) m₆ ((n + 15 : ℕ), (w₆, s₅)) := by
    simp only [Fallback.lifetime]
    refine ⟨Selector.note 0 { allowed := seats } (first :: seats.tail) y₇, if y₇.misfit.isSome then first :: seats.tail else
      (Selector.widen 0 { allowed := seats } (first :: seats.tail)).1, (Goes.hear xs A _ _ (n + 12) _).bind ?_⟩
    rw [hl.home, pick_three _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩]
    simp only [A, chosen_three]
    exact Goes.bind b₂ ((Goes.pure _ _ _).bind (Goes.pure _ _ _))
  have hU : Goes g (listed xs A) (do
      let a ← askCorrupt {}; pure (a.key, ← Fallback.lifetime a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) 2 {} { limit := 0 })) {}
      ((0 : ℕ), GameState.init) (key, (P, [(S, y₇)]), M₁) m₆ ((n + 15 : ℕ), (w₆, s₅)) := by
    refine (Goes.hear0 xs A {} (path_walk _ hpath rfl).2).bind (Goes.bind ?_ (Goes.pure _ _ _))
    show Goes g _ (Fallback.lifetime key 4 (1 + 1) {} _) _ _ _ _ _
    rw [Fallback.lifetime]
    refine (Goes.hear xs A _ _ 0 _).bind ?_
    rw [hl.home, pick_three _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩]
    simp only [A, chosen_three]
    exact Goes.bind b₁ (Goes.bind l₂ (Goes.pure _ _ _))
  have hW : Walk g ((Fallback.beside (listed xs A) 2 0 ()).serve (host (μR (G := T3))) GameState.init)
      (((key, P, [(S, y₇)], m₆.missed), M₁), (w₆, s₅)) := by
    have ha := walk_nest (listed xs A) _ _ _ _ _ _ _ hU
    unfold Fallback.beside
    exact Under.map (fun y => ((y.1.1.1, y.1.1.2.1.1, y.1.1.2.1.2, y.1.2.missed), y.1.1.2.2)) ha
  refine ⟨T3, listed xs A, 2, g, _, _, first :: seats.tail, v, trio_ok 1, rfl, fun x s => ?_,
    ⟨fun z => by cases z <;> first | exact PMF.mem_support_uniformOfFintype _ | exact Chain.table_mem _, hW, first, rep⟩,
    by rw [su]; show _ = T3.members key.committee; rw [hl.home, trio_on_zero], by rw [su]; decide, rfl, rfl, fun j _ _ => ?_,
    fun y my => List.mem_singleton.1 my ▸ f₇, _, ⟨least t.row 0 (enc' 14 0) 0, take 48 Live.fineOut, Live.fineBall⟩, dig, Correct.picked_iff.2 ?_, Live.fine_weight⟩
  · simp only [listed]
    split
    · refine Law.calls_bind.2 (Law.calls_iff.1 (calls_listed_moves xs fun x u => ?_) |>.imp fun _ _ _ => trivial)
      have := hp.2 x (List.mem_filter.1 u).1
      have h2 := filter_starts xs₀ x u
      split
      · cases h2
      · exact ((this _ _ _).1 rfl).elim
      · exact ((this _ _ _).2 _ rfl).elim
      · rfl
    · trivial
  · obtain ⟨a, ma, a1, a2, a3, a4⟩ := hsent j
    refine ⟨a, ma, a1, ⟨4, by rw [a2, su]; rfl⟩, a4, { request := ([0], []) }, ?_, rfl, rfl⟩
    rw [Option.mem_def, show 6 - 1 = 5 + 0 from rfl, ← List.getElem?_drop, a3]; rfl
  · have := pk
    simp only [Correct.picksAt, Ask.ans] at this
    rwa [if_pos (by omega), show g (.a (v 0).key.rho) = (0 : Mat) from rfl, dig, Option.bind_some] at this
end MoulinHelped.Witness.Beside
