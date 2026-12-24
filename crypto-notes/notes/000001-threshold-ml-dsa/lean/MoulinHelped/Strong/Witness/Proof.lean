import MoulinHelped.Strong.Witness.Statement
import MoulinHelped.Strong.Witness.Frame
import MoulinHelped.Strong.Witness.Coins
/-! # What the count tells apart -/
open Common Common.Hop Moulin MoulinHelped.Correct MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Fast.Witness
open MoulinMajority (ofP Vals Twin curve)
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open MoulinHelped.Witness (hon CalmC HalfC numberedC own' L D rid₀ passedAfter enterAll keepB entryAt lq lateAt lateView lrun Dl LHalf batchQ PathN lateHeard runAt)
open MoulinHelped.Witness.More (Plain zeroSign)
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

variable (g : Oracles) in
variable (g : Oracles) in
theorem keepers_all (hH : ∀ y, g (Ora.h y) = Chain.full) (key : KeyInfo) (A₀ : Mat) (D : Transcript G) (msg : Bytes)
    (c : Party G → ℕ) (a : Party G → OnlineRun G) (pool : Party G → ReadyBatch) (w : World G) (b : Bool) (rx : Vals) :
    ∀ (l : List (Party G)) (s : State G), l.Nodup →
    (∀ j ∈ l, s.runs[c j]? = some (a j) ∧ (a j).party = j ∧ (a j).transcript = D ∧ (a j).result = some (some (pool j)) ∧
      (pool j).key = key ∧ (pool j).A = A₀ ∧ (pool j).image 0 ≠ none ∧ j ∈ D.task.signers ∧ (a j).own.2 .macKeys = 0 ∧
      (a j).own.2 .part = 0 ∧ (a j).own.2 (.nonce 0) = 0) →
    s.attemptsSpent + l.length ≤ G.maxAttempts → (∀ v ∈ s.fast.pads, v.2 = 0) →
    ∃ xs s', Witness.Path Task.plan g (w, (s, b)) xs (w, (s', b)) ∧ s'.tags = s.tags ∧ s'.stored = s.stored ∧
      s'.reports = s.reports ∧
      s'.sessions = l.reverse.map (fun _ => (key.keyNo, firstDg D msg, msg, Hop.eval g (digest hash (key.pk A₀) msg))) ++
        s.sessions ∧
      (∀ i e, s.runs.length ≤ i → s'.runs[i]? = some e → ∃ j ∈ l, e.own = (a j).own ∧ e.log.map (·.1) = flightsOf D.task j (pool j) rx) ∧
      s.runs.length ≤ s'.runs.length ∧ (∀ i < s.runs.length, (∀ j ∈ l, i ≠ c j) → s'.runs[i]? = s.runs[i]?) ∧
      (∀ m ∈ s.fast.marks, m ∈ s'.fast.marks) ∧ (∀ j ∈ l, (j, firstDg D msg) ∈ s'.fast.marks.map (·.1)) ∧
      (∀ v ∈ s'.fast.pads, v.2 = 0) ∧ (∀ x ∈ s.fast.waits, x.1 < s.runs.length → x ∈ s'.fast.waits) ∧ s.fast.pads ⊆ s'.fast.pads ∧
      ∀ j ∈ l, ∃ (n : ℕ) (e : OnlineRun G), s'.runs[n]? = some e ∧ e.party = j ∧
        e.transcript = ⟨D.task, ({} : Broadcast G) :: { sum := rx } :: ({} : Broadcast G) :: (firstDg D msg).past⟩ ∧
        e.log.length = 4 ∧ (j, e.transcript) ∈ s'.fast.marks.map (·.1) ∧ e.log.map (·.2.sum) = [0, 0, v3Of g (a j) (pool j) msg, 0] ∧
        e.log.map (·.1) = flightsOf D.task j (pool j) rx ∧ e.own = (a j).own ∧ (∃ k, (n, k) ∈ s'.fast.waits) ∧
        (∀ d ∈ [firstDg D msg, ⟨D.task, {} :: (firstDg D msg).past⟩, ⟨D.task, { sum := rx } :: {} :: (firstDg D msg).past⟩, e.transcript], d ∈ s'.fast.pads.map (·.1)) ∧
        ∀ y ∈ e.log, y.2.sum = y.1.shown (y.1.body (additiveShares D.task j (a j).own.2)).sum
  | [], s, _, _, _, hpad => ⟨[], s, .nil _, rfl, rfl, rfl, by simp, fun _ _ l h => absurd (List.getElem?_eq_some_iff.1 h).1 (by omega), le_rfl, fun _ _ _ => rfl, fun _ h => h,
      fun _ h => absurd h List.not_mem_nil, hpad, fun _ h _ => h, fun _ h => h, fun _ h => absurd h List.not_mem_nil⟩
  | j :: l, s, hnd, hl, hmet, hpad => by
    obtain ⟨hc, hseat, hdg, hk, hkey, hA, h0, hkeep, hg, hp, hnx⟩ := hl j List.mem_cons_self
    obtain ⟨xs, s₁, hp1, htag, hrec, hrep, hwv, hmet1, hlen, hother, hmk, hmine, hpad1, hwt, hsub, e, he, hes, hed, hel, hem, hlog, hfl, hown, ⟨kw, hkw⟩, hds, hsh⟩ :=
      keeper_waits g hH w b s (c j) (a j) hc (pool j) hk msg h0 (by simp only [List.length_cons] at hmet; omega)
        (by rw [hdg]; rw [← hseat] at hkeep; exact hkeep) hg hp hnx rx hpad
    have hfirst : dOf (a j) msg = firstDg D msg := by simp [dOf, shortRun, firstDg, hdg]
    have hl₁ : ∀ j' ∈ l, s₁.runs[c j']? = some (a j') ∧ (a j').party = j' ∧ (a j').transcript = D ∧
        (a j').result = some (some (pool j')) ∧ (pool j').key = key ∧ (pool j').A = A₀ ∧ (pool j').image 0 ≠ none ∧
        j' ∈ D.task.signers ∧ (a j').own.2 .macKeys = 0 ∧ (a j').own.2 .part = 0 ∧ (a j').own.2 (.nonce 0) = 0 := by
      intro j' hj'
      obtain ⟨hc', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hl j' (List.mem_cons_of_mem _ hj')
      have hne : c j' ≠ c j := by
        intro h
        rw [h, hc] at hc'
        have ha : a j = a j' := Option.some.inj hc'
        have hjj : j' = j := by rw [← h1, ← ha, hseat]
        exact (List.nodup_cons.1 hnd).1 (hjj ▸ hj')
      have hlt : c j' < s.runs.length := by rcases List.getElem?_eq_some_iff.1 hc' with ⟨h, -⟩; exact h
      exact ⟨by rw [hother _ hne hlt, hc'], h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    obtain ⟨ys, s', hp', htag', hrec', hrep', hwv', hnew', hlen', hother', hmk', hmine', hpad', hwt', hsub', hruns'⟩ :=
      keepers_all hH key A₀ D msg c a pool w b rx l s₁ (List.nodup_cons.1 hnd).2 hl₁
        (by simp only [List.length_cons] at hmet; omega) hpad1
    have hkeepn : ∀ j' ∈ l, s.runs.length ≠ c j' := by
      intro j' hj' h
      obtain ⟨hc', -⟩ := hl j' (List.mem_cons_of_mem _ hj')
      have : c j' < s.runs.length := by rcases List.getElem?_eq_some_iff.1 hc' with ⟨h, -⟩; exact h
      omega
    refine ⟨xs ++ ys, s', path_append g hp1 hp', htag'.trans htag, hrec'.trans hrec, hrep'.trans hrep, ?_, fun i x hi hx => ?_,
      by omega, fun i hi hne => ?_, fun m hm => hmk' m (hmk m hm), fun j' hj' => ?_, hpad',
      fun x hx lt => hwt' x (hwt x hx lt.ne) (by omega), List.Subset.trans hsub hsub', fun j' hj' => ?_⟩
    · rw [hwv', hwv, hfirst]
      simp [muOf, hkey, hA]
    · rcases hi.eq_or_lt with rfl | lt
      · cases ((hother' s.runs.length (by omega) hkeepn).trans he).symm.trans hx
        exact ⟨j, List.mem_cons_self, hown, by rw [hfl, hdg, hseat]⟩
      · exact (hnew' i x (by omega) hx).imp fun _ h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩
    · rw [hother' i (by omega) fun j' hj' => hne j' (List.mem_cons_of_mem _ hj'), hother i (hne j List.mem_cons_self) hi]
    · rcases List.mem_cons.1 hj' with rfl | hj'
      · obtain ⟨m, hm, he⟩ := List.mem_map.1 hmine
        exact List.mem_map.2 ⟨m, hmk' m hm, by rw [he, hseat, hfirst]⟩
      · exact hmine' j' hj'
    · rcases List.mem_cons.1 hj' with rfl | hj'
      · refine ⟨s.runs.length, e, ?_, by rw [hes, hseat], by rw [hed, hfirst, hdg], hel, ?_, hlog, by rw [hfl, hdg, hseat], hown,
          ⟨kw, hwt' _ hkw (by omega)⟩, fun d hd => List.map_subset _ hsub' (hds d (by rwa [hfirst, hdg])), by rwa [hdg, hseat] at hsh⟩
        · have := hother' s.runs.length (by omega) hkeepn
          rwa [he] at this
        · obtain ⟨m, hm, hme⟩ := List.mem_map.1 hem
          exact List.mem_map.2 ⟨m, hmk' m hm, by rw [hme, hseat]⟩
      · exact hruns' j' hj'
theorem tells_at {G : Setup} (hD : Duo G) (room : 6 ≤ G.maxRuns ∧ 0 < G.maxKeys ∧ 0 < G.maxBatches ∧ 2 ≤ G.maxAttempts) (j₀ : Party G)
    (e₀ : j₀ ∉ G.corrupt ∧ G.point j₀ ∈ ({1, 2} : Finset ℕ))
    (hmk : (Task.keygen 0 : Task G).Ok) (hok' : ∀ key : KeyInfo, key.committee = 0 → (Task.batch (G.members 0) key sizeD : Task G).Ok)
    (hC : G.corrupt = ∅) {cb : ℕ → Bool} (hcb : ∀ j, 552 ≤ j → cb j = false) (true' passes sound : Bool) (alt : Fp) (ne : true' = false → ((More.coinW cb).gn : Fp) ≠ alt)
    (verdict : Accepts (G.params 0).row (if true' then ((More.coinW cb).gn : Fp) else alt) 0 ↔ passes)
    (honest : Accepts (G.params 0).row ((More.coinW cb).gn : Fp) 0 ↔ sound) :
    Strong.Ends true' passes sound (if true' = true ∧ Accepts (G.params 0).row ((More.coinW cb).gn : Fp) 0 then 1 else 0) := by
  have hG := hD.1
  have on0 (j : Party G) : j ∈ G.members 0 := by rw [hD.2.2.1]; exact mem_univ j
  have hc3 : #(hon (Task.keygen 0 : Task G)) ≤ 3 := (card_le_univ _).trans (by rw [Fintype.card_fin, hD.2.1])
  have hneK : (hon (Task.keygen 0 : Task G)).Nonempty := ⟨j₀, mem_sdiff.2 ⟨on0 _, e₀.1⟩⟩
  set g := Chain.table
  have hH : ∀ y, g (Box.Ora.h y) = Chain.full := fun _ => rfl
  obtain ⟨δ, hδ⟩ := exists_dith
  obtain ⟨T, hT⟩ := More.key_table hG (Task.keygen 0 : Task G) hmk rfl δ
  obtain ⟨n, key, w, s, ⟨xs, hp⟩, hk⟩ := key_reachedN hG (Task.keygen 0 : Task G) rfl hmk hneK (by omega) room.2.1 hδ hT
  obtain ⟨hst, ⟨u, hu⟩, hpass, hmet, hhome⟩ := start_of_keyed G g 0 _ T δ n key w s xs sizeD hG rfl room.2.2.1
    (by omega) hp hk
  have hneB : (hon (Task.batch (G.members 0) key sizeD : Task G)).Nonempty := hneK
  obtain ⟨ys, z₁, c, r, p, w', s', Dr, said, T', rr, N, x, hpN, hstep, hDt, hmet', hrecs, -, hword, ⟨pool, no, hno, hall⟩, ⟨hPl, hTC⟩, hN3, hruns, htab,
    hsuf, hx0, htold⟩ := batch_coins hcb g hneB hG (hok' key hhome) rfl rfl hst (by rw [hhome]; exact hu) hpass
  set t : Task G := Task.batch (G.members 0) key sizeD with ht_def
  have hPall : PathN g Play.init (xs ++ ys ++ [.online (.next c r p)]) (w', (s', false)) :=
    PathN.append g (PathN.append g hp hpN)
      ⟨Path.single g hstep, fun x hx => by rw [List.mem_singleton.1 hx]; exact noWave_next _ _ _⟩
  have hinv0 : Approvals.Core.Inv ((Play.init : Play G).1, (Play.init : Play G).2.1) :=
    ⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩
  have hside : s'.fast = {} := side_pathN hG hPall hinv0 rfl
  have hwv0 : s'.sessions = [] := More.waves_pathN hG hPall hinv0
  have hmet0 : s'.attemptsSpent = 0 := hmet'.trans hmet
  have hhon : ∀ j ∉ G.corrupt, j ∈ hon t := fun j hj => mem_sdiff.2 ⟨on0 j, hj⟩
  have : Nonempty (OnlineRun G) := ⟨(hall j₀ (hhon _ e₀.1)).choose_spec.choose⟩
  choose! ci ai hci hseat hdg hkept hkey hA hi0 hg hnx hpt hnum hc0 hc1 using fun j (hj : j ∉ G.corrupt) => hall j (hhon j hj)
  replace hkey := hkey j₀; replace hA := hA j₀; replace hi0 := hi0 j₀
  have hkey := hkey e₀.1; have hA := hA e₀.1; have hi0 := hi0 e₀.1
  set l := (t.signers \ G.corrupt).sort (· ≤ ·) with hl
  set v3 : Party G → Vals := fun j => if j ∈ G.corrupt then 0 else v3Of g (ai j) pool [] with hv3
  set rx : Vals := if true' then ∑ j ∈ t.signers, v3 j else ofP fun _ => alt with hrx
  have hlen : l.length ≤ 2 := by
    have := Task.Ok.keepers_card (S := G.members 0) (key := key) (K := sizeD) hG (hok' key hhome)
    rw [hl, length_sort]
    exact (card_le_card sdiff_subset).trans (this.trans_le (by rw [show G.threshold _ = G.threshold 0 by rw [← hhome], hD.2.2.2.1]))
  obtain ⟨zs, s'', hpw, htag, hrec, hrep, hwv, hnew, -, hother, -, hmarks, hpz, -, -, hruns'⟩ := keepers_all g hH key (g (Ora.a key.rho))
    Dr [] ci ai (fun _ => pool) w' false rx l s' (sort_nodup _ _) (fun j hj => by
      have hj' := (mem_sort _).1 hj
      have hc := (mem_sdiff.1 hj').2
      exact ⟨hci j hc, hseat j hc, hdg j hc, hkept j hc, hkey, hA, hi0, by rw [hDt]; exact (mem_sdiff.1 hj').1,
        hg j hc, hpt j hc, hnx j hc⟩)
    (by omega) (by rw [hside]; nofun)
  have hreach : Witness.Reached g (w', (s'', false)) := ⟨_, path_append g hPall.1 hpw⟩
  have nc (j : Party G) : j ∉ G.corrupt := by rw [hC]; exact notMem_empty j
  have okt := hok' key hhome
  have gv (h : true' = true) : (rx 0).1 = ((More.coinW cb).gn : Fp) := by
    have one := congrArg Prod.fst (sum_weightIn_deg (g := fun _ => (1 : Twin)) hG ((Task.keepers_old t).trans okt.1) (keepers_card hG okt rfl).2.1
      ⟨fun m => if m = 0 then 1 else 0, fun e => by simp [curve]⟩)
    simp only [smul_eq_mul, mul_one, Prod.fst_sum, Prod.fst_one] at one
    have hX (j) := hc0 j (nc j)
    generalize ((More.coinW cb).gn : Fp) = X at hX ⊢
    rw [hrx, if_pos h, Finset.sum_apply, Prod.fst_sum, ← one_mul X, ← one, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    simp only [hv3, if_neg (nc j), v3Of, chOf_zero g hH, hdg j (nc j), hDt, hseat j (nc j)]
    rw [gv_zero, ← hX j, additiveShares, if_neg (show Output.noise 0 ≠ .part from nofun)]; rfl
  obtain ⟨j₁, hj₁⟩ := (keepers_card hG okt rfl).2.2.2
  have l₁ : j₁ ∈ l := (mem_sort _).2 hj₁
  have stays (j) (hk' : j ∉ t.signers) : ai j ∈ s''.runs := by
    have hne : ∀ i ∈ l, ci j ≠ ci i := fun i hi e => by
      have h1 := hci j (nc j); rw [e, hci i (nc i)] at h1
      have : j = i := by rw [← hseat j (nc j), ← Option.some.inj h1, hseat i (nc i)]
      exact hk' (this ▸ (mem_sdiff.1 ((mem_sort _).1 hi)).1)
    exact List.mem_of_getElem? ((hother (ci j) (List.getElem?_eq_some_iff.1 (hci j (nc j))).1 hne).trans (hci j (nc j)))
  have tot (k) (y : Fp) (h : ∀ j, ((ai j).own.2 (.noise 0) k).1 = y) : (secretOf t.parties t.f (fun j => (ai j).own.2) (.noise 0) k).1 = y := by
    obtain ⟨h1, h2, -⟩ := Correct.total_fst hG okt rfl (fun j => (ai j).own.2) (.noise 0) k
    rw [h1, sum_congr rfl fun j _ => by rw [h j], ← sum_mul, h2, one_mul]
  obtain ⟨n₁, e, he, -, hed, -, -, -, hfl, hown, -⟩ := hruns' j₁ l₁
  have sent {P : Step → Prop} (h : ∃ f ∈ flightsOf Dr.task j₁ pool rx, P f.step) : 
      Strong.SentIn s'' ⟨Dr.task, {} :: { sum := rx } :: {} :: (firstDg Dr []).past⟩ no P := by
    obtain ⟨f, hf, p⟩ := h
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (hfl ▸ hf)
    exact ⟨e, List.mem_of_getElem? he, (congrArg Prod.fst hown).trans (hnum j₁ (nc j₁)), by rw [hed],
      by rw [hed], y, hy, p⟩
  have held (j) : ∃ b ∈ s''.runs, b.party = j ∧ b.own = (no, (ai j).own.2) := by
    by_cases hk' : j ∈ t.signers
    · obtain ⟨n, e, he, hes, -, -, -, -, -, hown, -⟩ := hruns' j ((mem_sort _).2 (mem_sdiff.2 ⟨hk', nc j⟩))
      exact ⟨e, List.mem_of_getElem? he, hes, hown.trans (Prod.ext (hnum j (nc j)) rfl)⟩
    · exact ⟨ai j, stays j hk', hseat j (nc j), Prod.ext (hnum j (nc j)) rfl⟩
  have row : t.row = (G.params 0).row := by rw [← hhome]; rfl
  have rel (h : true' = true) (acc : Accepts (G.params 0).row ((More.coinW cb).gn : Fp) 0) : Strong.Released s'' (firstDg Dr []) (no, 0) := by
    refine ⟨    by show (match Dr.task with | .batch .. => true | _ => false) = true; rw [hDt], fun j => (ai j).own.2, fun j _ => ?_, ?_⟩
    · exact held j
    refine (if_pos rfl).mpr ⟨{}, { sum := rx }, {}, fun j hj => ?_, 0, sent ⟨_, .tail _ (.tail _ (.head _)), _, rfl, rfl⟩, ?_⟩
    · obtain ⟨n, e, -, -, hed, -, mk, -⟩ := hruns' j ((mem_sort _).2 (hDt ▸ hj))
      exact hed ▸ mk
    have val : Strong.trueValue Dr.task 0 0 (secretOf Dr.task.parties Dr.task.f fun j => (ai j).own.2) = (rx 0).1 := by
      rw [Strong.trueValue, gvPoint_zero, hDt, tot 0 _ fun j => hc0 j (nc j), gv h]
    show Strong.SentIn s'' _ no (fun y => ∃ tv, y = .release tv ∧ tv 0 = some (Strong.trueValue Dr.task 0 0 (secretOf Dr.task.parties Dr.task.f _))) ∧
      Strong.Accepted Dr.task.row (secretOf Dr.task.parties Dr.task.f _) 0 (Strong.trueValue Dr.task 0 0 (secretOf Dr.task.parties Dr.task.f _))
    rw [val]
    refine ⟨sent ⟨_, .head _, _, rfl, rfl⟩, ?_⟩
    rw [gv h, hDt]
    have ha : Admitted t.row ((More.coinW cb).gn : Fp) 0 := by rwa [Accepts, ZMod.val_zero, Nat.zero_div, ← row] at acc
    rw [Strong.Accepted, sum_congr rfl fun k _ => tot (1 + k) _ fun j => hc1 j (nc j) k, sum_eq_single 0]
    · simp [hotOf]
    · intro j _ h; simp [hotOf, Ne.symm h]
    · intro h; exact absurd (mem_filter.2 ⟨by simp, ha⟩) h
  have H := More.held hG hreach
  have H' := More.held hG ⟨_, hPall.1⟩
  obtain ⟨w0, calm⟩ := H'.calm hwv0
  have kinds (x) (hx : x ∈ s''.runs) : (∀ e ∈ x.log, More.Off e.1.step) ∨ ∃ j ∈ l, x.own = (ai j).own ∧ x.log.map (·.1) = flightsOf Dr.task j pool rx := by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx
    by_cases lt : i < s'.runs.length
    swap; · exact .inr (hnew i x (by omega) hi)
    by_cases c : ∃ j ∈ l, i = ci j
    · obtain ⟨j, -, rfl⟩ := c
      have m := List.mem_of_getElem? (hci j (nc j))
      obtain ⟨a', h', e⟩ := More.still hG hpw H' (hci j (nc j)) (fun _ => by rw [w0]; nofun) (H'.rests _ m (by rw [hkept j (nc j)]; nofun))
      cases hi.symm.trans h'
      exact .inl (e ▸ (calm _ m).1)
    · exact .inl (calm x (List.mem_of_getElem? ((hother i lt fun j hj e => c ⟨j, hj, e⟩).symm.trans hi))).1
  have only (x) (r : Strong.Released s'' (firstDg Dr []) x) : x = (no, 0) ∧ true' = true ∧ Accepts (G.params 0).row ((More.coinW cb).gn : Fp) 0 := by
    obtain ⟨-, o, ho, r⟩ := r
    obtain ⟨_, _, _, -, c, ⟨a', ha', -, -, -, y', hy', cs, st', hc⟩, ⟨a, ha, n, -, -, y, hy, tv, st, hv⟩, acc⟩ := (if_pos rfl).mp r
    generalize ev : Strong.trueValue _ c x.2 _ = v at hv acc
    replace ev := ev.symm
    obtain ⟨j, -, e1, e2⟩ := (kinds a ha).resolve_left fun h => (h y hy).2 _ st
    obtain ⟨j', -, -, e2'⟩ := (kinds a' ha').resolve_left fun h => (h y' hy').1 _ st'
    have m : y.1 ∈ flightsOf Dr.task j pool rx := e2 ▸ List.mem_map_of_mem hy
    have m' : y'.1 ∈ flightsOf Dr.task j' pool rx := e2' ▸ List.mem_map_of_mem hy'
    simp only [flightsOf, List.mem_cons, List.not_mem_nil, or_false] at m m'
    have x2 : x.2 = 0 ∧ c = 0 := by
      rcases m' with m' | m' | m' | m' <;> rw [m'] at st' <;> cases st'
      unfold zeroPick at hc; split_ifs at hc with z
      exact ⟨z, (Option.some.inj hc).symm⟩
    have x1 : x.1 = no := n.symm.trans ((congrArg Prod.fst e1).trans (hnum j (nc j)))
    have v0 : v = (rx 0).1 := by
      rcases m with m | m | m | m <;> rw [m] at st <;> cases st
      rw [x2.1] at hv; exact (Option.some.inj hv).symm
    have pts (j) : o j (.noise 0) = (ai j).own.2 (.noise 0) := by
      obtain ⟨b, hb, p, e⟩ := ho j (by rw [show (firstDg Dr []).task = t from hDt]; exact mem_sdiff.2 ⟨on0 j, nc j⟩)
      obtain ⟨b', hb', p', e'⟩ := held j
      have := H.points hb hb' (p.trans p'.symm) (by rw [e, e', x1]) 0
      rwa [e, e'] at this
    have sum (k y) (h : ∀ j, ((ai j).own.2 (.noise 0) k).1 = y) : (secretOf t.parties t.f o (.noise 0) k).1 = y := by
      obtain ⟨h1, h2, -⟩ := Correct.total_fst hG okt rfl o (.noise 0) k
      rw [h1, sum_congr rfl fun j _ => by rw [pts j, h j], ← sum_mul, h2, one_mul]
    have : v = ((More.coinW cb).gn : Fp) := by
      rw [ev, x2.1, x2.2, Strong.trueValue, gvPoint_zero, show (firstDg Dr []).task = t from hDt]
      exact sum 0 _ fun j => hc0 j (nc j)
    refine ⟨Prod.ext x1 x2.1, by_contra fun f => ne (by simpa using f) (by rw [← this, v0, hrx, if_neg f]; rfl), by_contra fun f => ?_⟩
    rw [Strong.Accepted, x2.1, this, show (firstDg Dr []).task = t from hDt, sum_congr rfl fun k _ => sum (1 + k) _ fun j => hc1 j (nc j) k,
      sum_hot, row, if_neg f] at acc
    exact zero_ne_one acc
  have ses (y) (hy : y ∈ s''.sessions) : y.1 = key.keyNo ∧ y.2.1 = firstDg Dr [] ∧ y.2.2.1 = [] := by
    rw [hwv, hwv0, List.append_nil] at hy
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hy; exact ⟨rfl, rfl, rfl⟩
  have sg : s''.Signed (firstDg Dr []) := fun j hj => .inr (hmarks j ((mem_sort _).2 (hDt ▸ hj)))
  have mem : (key.keyNo, firstDg Dr [], [], Hop.eval g (digest hash (key.pk (g (Ora.a key.rho))) [])) ∈ s''.sessions :=
    hwv ▸ List.mem_append_left _ (List.mem_map.2 ⟨j₁, List.mem_reverse.2 l₁, rfl⟩)
  refine ⟨G, g, (w', (s'', false)), key, hG, hD.2.1, hC, fun _ => rfl, fun _ => Chain.ball_full, hreach,
    ⟨j₀, hrep ▸ reports_path (Path.append _ hpN.1 (Path.single g hstep)) _ (hk.holds.2.1 j₀ (mem_sdiff.2 ⟨by rw [hhome]; exact on0 _, e₀.1⟩))⟩,
    _, mem, rfl, ⟨_, hDt.trans (by rw [ht_def, hD.2.2.1])⟩, ?_, rfl, rfl, sg,
    ⟨{}, { sum := rx }, {}, fun j hj => ?_, no, fun j => (ai j).own.2, fun j _ => held j, fun j hj => ?_, ?_, ?_, ?_⟩, ?_⟩
  · show #Dr.task.signers = 2
    rw [hDt, Task.Ok.keepers_card hG okt, hhome, hD.2.2.2.1]
  · obtain ⟨n, e, -, -, hed, -, mk, -⟩ := hruns' j ((mem_sort _).2 (hDt ▸ hj))
    exact hed ▸ mk
  · obtain ⟨n, e, he, hes, hed, -, -, -, -, hown, -⟩ := hruns' j ((mem_sort _).2 (mem_sdiff.2 ⟨hDt ▸ hj, nc j⟩))
    exact ⟨e, List.mem_of_getElem? he, hes, hed, hown.trans (Prod.ext (hnum j (nc j)) rfl)⟩
  · show (rx 0).1 = testShare Dr.task _ 0 0 (secretOf Dr.task.parties Dr.task.f _) ↔ _
    rw [gvPoint_zero, hDt, tot 0 _ fun j => hc0 j (nc j)]
    exact ⟨fun e => by_contra fun f => ne (by simpa using f) (by rw [← e, hrx, if_neg f]; rfl), gv⟩
  · show Strong.Accepted Dr.task.row (secretOf Dr.task.parties Dr.task.f _) 0 (rx 0).1 ↔ _
    rw [Strong.Accepted, hDt, sum_congr rfl fun k _ => tot (1 + k) _ fun j => hc1 j (nc j) k, sum_hot, row, ← verdict,
      show (rx 0).1 = if true' then ((More.coinW cb).gn : Fp) else alt by split_ifs with h; exacts [gv h, by rw [hrx, if_neg h]; rfl]]
    exact ⟨fun e => by_contra fun n => zero_ne_one ((if_neg n).symm.trans e), fun a => if_pos a⟩
  · show Strong.Accepted Dr.task.row (secretOf Dr.task.parties Dr.task.f _) 0 (testShare Dr.task _ 0 0 (secretOf Dr.task.parties Dr.task.f _)) ↔ _
    rw [gvPoint_zero, Strong.Accepted, hDt, tot 0 _ fun j => hc0 j (nc j), sum_congr rfl fun k _ => tot (1 + k) _ fun j => hc1 j (nc j) k, sum_hot, row, ← honest]
    exact ⟨fun e => by_contra fun n => zero_ne_one ((if_neg n).symm.trans e), fun a => if_pos a⟩
  split_ifs with c
  · exact Set.encard_eq_one.2 ⟨(no, 0), Set.eq_singleton_iff_unique_mem.2 ⟨⟨_, mem, rfl, rfl, sg, rel c.1 c.2⟩,
      fun x ⟨y, hy, _, _, _, r⟩ => (only x ((ses y hy).2.1 ▸ r)).1⟩⟩
  · exact Set.encard_eq_zero.2 (Set.eq_empty_of_forall_notMem fun x ⟨y, hy, _, _, _, r⟩ => c (only x ((ses y hy).2.1 ▸ r)).2)
theorem tells : Strong.Tells := by
  have run := @tells_at _ duo0_duo (by decide) ⟨0, by decide⟩ (by decide) mk0D_ok duo0_tb_ok rfl
  have high (j : ℕ) (h : 552 ≤ j) : coinBit j = false := by simp [coinBit, show ¬ j < 552 by omega]
  have yes : Accepts (duo0.params 0).row (More.coinW coinBit).gn 0 := by
    rw [show More.coinW coinBit = coinC from rfl, gn_coinC]; exact_mod_cast Chain.accepts0 _
  have no : ¬ Accepts (duo0.params 0).row (More.coinW fun _ => false).gn 0 := by
    show ¬ Accepts Moulin.Proof.Class.c32.row _ 0
    simp only [Accepts, Admitted, Moulin.Proof.Class.row]; decide +kernel
  have yes' : Accepts (duo0.params 0).row (((More.coinW coinBit).gn : Fp) + 1) 0 := by
    rw [show More.coinW coinBit = coinC from rfl, gn_coinC]
    show Accepts Moulin.Proof.Class.c32.row _ 0
    simp only [Accepts, Admitted, Moulin.Proof.Class.row]; decide +kernel
  have one := run high true true true 0 nofun (iff_of_true yes rfl) (iff_of_true yes rfl)
  have lie := run high false true true _ (fun _ e => one_ne_zero (by linear_combination -e : (1 : Fp) = 0)) (iff_of_true yes' rfl) (iff_of_true yes rfl)
  have two := run (cb := fun _ => false) (fun _ _ => rfl) false true false _ (fun _ e => no (e ▸ yes)) (iff_of_true yes rfl) (iff_of_false no nofun)
  have three := run (cb := fun _ => false) (fun _ _ => rfl) true false false 0 nofun (iff_of_false no nofun) (iff_of_false no nofun)
  rw [if_pos ⟨rfl, yes⟩] at one; rw [if_neg fun h => nomatch h.1] at lie two; rw [if_neg fun h => no h.2] at three
  exact ⟨one, lie, two, three⟩
end MoulinHelped.Fast.Witness
