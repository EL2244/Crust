import MoulinHelped.Witness.Begun.Spec
import MoulinHelped.Witness.Fast.Ver
import MoulinHelped.Witness.Runs.LiarsChance
open Common.Hop MoulinMajority MoulinHelped.Witness Moulin.Base
noncomputable section
namespace MoulinHelped.Fast.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open MoulinHelped.Witness (hon PathN)
variable {G : Setup}

theorem wave_rest (g : Oracles) {s s' : State G} {c : ℕ} {a : OnlineRun G} (hc : s.runs[c]? = some a) {pool : ReadyBatch}
    (hk : a.result = some (some pool)) {ts : List ℕ} {msg : Bytes}
    (hts : ts ≠ [] ∧ ts.Pairwise (· < ·) ∧ (∀ τ ∈ ts, pool.image τ ≠ none) ∧
      s.attemptsSpent + (if a.transcript.task.IsSpender a.party then ts.length else 0) ≤ G.maxAttempts) {y : Response G}
    (h : fixed g (State.answer realHooks (.sign c ts msg) s) = PMF.pure (y, s')) :
    s'.fast = s.fast ∧ ∀ τ ∈ s'.tags, τ ∈ s.tags ∨ τ.1 = a.party := by
  obtain ⟨k, hq, hk1⟩ := signing_start a.transcript.task a.party pool ts msg
  obtain ⟨f, k', hf, -, -⟩ := hk1 (muAt g pool msg)
  simp only [State.answer, hc, hk] at h
  rw [if_pos hts, hq, late_ask g _ s.runs.length ⟨a.party, ⟨a.transcript.task, { request := (ts, msg) } :: a.transcript.past⟩, a.own, [], none, none⟩
    (by simp), serve_spend, PMF.pure_bind] at h
  dsimp only at h
  rw [show Hop.eval g (digest hash (pool.key.pk pool.A) msg) = muAt g pool msg from rfl, hf,
    late_fly g _ s.runs.length ⟨a.party, ⟨a.transcript.task, { request := (ts, msg) } :: a.transcript.past⟩, a.own, [], none, none⟩ (by simp)] at h
  rw [← (Prod.mk.inj (pure_inj h)).2]
  refine ⟨rfl, fun τ hτ => ?_⟩
  simp only [Run.send] at hτ
  split_ifs at hτ
  · exact (List.mem_cons.1 hτ).elim (fun e => .inr (e ▸ rfl)) .inl
  · exact .inl hτ

/-- The parties of l begin a phase of six rounds on attempt 0. -/
theorem begin_all (g : Oracles) (pool : ReadyBatch) (D : Transcript G) (m : Bytes) (c : Party G → ℕ) (a : Party G → OnlineRun G) (h0 : pool.image 0 ≠ none)
    (w : World G) (b : Bool) : ∀ (l : List (Party G)) (s : State G), l.Nodup →
    (∀ j ∈ l, s.runs[c j]? = some (a j) ∧ (a j).party = j ∧ (a j).transcript = D ∧ (a j).result = some (some pool) ∧ j ∈ D.task.parties) →
    s.attemptsSpent + l.length ≤ G.maxAttempts →
    ∃ xs s', Path Task.plan g (w, (s, b)) xs (w, (s', b)) ∧ s'.stored = s.stored ∧ s'.fast = s.fast ∧ (∀ τ ∈ s.tags, τ ∈ s'.tags) ∧
      (∀ τ ∈ s'.tags, τ ∈ s.tags ∨ τ.1 ∈ l) ∧ (∀ j ∈ l, ∃ τ ∈ s'.tags, τ.1 = j ∧ τ.2.1 = waveDg D [0] m) ∧
      s'.sessions = l.map (fun _ => (pool.key.keyNo, waveDg D [0] m, m, muAt g pool m)) ++ s.sessions
  | [], s, _, _, _ => ⟨[], s, .nil _, rfl, rfl, fun _ h => h, fun _ h => .inl h, nofun, rfl⟩
  | j :: l, s, nd, hl, room => by
    obtain ⟨hc, hj, hd, hk, hm⟩ := hl j List.mem_cons_self
    have hts : ([0] : List ℕ) ≠ [] ∧ ([0] : List ℕ).Pairwise (· < ·) ∧ (∀ τ ∈ ([0] : List ℕ), pool.image τ ≠ none) ∧
        s.attemptsSpent + (if (a j).transcript.task.IsSpender (a j).party then ([0] : List ℕ).length else 0) ≤ G.maxAttempts :=
      ⟨nofun, by simp, by simpa using h0, by simp only [List.length_cons] at room ⊢; split_ifs <;> simp <;> omega⟩
    obtain ⟨y, s₁, e, -, t1, -, st, -, -, t2, met, other, -⟩ := wave_step g s (c j) (a j) hc pool hk [0] m hts
    obtain ⟨f1, t3⟩ := wave_rest g hc hk hts e
    have ss := More.wave_adds hc hk hts e
    obtain ⟨xs, s', p, st', f', u1, u2, u3, ss'⟩ := begin_all g pool D m c a h0 w b l s₁ (List.nodup_cons.1 nd).2 (fun i hi => by
      obtain ⟨hc', r⟩ := hl i (List.mem_cons_of_mem _ hi)
      refine ⟨(other _ (fun v => ?_) (List.getElem?_eq_some_iff.1 hc').1).trans hc', r⟩
      rw [v, hc] at hc'
      exact (List.nodup_cons.1 nd).1 (by rw [← hj, Option.some.inj hc', r.1]; exact hi))
      (by rw [met]; simp only [List.length_cons] at room; split_ifs <;> simp <;> omega)
    refine ⟨_, s', .cons _ _ _ _ _ _ (after_mem g w s b _ _ s₁ e) p, st'.trans st, f'.trans f1, fun τ h => u1 τ (t1 τ h), fun τ h => ?_, fun i hi => ?_, ?_⟩
    · rcases u2 τ h with h | h
      · exact (t3 τ h).imp_right fun v => by rw [v, hj]; exact List.mem_cons_self
      · exact .inr (List.mem_cons_of_mem _ h)
    · rcases List.mem_cons.1 hi with rfl | hi
      · exact ⟨_, u1 _ (t2 (by rw [hj, hd]; exact hm)), hj, by rw [hd]; rfl⟩
      · exact u3 i hi
    · rw [ss', ss, hd, List.map_const', List.map_const', List.length_cons, List.replicate_succ', List.append_assoc]; rfl

theorem calls_moves {α : Type} (o : Move G → Bool) (x : α) : ∀ (xs : List (Move G)) (n : ℕ), xs.length ≤ n → Law.Calls o ((fun _ => x) <$> moves xs) n
  | [], _, _ => trivial
  | y :: xs, n, h => ⟨by simp only [List.length_cons] at h; cases o y <;> simp; omega,
      fun _ => calls_moves o x xs _ (by simp only [List.length_cons] at h; cases o y <;> simp <;> omega)⟩

theorem unexcused_at {bad : Bool} (hD : Duo G) (room : 6 ≤ G.maxRuns ∧ 0 < G.maxKeys ∧ 0 < G.maxBatches ∧ 3 ≤ G.maxAttempts) (j₀ h₂ : Party G)
    (e₀ : j₀ ∉ G.corrupt ∧ G.point j₀ ∈ ({1, 2} : Finset ℕ)) (e₂ : h₂ ∉ G.corrupt ∧ h₂ ≠ j₀)
    (hmk : (Task.keygen 0 : Task G).Ok) (hok' : ∀ key : KeyInfo, key.committee = 0 → (Task.batch (G.members 0) key sizeD : Task G).Ok)
    (hbad : Sides G bad) : Begun bad ∧ Forges bad := by
  have hG := hD.1
  have on0 (j : Party G) : j ∈ G.members 0 := by rw [hD.2.2.1]; exact mem_univ j
  have hc3 : #(hon (Task.keygen 0 : Task G)) ≤ 3 := (card_le_univ _).trans (by rw [Fintype.card_fin, hD.2.1])
  have hneK : (hon (Task.keygen 0 : Task G)).Nonempty := ⟨j₀, mem_sdiff.2 ⟨on0 _, e₀.1⟩⟩
  set g := Chain.table
  obtain ⟨δ, hδ⟩ := exists_dith
  obtain ⟨T, hT⟩ := More.key_table hG (Task.keygen 0 : Task G) hmk rfl δ
  obtain ⟨n, key, w, s, ⟨xs, hp⟩, hk⟩ := key_reachedN hG (Task.keygen 0 : Task G) rfl hmk hneK (by omega) room.2.1 hδ hT
  obtain ⟨hst, ⟨u, hu⟩, hpass, hmet, hhome⟩ := start_of_keyed G g 0 _ T δ n key w s xs sizeD hG rfl room.2.2.1 (by omega) hp hk
  have hneB : (hon (Task.batch (G.members 0) key sizeD : Task G)).Nonempty := hneK
  obtain ⟨ys, z₁, c, r, p, w', s', Dr, said, T', rr, N, x, hpN, hstep, hDt, hmet', hrecs, -, ⟨pool, hall⟩, -⟩ :=
    batch_readyZ g hneB hG (hok' key hhome) rfl rfl hst (by rw [hhome]; exact hu) hpass
  set t : Task G := Task.batch (G.members 0) key sizeD with ht_def
  have hPall : PathN g Play.init (xs ++ ys ++ [.online (.next c r p)]) (w', (s', false)) :=
    PathN.append g (PathN.append g hp hpN) ⟨Path.single g hstep, fun x hx => by rw [List.mem_singleton.1 hx]; exact noWave_next _ _ _⟩
  have hinv0 : Approvals.Core.Inv ((Play.init : Play G).1, (Play.init : Play G).2.1) := ⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩
  have hside : s'.fast = {} := side_pathN hG hPall hinv0 rfl
  have hwv0 : s'.sessions = [] := More.waves_pathN hG hPall hinv0
  have hmet0 : s'.attemptsSpent = 0 := hmet'.trans hmet
  have hhon : ∀ j ∉ G.corrupt, j ∈ hon t := fun j hj => mem_sdiff.2 ⟨on0 j, hj⟩
  have : Nonempty (OnlineRun G) := ⟨(hall j₀ (hhon _ e₀.1)).choose_spec.choose⟩
  choose! ci ai hci hseat hdg hkept hkey hA hi0 rest using fun j (hj : j ∉ G.corrupt) => hall j (hhon j hj)
  replace hkey := hkey j₀ e₀.1; replace hi0 := hi0 j₀ e₀.1
  obtain ⟨m, hm⟩ : ∃ m : Bytes, m ∉ (s'.tags.map fun τ => (τ.2.1.past.headD {}).request.2).toFinset := Infinite.exists_notMem_finset _
  let l := ((univ \ G.corrupt).erase j₀).toList
  have inl (j) : j ∈ l ↔ j ≠ j₀ ∧ j ∉ G.corrupt := by simp [l]
  obtain ⟨zs, s'', hpw, hrec, hfast, -, htag, hbeg, hwv⟩ := begin_all g pool Dr m ci ai hi0 w' false l s' (nodup_toList _) (fun j hj =>
    have hc := ((inl j).1 hj).2; ⟨hci j hc, hseat j hc, hdg j hc, hkept j hc, by rw [hDt]; exact on0 j⟩) (by
      have : l.length ≤ 3 := by rw [length_toList]; exact (card_le_univ _).trans (by rw [Fintype.card_fin, hD.2.1])
      omega)
  have path := path_append g hPall.1 hpw
  obtain ⟨c₀, -, hin, -⟩ := hk.line
  obtain ⟨v, hv⟩ : ∃ v, (j₀, key, v) ∈ s''.stored := ⟨_, by rw [hrec]; exact hrecs _ (hin j₀ (mem_sdiff.2 ⟨on0 _, e₀.1⟩))⟩
  obtain ⟨no, hno⟩ := List.getElem?_of_mem hv
  have hk0 : j₀ ∈ t.signers \ G.corrupt := mem_sdiff.2 ⟨mem_filter.2 ⟨on0 _, e₀.2⟩, e₀.1⟩
  have unsigned : ¬ s''.Signed (waveDg Dr [0] m) := fun h => by
    rcases h j₀ (by rw [show (waveDg Dr [0] m).task = t from hDt]; exact hk0) with ⟨τ, hτ, e1, e2⟩ | h
    · rcases htag τ hτ with h | h
      · exact hm (List.mem_toFinset.2 (List.mem_map.2 ⟨τ, h, by rw [e2]; rfl⟩))
      · exact ((inl _).1 h).1 e1
    · rw [hfast, hside] at h; cases h
  let σ : Sig := ⟨take 48 Chain.full, 0, fun _ => false⟩
  have wins (onMu) : fixed g (KeyOnly.stock false onMu (.forged no m σ) s'') = .pure true := by
    have e : More.Gives g onMu (.forged no m σ) s'' true := More.gives_forged g hno onMu m σ ⟨fun _ => rfl, fun _ =>
      ⟨More.verify_short _ _ (Finset.sup_le fun i _ => by simp [centred]), fun y hy _ hs => by
        rw [hwv, hwv0, List.append_nil] at hy
        obtain ⟨_, -, rfl⟩ := List.mem_map.1 hy
        exact (unsigned hs).elim⟩⟩
    rw [KeyOnly.stock, fixed_map, show fixed g _ = _ from e, PMF.pure_map]
    simp [KeyOnly.Counts, KeyOnly.weight, σ]
  refine ⟨⟨G, g, (w', (s'', false)), no, (j₀, key, v), waveDg Dr [0] m, m, muAt g pool m, σ, j₀, ?_⟩,
    G, fun _ => (fun _ => Win.forged no m σ) <$> moves _, _, _, hD, hbad, fun _ => calls_moves _ _ _ _ le_rfl, fun _ => calls_moves _ _ _ _ le_rfl,
    chance_pos_walk _ _ g Chain.table_mem (Four.Wit.Walk.Under.map (fun _ => Win.forged no m σ) (path_walk g path rfl).2)
      (walk_of_mem_fixed _ _ (by rw [wins false]; simp))⟩
  dsimp only
  rw [tbD_eq hhome]
  refine ⟨hD, hbad, ⟨_, path⟩, hno, hok' key hhome, hDt, ?_, hk0, fun j hj ne => hbeg j ((inl j).2 ⟨ne, (mem_sdiff.1 hj).2⟩), wins⟩
  rw [hwv, ← hkey]
  exact List.mem_append_left _ (List.mem_map.2 ⟨h₂, (inl _).2 ⟨e₂.2, e₂.1⟩, rfl⟩)

theorem unexcused : Unexcused := fun bad => by
  cases bad
  · exact unexcused_at duo0_duo (by decide) ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide) mk0D_ok duo0_tb_ok rfl
  · exact unexcused_at duoC_duo (by decide) ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide) mkC_ok duoC_tb_ok ⟨rfl, by decide⟩
end MoulinHelped.Fast.Witness
