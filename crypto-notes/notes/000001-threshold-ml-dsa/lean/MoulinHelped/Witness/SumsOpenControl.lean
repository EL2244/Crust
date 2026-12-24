import MoulinHelped.Proof.Correct.Top
import MoulinHelped.Witness.Correct.Fast
import MoulinHelped.Witness.Fast.ReadyDuoC
import MoulinHelped.Witness.Spec.SumsOpenControl
open Common.Hop MoulinMajority MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Fast.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open MoulinHelped.Witness (hon CalmC HalfC numberedC own' L D rid₀ passedAfter enterAll keepB entryAt lq lateAt lateView lrun Dl LHalf batchQ PathN lateHeard runAt)
open MoulinHelped.Witness.More (Plain zeroSign)
open Moulin.Proof.Box (Ora X)
open MoulinHelped.SumsOpen
variable {G : Setup}

abbrev allPads : Hooks G X := { realHooks with pad := paddedAll }
theorem settle_all (c : ℕ) (p : PostCommit G (Option ReadyBatch)) : ∀ s : State G, State.settle allPads c p s = State.settle realHooks c p s := by
  induction p with
  | ask x k ih => intro s; simp only [State.settle, ih]
  | _ => intro s; rfl
theorem enter_all : State.enter (G := G) allPads = State.enter realHooks := by
  funext e s; simp only [State.enter, settle_all]
theorem host_all (x : Move G) (hx : NoWave x) (z : GameState G) (hz : z.2.fast.waits = []) :
    host (mode allPads fun _ _ _ => pure 0) x z = host (mode realHooks fun _ _ _ => pure 0) x z := by
  have e : (mode allPads fun _ _ _ => pure 0 : Mode G _) = { (mode realHooks fun _ _ _ => pure 0 : Mode G _) with online := State.answer allPads } := by
    simp only [mode, enter_all]
  rw [e]
  cases x with
  | online y =>
    have : State.answer allPads y z.2 = State.answer realHooks y z.2 := by
      cases y with
      | fastSign c ts m v => exact absurd rfl ((hx c ts m).2 v)
      | fastNext c r v => rw [answer_onward, answer_onward, hz]; cases z.2.runs[c]? <;> rfl
      | peek c r => simp only [State.answer, hz, List.lookup_nil]; cases z.2.runs[c]? <;> rfl
      | _ => simp only [State.answer, settle_all]
    exact congrArg (fun p => (fun r => (r.1.1, r.1.2, r.2)) <$> (p >>= fun r => (pure ((r.1, z.1), r.2) : X _))) this
  | _ => rfl
theorem path_all {g : Oracles} (hG : G.Ok) {z z' : Play G} {xs} (h : Witness.Path Task.plan g z xs z') (hx : ∀ x ∈ xs, NoWave x)
    (hz : z.2.2 = false) (h₀ : ∃ ys, PathN g Play.init ys z) (l : List (Note G)) : ∃ u, TraceAll g ((z.1, z.2.1), l) ((z'.1, z'.2.1), u ++ l) := by
  induction h generalizing l with
  | nil z => exact ⟨[], .refl⟩
  | cons x z r y xs z' m _ ih =>
    obtain ⟨ys, h₀⟩ := h₀
    have side : z.2.1.fast = {} := side_pathN hG h₀ ⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩ rfl
    have next := PathN.append g h₀ ⟨Path.single g m, fun y hy => List.mem_singleton.1 hy ▸ hx x List.mem_cons_self⟩
    obtain ⟨w, s, b⟩ := z
    cases hz
    obtain ⟨⟨r₁, w₁, s₁⟩, hr, e⟩ := (PMF.mem_support_map_iff ..).1 (Correct.loose_step (g := g) x (w, s) ▸ m :)
    cases e
    obtain ⟨u, hu⟩ := ih (fun y hy => hx y (List.mem_cons_of_mem _ hy)) rfl ⟨_, next⟩ (notes s s₁ x r₁ ++ l)
    rw [← host_all x (hx x List.mem_cons_self) (w, s) (congrArg (·.waits) side)] at hr
    exact ⟨u ++ notes s s₁ x r₁, List.append_assoc .. ▸ Relation.ReflTransGen.head ⟨x, r₁, hr, rfl⟩ hu⟩
theorem open_all (g : Oracles) (s : State G) (c : ℕ) (a : OnlineRun G) (hc : s.runs[c]? = some a) (pool : ReadyBatch)
    (hk : a.result = some (some pool)) (hts : [0] ≠ [] ∧ [0].Pairwise (· < ·) ∧ (∀ τ ∈ [0], pool.image τ ≠ none) ∧
      s.attemptsSpent + (if a.transcript.task.IsSpender a.party then [0].length else 0) ≤ G.maxAttempts ∧ a.party ∈ a.transcript.task.signers) (hp : s.fast.pads = []) (π : Table G) :
    let f := sentW (G := G) pool.A [0] (pool.on [0])
    let m := f.shown ((f.body (additiveShares a.transcript.task a.party a.own.2)).sum + padOver a.party a.transcript.task.signers (fun i => (π a.party i, π i a.party)) .online + 0)
    ∃ s', ((.sent { sum := m } : Response G), s') ∈ (fixed g (State.answer allPads (.fastSign c [0] [] 0) s)).support ∧
      s'.runs[s.runs.length]? = some { shortRun a [0] [] with log := [(f, { sum := m })] } := by
  intro f m
  have h0 : (opened g s c a pool [0] []).runs[s.runs.length]? = some (shortRun a [0] []) := by simp [opened, List.length_set]
  simp only [State.answer, hc, hk]
  rw [if_pos hts, short_eq]
  simp only [State.fastSettle, List.getElem?_append_right, List.length_set, le_refl, Nat.sub_self, List.getElem?_cons_zero,
    Option.elim_some, realHooks, id]
  rw [fixed_bind, serve_spend' g, PMF.pure_bind]
  let o := opened g s c a pool [0] []
  let v : Party G → Vals := fun j => padOver j a.transcript.task.signers (fun i => (π j i, π i j)) .online
  let z := State.formed { o with fast.pads := ((shortRun a [0] []).transcript, v) :: o.fast.pads } (shortRun a [0] []) f
    ((f.body (additiveShares a.transcript.task a.party a.own.2)).sum + v a.party + 0)
  refine ⟨(z.2.flew s.runs.length (shortRun a [0] []) f (afterW a.transcript.task a.party pool [0] (muOf g pool [])) m).2, ?_,
    List.getElem?_set_self (List.getElem?_eq_some_iff.1 h0).1⟩
  show _ ∈ (fixed g (State.fastSettle allPads s.runs.length 0 (.send f (afterW a.transcript.task a.party pool [0] (muOf g pool []))) o)).support
  simp only [State.fastSettle, show o.runs[s.runs.length]? = _ from h0, Option.elim]
  rw [fixed_map]
  refine (PMF.mem_support_map_iff _ _ _).2 ⟨z, ?_, rfl⟩
  show _ ∈ (fixed g (paddedAll (shortRun a [0] []) f 0 o)).support
  unfold paddedAll
  rw [if_pos (show f.holds _ from trivial), fixed_bind]
  refine (PMF.mem_support_bind_iff _ _ _).2 ⟨v, ?_, (PMF.mem_support_pure_iff _ _).2 rfl⟩
  rw [show o.fast.pads = [] from hp, List.lookup_nil, Option.elim, fixed_map]
  refine (PMF.mem_support_map_iff _ _ _).2 ⟨π, ?_, rfl⟩
  rw [show fixed g (sample (unif (Table G)) : X (Table G)) = unif (Table G) from PMF.bind_pure _]
  exact PMF.mem_support_uniformOfFintype _
theorem control_at {G : Setup} (hD : Duo G) (room : 6 ≤ G.maxRuns ∧ 0 < G.maxKeys ∧ 0 < G.maxBatches ∧ 2 ≤ G.maxAttempts) (j₀ : Party G)
    (e₀ : j₀ ∉ G.corrupt ∧ G.point j₀ ∈ ({1, 2} : Finset ℕ))
    (hmk : (Task.keygen 0 : Task G).Ok) (hok' : ∀ key : KeyInfo, key.committee = 0 → (Task.batch (G.members 0) key sizeD : Task G).Ok)
    (i₀ : Party G) (hK : ∀ key : KeyInfo, (Task.batch (G.members 0) key sizeD : Task G).signers = {i₀, j₀}) (hC : G.corrupt = {i₀}) (lt : i₀ < j₀) : Control := by
  have hG := hD.1
  have on0 (j : Party G) : j ∈ G.members 0 := by rw [hD.2.2.1]; exact mem_univ j
  have hc3 : #(hon (Task.keygen 0 : Task G)) ≤ 3 := (card_le_univ _).trans (by rw [Fintype.card_fin, hD.2.1])
  have hneK : (hon (Task.keygen 0 : Task G)).Nonempty := ⟨j₀, mem_sdiff.2 ⟨on0 _, e₀.1⟩⟩
  set g := Chain.table
  have hH : ∀ y, g (Ora.h y) = Chain.full := fun _ => rfl
  obtain ⟨δ, hδ⟩ := exists_dith
  obtain ⟨T, hT⟩ := More.key_table hG (Task.keygen 0 : Task G) hmk rfl δ
  obtain ⟨n, key, w, s, ⟨xs, hp⟩, hk⟩ := key_reachedN hG (Task.keygen 0 : Task G) rfl hmk hneK (by omega) room.2.1 hδ hT
  obtain ⟨hst, ⟨u, hu⟩, hpass, hmet, hhome⟩ := start_of_keyed G g 0 _ T δ n key w s xs sizeD hG rfl room.2.2.1
    (by omega) hp hk
  have hneB : (hon (Task.batch (G.members 0) key sizeD : Task G)).Nonempty := hneK
  obtain ⟨ys, z₁, c, r, p, w', s', Dr, said, T', rr, N, x, hpN, hstep, hDt, hmet', hrecs, -, hword, ⟨pool, no, hno, hall⟩, ⟨hPl, hTC⟩, hN3, hruns, htab,
    hsuf, hx0, htold⟩ := batch_tied g hneB hG (hok' key hhome) rfl rfl hst (by rw [hhome]; exact hu) hpass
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
  have kp : t.signers = {i₀, j₀} := hK key
  have one : t.signers \ G.corrupt = {j₀} := by rw [kp, hC, insert_sdiff_of_mem _ (mem_singleton_self _), sdiff_eq_self_of_disjoint (disjoint_singleton.2 lt.ne')]
  obtain ⟨nl, tr⟩ := path_all hG hPall.1 hPall.2 rfl ⟨[], .nil g _⟩ []
  obtain ⟨s₁, h1, h2⟩ := open_all g s' (ci j₀) (ai j₀) (hci j₀ e₀.1) pool (hkept j₀ e₀.1)
    ⟨List.cons_ne_nil _ _, List.pairwise_singleton _ _, by simpa using hi0, by split_ifs <;> simp <;> omega,
      by rw [hdg j₀ e₀.1, hseat j₀ e₀.1, hDt, kp]; simp⟩ (by rw [hside]) fun _ _ _ _ => 1
  generalize hm : Outgoing.shown _ _ = m at h1 h2
  refine ⟨G, g, ((w', s₁), notes s' s₁ (.online (.fastSign (ci j₀) [0] [] 0)) (.sent { sum := m }) ++ (nl ++ [])), hG,
    tr.tail ⟨.online (.fastSign (ci j₀) [0] [] 0), .sent { sum := m }, ?_, rfl⟩, ?_⟩
  · rw [host, fixed_map]
    refine (PMF.mem_support_map_iff ..).2 ⟨((_, w'), s₁), ?_, rfl⟩
    show _ ∈ (fixed g (State.answer allPads (.fastSign (ci j₀) [0] [] 0) s' >>= fun r => pure (((r.1 : Response G), w'), r.2))).support
    rw [fixed_bind]
    exact (PMF.mem_support_bind_iff ..).2 ⟨_, h1, (PMF.mem_support_pure_iff ..).2 rfl⟩
  · simp only [notes, noteAt, h2, Option.map_some, Option.toList_some, List.singleton_append]
    have dt : (shortRun (ai j₀) [0] []).transcript.task = t := by rw [← hDt, ← hdg j₀ e₀.1]; rfl
    refine ⟨(shortRun (ai j₀) [0] []).transcript, fun _ => _, fun j hj => ⟨List.mem_cons_self, ?_, rfl, fun y hy => by cases hy; trivial⟩, ?_⟩
    · rw [dt, one, mem_singleton] at hj; exact hj ▸ hseat j₀ e₀.1
    · rintro ⟨v, sh, e⟩
      rw [dt, one] at sh e
      rw [sum_singleton, sum_singleton, sub_zero] at e
      obtain ⟨y, hy, m'⟩ := sh j₀ (mem_singleton_self _)
      cases hy
      have := congrArg (fun u : Vals => (u 0).2) (hm.trans m')
      simp only [e, Note.share, List.head?_cons, Option.elim, shortRun, sentW, briefSent, cut, hdg j₀ e₀.1, hDt, hseat j₀ e₀.1, kp, padOver,
        mem_insert, mem_singleton, or_true, if_true, erase_insert_of_ne lt.ne, erase_singleton, insert_empty_eq, sum_singleton, if_neg lt.not_gt] at this
      simp [Moulin.Engine.nth, cut] at this
theorem _root_.MoulinHelped.SumsOpen.control : Control :=
  control_at duoC_duo (by decide) ⟨1, by decide⟩ (by decide) mkC_ok duoC_tb_ok ⟨0, by decide⟩
    (fun key => by simp only [Task.signers, Task.parties, duoC_on0]; decide) rfl (by decide)
end MoulinHelped.Fast.Witness
