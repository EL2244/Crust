import MoulinHelped.Fallback.Proof.TrueTop
import MoulinHelped.Fallback.Verdicts
open Common.Hop
open MoulinMajority
noncomputable section
namespace MoulinHelped.Fallback.Link
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Quantum
open Correct
variable {G : Setup} {g : Oracles} {m : CoordRuns G} {z : St (later G g)}

theorem test_congr {t : Task G} {d c τ} {o o' : OutputShares} (h : ∀ x, x ≠ .wideMask → x ≠ .part → o x = o' x) : testShare t d c τ o = testShare t d c τ o' := by
  unfold testShare
  rw [h (.cross τ) nofun nofun, h (.nonce τ) nofun nofun, h .key nofun nofun, h (.noise τ) nofun nofun]
theorem acc_at {C : Crowd G} {d key τ c} (mem : τ ∈ C.live g d key) (hc : C.c g d key τ = some c) : (C.acc g d key ((C.live g d key).idxOf τ)).1 =
    ∑ j ∈ range 120 with Admitted C.t.row (testShare C.t (fun k => (C.diff k).1) c τ C.tot) j, (C.tot (.noise τ) (1 + j)).1 := by
  have at' (x : ℕ → ℕ → Moulin.Fp) : byAttempt (C.live g d key) 1 x ((C.live g d key).idxOf τ) = x τ 0 := by
    simpa using byTry_at (m := 1) (k := 0) x (idxOf?_get mem).2 one_pos
  have gv : (C.gv g d key ((C.live g d key).idxOf τ)).1 = testShare C.t (fun k => (C.diff k).1) c τ C.tot := by
    rw [Crowd.gv, gvPoints, ofP, at', hc, Option.getD_some, show (C.pool g key).maskedKey = fun k => (C.diff k).1 from rfl]
  rw [Crowd.acc, accPoints, ofP, at', gvOf, (idxOf?_get mem).1, Option.map_some, Option.getD_some, gv]
theorem verdicts_of (hG : G.Ok) (hz : Reached g z) (un : z.2.2 = false) {b v} (h : Kept b v m z) (rep : ∃ j, (j, b.key) ∈ z.2.1.reports) (τ) :
    ∃ no a o, ({ v τ with no := no } : Phase G).Ready (drop z) (g (.a b.key.rho)) a ∧
      TrueVerdicts { v τ with no := no } (drop z) (g (.a b.key.rho)) (picksAt g (v τ)) o := by
  obtain ⟨ts, msg, l, p, i, κ, I, rfl, pa, po, op, th, r, full, pt, stop, sent⟩ := h
  obtain ⟨no, a, hn, long, ready⟩ := ready_of hG hz un pa th rep
  obtain ⟨S, K, ht⟩ := pa.task
  obtain ⟨K', hK', -⟩ := Task.after_batch ht
  have okA := pa.ok.1.after hG
  obtain ⟨L, sn, hL⟩ : ∃ L, Snap b.task I b.key κ.revealed (b.at { request := (ts, msg) }) L z ∧ L = if full then l else l.dropLast := by
    cases full
    · exact ⟨_, stop rfl, rfl⟩
    · choose! c hc using sent rfl
      exact ⟨_, snap_of hG ht pa.ok.1 pa.rid (l₀ := _ :: _) (by simp [pa.load]) hz th hc, rfl⟩
  obtain ⟨s₀, s₁, s₂, l', f₁, rfl, fw, fw', cases⟩ := path_sign pa.ok.2 hG okA (by rw [hK']; rfl) pt
  have lv := live_eq (msg := msg) (s₀ := s₀) (s₂ := s₂) (l' := l') (τ := τ) long po op fw'
  obtain ⟨no', C, hn', ct, told, und, at3, ⟨E, hE, tr⟩, tags, fx⟩ := sn un
  obtain ⟨ds, W, hC⟩ := fx un
  obtain rfl := numbered_eq W.sane hn hn'
  have cr := W.tidy.crowds.2 no C hC
  have one : L[1]? = some s₁ := by rw [hL]; split_ifs; exacts [rfl, by cases l' <;> rfl]
  have run (j) (hj : j ∈ C.t.parties \ G.corrupt) : ∃ r ∈ z.2.1.runs, r.party = j ∧ r.own.1 = no ∧ C.Had r (b.at { request := (ts, msg) }) :=
    cr.1 ▸ W.tidy.has_run (cr.1 ▸ hC) (tags (List.getElem?_eq_some_iff.1 one).1 j hj) und
  have : Nonempty (OnlineRun G) := ⟨⟨i, b.transcript, 0, [], none, none⟩⟩
  choose! R hR using run
  have tot {x} (hx : x ≠ .wideMask) (hx' : x ≠ .part) : secretOf C.t.parties C.t.f (fun j => (R j).own.2) x = C.tot x := total_congr fun j hj => by
    obtain ⟨h1, h2, h3, -⟩ := hR j hj
    rw [own_eq (fine_of W.tidy h1 (h3 ▸ hC)) hx hx', h2]
  set v := b.six ts msg (s₀ :: s₁ :: s₂ :: l') τ with hv
  have vd : v.d = b.at { request := (ts, msg) } := rfl
  have vt : v.d.task = C.t := (six_task ..).trans ct.symm
  rw [← vd] at und at3 tr hR
  have ts' : C.ts v.d = ts := (ts_eq und at3).symm
  have msg' : v.msg = C.msg v.d := by rw [Phase.msg, head_eq und at3]; rfl
  have cw : v.cw 0 = C.w g v.d b.key := by
    rw [show v.cw = f₁ by simp [hv, BatchSeen.six, fw'], fit_total hG okA (by rw [hK']; rfl) fw ((lin_signW _ (C.ts v.d)).cut _) fun j hj => (tr j (ct ▸ hj)).1 _ one, Crowd.w, ← ct]
    simp only [signW, fun τ => hE (.nonce τ) nofun nofun]
  have dg : v.digits (g (.a b.key.rho)) = tildes (C.pool g b.key) (C.ts v.d) (C.w g v.d b.key) := funext fun τ' => by
    rw [Phase.digits, tildes, ts_eq und at3, cw]
    by_cases hτ : τ' ∈ C.ts v.d
    · obtain ⟨y, hy⟩ : ∃ y, b.revealed τ' = some y := by
        cases hb : b.revealed τ'
        · exact absurd (by rw [(po.2.2 τ').resolve_left (op τ' (ts' ▸ hτ)), images, hb]; rfl) (op τ' (ts' ▸ hτ))
        · exact ⟨_, rfl⟩
      have hy' : v.told τ' = some y := hy
      have hC' : C.told τ' = some y := by rw [told, pa.told, hy]
      have word : C.base.reply 4 = v.d.reply 4 := und.pre.reply (cr.2.2.2.1 (by rw [ct, hK']; rfl))
      rw [show v.image (g (.a b.key.rho)) τ' = (C.pool g b.key).on (C.ts v.d) τ' by
        simp only [ReadyBatch.on, if_pos hτ, Crowd.pool, hC', Option.map_some, Option.getD_some, word, ← vt]
        funext k; simp only [Phase.image, hy', Option.getD_some]]
    · rw [List.idxOf?_eq_none_iff.2 hτ, Option.map_none, Option.map_none]
  have pk : picksAt g v = C.pick g v.d b.key := by
    unfold picksAt Crowd.pick Crowd.mu; dsimp only; rw [show v.key = b.key from rfl, dg, msg', vt]
  have live : v.attempts.filter (picksAt g v · ≠ none) = C.live g v.d b.key := by
    rw [Crowd.live, ts_eq und at3, pk]; congr 1; funext τ; simp [Crowd.c]
  refine ⟨no, a, fun j => (R j).own.2, ready .., fun j hj => ?_, fun τ' mem k => ?_, fun τ' mem q hq => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hR j (vt ▸ hj)
    exact ⟨_, h1, h2, Prod.ext h3 rfl, h4.pre.t.symm, by rw [show v.d.past = _ from congrArg Transcript.past h4.2.1]; exact List.drop_suffix ..⟩
  · change τ' ∈ v.attempts at mem
    show (v.cw 0 (1536 * v.attempts.idxOf τ' + k)).2 = imageOf _ (fun n => (secretOf v.d.task.parties v.d.task.f _ (.nonce τ') n).2) k
    rw [ts_eq und at3] at mem ⊢
    have lt : 1536 * (C.ts v.d).idxOf τ' + k.val < 1536 * (C.ts v.d).length := by
      have := List.idxOf_lt_length_of_mem mem; have := k.2; nlinarith
    simp only [vt, tot (x := .nonce τ') nofun nofun, cw, Crowd.w, cut, if_pos lt, signW, ofQ, byTry_at _ (idxOf?_get mem).2 (show k.val < 1536 from k.2), nth_fin]
  change τ' ∈ v.attempts.filter (picksAt g v · ≠ none) at mem
  show (v.cb 0 ((v.attempts.filter (picksAt g v · ≠ none)).idxOf τ')).1 = ∑ j ∈ range 120 with Admitted v.d.task.row (testShare v.d.task
    (fun k => (cut (2816, 0) (secretOf v.d.task.parties v.d.task.f _ .key - secretOf v.d.task.parties v.d.task.f _ .keyMask) k).1) q.c τ'
      (secretOf v.d.task.parties v.d.task.f _)) j, (secretOf v.d.task.parties v.d.task.f _ (.noise τ') (1 + j)).1
  obtain ⟨s₄, f₄, fb, cb, four⟩ : ∃ s₄ f₄, fit G.point b.task.afterCommit.parties b.task.afterCommit.f (fun j => (RoundSeen.messages s₄ j).entry j) = some f₄ ∧
      v.cb = f₄ ∧ L[4]? = some s₄ := by
    rcases cases with ⟨e, -⟩ | ⟨s₃, s₄, l'', f₄, rfl, fb, fb', ⟨-, rfl, e⟩ | ⟨s₅, f₅, rfl, rfl, -⟩⟩
    · rw [lv, e] at mem; cases mem
    · obtain ⟨s₅, rfl⟩ := List.length_eq_one_iff.1 e
      exact ⟨s₄, f₄, fb, by simp [hv, BatchSeen.six, fb'], by rw [hL]; rfl⟩
    · exact ⟨s₄, f₄, fb, by simp [hv, BatchSeen.six, fb'], by rw [hL]; rfl⟩
  have acc : v.cb 0 = C.acc g v.d b.key := by
    rw [cb, fit_total hG okA (by rw [hK']; rfl) fb (lin_accPoints C.t _ _) fun j hj => (tr j (ct ▸ hj)).2 _ four, Crowd.acc, ← ct]
    simp only [accPoints, fun τ => hE (.noise τ) nofun nofun]
  rw [live] at mem ⊢
  have hc : C.c g v.d b.key τ' = some q.c := by rw [Crowd.c, ← pk, show picksAt g v τ' = some q from hq]; rfl
  rw [acc, acc_at mem hc, vt, test_congr @tot, tot (x := .key) nofun nofun, tot (x := .keyMask) nofun nofun, tot (x := .noise τ') nofun nofun, Crowd.diff]
theorem picks_eq {β : Type} (v : Phase G) (k : Mat → (Fin 32 → Option Pick) → X β) : ∃ l : Fin 32 → Option Pick,
    (fun τ => if h : τ < 32 then l ⟨τ, h⟩ else none) = picksAt g v ∧ fixed g (do
      let A ← call (Ora.a v.key.rho); let mu ← digest hash (v.key.pk A) v.msg
      let l ← each 32 fun τ => (v.digits A τ).elim (pure none) (pickOffset v.d.task.row hash A mu)
      k A l) = fixed g (k (g (.a v.key.rho)) l) := by
  set A := g (.a v.key.rho)
  have e : fixed g (each 32 fun τ : Fin 32 => (v.digits A τ).elim (pure none)
      (pickOffset v.d.task.row hash A (Up.Table.mu g (v.key.pk A) v.msg))) =
      PMF.pure fun τ : Fin 32 => (v.digits A τ).bind (Up.Table.pick g v.d.task.row A (Up.Table.mu g (v.key.pk A) v.msg)) :=
    Up.fixed_each_pure g fun τ => by
      cases v.digits A τ with
      | none => rfl
      | some x => exact Up.fixed_steer g _ A _ x
  refine ⟨fun τ => (v.digits A τ).bind (Up.Table.pick g v.d.task.row A (Up.Table.mu g (v.key.pk A) v.msg)), funext fun τ => by
    simp only [picksAt, Ask.ans, dite_eq_ite, A], ?_⟩
  rw [fixed_bind, show fixed g (call (Ora.a v.key.rho) : X _) = PMF.pure A from rfl, PMF.pure_bind, fixed_bind,
    show fixed g (digest hash (v.key.pk A) v.msg) = PMF.pure (Up.Table.mu g (v.key.pk A) v.msg) from rfl, PMF.pure_bind,
    fixed_bind, e, PMF.pure_bind]
/-- A claim on each kept phase bounds the event. -/
theorem none_of (B : Cheaters G) (n N) (bad : GameState G → (ℕ → Phase G) × ℕ → ℕ → X Bool) (hG : G.Ok) (key : Bool)
    (h : ∀ g (z : St (later G g)) b v m, Reached g z → z.2.2 = false → (key → ¬ z.2.1.BrokenAt g) → Kept b v.1 m z → v.2 ∈ (fixed g (validSignatures v.1)).support →
      (∃ j, (j, b.key) ∈ z.2.1.reports) → ∀ τ < 32, fixed g (bad (drop z) v τ) = .pure false) :
    (watched fun (y : RunSummary G × Memory G) z => do
      let l ← y.2.ended.mapM fun v => each 32 fun τ => bad z v τ
      pure (decide ((∃ f ∈ l, ∃ τ, f τ = true) ∧ ∃ j, (j, y.1.1) ∈ z.2.reports))).chance (beside B n N) ≤
      (G.maxRuns / 2 ^ 329 : ℝ) + if key then (G.maxRuns / 2 ^ 329 : ℝ) + G.maxKeys / 2 ^ 146 else 0 := by
  refine chance_le' hG _ _ key fun g r hr kept whole => ?_
  by_cases rep : ∃ j, (j, r.1.1.1) ∈ r.2.2.1.reports
  swap
  · exact fixed_never g _ (Find.always_bind _ _ (Find.always_true _) fun _ _ => decide_eq_false fun h => rep h.2)
  rw [fixed_bind, fixed_mapM (y := fun _ => false) _ fun v hv => Up.fixed_each_pure g fun τ => ?_, PMF.pure_bind, fixed_pure, PMF.pure_apply, if_neg (by simp)]
  obtain ⟨b, m, hb, k, hs⟩ := beside_kept hG B n N r hr v hv
  exact h g r.2 b v m (reached_ends _ _ .refl r hr) kept whole k hs (hb ▸ rep) τ τ.2
theorem verdictsTrue : VerdictsTrue := fun G B n N hG => by
  refine (none_of B n N (fun z v τ => misjudged z (v.1 τ)) hG false fun g z b v m hz kept _ k _ rep τ _ => ?_).trans_eq (by simp)
  obtain ⟨l, pk, e⟩ := picks_eq (g := g) (v.1 τ) fun A l => pure (decide ¬ ∃ no a o, ({ v.1 τ with no := no } : Phase G).Ready (drop z) A a ∧
    TrueVerdicts { v.1 τ with no := no } (drop z) A (fun τ => if h : τ < 32 then l ⟨τ, h⟩ else none) o)
  have vk : (v.1 τ).key = b.key := by obtain ⟨_, _, _, _, _, _, _, e, -⟩ := k; rw [e]; rfl
  refine e.trans ?_
  rw [pk, vk]
  exact congrArg PMF.pure (decide_eq_false (not_not.2 (verdicts_of hG hz kept k rep τ)))
theorem valid_pos {v : ℕ → Phase G} {s τ p wt} (hs : s ∈ (fixed g (validSignatures v)).support) (lt : τ < 32) (tk : τ ∈ (v 0).taken (picksAt g (v 0)))
    (hp : picksAt g (v 0) τ = some p) (hw : (v 0).digits (g (.a (v 0).key.rho)) τ = some wt)
    (acc : Accepted g ((v 0).key.pk (g (.a (v 0).key.rho))) (v 0).msg (assemble ((v 0).key.pk (g (.a (v 0).key.rho))) wt p ((v τ).z (picksAt g (v 0)) p))) : 0 < s := by
  obtain ⟨l, pk, e⟩ := picks_eq (g := g) (v 0) fun A l => do
    let pick (τ : ℕ) := if h : τ < 32 then l ⟨τ, h⟩ else none
    let ok ← each 32 fun τ => match pick τ, (v 0).digits A τ with
      | some p, some wt => KeyOnly.accepts hash 55 ((v 0).key.pk A) (v 0).msg (assemble ((v 0).key.pk A) wt p ((v τ).z pick p))
      | _, _ => pure False
    pure (((v 0).taken pick).countP fun τ => ∃ h : τ < 32, ok ⟨τ, h⟩)
  rw [show fixed g (validSignatures v) = _ from e] at hs
  dsimp only at hs
  have one (τ' : Fin 32) : ∃ ok : Prop, fixed g (match picksAt g (v 0) τ', (v 0).digits (g (.a (v 0).key.rho)) τ' with
      | some p, some wt => KeyOnly.accepts hash 55 ((v 0).key.pk (g (.a (v 0).key.rho))) (v 0).msg
          (assemble ((v 0).key.pk (g (.a (v 0).key.rho))) wt p ((v τ').z (picksAt g (v 0)) p))
      | _, _ => pure False) = .pure ok ∧ (τ'.val = τ → ok) := by
    by_cases e : τ'.val = τ
    · rw [e, hp, hw]; exact ⟨True, acc, fun _ => trivial⟩
    split
    exacts [⟨_, accepts_eq .., fun h => absurd h e⟩, ⟨False, rfl, fun h => absurd h e⟩]
  choose ok hok yes using one
  simp only [pk, fun τ' : Fin 32 => congrFun pk τ'] at hs
  rw [fixed_bind, Up.fixed_each_pure g hok, PMF.pure_bind, fixed_pure, PMF.mem_support_pure_iff] at hs
  rw [hs]
  exact List.countP_pos_iff.2 ⟨τ, tk, decide_eq_true ⟨lt, yes ⟨τ, lt⟩ (Fin.val_mk ..)⟩⟩
theorem counted : Counted := fun G B n N hG => by
  refine (none_of B n N (fun z v τ => uncounted z v.2 (v.1 τ)) hG true fun g z b y m hz kept whole k hs rep τ lt => ?_).trans_eq
    (by simp only [if_true, Tight.blameError]; ring)
  obtain ⟨v, s⟩ := y
  dsimp only at k hs ⊢
  obtain ⟨l, pk, e⟩ := picks_eq (g := g) (v τ) fun A l => let pick (τ : ℕ) := if h : τ < 32 then l ⟨τ, h⟩ else none
    pure (decide ((v τ).τ ∈ (v τ).taken pick ∧ ∃ p ∈ pick (v τ).τ, ∃ wt ∈ (v τ).digits A (v τ).τ, ¬ ∃ no a o, let u : Phase G := { v τ with no := no }
      u.Completed (drop z) A pick a o ∧ u.Signs (drop z) A a o p (assemble ((v τ).key.pk A) wt p ((v τ).z pick p)) (0 < s)))
  refine e.trans ?_
  refine congrArg PMF.pure (decide_eq_false fun h => ?_)
  dsimp only at h
  rw [pk, congrFun pk (v τ).τ] at h
  obtain ⟨tk, p, hp, wt, hw, bad⟩ := h
  refine bad ?_
  obtain ⟨vt, vk, e1, e2, e3, e4, e5⟩ : (v τ).τ = τ ∧ (v τ).key = b.key ∧ (v τ).key = (v 0).key ∧ (v τ).msg = (v 0).msg ∧ (v τ).digits = (v 0).digits ∧
      (v τ).taken = (v 0).taken ∧ picksAt g (v τ) = picksAt g (v 0) := by
    obtain ⟨_, _, _, _, _, _, _, rfl, -⟩ := k
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨no, a, o, H⟩ := completed_of hG hz kept k rep (vt ▸ tk)
  obtain ⟨ds, W, L, -⟩ := inv hG logged_carried hz kept
  rw [← vk] at H
  refine ⟨no, a, o, H, signs_of (v := { v τ with no := no }) hG W L (glob hG (planned G hG) hz).single (whole rfl) H hp hw tk fun acc => ?_⟩
  change Accepted g ((v τ).key.pk (g (.a (v τ).key.rho))) (v τ).msg (assemble ((v τ).key.pk (g (.a (v τ).key.rho))) wt p ((v τ).z (picksAt g (v τ)) p)) at acc
  rw [vt] at tk hp hw
  rw [e4, e5] at tk; rw [e5] at hp; rw [e1, e3] at hw; rw [e1, e2, e5] at acc
  exact valid_pos hs lt tk hp hw acc
end MoulinHelped.Fallback.Link
