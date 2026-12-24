import MoulinHelped.Fallback.Proof.TrueLife
import MoulinHelped.Fallback.SixRounds
import MoulinHelped.Proof.Tight
open Common.Hop
open MoulinMajority
noncomputable section
namespace MoulinHelped.Fallback.Link
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Quantum
open Moulin.Engine (nth)
open Correct
open scoped ENNReal
set_option exponentiation.threshold 400
variable {G : Setup} {α β : Type} {g : Oracles} {m : CoordRuns G} {z : St (later G g)}

theorem chance_le' (hG : G.Ok) (last : α → GameState G → X Bool) (A : Adversary G α) (key : Bool)
    (h : ∀ g, ∀ r ∈ (lawWith (step Task.plan (strict G g)) (A ()) (.empty, GameState.init.2, false)).support, r.2.2.2 = false → (key → ¬ r.2.2.1.BrokenAt g) →
      fixed g (last r.1 (drop r.2)) true = 0) :
    (watched last).chance A ≤ (G.maxRuns / 2 ^ 329 : ℝ) + if key then (G.maxRuns / 2 ^ 329 : ℝ) + G.maxKeys / 2 ^ 146 else 0 := by
  have : ∀ z : Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  set A' : Adversary G Unit := fun _ => (fun _ => ()) <$> A () with hA'
  set d : ℝ≥0∞ := G.maxRuns * ENNReal.ofReal (2 ^ (-329.2 : ℝ)) with hd
  have fix (g : Oracles) : fixed g ((watched last).play A) true ≤
      (if key then 1 else 0) * fixed g ((game inconsistent).play A') true + fixed g (pure false : X Bool) true + d := by
    rw [play_strict, show (game inconsistent).play A' = (watched fun a z => inconsistent a z.2).play A' from rfl, play_strict]
    refine le_trans ?_ (add_le_add le_self_add (lost_le (g := g) hG A))
    simp only [Hop.val, hA', lawWith_map, avg_map]
    rw [← avg_mul_left', ← avg_add']
    refine avg_le_avg fun r hr => ?_
    have := h g r hr
    have le := PMF.coe_le_one (fixed g (last r.1 (drop r.2))) true
    simp only [fixed_broken, drop] at this le ⊢
    by_cases l : r.2.2.2 <;> by_cases b : r.2.2.1.BrokenAt g <;> cases key <;> simp_all
    exact le.trans le_self_add
  have l := lazy_le Ora.law _ _ _ _ d fix
  have w := Tight.kw2_holds G A' hG
  rw [chance_eq] at w
  rw [show lazy Ora.law (pure false : X Bool) (fun _ => none) = PMF.pure false from rfl, PMF.pure_apply, if_neg (show ¬ true = false from nofun), add_zero] at l
  have dt : d ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  have nb0 : (0 : ℝ) ≤ G.maxRuns := Nat.cast_nonneg _
  have hd' : d.toReal ≤ (G.maxRuns / 2 ^ 329 : ℝ) := by
    rw [hd, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity), div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (half_le.trans (by norm_num)) nb0
  rw [chance_eq]
  cases key
  · simp only [Bool.false_eq_true, if_false, zero_mul, zero_add, add_zero] at l ⊢
    exact (ENNReal.toReal_mono dt l).trans hd'
  · simp only [if_true, one_mul] at l ⊢
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, dt⟩) l
    rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) dt] at this
    exact this.trans ((add_le_add w hd').trans_eq (add_comm ..))

theorem reply_append (t : Task G) (l l' : List (Broadcast G)) {n : ℕ} (hn : n < l'.length) :
    (⟨t, l ++ l'⟩ : Transcript G).reply (n + 1) = (⟨t, l'⟩ : Transcript G).reply (n + 1) := by
  simp [Transcript.reply, List.getD_eq_getElem?_getD, List.getElem?_append_left, hn]
theorem reply_whole (t : Task G) (h : RoundLog G) (n : ℕ) : ((whole t h).reply (n + 1)).word = h.rounds[n]?.elim 0 (·.2.broadcast.word) := by
  rw [Transcript.reply, whole, List.reverse_reverse, List.getD_eq_getElem?_getD, List.getElem?_map]
  rw [Nat.add_sub_cancel]
  cases h.rounds[n]? <;> rfl
/-- The fourth reply of a phase holds the word of its batch. -/
theorem word_at {b : BatchSeen G} (long : wordAt b.task < b.rounds.rounds.length) (r : Broadcast G) :
    ((b.at r).reply 4).word = b.rounds.rounds[wordAt b.task]?.elim 0 (·.2.broadcast.word) := by
  have len : b.transcript.past.length = b.rounds.rounds.length := by simp [BatchSeen.transcript]
  unfold wordAt at long ⊢
  rw [BatchSeen.at, reply_append (n := 3)]
  · show (b.transcript.afterCommit.reply 4).word = _
    split_ifs at long ⊢ with h0
    · rw [Transcript.after_plain h0]; exact reply_whole _ _ 3
    · rw [Packed.Name.after_reply_four h0 (by omega)]; exact reply_whole _ _ 6
  · split_ifs at long with h0
    · rw [Transcript.after_plain h0]; omega
    · rw [Transcript.afterCommit, if_neg (show b.transcript.task.slots ≠ 0 from h0)]; simp; omega
theorem image_eq {b : BatchSeen G} (long : wordAt b.task < b.rounds.rounds.length) (wd : WordOk g b.task b.key b.rounds) (ts msg l τ) :
    let v := b.six ts msg l τ; let A := g (.a b.key.rho); v.image A τ = A.app v.pub.1 + v.pub.2 := by
  intro v A
  funext k
  have lt := k.2
  have e : (1536 * τ + k) / 1536 = τ ∧ (1536 * τ + k) % 1536 = k := by omega
  have w : (v.d.reply 4).word = wordOf b.task A b.rounds := by
    rw [show v.d = b.at _ from rfl, word_at long, List.getElem?_eq_getElem long]; exact wd _ (List.getElem?_eq_getElem long)
  have rd (x) : rounded v.d.task x 0 = rounded b.task x 0 := by
    rw [show v.d.task = b.task.afterCommit from Transcript.after_t _]; unfold rounded; rw [Task.after_row]
  have md {n} (x y : Vec n ℤ) : modq (x + y) = modq x + modq y := funext fun k => Int.cast_add ..
  have nt (u : Vec 6 Fq) : nth u k = u k := dif_pos lt
  simp only [Phase.image, w, rd]
  simp only [v, BatchSeen.six, BatchSeen.publicNonce, wordOf]
  split_ifs
  · simp only [plainWord, ofQ, e.1, e.2, add_zero, Prod.fst_add, Prod.snd_add, Correct.app_add, Pi.add_apply, Common.image, imageOf, nt]
    rw [add_add_add_comm]
    rfl
  · simp only [RoundLog.word, ofQ, e.1, e.2, Prod.fst_add, Prod.snd_add, md, Correct.app_add, Pi.add_apply, Common.image, imageOf, nt]
    exact (fun a b c d e f : Fq => (by ring : a + b + (c + d) + (e + f) = a + (e + c) + (b + (f + d)))) _ _ _ _ _ _
theorem six_task (b : BatchSeen G) (ts msg l τ) : (b.six ts msg l τ).d.task = b.task.afterCommit := Transcript.after_t _
theorem ready_of (hG : G.Ok) (hz : Reached g z) (un : z.2.2 = false) {b : BatchSeen G} {i κ I} (pa : Passing g b i κ I)
    (th : ∀ j ∈ b.task.afterCommit.parties \ G.corrupt, Through b.task b.rounds κ j z.1) (rep : ∃ j, (j, b.key) ∈ z.2.1.reports) :
    ∃ no a, Numbered I no z.1 ∧ wordAt b.task < b.rounds.rounds.length ∧
      ∀ ts msg l τ, Phase.Ready { b.six ts msg l τ with no := no } (drop z) (g (.a b.key.rho)) a := by
  obtain ⟨⟨S, K, ht⟩, ⟨ok, io⟩, told, rid, wd, pk, -⟩ := pa
  have okA := ok.after hG
  obtain ⟨j₀, hj₀⟩ := honest_nonempty hG okA
  obtain ⟨ds, W, -⟩ := inv hG logged_carried hz un
  obtain ⟨c₀, a, ha, -, da, -, ka, -⟩ := th j₀ hj₀
  have ra : a.transcript.sid = some I := da ▸ rid
  obtain ⟨no, D, x, hD, hp, -, len, up, -⟩ := enters_holds G z.1 ds a κ I hG W.sane W.owes (List.mem_of_getElem? ha) ka ra
  have hn : Numbered I no z.1 := by rw [Numbered, List.getElem?_map, hp]; rfl
  have long : wordAt b.task < b.rounds.rounds.length := by
    unfold wordAt
    split_ifs with h0
    · have bt : D.base.task = b.task := by rw [← up, da]; rfl
      have ba : D.base.afterCommit = D.base := Transcript.after_plain (bt ▸ h0)
      have := (W.tidy.crowds.2 no (Up.crowdOf z.1 no D) (by rw [Up.crowds_get, hD]; rfl)).2.2.2.1
        (show D.base.afterCommit.task.receivers = ∅ by rw [ba, bt, ht]; rfl)
      change 4 ≤ D.base.afterCommit.past.length at this
      rw [ba] at this; rw [da] at len; simp [whole] at len; omega
    · have := pk h0; omega
  obtain ⟨K', hK', -⟩ := Task.after_batch ht
  exact ⟨no, a, hn, long, fun ts msg l τ => ⟨⟨(six_task b ts msg l τ).trans (by rw [da]; rfl), _, K', (six_task b ts msg l τ).trans hK'⟩, rep,
    ⟨List.mem_of_getElem? ha, by rw [ra]; rfl, hn.trans ra.symm, κ, ka, told⟩, image_eq long wd ts msg l τ⟩⟩
theorem live_eq {b : BatchSeen G} {p ts msg s₀ s₁ s₂ l' f₁ τ} (long : wordAt b.task < b.rounds.rounds.length) (po : Pooled g b p) (op : ∀ τ ∈ ts, p.image τ ≠ none)
    (fw' : s₁.fitted = some f₁) : (b.six ts msg (s₀ :: s₁ :: s₂ :: l') τ).attempts.filter (picksAt g (b.six ts msg (s₀ :: s₁ :: s₂ :: l') τ) · ≠ none) =
      liveOn g b.task.afterCommit p ts msg (cut (0, 1536 * ts.length) (f₁ 0)) := by
  obtain ⟨pk', pA, pi⟩ := po
  have dg : (b.six ts msg (s₀ :: s₁ :: s₂ :: l') τ).digits (g (.a b.key.rho)) = tildes p ts (cut (0, 1536 * ts.length) (f₁ 0)) := funext fun τ' => by
    rw [Phase.digits, tildes, show (b.six ts msg (s₀ :: s₁ :: s₂ :: l') τ).attempts = ts from rfl]
    rcases e : ts.idxOf? τ' with _ | n
    · rw [Option.map_none, Option.map_none]
    obtain ⟨lt, e', -⟩ := List.idxOf?_eq_some_iff.1 e
    have mem : τ' ∈ ts := e' ▸ List.getElem_mem lt
    have im := (pi τ').resolve_left (op τ' mem)
    obtain ⟨y, hy⟩ : ∃ y, b.revealed τ' = some y := by
      cases hb : b.revealed τ'
      · exact absurd (by rw [im, images, hb]; rfl) (op τ' mem)
      · exact ⟨_, rfl⟩
    refine congrArg (fun u => some (enc' 14 u)) (funext fun k => ?_)
    have lk : 1536 * n + k < 1536 * ts.length := by have := k.2; omega
    have wa := word_at long { request := (ts, msg) }
    have ta : (b.at { request := (ts, msg) }).task = b.task.afterCommit := Transcript.after_t _
    simp only [ReadyBatch.on, mem, im, images, pA, Phase.image, BatchSeen.six, wa, ta, List.getD_cons_succ, List.getD_cons_zero, fw', Option.getD_some, hy, cut, lk,
      if_true, Option.map_some]
  rw [liveOn, picksAt, pA, pk']
  refine List.filter_congr fun τ' _ => ?_
  rw [show (b.six ts msg (s₀ :: s₁ :: s₂ :: l') τ).key = b.key from rfl, dg, six_task]
  simp only [ne_eq, Option.map_eq_none_iff]
  rfl
/-- At a state that is not lost, an accepted attempt of a kept phase is complete. -/
theorem completed_of (hG : G.Ok) (hz : Reached g z) (un : z.2.2 = false) {b v} (h : Kept b v m z) (rep : ∃ j, (j, b.key) ∈ z.2.1.reports) {τ}
    (tk : τ ∈ (v τ).taken (picksAt g (v τ))) : ∃ no a o, ({ v τ with no := no } : Phase G).Completed (drop z) (g (.a b.key.rho)) (picksAt g (v τ)) a o := by
  obtain ⟨ts, msg, l, p, i, κ, I, rfl, pa, po, op, th, r, full, pt, -, sent⟩ := h
  obtain ⟨no, a, hn, long, ready⟩ := ready_of hG hz un pa th rep
  obtain ⟨S, K, ht⟩ := pa.task
  obtain ⟨K', hK', -⟩ := Task.after_batch ht
  obtain ⟨s₀, s₁, s₂, l', f₁, rfl, fw, fw', cases⟩ := path_sign pa.ok.2 hG (pa.ok.1.after hG) (by rw [hK']; rfl) pt
  have lv := live_eq (msg := msg) (s₀ := s₀) (s₂ := s₂) (l' := l') (τ := τ) long po op fw'
  rw [Phase.taken, lv] at tk
  rcases cases with ⟨e, -⟩ | ⟨s₃, s₄, l'', f₄, rfl, fb, fb', ⟨e, -⟩ | ⟨s₅, f₅, rfl, rfl, fz, fz'⟩⟩
  · rw [e] at tk; cases tk
  · simp only [BatchSeen.six, List.getD_cons_succ, List.getD_cons_zero, fb', Option.getD_some] at tk
    rw [e] at tk; cases tk
  have one (j) (hj : j ∈ b.task.afterCommit.parties \ G.corrupt) :
      ∃ o, Phase.Sent { b.six ts msg [s₀, s₁, s₂, s₃, s₄, s₅] τ with no := no } z.2.1 j o := by
    obtain ⟨c, no', hn', -, a, ha, sa, own, da, hl⟩ := sent rfl j hj
    obtain ⟨wt, lg, -⟩ := hl _ rfl
    exact ⟨a.own.2, a, List.mem_of_getElem? ha, sa, Prod.ext (own.trans (numbered_eq (glob hG (planned G hG) hz).sane hn' hn)
     ) rfl, wt, by rw [da]; rfl, by rw [da]; rfl, _, _, _, _, _, _, lg, rfl, rfl, rfl⟩
  choose! E hE using one
  refine ⟨no, a, E, ready .., fun j hj => hE j (by rwa [six_task] at hj), ?_⟩
  rw [six_task]
  simp only [BatchSeen.six, List.getD_cons_succ, List.getD_cons_zero, fw', fb', fz', Option.getD_some]
  exact ⟨fw, fb, fz⟩
theorem untrue_eq (z : GameState G) (v : Phase G) : ∃ ok : Pick → Digits → Prop, let A := g (.a v.key.rho)
    (∀ p wt, Accepted g (v.key.pk A) v.msg (assemble (v.key.pk A) wt p (v.z (picksAt g v) p)) → ok p wt) ∧
    fixed g (untrue z v) = .pure (decide (∃ p ∈ picksAt g v v.τ, ∃ wt ∈ v.digits A v.τ, v.τ ∈ v.taken (picksAt g v) ∧ ¬ ∃ no a o,
      ({ v with no := no } : Phase G).Completed z A (picksAt g v) a o ∧
        ({ v with no := no } : Phase G).Signs z A a o p (assemble (v.key.pk A) wt p (v.z (picksAt g v) p)) (ok p wt))) := by
  set A := g (.a v.key.rho)
  have acc (σ) : ∃ ok : Prop, fixed g (KeyOnly.accepts hash 55 (v.key.pk A) v.msg σ) = .pure ok := ⟨_, accepts_eq ..⟩
  choose ok hok using acc
  refine ⟨fun p wt => ok (assemble (v.key.pk A) wt p (v.z (picksAt g v) p)), fun p wt acc => ?_, ?_⟩
  · rw [Accepted, hok] at acc
    have := congrArg PMF.support acc
    simp only [PMF.support_pure, Set.singleton_eq_singleton_iff] at this
    exact of_eq_true this
  have e : fixed g (each 32 fun τ : Fin 32 => (v.digits A τ).elim (pure none)
      (pickOffset v.d.task.row hash A (Up.Table.mu g (v.key.pk A) v.msg))) =
      PMF.pure fun τ : Fin 32 => (v.digits A τ).bind (Up.Table.pick g v.d.task.row A (Up.Table.mu g (v.key.pk A) v.msg)) :=
    Up.fixed_each_pure g fun τ => by
      cases v.digits A τ with
      | none => rfl
      | some x => exact Up.fixed_steer g _ A _ x
  have pk : (fun τ => if h : τ < 32 then (fun τ : Fin 32 => (v.digits A τ).bind (Up.Table.pick g v.d.task.row A
      (Up.Table.mu g (v.key.pk A) v.msg))) ⟨τ, h⟩ else none) = picksAt g v := funext fun τ => by
    simp only [picksAt, Ask.ans, dite_eq_ite, A]
  rw [untrue, fixed_bind, show fixed g (call (Ora.a v.key.rho) : X _) = PMF.pure A from rfl, PMF.pure_bind, fixed_bind,
    show fixed g (digest hash (v.key.pk A) v.msg) = PMF.pure (Up.Table.mu g (v.key.pk A) v.msg) from rfl, PMF.pure_bind,
    fixed_bind, e, PMF.pure_bind]
  dsimp only
  rw [pk, congrFun pk v.τ]
  rcases picksAt g v v.τ with _ | p <;> rcases v.digits A v.τ with _ | wt
  iterate 3 exact congrArg PMF.pure (by simp)
  dsimp only
  rw [fixed_bind, hok, PMF.pure_bind]
  exact congrArg PMF.pure (by simp)
theorem fixed_mapM {γ : Type} {f : γ → X β} {y : β} : ∀ l : List γ, (∀ x ∈ l, fixed g (f x) = .pure y) → fixed g (l.mapM f) = .pure (l.map fun _ => y)
  | [], _ => rfl
  | x :: l, h => by
    rw [List.mapM_cons, fixed_bind, h x List.mem_cons_self, PMF.pure_bind, fixed_bind, fixed_mapM l fun x hx => h x (List.mem_cons_of_mem _ hx), PMF.pure_bind]
    rfl
theorem sixRoundsTrue : SixRoundsTrue := fun G B n N hG => by
  refine (chance_le' hG _ _ true fun g r hr kept whole => ?_).trans_eq (by simp only [if_true, Tight.blameError]; ring)
  have hz := reached_ends _ _ .refl r hr
  by_cases rep : ∃ j, (j, r.1.1.1) ∈ r.2.2.1.reports
  swap
  · exact fixed_never g _ (Find.always_bind _ _ (Find.always_true _) fun _ _ => decide_eq_false fun h => rep h.2)
  rw [fixed_bind, fixed_mapM (y := fun _ => false) _ fun v hv => Up.fixed_each_pure g fun τ => ?_, PMF.pure_bind, fixed_pure, PMF.pure_apply, if_neg (by simp)]
  obtain ⟨b, m, hb, k, -⟩ := beside_kept hG B n N r hr v hv
  obtain ⟨v, s⟩ := v
  obtain ⟨ok, acc, e⟩ := untrue_eq (g := g) (drop r.2) (v τ)
  dsimp only at k ⊢
  rw [e]
  refine congrArg PMF.pure (decide_eq_false fun ⟨p, hp, wt, hw, tk, bad⟩ => bad ?_)
  obtain ⟨vt, vk⟩ : (v τ).τ = τ ∧ (v τ).key = b.key := by obtain ⟨_, _, _, _, _, _, _, rfl, -⟩ := k; exact ⟨rfl, rfl⟩
  obtain ⟨no, a, o, H⟩ := completed_of hG hz kept k (hb ▸ rep) (vt ▸ tk)
  obtain ⟨ds, W, L, -⟩ := inv hG logged_carried hz kept
  rw [← vk] at H
  exact ⟨no, a, o, H, signs_of (v := { v τ with no := no }) hG W L (glob hG (planned G hG) hz).single (whole rfl) H hp hw tk (acc p wt)⟩
end MoulinHelped.Fallback.Link
