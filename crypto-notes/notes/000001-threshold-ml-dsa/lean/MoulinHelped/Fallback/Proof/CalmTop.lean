import MoulinHelped.Fallback.Calm
import MoulinHelped.Fallback.Proof.CalmLife
import MoulinHelped.Live.Proof.ShortPhase
open Common.Hop
open MoulinMajority
noncomputable section
namespace MoulinHelped.Fallback.Calm
open Classical Finset Shared.Games Moulin.Proof Common Link Short Correct
open Moulin.Proof.Box (Ora X)
open Quantum
variable {G : Setup} {g : Oracles} {m : CoordRuns G} {z : St (later G g)}

/-- The first messages and the coordinator's term add to the images of the batch's true nonces. -/
theorem first_cw {w : World G} {s : State G} {ds no C key} {d : Transcript G} {m : Party G → Vals} (hG : G.Ok) (W : Well w g s ds) (B : Briefed g s (w.crowds ds))
    (hC : (w.crowds ds)[no]? = some C) (h : Starts C key d) (h0 : d.task.slots = 0) (hon : Disjoint d.task.parties G.corrupt)
    (pad : ∑ j ∈ d.task.parties, C.E j .pad = 0) (dep im) (runs : ∀ j ∈ d.task.signers, ∃ (c : ℕ) (a : OnlineRun G), s.runs[c]? = some a ∧ a.party = j ∧ a.own.1 = no ∧
      d.Pre a.transcript ∧ ∃ y P, a.log.reverse[0]? = some y ∧ y.2.sum = m j ∧ Left s j a.own.2 d y P) : ∀ τ ∈ C.ts d, ∀ n < 1536,
    ((∑ j ∈ d.task.signers, m j + ((sentW (G := G) (g (.a key.rho)) (C.ts d) im).body (hubOf d.task dep)).sum) (1536 * (C.ts d).idxOf τ + n)).2 =
      imaged (g (.a key.rho)) τ C.tot n := by
  obtain ⟨S, K, ht⟩ := h.batch
  obtain ⟨j₀, hj₀⟩ := (keepers_card hG (h.under.t ▸ W.tidy.ok hC) ht).2.2.2
  replace hj₀ := (mem_sdiff.1 hj₀).1
  have := some_round (G := G); have := some_run j₀
  choose! c a ha sa na pre y P hy e lf using runs
  have hC' (j) (hj : j ∈ d.task.signers) : (w.crowds ds)[(a j).own.1]? = some C := (na j hj).symm ▸ hC
  have e₁ (j) (hj : j ∈ d.task.signers) := first_sent B h (ha j hj) (hC' j hj) (pre j hj) (hy j hj)
  let E (j) := if j ∈ d.task.signers then (a j).own.2 else Function.update (C.E j) .part (C.term g j)
  have h1 := (sums_true (E := E) hG W hC h h0 hon pad (fun _ => by
      rw [Crowd.ts_pre (pre j₀ hj₀) h.three.ge]
      exact (fine_of W.tidy (List.mem_of_getElem? (ha j₀ hj₀)) (hC' j₀ hj₀)).under.2.2 (wave_at h (pre j₀ hj₀)))
    (fun j _ x hx => by
      simp only [E]; split_ifs with hj
      · have := own_past W (hC' j hj) (List.mem_of_getElem? (ha j hj)) (.inl (wave_at h (pre j hj))) x hx; rwa [sa j hj] at this
      · rfl) (fun _ => none) j₀ _ _ rfl rfl).1
  have fs := full_sum (E := E) (m := m) B (hon.mono_left (Task.keepers_old _)) fun j hj =>
    ⟨y j, e₁ j hj, by simp only [E, if_pos hj]; exact e j hj ▸ ((lf j hj).formed fun _ => by rw [e₁ j hj]; trivial).padded⟩
  intro τ hτ n hn
  rw [fs, hub_w _ _ _ dep (E · .part)]
  exact h1 τ hτ n hn
/-- The record of a short phase, with its batch number. -/
def record (b : BatchSeen G) (no : ℕ) (ts : List ℕ) (msg : Bytes) (l : List (Seen G)) (τ : ℕ) : FastPhase G := let round (n : ℕ) := l.getD n (0, {}, 0)
  ⟨no, b.key, b.at { request := (ts, msg), fast := true }, τ, b.revealed, b.publicNonce τ, (round 0).2.1, (round 1).2.1, (round 2).2.1,
    (round 0).1, (round 1).1, (round 2).1, (round 3).1, (round 0).2.2, (round 1).2.2, (round 2).2.2, (round 3).2.2⟩
theorem ready_short {b : BatchSeen G} {no a A} (long : wordAt b.task < b.rounds.rounds.length) (ts msg l τ)
    (h : Phase.Ready { b.six ts msg [] τ with no := no } (drop z) A a) : (record b no ts msg l τ).phase.Ready (drop z) A a :=
  ⟨h.task, h.reported, h.passed, Eq.trans (funext fun k => by
    simp only [Phase.image, record, FastPhase.phase, BatchSeen.six, word_at long]; rfl) h.word⟩
theorem live_short {b : BatchSeen G} {p ts msg l τ no} (long : wordAt b.task < b.rounds.rounds.length) (po : Pooled g b p) (op : ∀ τ ∈ ts, p.image τ ≠ none) :
    let v := (record b no ts msg l τ).phase; v.attempts.filter (picksAt g v · ≠ none) = liveOn g b.task.afterCommit p ts msg (l.getD 0 (0, {}, 0)).2.1.sum := by
  intro v
  obtain ⟨pk', pA, pi⟩ := po
  have ta : (b.at { request := (ts, msg), fast := true }).task = b.task.afterCommit := Transcript.after_t _
  have dg : v.digits (g (.a b.key.rho)) = tildes p ts (l.getD 0 (0, {}, 0)).2.1.sum := funext fun τ' => by
    rw [Phase.digits, tildes, show v.attempts = ts from rfl]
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
    simp only [v, record, FastPhase.phase, ReadyBatch.on, mem, im, images, pA, Phase.image, word_at long, ta, Option.getD_some, hy, if_true, Option.map_some]
  rw [liveOn, picksAt, pA, pk']
  refine List.filter_congr fun τ' _ => ?_
  rw [show v.key = b.key from rfl, dg, show v.d.task = _ from ta]
  simp only [ne_eq, Option.map_eq_none_iff]
  rfl
theorem calm_of (hG : G.Ok) (hz : Reached g z) (un : z.2.2 = false) (whole : ¬ z.2.1.BrokenAt g) {b v s} (h : KeptS b v m z)
    (hs : s ∈ (fixed g (validSignatures v)).support) (rep : ∃ j, (j, b.key) ∈ z.2.1.reports) {τ} (lt : τ < 32) (hon : Disjoint (v τ).d.task.parties G.corrupt) :
    let A := g (.a b.key.rho); ∃ no a o, let u : Phase G := { v τ with no := no }
      u.Ready (drop z) A a ∧ TrueCommitments u (drop z) A o ∧ ∀ p ∈ picksAt g (v τ) τ, ∀ wt ∈ (v τ).digits A τ, hiddenVerdict u p o = 1 →
        ∃ b' : FastPhase G, b'.phase = u ∧ Ran b' (drop z) o ∧
          u.Signs (drop z) A a o p (assemble (b.key.pk A) wt p ((v τ).z (picksAt g (v τ)) p)) (0 < s) := by
  obtain ⟨ts, msg, l, p₀, i, κ, I, rfl, pa, po, op, ⟨th, dp⟩, rest⟩ := h
  intro A
  obtain ⟨no, a, hn, long, ready⟩ := ready_of hG hz un pa th rep
  obtain ⟨S, K, ht⟩ := pa.task
  obtain ⟨K', hK', -⟩ := Task.after_batch ht
  have okA := pa.ok.1.after hG
  obtain ⟨j₀, hj₀⟩ := honest_nonempty hG okA
  obtain ⟨ds, W, B, -⟩ := inv hG (briefed_carried hG) hz un
  obtain ⟨C, hC, ct, tl, ln, un'⟩ := crowd_of hG W (th j₀ hj₀) pa.rid hn
  set r := record b no ts msg l τ with hr
  have dt : r.d.task = b.task.afterCommit := Transcript.after_t _
  change Disjoint r.d.task.parties G.corrupt at hon
  obtain ⟨full, pt, sent⟩ := rest (dt ▸ hon.mono_left (Task.keepers_old _))
  have rd := ready_short (l := l) long ts msg τ (ready ts msg [] τ)
  have good {j} (hj : j ∈ r.d.task.parties) : j ∈ r.d.task.parties \ G.corrupt := mem_sdiff.2 ⟨hj, disjoint_left.1 hon hj⟩
  have mem {j} (hj : j ∈ r.d.task.signers) : j ∈ (b.task.afterCommit.among b.task.afterCommit.signers).parties \ G.corrupt :=
    mem_sdiff.2 ⟨dt ▸ Task.mem_among hj (Task.keepers_old _ hj), disjoint_left.1 hon (Task.keepers_old _ hj)⟩
  have und := un' ({ request := (ts, msg), fast := true } :: (b.opening.dropLast.map (·.view.broadcast)).reverse)
  have under : C.Under r.d := und.1
  have at3 : C.at r.d = 3 := und.2.trans (by simp [pa.load])
  have rp : C.rep r.d 3 = { request := (ts, msg), fast := true } := Option.some.inj ((head_eq (v := r.phase) under at3).symm.trans rfl)
  have st : Starts C b.key r.d := ⟨under, at3, by rw [rp], _, K', dt.trans hK'⟩
  have gl := glob hG (planned G hG) hz
  have pc : Live.PadsCancel z.1 := fun y hy _ => by simp [gl.zero y hy]
  have pad : ∑ j ∈ r.d.task.parties, C.E j .pad = 0 := Live.crowd_pads hG W pc rd hC hon
  have k0 : r.d.task.slots = 0 := dt ▸ Task.after_k _
  have e1 : C.ts r.d = ts := by rw [Crowd.ts, rp]
  have e2 : C.msg r.d = msg := by rw [Crowd.msg, rp]
  let dep (j) : Vals := b.opening.getLast?.elim 0 fun y => (y.messages j).sum
  have hub : b.held = hubOf b.task.afterCommit dep := rfl
  have helpers (j) (hj : j ∈ r.d.task.parties \ r.d.task.signers) :
      ∃ a ∈ z.2.1.runs, a.party = j ∧ a.own.1 = no ∧ (∃ p, a.result = some (some p)) ∧ a.own.2 .part = dep j := by
    obtain ⟨sn, hs⟩ : ∃ sn, b.opening.getLast? = some sn := ⟨_, List.getLast?_eq_getLast_of_ne_nil (List.ne_nil_of_length_eq_add_one pa.load)⟩
    obtain ⟨no', hn', c, a, ha, h1, h2, h3, h4, -⟩ := dp j (mem_sdiff.2 ⟨dt ▸ hj, disjoint_left.1 hon (mem_sdiff.1 hj).1⟩) sn hs
    exact ⟨a, List.mem_of_getElem? ha, h1, h2.trans (numbered_eq W.sane hn' hn), h3, by simp only [dep, hs, h4, Option.elim]⟩
  refine ⟨no, a, ?_⟩
  change ∃ o, r.phase.Ready _ _ _ ∧ TrueCommitments r.phase _ _ o ∧ ∀ p ∈ picksAt g r.phase τ, ∀ wt ∈ r.phase.digits A τ, hiddenVerdict r.phase p o = 1 →
    ∃ b' : FastPhase G, b'.phase = r.phase ∧ Ran b' _ o ∧ r.phase.Signs _ A a o p (assemble (b.key.pk A) wt p (r.phase.z (picksAt g r.phase) p)) (0 < s)
  have lv := live_short (l := l) (τ := τ) (no := no) (msg := msg) long po op
  have live {p wt} (hp : picksAt g r.phase τ = some p) (hw : r.phase.digits A τ = some wt) : τ ∈ r.phase.attempts.filter (picksAt g r.phase · ≠ none) :=
    List.mem_filter.2 ⟨by_contra fun e => (by rw [Phase.digits, List.idxOf?_eq_none_iff.2 e] at hw; cases hw), by simp [hp]⟩
  have ts' : r.phase.attempts = C.ts r.d := ts_eq (v := r.phase) under at3
  rw [hub] at pt
  obtain ⟨s₀, l', rfl, f₀, e₀, cases⟩ := path_short pt
  have first (j) (hj : j ∈ r.d.task.signers) : ∃ (c : ℕ) (x : OnlineRun G), z.2.1.runs[c]? = some x ∧ x.party = j ∧ x.own.1 = no ∧
      (x.transcript.task = r.d.task ∧ r.d.past <:+ x.transcript.past) ∧ ∃ y P, x.log.reverse[0]? = some y ∧ y.2.sum = s₀.1 j ∧ Left z.2.1 j x.own.2 r.d y P := by
    obtain ⟨c, no', _, hn', ⟨-, x, hx, rfl, -⟩, sa, na, da, kp, -⟩ := sent j (mem hj)
    obtain ⟨y, h1, h2, h3⟩ := kp 0 s₀ rfl
    exact ⟨c, x, hx, sa, na.trans (numbered_eq W.sane hn' hn), ⟨by rw [da]; rfl, by rw [da]; exact List.suffix_append ..⟩, y, _, h1, h2, h3⟩
  have pre {d' : Transcript G} (h : d'.task = r.d.task ∧ r.d.past <:+ d'.past) : r.d.Pre d' := by
    obtain ⟨t', l⟩ := d'
    obtain ⟨rfl, u, rfl⟩ := h
    induction u with
    | nil => exact .refl _
    | cons x u ih => exact ih.trans (Transcript.pre_cons ⟨r.d.task, u ++ r.d.past⟩ x)
  have cw (E : Party G → OutputShares) (tt : ∀ τ', secretOf r.d.task.parties r.d.task.f E (.nonce τ') = C.tot (.nonce τ')) (τ') (mem : τ' ∈ r.phase.attempts) (k : Fin (6 * 256)) :
      (r.phase.cw 0 (1536 * r.phase.attempts.idxOf τ' + k)).2 = imageOf A (fun n => (secretOf r.phase.d.task.parties r.phase.d.task.f E (.nonce τ') n).2) k := by
    have := first_cw (m := s₀.1) hG W B hC st k0 hon pad dep (p₀.on ts) (fun j hj =>
      let ⟨c, x, h1, h2, h3, h4, h5⟩ := first j hj; ⟨c, x, h1, h2, h3, pre h4, h5⟩) τ' (ts' ▸ mem) k k.2
    rw [ts']
    show (s₀.2.1.sum _).2 = imageOf A (fun n => (secretOf r.d.task.parties r.d.task.f E (.nonce τ') n).2) k
    rw [e₀, f₀, po.2.1, ← dt, tt]
    rw [e1] at this ⊢
    rw [this, imaged, nth_fin]
  rcases cases with ⟨rfl, rfl, e⟩ | ⟨s₁, s₂, s₃, rfl, rfl, f₁, f₂, f₃, e₁, e₂⟩
  · have := some_round (G := G); have := some_run j₀
    choose! c x hx sa na da y using first
    choose! u hu su nu ru pu using helpers
    let E (j) := if j ∈ r.d.task.signers then (x j).own.2 else (u j).own.2
    refine ⟨E, rd, ⟨fun j hj => ⟨x j, List.mem_of_getElem? (hx j hj), sa j hj, Prod.ext (na j hj) (if_pos hj).symm, da j hj⟩,
      fun j hj => ⟨u j, hu j hj, su j hj, Prod.ext (nu j hj) (if_neg (mem_sdiff.1 hj).2).symm, ru j hj⟩, cw E fun τ' => ?_⟩, fun p hp wt hw _ => ?_⟩
    · rw [Crowd.tot, ct, ← dt]
      refine total_congr fun j hj => ?_
      simp only [E]; split_ifs with k
      · rw [own_eq (x := .nonce τ') (fine_of W.tidy (List.mem_of_getElem? (hx j k)) ((na j k).symm ▸ hC)) nofun nofun, sa j k]
      · have k' := mem_sdiff.2 ⟨(mem_sdiff.1 hj).1, k⟩
        rw [own_eq (x := .nonce τ') (fine_of W.tidy (hu j k') ((nu j k').symm ▸ hC)) nofun nofun, su j k']
    · have := live hp hw
      rw [lv] at this
      exact absurd (e ▸ this) List.not_mem_nil
  have on' : p₀.on ts = (C.pool g b.key).on ts := funext fun τ' => by
    have word : C.base.reply 4 = r.d.reply 4 := under.pre.reply ((W.tidy.crowds.2 no C hC).2.2.2.1 (by rw [ct, hK']; rfl))
    simp only [ReadyBatch.on]
    split_ifs with hτ
    · rw [(po.2.2 τ').resolve_left (op τ' hτ), ← word_at long { request := (ts, msg), fast := true }]
      simp only [images, Crowd.pool, word, tl, pa.told, ct, po.2.1]
      rfl
    · rfl
  have til : tildes p₀ ts = tildes (C.pool g b.key) ts := by funext w τ; simp only [tildes, on']
  let d₄ : Transcript G := ⟨r.d.task, s₀.2.1 :: r.d.past⟩
  have ec : chOn g b.task.afterCommit p₀ ts msg s₀.2.1.sum = C.c' g d₄ b.key := by
    have r4 : C.rep d₄ 4 = s₀.2.1 := by have := st.under.rep_cons s₀.2.1; rwa [st.three] at this
    have e := Crowd.rep_pre (C := C) (r.d.pre_cons s₀.2.1) st.three.ge (by decide)
    funext τ
    rw [Crowd.c', Crowd.pick', ← Crowd.mu_congr g _ e, ← Crowd.ts_congr e, r4, Crowd.mu, e1, e2, ct, ← til, chOn, po.1, po.2.1]
  have el : liveOn g b.task.afterCommit p₀ ts msg s₀.2.1.sum = C.live' g d₄ b.key := by
    rw [Crowd.live', ← ec, ← Crowd.ts_pre (r.d.pre_cons _) st.three.ge, e1]; rfl
  rw [ec, el] at f₁ f₂ f₃
  have sums : r.r₁.sum = ∑ j ∈ r.d.task.signers, r.m₁ j + r.h₁ ∧ r.r₂.sum = ∑ j ∈ r.d.task.signers, r.m₂ j + r.h₂ ∧
      r.r₃.sum = ∑ j ∈ r.d.task.signers, r.m₃ j + r.h₃ := dt ▸ ⟨e₀, e₁, e₂⟩
  obtain ⟨E, hE, hH⟩ := sent_true (b := r) (dep := dep) (i := i) hG W B hC st k0 hon pad sums
    (by
      rw [po.2.1] at f₀
      rw [hub_gv p₀.maskedKey (C.pool g b.key).maskedKey] at f₁
      rw [← dt, ← e1] at f₀ f₁
      rw [← dt] at f₂ f₃
      exact congrArg₂ List.cons f₀ (congrArg₂ List.cons f₁ (congrArg₂ List.cons f₂ (congrArg₂ List.cons f₃ rfl))))
    helpers fun j hj => by
      obtain ⟨c, no', _, hn', ⟨-, a, ha, rfl, wt⟩, sa, na, da, kp, len⟩ := sent j (mem hj)
      obtain ⟨y₄, y₃, y₂, y₁, lg⟩ : ∃ y₄ y₃ y₂ y₁, a.log = [y₄, y₃, y₂, y₁] := by
        have := len rfl
        rcases e : a.log with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩ <;> rw [e] at this <;> first | exact ⟨_, _, _, _, rfl⟩ | simp at this
      obtain ⟨_, a1, a2, a3⟩ := kp 0 s₀ rfl
      obtain ⟨_, b1, b2, b3⟩ := kp 1 s₁ rfl
      obtain ⟨_, c1, c2, c3⟩ := kp 2 s₂ rfl
      obtain ⟨_, d1, d2, d3⟩ := kp 3 s₃ rfl
      rw [lg] at a1 b1 c1 d1 d3
      cases a1; cases b1; cases c1; cases d1
      exact ⟨c, a, ha, wt rfl, sa, na.trans (numbered_eq W.sane hn' hn), da, _, _, _, _, _, _, _, lg, a2, b2, c2, d2,
        a3, b3, c3, da ▸ d3.imp_right fun ⟨l, h1, h2, h3⟩ => ⟨l, h1, h2, fun all => h3 ⟨by decide, fun _ e => by cases e; exact all⟩⟩⟩
  have ran : Live.Ran r (z.1, z.2.1) A a E := ⟨rd, hon, hE, hH, sums⟩
  obtain ⟨D, T, pk, -, sg⟩ := Live.ran_facts hG W B pc gl.single whole ran
  obtain rfl : Up.crowdOf z.1 no D = C := Option.some.inj ((by rw [Up.crowds_get, show ds[no]? = some D from T.due]; rfl : _ = some _).symm.trans hC)
  have tot {x} (h1 : x ≠ .wideMask) (h2 : x ≠ .part) : secretOf r.d.task.parties r.d.task.f E x = (Up.crowdOf z.1 no D).tot x := T.tot h1 h2
  refine ⟨E, rd, ⟨fun j hj => ?_, hH, cw E fun τ' => tot nofun nofun⟩, fun p hp wt hw acc => ?_⟩
  · obtain ⟨c, x, k, hx, -, sa, own, da, -⟩ := hE j hj
    exact ⟨x, List.mem_of_getElem? hx, sa, own, by rw [da]; rfl,
      by rw [da]; exact (List.suffix_cons ..).trans ((List.suffix_cons ..).trans (List.suffix_cons ..))⟩
  change picksAt g r.phase = (Up.crowdOf z.1 no D).pick g r.d b.key at pk
  have mem' : τ ∈ (Up.crowdOf z.1 no D).live g r.d b.key := by
    have := live hp hw
    rw [ts', pk] at this
    exact List.mem_filter.2 ⟨(List.mem_filter.1 this).1, by simpa [Crowd.c] using (List.mem_filter.1 this).2⟩
  obtain ⟨tk, sg⟩ := sg (List.mem_filter.2 ⟨mem', decide_eq_true (by
    show ((Up.crowdOf z.1 no D).acc g r.d b.key (((Up.crowdOf z.1 no D).live g r.d b.key).idxOf τ)).1 = 1
    rw [acc_at mem' (c := p.c) (by rw [Crowd.c, ← pk, hp]; rfl), ← acc, hiddenVerdict, show r.phase.d.task = r.d.task from rfl,
      test_congr @tot, tot (x := .key) nofun nofun, tot (x := .keyMask) nofun nofun, tot (x := .noise _) nofun nofun, Crowd.diff, ct, ← dt]
    rfl)⟩)
  exact ⟨r, rfl, ⟨hE, sums⟩, sg p wt _ hp hw fun ok => valid_pos hs lt tk hp hw ok⟩
theorem calmPhasesTrue : CalmPhasesTrue := fun G B n N hG => by
  refine (chance_le' hG _ _ true fun g r hr kept whole => ?_).trans_eq (by simp only [if_true, Tight.blameError]; ring)
  by_cases rep : ∃ j, (j, r.1.1.1) ∈ r.2.2.1.reports
  swap
  · exact fixed_never g _ (Find.always_bind _ _ (Find.always_true _) fun _ _ => decide_eq_false fun h => rep h.2)
  rw [fixed_bind, fixed_mapM (y := fun _ => false) _ fun v hv => Up.fixed_each_pure g fun τ => ?_, PMF.pure_bind, fixed_pure, PMF.pure_apply, if_neg (by simp)]
  obtain ⟨b, m, hb, k, hs⟩ := beside_short hG B n N r hr v hv
  obtain ⟨v, s⟩ := v
  dsimp only at k hs ⊢
  obtain ⟨l, pk, e⟩ := picks_eq (g := g) (v τ) fun A l => let pick (τ : ℕ) := if h : τ < 32 then l ⟨τ, h⟩ else none
    pure (decide (Disjoint (v τ).d.task.parties G.corrupt ∧ ¬ ∃ no a o, let u : Phase G := { v τ with no := no }
      u.Ready (drop r.2) A a ∧ TrueCommitments u (drop r.2) A o ∧ ∀ p ∈ pick (v τ).τ, ∀ wt ∈ (v τ).digits A (v τ).τ, hiddenVerdict u p o = 1 →
        ∃ b : FastPhase G, b.phase = u ∧ Ran b (drop r.2) o ∧ u.Signs (drop r.2) A a o p (assemble ((v τ).key.pk A) wt p ((v τ).z pick p)) (0 < s)))
  refine e.trans (congrArg PMF.pure (decide_eq_false fun h => h.2 ?_))
  obtain ⟨vt, vk⟩ : (v τ).τ = τ ∧ (v τ).key = b.key := by obtain ⟨_, _, _, _, _, _, _, rfl, -⟩ := k; exact ⟨rfl, rfl⟩
  dsimp only
  rw [pk, congrFun pk (v τ).τ]
  have := calm_of hG (reached_ends _ _ .refl r hr) kept (whole rfl) k hs (hb ▸ rep) τ.2 h.1
  rw [← vk] at this
  simpa only [vt] using this
end MoulinHelped.Fallback.Calm
