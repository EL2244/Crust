import MoulinHelped.Proof.Blame.LateFrame
import MoulinHelped.Proof.Correct.Fast
/-! # A short session among honest parties, on true sums

The lemmas speak of runs and logs, and of no coordinator. Where each signer is honest, the replies are the true sums and no vector is named
beside the pads, the first reply is the true w, each verdict is 0, and so each signer sends its fourth message under its pad. -/
open MoulinMajority Common.Hop MoulinHelped.Fast.Witness
noncomputable section
namespace MoulinHelped.Short
open Classical Finset Shared.Games Moulin.Proof Common Correct
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {g : Oracles} {s s' : State G} {j : Party G} {o : OutputShares} {d : Transcript G} {x : Vals}
  {y : Outgoing G OutputShares × Message G}

/-- Pads stay, and the messages formed under pads grow. -/
def Sides (s s' : State G) : Prop := (∀ d v, s.fast.pads.lookup d = some v → s'.fast.pads.lookup d = some v) ∧ s.fast.marks <:+ s'.fast.marks
theorem Sides.of_eq (e : s'.fast = s.fast) : Sides s s' := ⟨fun _ _ h => e ▸ h, e ▸ List.suffix_refl _⟩
theorem Sides.trans {s'' : State G} (h : Sides s s') (h' : Sides s' s'') : Sides s s'' := ⟨fun d v e => h'.1 d v (h.1 d v e), h.2.trans h'.2⟩
def before (d : Transcript G) : Transcript G := ⟨d.task, d.past.tail⟩
/-- Party j formed the message of y on d from the points o, under its pad and the named vector x. -/
def Masked (s : State G) (j : Party G) (o : OutputShares) (d : Transcript G) (x : Vals) (y : Outgoing G OutputShares × Message G) : Prop :=
  ∃ v ∈ s.fast.pads.lookup d, y.2.sum = y.1.shown ((y.1.body (additiveShares d.task j o)).sum + v j + x) ∧
    ((j, d), (y.1.body (additiveShares d.task j o)).sum + v j + x) ∈ s.fast.marks
/-- The test of y failed on the message that j had formed in the round before. -/
def Withheld (s : State G) (j : Party G) (d : Transcript G) (y : Outgoing G OutputShares × Message G) (marked : Prop) : Prop :=
  ∃ l, l <:+ s.fast.marks ∧ ¬ y.1.holds ((l.lookup (j, before d)).getD 0) ∧ (marked → ∃ u, ((j, before d), u) ∈ l)
theorem Masked.mono (h : Masked s j o d x y) (e : Sides s s') : Masked s' j o d x y := let ⟨v, hv, h1, h2⟩ := h; ⟨v, e.1 d v hv, h1, e.2.subset h2⟩
theorem Withheld.mono {P} (h : Withheld s j d y P) (e : Sides s s') : Withheld s' j d y P := let ⟨l, h1, h2⟩ := h; ⟨l, h1.trans e.2, h2⟩
theorem Masked.padded (h : Masked s j o d 0 y) : Padded s j o d y y.2.sum := let ⟨v, hv, h1, _⟩ := h; ⟨v, hv, rfl, by rw [h1, add_zero]⟩
theorem round_spec (a : OnlineRun G) (f : Outgoing G OutputShares) (x : Vals) (s : State G) : ∀ r ∈ (fixed g (State.padded a f x s)).support,
    Sides s r.2 ∧ (Masked r.2 a.party a.own.2 a.transcript x (f, { sum := r.1 }) ∨
      Withheld r.2 a.party a.transcript (f, { sum := r.1 }) (∃ u, ((a.party, before a.transcript), u) ∈ s.fast.marks)) := by
  intro r hr
  unfold State.padded at hr
  dsimp only at hr
  split_ifs at hr with h
  · rw [fixed_bind, PMF.mem_support_bind_iff] at hr
    obtain ⟨v, hv, hr⟩ := hr
    cases (PMF.mem_support_pure_iff ..).1 hr
    refine ⟨⟨fun d' v' e => ?_, List.suffix_cons _ _⟩, .inl ⟨v, by simp [State.formed, List.lookup], rfl, List.mem_cons_self⟩⟩
    show List.lookup d' ((a.transcript, v) :: s.fast.pads) = _
    by_cases e' : d' = a.transcript
    · subst e'; rw [e] at hv; cases (PMF.mem_support_pure_iff ..).1 hv; simp [List.lookup]
    · simp only [List.lookup, beq_eq_false_iff_ne.2 e', e]
  · cases (PMF.mem_support_pure_iff ..).1 hr
    exact ⟨.of_eq rfl, .inr ⟨_, List.suffix_refl _, h, id⟩⟩
theorem brief_step {c : ℕ} {a : OnlineRun G} (x : Vals) (p : PostCommit G Unit) (ha : s.runs[c]? = some a) :
    ∀ u ∈ (fixed g (State.fastSettle realHooks c x p s)).support, Sides s u.2 ∧ ((u.1 = .quiet ∧ u.2.runs[c]? = some a) ∨
      ∃ f v, u.1 = .sent { sum := v } ∧ u.2.runs[c]? = some { a with log := (f, { sum := v }) :: a.log } ∧ (u.2.fast.waits.lookup c).isSome ∧
        (Masked u.2 a.party a.own.2 a.transcript x (f, { sum := v }) ∨
          Withheld u.2 a.party a.transcript (f, { sum := v }) (∃ u, ((a.party, before a.transcript), u) ∈ s.fast.marks))) := by
  induction p generalizing s with
  | ask z k ih =>
    intro u hu
    rw [State.fastSettle, ha, Option.elim] at hu
    simp only [realHooks, id, fixed_bind, fixed_eval g (noDraw_serve' a z), eval_serve, PMF.pure_bind] at hu
    have e : (s.served a z (z.at g)).fast = s.fast := by cases z <;> rfl
    have := ih (z.at g) (by rw [(served_spec a z _).1]; exact ha) u hu
    rw [e] at this
    exact ⟨(Sides.of_eq e).trans this.1, this.2⟩
  | send f k =>
    intro u hu
    rw [State.fastSettle, ha, Option.elim, fixed_map, PMF.mem_support_map_iff] at hu
    obtain ⟨r, hr, rfl⟩ := hu
    obtain ⟨h1, h2⟩ := round_spec a f x s r hr
    have lt : c < r.2.runs.length := by rw [(padded_keeps a f x s r hr).1]; exact (List.getElem?_eq_some_iff.1 ha).1
    exact ⟨h1, .inr ⟨f, r.1, rfl, List.getElem?_set_self lt, by simp [List.lookup], h2⟩⟩
  | done b =>
    intro u hu
    rw [show State.fastSettle realHooks c x (.done b) s = pure (.quiet, s) by rw [State.fastSettle] <;> nofun, fixed_pure,
      PMF.mem_support_pure_iff] at hu
    subst hu; exact ⟨.of_eq rfl, .inl ⟨rfl, ha⟩⟩
  | fail =>
    intro u hu
    rw [show State.fastSettle realHooks c x .fail s = pure (.quiet, s) by rw [State.fastSettle] <;> nofun, fixed_pure,
      PMF.mem_support_pure_iff] at hu
    subst hu; exact ⟨.of_eq rfl, .inl ⟨rfl, ha⟩⟩
theorem sides_answer (x : OnlineMove G) (s : State G) : ∀ u ∈ (fixed g (State.answer realHooks x s)).support, Sides s u.2 := by
  intro u hu
  have same {β : Type} {y : β} {u : β × State G} (h : u ∈ (fixed g (pure (y, s) : X _)).support) : Sides s u.2 := by
    rw [fixed_pure, PMF.mem_support_pure_iff] at h; subst h; exact .of_eq rfl
  cases x with
  | ora z => rw [State.answer, fixed_map, PMF.mem_support_map_iff] at hu; obtain ⟨y, -, rfl⟩ := hu; exact .of_eq rfl
  | look => exact same hu
  | next c r p =>
    rw [fixed_eval g (noDraw_answer _ _), PMF.mem_support_pure_iff] at hu
    subst hu
    rw [answer_next]
    split
    · exact .of_eq rfl
    · split
      exacts [.of_eq rfl, .of_eq rfl, .of_eq (settle_side ..)]
  | sign c ts msg =>
    rw [fixed_eval g (noDraw_answer _ _), PMF.mem_support_pure_iff] at hu
    subst hu
    rw [answer_wave]
    split
    · exact .of_eq rfl
    · split
      · split_ifs
        exacts [.of_eq (settle_side ..), .of_eq rfl]
      · exact .of_eq rfl
  | fastSign c ts msg x =>
    rw [answer_brief] at hu
    split at hu
    · exact same hu
    · split at hu
      · split_ifs at hu
        exacts [(brief_step _ _ (briefed_get ..) u hu).1, same hu]
      · exact same hu
  | fastNext c r x =>
    rw [answer_onward] at hu
    split at hu
    · rename_i ha _; exact (brief_step _ _ (onward_get ha r) u hu).1
    · exact same hu
  | peek c r =>
    simp only [State.answer] at hu
    split at hu
    · rw [fixed_map, PMF.mem_support_map_iff] at hu; obtain ⟨_, -, rfl⟩ := hu; exact .of_eq rfl
    · exact same hu

variable {cs : List (Crowd G)} {C : Crowd G} {key : KeyInfo} {c : ℕ} {a : OnlineRun G}
/-- The session that starts on d, on the batch C. -/
structure Starts (C : Crowd G) (key : KeyInfo) (d : Transcript G) : Prop where
  (under : C.Under d) (three : C.at d = 3) (short : (C.rep d 3).fast = true) (batch : ∃ S K, d.task = .batch S key K)
theorem line_at (B : Briefed g s cs) (h : Starts C key d) (ha : s.runs[c]? = some a) (hC : cs[a.own.1]? = some C) (pre : d.Pre a.transcript) :
    Line g C key a ∧ a.transcript.upto (C.len + 3) = d := by
  obtain ⟨S, K, ht⟩ := h.batch
  have len := h.under.length
  have ct := h.under.t
  refine ⟨(B.runs c a ha C hC ⟨⟨by rw [← ct, ht], ?_⟩, by rw [← Crowd.rep_pre pre h.three.ge (by decide)]; exact h.short⟩ S key K (ct ▸ ht)).1, ?_⟩
  · have := pre.1; have := h.three; unfold Crowd.at at *; omega
  · rw [← h.three, ← len]; exact pre.2.symm
theorem first_sent (B : Briefed g s cs) (h : Starts C key d) (ha : s.runs[c]? = some a) (hC : cs[a.own.1]? = some C) (pre : d.Pre a.transcript)
    (hy : a.log.reverse[0]? = some y) : y.1 = sentW (C.pool g key).A (C.ts d) ((C.pool g key).on (C.ts d)) := by
  obtain ⟨ln, e⟩ := line_at B h ha hC pre
  rw [(ln 0 y hy).2, e, Crowd.briefSent, h.three]; rfl
theorem later_sent (B : Briefed g s cs) (h : Starts C key d) (ha : s.runs[c]? = some a) (hC : cs[a.own.1]? = some C) {r₁ r₂ r₃ y₁ y₂ y₃ y₄}
    (da : a.transcript = ⟨d.task, r₃ :: r₂ :: r₁ :: d.past⟩) (lg : a.log = [y₄, y₃, y₂, y₁]) : let d₄ : Transcript G := ⟨d.task, r₁ :: d.past⟩
    y₂.1 = sentGv d.task (C.pool g key).maskedKey (C.c' g d₄ key) (C.ts d) (C.live' g d₄ key) r₁.sum ∧
      y₃.1 = sentAcc d.task a.party (C.c' g d₄ key) (C.live' g d₄ key) r₂.sum ∧ y₄.1 = sentShut d.task a.party (C.c' g d₄ key) (C.live' g d₄ key) r₂.sum r₃.sum := by
  intro d₄
  let d₅ : Transcript G := ⟨d.task, r₂ :: r₁ :: d.past⟩
  have p₅ : d₅.Pre a.transcript := da ▸ d₅.pre_cons r₃
  have p₄ : d₄.Pre a.transcript := (d₄.pre_cons r₂).trans p₅
  obtain ⟨ln, -⟩ := line_at B h ha hC ((d.pre_cons r₁).trans p₄)
  have u3 := h.under; have a3 := h.three; have ct := u3.t
  have u4 : C.Under d₄ := u3.cons _
  have u5 : C.Under d₅ := u4.cons _
  have a4 : C.at d₄ = 4 := by rw [u3.at_cons, a3]
  have a5 : C.at d₅ = 5 := (u4.at_cons _).trans (by rw [a4])
  have a6 : C.at a.transcript = 6 := by rw [da]; exact (u5.at_cons r₃).trans (by rw [a5])
  have e4 : a.transcript.upto (C.len + 4) = d₄ := by rw [← a4, ← u4.length]; exact p₄.2.symm
  have e5 : a.transcript.upto (C.len + 5) = d₅ := by rw [← a5, ← u5.length]; exact p₅.2.symm
  have e6 : a.transcript.upto (C.len + 6) = a.transcript := by rw [← a6]; exact Crowd.upto_at (u5.of_pre p₅)
  have t4 : C.ts d₄ = C.ts d := (Crowd.ts_pre (d.pre_cons _) a3.ge).symm
  have r4 : C.rep d₄ 4 = r₁ := by have := u3.rep_cons r₁; rwa [a3] at this
  have r5 : C.rep d₅ 5 = r₂ := by have := u4.rep_cons r₂; rwa [a4] at this
  have r6 : C.rep a.transcript 6 = r₃ := by have := u5.rep_cons r₃; rw [a5] at this; rw [da]; exact this
  have r5' : C.rep a.transcript 5 = r₂ := (Crowd.rep_pre p₅ a5.ge (by decide)).symm.trans r5
  have c5 := Crowd.c'_pre (g := g) (key := key) (d₄.pre_cons r₂) a4.ge
  have c6 := Crowd.c'_pre (g := g) (key := key) p₄ a4.ge
  refine ⟨?_, ?_, ?_⟩
  · rw [(ln 1 y₂ (by rw [lg]; rfl)).2, e4, Crowd.briefSent, a4, ← ct, t4, r4]; rfl
  · rw [(ln 2 y₃ (by rw [lg]; rfl)).2, e5, Crowd.briefSent, a5, ← ct, r5, ← c5.1, ← c5.2]; rfl
  · rw [(ln 3 y₄ (by rw [lg]; rfl)).2, e6, Crowd.briefSent, a6, ← ct, r5', r6, ← c6.1, ← c6.2]; rfl

variable {E : Party G → OutputShares} {m : Party G → Vals} {t : Task G}
/-- Where all of a message leaves, the pads cancel in the sum. -/
theorem full_sum (B : Briefed g s cs) (hon : Disjoint d.task.signers G.corrupt) {l n x st}
    (h : ∀ j ∈ d.task.signers, ∃ y, y.1 = briefSent l n x st (fun _ => False) (fun _ => True) ∧ Padded s j (E j) d y (m j)) : ∑ j ∈ d.task.signers, m j =
    ∑ j ∈ d.task.signers, ((briefSent (G := G) l n x st (fun _ => False) fun _ => True).body (additiveShares d.task j (E j))).sum := by
  funext i
  have at' (t : Twin) (hL) := sum_padded B hon h (place i t) hL
  have out (j) (hj : j ∈ d.task.signers) : (¬ i < n.1 * l.length → (m j i).1 = 0) ∧ (¬ i < n.2 * l.length → (m j i).2 = 0) := by
    obtain ⟨y, e, v, -, -, hm⟩ := h j hj
    rw [hm, e]; exact ⟨fun h => if_neg h, fun h => if_neg h⟩
  refine Prod.ext ?_ ?_
  · by_cases lt : i < n.1 * l.length
    · have := congrArg Prod.fst (at' (1, 0) fun j v => by simp [place, briefSent, cut, lt, Prod.ext_iff])
      simpa only [place, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.fst_mul, one_mul] using this
    · simp only [Finset.sum_apply, Prod.fst_sum]
      exact sum_congr rfl fun j hj => ((out j hj).1 lt).trans (if_neg lt).symm
  · by_cases lt : i < n.2 * l.length
    · have := congrArg Prod.snd (at' (0, 1) fun j v => by simp [place, briefSent, cut, lt, Prod.ext_iff])
      simpa only [place, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.snd_mul, one_mul] using this
    · simp only [Finset.sum_apply, Prod.snd_sum]
      exact sum_congr rfl fun j hj => ((out j hj).2 lt).trans (if_neg lt).symm
/-- Two sets of shares agree in what the values mod q of rounds 1 to 3 read. -/
def SameQ (K K' : OutputShares) : Prop := K .macKeys = K' .macKeys ∧ (∀ τ, K (.nonce τ) = K' (.nonce τ)) ∧ ∀ k, (K .part k).2 = (K' .part k).2
theorem SameQ.w {K K'} (h : SameQ K K') (A ts im) : ((sentW (G := G) A ts im).body K).sum = ((sentW (G := G) A ts im).body K').sum := by
  simp only [sentW, briefSent, fieldW, imaged, h.2.1]
theorem SameQ.gv {K K'} (h : SameQ K K') (dk c ts l w k) : (((sentGv t dk c ts l w).body K).sum k).2 = (((sentGv t dk c ts l w).body K').sum k).2 := by
  simp only [sentGv, briefSent, cut, fieldGv, Pi.add_apply, Prod.snd_add, ofP, ofQ, Prod.snd_sub, depositOf, skip, macOf, h.1, h.2.2]
theorem SameQ.acc {K K'} (h : SameQ K K') {x x' : Vals} (e : ∀ k, (x k).2 = (x' k).2) (i i' c l k) :
    (((sentAcc t i c l x).body K).sum k).2 = (((sentAcc t i' c l x').body K').sum k).2 := by
  simp only [sentAcc, briefSent, cut, fieldAcc, Pi.add_apply, Prod.snd_add, ofQ, depositOf, skip, macTimes, macOf, MacField.byCoef, MacField.narrow,
    MacField.element, MacField.wide, Prod.snd_mul, h.1, h.2.2, e]
/-- On points that lie on polynomials, whatever the key's points are: w is true and the verdicts add to 0. -/
theorem values_true (hG : G.Ok) (ok : t.Ok) (hb : ∃ S key K, t = .batch S key K ∧ K.slots = 0) (p : ReadyBatch) (cc : ℕ → OutputShares) (ts ch h)
    (tr : ∀ τ ∈ ts, τ < t.attempts) (on : ∀ j ∈ t.holders, ∀ x, x ≠ .pad → x ≠ .wideMask → x ≠ .key → x ≠ .part → E j x = curve t.f (cc · x) (G.point j))
    (pad : ∑ j ∈ t.holders, E j .pad = 0) : let l := ts.filter (ch · ≠ none)
    let w := replied t p E h fun _ K => ((sentW (G := G) p.A ts (p.on ts)).body K).sum
    let x := replied t p E h fun _ K => ((sentGv t p.maskedKey ch ts l w).body K).sum
    (∀ τ ∈ ts, ∀ n < 1536, (w (1536 * ts.idxOf τ + n)).2 = imaged p.A τ (cc 0) n) ∧
      ∀ k < 8 * #t.signers * l.length, (replied t p E h (fun i K => ((sentAcc t i ch l x).body K).sum) k).2 = 0 := by
  intro l w x
  let E' (j) := Function.update (E j) .key 0
  obtain ⟨h1, -, h3, -⟩ := complete G t p (fun n => Function.update (cc n) .key 0) E' ts ch h hG ok hb tr (fun j hj x hx => by
    by_cases e : x = .key
    · subst e; funext k; simp [E', curve, Finset.sum_apply]
    · have n : x ≠ .pad ∧ x ≠ .wideMask ∧ x ≠ .part := by rcases hx with rfl | rfl | ⟨τ, rfl | rfl | rfl⟩ <;> exact ⟨nofun, nofun, nofun⟩
      simp only [E']
      rw [Function.update_of_ne e, on j hj x n.1 n.2.1 e n.2.2]
      simp [curve, Finset.sum_apply, Function.update_of_ne e]) (by simpa [E'] using pad)
  have dep (j k) : (depositShare t j p (E' j) k).2 = (depositShare t j p (E j) k).2 := by
    have mk : E' j .macKeys = E j .macKeys := by simp [E']
    have pd : E' j .pad = E j .pad := by simp [E']
    have nc (τ) : E' j (.nonce τ) = E j (.nonce τ) := by simp [E']
    simp only [depositShare, depositProducts, attemptProducts, cut, cat, ofP, macTimes, macOf, imaged, mk, pd, nc, Pi.add_apply, Prod.snd_add, Pi.smul_apply,
      smul_eq_mul, Prod.snd_mul]
  have q₁ (i) : SameQ (additiveShares t i (keeperKeep t p E' i)) (additiveShares t i (keeperKeep t p E i)) :=
    ⟨by simp [additiveShares, keeperKeep, E'], fun τ => by simp [additiveShares, keeperKeep, E'], fun k => by simpa [additiveShares, keeperKeep] using dep i k⟩
  have q₂ : SameQ (hubKeep t p E') (hubKeep t p E) :=
    ⟨by simp only [hubKeep, reduceCtorEq, if_false], fun _ => by simp only [hubKeep, reduceCtorEq, if_false], fun k => by simp only [hubKeep, if_true, Finset.sum_apply, Prod.snd_sum, dep]⟩
  have ew : (replied t p E' h fun _ K => ((sentW (G := G) p.A ts (p.on ts)).body K).sum) = w := by simp only [w, replied, (q₁ _).w, q₂.w]
  rw [ew] at h1 h3
  have ex (k) : (replied t p E' h (fun _ K => ((sentGv t p.maskedKey ch ts l w).body K).sum) k).2 = (x k).2 := by
    simp only [x, replied, Pi.add_apply, Prod.snd_add, Finset.sum_apply, Prod.snd_sum, (q₁ _).gv, q₂.gv]
  refine ⟨fun τ hτ n hn => (h1 τ hτ n hn).trans (by simp only [imaged, Function.update_of_ne (show Output.nonce τ ≠ .key from nofun)]),
    fun k hk => Eq.trans ?_ (h3 k hk)⟩
  simp only [replied, Pi.add_apply, Prod.snd_add, Finset.sum_apply, Prod.snd_sum]
  exact congrArg₂ (· + ·) (sum_congr rfl fun i _ => ((q₁ i).acc ex _ _ _ _ _).symm) (q₂.acc ex _ _ _ _ _).symm
/-- With the true third sum, the verdict of each honest signer is 0. -/
theorem verdict (B : Briefed g s cs) (hon : Disjoint d.task.signers G.corrupt) {ch live x} {h : Vals} {y : Party G → Outgoing G OutputShares × Message G}
    (hy : ∀ j ∈ d.task.signers, (y j).1 = sentAcc d.task j ch live x ∧ Masked s j (E j) d 0 (y j))
    (zero : ∀ k < 8 * #d.task.signers * live.length, ((∑ i ∈ d.task.signers, ((sentAcc d.task i ch live x).body (additiveShares d.task i (E i))).sum + h) k).2 = 0)
    (hj : j ∈ d.task.signers) {v} (hv : s.fast.pads.lookup d = some v) :
    (sentShut d.task j ch live x (∑ i ∈ d.task.signers, (y i).2.sum + h)).holds (((y j).1.body (additiveShares d.task j (E j))).sum + v j + 0) := by
  intro k own
  have z := B.pads _ (Up.lookup_mem hv)
  rw [sdiff_eq_self_of_disjoint hon] at z
  have each (i) (hi : i ∈ d.task.signers) : ((y i).2.sum k).2 = if i = j then 0 else
      ((((sentAcc d.task i ch live x).body (additiveShares d.task i (E i))).sum + v i) k).2 := by
    obtain ⟨e, v', hv', e', -⟩ := hy i hi
    cases hv.symm.trans hv'
    rw [e', e, add_zero]
    have : ownAt d.task i live k ↔ i = j := ⟨fun h => (List.idxOf_inj ((mem_sort _).2 hi)).1 (h.2.symm.trans own.2), fun h => h ▸ own⟩
    simp only [sentAcc, briefSent, cut, own.1, if_true, this]
  have total := zero k own.1
  simp only [Pi.add_apply, Prod.snd_add, Finset.sum_apply, Prod.snd_sum] at total
  have zk := congrArg (fun u : Vals => (u k).2) z
  simp only [Finset.sum_apply, Prod.snd_sum] at zk
  rw [Pi.add_apply, Prod.snd_add, add_right_comm]
  simp only [Finset.sum_apply, Prod.snd_sum, sum_congr rfl each, (hy j hj).1, add_zero]
  rw [← add_sum_erase _ _ hj, if_pos rfl, zero_add, sum_congr rfl fun i hi => if_neg (ne_of_mem_erase hi), add_comm (∑ _ ∈ _, _), add_sum_erase _
    (fun i => ((((sentAcc d.task i ch live x).body (additiveShares d.task i (E i))).sum + v i) k).2) hj]
  simp only [Pi.add_apply, Prod.snd_add, sum_add_distrib, zk]
  rw [← total]; exact congrArg (· + _) (add_zero _)

variable {w : World G} {ds : List (Due G)} {no : ℕ}
/-- The message of y left under the pad alone, or the test failed. -/
def Left (s : State G) (j : Party G) (o : OutputShares) (d : Transcript G) (y : Outgoing G OutputShares × Message G) (P : Prop) : Prop :=
  Masked s j o d 0 y ∨ Withheld s j d y P
theorem Left.formed {P} (h : Left s j o d y P) (all : ∀ v, y.1.holds v) : Masked s j o d 0 y := h.resolve_right fun ⟨_, _, n, _⟩ => n (all _)
theorem some_round : Nonempty (Outgoing G OutputShares × Message G) := ⟨({}, {})⟩
theorem some_run (j : Party G) : Nonempty (OnlineRun G) := ⟨⟨j, ⟨.keygen 0, []⟩, 0, [], none, none⟩⟩
theorem own_past (W : Well w g s ds) (hC : (w.crowds ds)[a.own.1]? = some C) (ha : a ∈ s.runs) (past : C.Past a) :
    ∀ x ≠ .wideMask, a.own.2 x = Function.update (C.E a.party) .part (C.term g a.party) x := fun x hx => by
  obtain ⟨u, hu⟩ := (fine_of W.tidy ha hC).own
  rw [hu, Pi.add_apply, Pi.single_eq_of_ne hx, add_zero, Crowd.owns, if_pos past]
theorem wave_at (h : Starts C key d) {d'} (pre : d.Pre d') : C.Wave d' := by
  obtain ⟨S, K, ht⟩ := h.batch
  refine ⟨by rw [← h.under.t, ht], ?_⟩
  have := pre.1; have := h.three; have := h.under.length; unfold Crowd.at at *; omega
/-- The coordinator's shares: the sum of the helpers' deposits. -/
def hubOf (t : Task G) (dep : Party G → Vals) : OutputShares := fun x => if x = .part then ∑ j ∈ t.parties \ t.signers, dep j else 0
def allOf (t : Task G) (E : Party G → OutputShares) (i : Party G) (F : Party G → Outgoing G OutputShares) : Vals :=
  ∑ j ∈ t.signers, ((F j).body (additiveShares t j (E j))).sum + ((F i).body (hubOf t (E · .part))).sum
/-- The sums of the rounds on the shares E of a batch of honest parties. -/
theorem sums_true (hG : G.Ok) (W : Well w g s ds) (hC : (w.crowds ds)[no]? = some C) (h : Starts C key d) (h0 : d.task.slots = 0)
    (hon : Disjoint d.task.parties G.corrupt) (pad : ∑ j ∈ d.task.parties, C.E j .pad = 0) (tries : C.Tries d)
    (own : ∀ j ∈ d.task.parties, ∀ x ≠ .wideMask, E j x = Function.update (C.E j) .part (C.term g j) x) (ch i) :
    let t := d.task; let p := C.pool g key; let ts := C.ts d; let l := ts.filter (ch · ≠ none)
    ∀ w x, w = allOf t E i (fun _ => sentW p.A ts (p.on ts)) → x = allOf t E i (fun _ => sentGv t p.maskedKey ch ts l w) →
    (∀ τ ∈ ts, ∀ n < 1536, (w (1536 * ts.idxOf τ + n)).2 = imaged p.A τ C.tot n) ∧ ∀ k < 8 * #t.signers * l.length, (allOf t E i (sentAcc t · ch l x) k).2 = 0 := by
  rintro _ _ _ _ _ _ rfl rfl
  obtain ⟨S, K, ht⟩ := h.batch
  have ct := h.under.t
  have ok : d.task.Ok := ct ▸ W.tidy.ok hC
  have hold := Task.holders_plain h0
  obtain ⟨cc, fit⟩ := W.fits C (List.mem_of_getElem? hC) (by rw [← ct, ht])
  have term' (j) (hj : j ∈ d.task.parties) : E j .part = depositShare d.task j (C.pool g key) (E j) := by
    rw [own j hj .part nofun, Function.update_self, Gap.term_alike _ _ _ fun x h1 h2 => (own j hj x h2).trans (Function.update_of_ne h1 ..)]
    unfold Crowd.term; rw [← ct, ht]
  have rep (F : Party G → OutputShares → Vals) : replied d.task (C.pool g key) E i F =
      ∑ j ∈ d.task.signers, F j (additiveShares d.task j (E j)) + F i (hubOf d.task (E · .part)) := by
    have e : hubKeep d.task (C.pool g key) E = hubOf d.task (E · .part) := funext fun x => by
      rw [hubKeep, hubOf, hold, sum_congr rfl fun j hj => term' j (mem_sdiff.1 hj).1]
    rw [replied, e]
    refine congrArg (· + _) (sum_congr rfl fun i hi => ?_)
    rw [keeperKeep, ← term' i (Task.keepers_old _ hi), Function.update_eq_self]
  have V := values_true (E := E) hG ok ⟨_, _, _, ht, by rw [ht] at h0; exact h0⟩ (C.pool g key) cc (C.ts d) ch i
    (fun τ hτ => ct ▸ (W.tidy.crowds.2 _ _ hC).2.2.2.2 τ (Option.isSome_iff_ne_none.2 ((tries (wave_at h (.refl _))).2.2 τ hτ)))
    (fun j hj x h1 h2 h3 h4 => by
      rw [hold] at hj
      rw [own j hj x h2, Function.update_of_ne h4, ct]; exact fit j (ct ▸ mem_sdiff.2 ⟨hj, disjoint_left.1 hon hj⟩) x h1 h2 h3)
    (by rw [hold, ← pad]; exact sum_congr rfl fun j hj => (own j hj .pad nofun).trans (Function.update_of_ne (show Output.pad ≠ .part from nofun) ..))
  simp only [rep] at V
  refine ⟨fun τ hτ n hn => (V.1 τ hτ n hn).trans ?_, V.2⟩
  rw [imaged, imaged, show cc 0 (.nonce τ) = C.tot (.nonce τ) from curve_total hG (ct ▸ ok) (by rw [← ct, ht]; rfl) (c := (cc · (.nonce τ))) (.name _)
    fun j hj => fit j hj _ nofun nofun nofun]
theorem hub_w (A ts im dep dep') : ((sentW (G := G) A ts im).body (hubOf t dep)).sum = ((sentW (G := G) A ts im).body (hubOf t dep')).sum := by
  simp only [sentW, briefSent, fieldW, imaged, hubOf, reduceCtorEq, if_false]
theorem hub_gv (dk dk' c ts l w dep) : ((sentGv t dk c ts l w).body (hubOf t dep)).sum = ((sentGv t dk' c ts l w).body (hubOf t dep)).sum := by
  simp only [sentGv, briefSent, fieldGv, testShare, hubOf, reduceCtorEq, if_false, Pi.zero_apply, Prod.fst_zero, show ∀ b k, slot (fun _ => (0 : Moulin.Fp)) b k = 0 from
    fun _ _ => by simp [slot, ntt], mul_zero]
/-- **The first reply is true.** The first messages and the coordinator's term give the commitments of the batch's true values. -/
theorem first_live (hG : G.Ok) (W : Well w g s ds) (B : Briefed g s (w.crowds ds)) (hC : (w.crowds ds)[no]? = some C) (h : Starts C key d)
    (h0 : d.task.slots = 0) (hon : Disjoint d.task.parties G.corrupt) (pad : ∑ j ∈ d.task.parties, C.E j .pad = 0) (dep)
    (runs : ∀ j ∈ d.task.signers, ∃ (c : ℕ) (a : OnlineRun G), s.runs[c]? = some a ∧ a.party = j ∧ a.own.1 = no ∧
      d.Pre a.transcript ∧ ∃ y P, a.log.reverse[0]? = some y ∧ y.2.sum = m j ∧ Left s j a.own.2 d y P) : let p := C.pool g key
    tildes p (C.ts d) (∑ j ∈ d.task.signers, m j + ((sentW (G := G) p.A (C.ts d) (p.on (C.ts d))).body (hubOf d.task dep)).sum) = tildes p (C.ts d) (C.w g d key) := by
  intro p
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
  funext τ
  by_cases hτ : τ ∈ C.ts d
  · simp only [tildes, (idxOf?_get hτ).1, Option.map_some]
    congr 2; funext k
    rw [fs, hub_w _ _ _ dep (E · .part)]
    refine congrArg (· + _) ((h1 τ hτ k k.2).trans ?_)
    rw [Crowd.w]
    simp only [cut, signW, ofQ, if_pos (Correct.place_lt (List.idxOf_lt_length_of_mem hτ) k.2), byTry_at _ (idxOf?_get hτ).2 k.2, imaged]
    rfl
  · simp only [tildes, List.idxOf?_eq_none_iff.2 hτ, Option.map_none]
/-- **Each signer sends its four messages under its pad.** -/
theorem sent_true (hG : G.Ok) (W : Well w g s ds) (B : Briefed g s (w.crowds ds)) {b : FastPhase G} (hC : (w.crowds ds)[b.no]? = some C)
    (h : Starts C b.key b.d) (h0 : b.d.task.slots = 0) (hon : Disjoint b.d.task.parties G.corrupt) (pad : ∑ j ∈ b.d.task.parties, C.E j .pad = 0)
    (sums : b.r₁.sum = ∑ j ∈ b.d.task.signers, b.m₁ j + b.h₁ ∧ b.r₂.sum = ∑ j ∈ b.d.task.signers, b.m₂ j + b.h₂ ∧ b.r₃.sum = ∑ j ∈ b.d.task.signers, b.m₃ j + b.h₃)
    {dep : Party G → Vals} {i} (hub : let d₄ : Transcript G := ⟨b.d.task, b.r₁ :: b.d.past⟩; let p := C.pool g b.key; let c := C.c' g d₄ b.key; let l := C.live' g d₄ b.key
      [b.h₁, b.h₂, b.h₃, b.h₄] = [sentW p.A (C.ts b.d) (p.on (C.ts b.d)), sentGv b.d.task p.maskedKey c (C.ts b.d) l b.r₁.sum, sentAcc b.d.task i c l b.r₂.sum,
        sentShut b.d.task i c l b.r₂.sum b.r₃.sum].map fun f => (f.body (hubOf b.d.task dep)).sum)
    (helpers : ∀ j ∈ b.d.task.parties \ b.d.task.signers, ∃ a ∈ s.runs, a.party = j ∧ a.own.1 = b.no ∧ (∃ p, a.result = some (some p)) ∧ a.own.2 .part = dep j)
    (runs : ∀ j ∈ b.d.task.signers, ∃ (c : ℕ) (a : OnlineRun G), s.runs[c]? = some a ∧ (s.fast.waits.lookup c).isSome ∧ a.party = j ∧ a.own.1 = b.no ∧
      a.transcript = ⟨b.d.task, b.r₃ :: b.r₂ :: b.r₁ :: b.d.past⟩ ∧ ∃ y₁ y₂ y₃ y₄ P₁ P₂ P₃, a.log = [y₄, y₃, y₂, y₁] ∧ y₁.2.sum = b.m₁ j ∧ y₂.2.sum = b.m₂ j ∧
        y₃.2.sum = b.m₃ j ∧ y₄.2.sum = b.m₄ j ∧ Left s j a.own.2 b.d y₁ P₁ ∧ Left s j a.own.2 ⟨b.d.task, b.r₁ :: b.d.past⟩ y₂ P₂ ∧
        Left s j a.own.2 ⟨b.d.task, b.r₂ :: b.r₁ :: b.d.past⟩ y₃ P₃ ∧ Left s j a.own.2 a.transcript y₄ (∀ v, y₃.1.holds v)) :
    ∃ E : Party G → OutputShares, (∀ j ∈ b.d.task.signers, b.Sent s E j) ∧
      ∀ j ∈ b.d.task.parties \ b.d.task.signers, ∃ c ∈ s.runs, c.party = j ∧ c.own = (b.no, E j) ∧ ∃ p, c.result = some (some p) := by
  obtain ⟨S, K, ht⟩ := h.batch
  obtain ⟨j₀, hj₀⟩ := (keepers_card hG (h.under.t ▸ W.tidy.ok hC) ht).2.2.2
  replace hj₀ := (mem_sdiff.1 hj₀).1
  have := some_round (G := G); have := some_run j₀
  choose! c a ha wt sa na da y₁ y₂ y₃ y₄ P₁ P₂ P₃ lg e₁ e₂ e₃ e₄ l₁ l₂ l₃ l₄ using runs
  choose! u hu su nu ru pu using helpers
  let d₄ : Transcript G := ⟨b.d.task, b.r₁ :: b.d.past⟩
  let d₅ : Transcript G := ⟨b.d.task, b.r₂ :: b.r₁ :: b.d.past⟩
  let E (j) := if j ∈ b.d.task.signers then (a j).own.2 else (u j).own.2
  have Es (j) (hj : j ∈ b.d.task.signers) : E j = (a j).own.2 := if_pos hj
  have Eh (j) (hj : j ∈ b.d.task.parties \ b.d.task.signers) : E j = (u j).own.2 := if_neg (mem_sdiff.1 hj).2
  have honK := hon.mono_left (Task.keepers_old b.d.task)
  have hC' (j) (hj : j ∈ b.d.task.signers) : (w.crowds ds)[(a j).own.1]? = some C := (na j hj).symm ▸ hC
  have pre (j) (hj : j ∈ b.d.task.signers) : b.d.Pre (a j).transcript := da j hj ▸ (b.d.pre_cons b.r₁).trans ((d₄.pre_cons b.r₂).trans (d₅.pre_cons b.r₃))
  have s₁ (j) (hj : j ∈ b.d.task.signers) := first_sent (y := y₁ j) B h (ha j hj) (hC' j hj) (pre j hj) (by rw [lg j hj]; rfl)
  have s₂ (j) (hj : j ∈ b.d.task.signers) := later_sent B h (ha j hj) (hC' j hj) (da j hj) (lg j hj)
  have f₁ (j) (hj : j ∈ b.d.task.signers) := (l₁ j hj).formed fun _ => by rw [s₁ j hj]; trivial
  have f₂ (j) (hj : j ∈ b.d.task.signers) := (l₂ j hj).formed fun _ => by rw [(s₂ j hj).1]; trivial
  have all₃ (j) (hj : j ∈ b.d.task.signers) (v) : (y₃ j).1.holds v := by rw [(s₂ j hj).2.1]; trivial
  have f₃ (j) (hj : j ∈ b.d.task.signers) := (l₃ j hj).formed (all₃ j hj)
  have eh : hubOf b.d.task (E · .part) = hubOf b.d.task dep := funext fun x => by
    rw [hubOf, hubOf, sum_congr rfl fun j hj => show E j .part = dep j by rw [Eh j hj, pu j hj]]
  have zero := sums_true (E := E) hG W hC h h0 hon pad (fun _ => by
      rw [Crowd.ts_pre (pre j₀ hj₀) h.three.ge]
      exact (fine_of W.tidy (List.mem_of_getElem? (ha j₀ hj₀)) (hC' j₀ hj₀)).under.2.2 (wave_at h (pre j₀ hj₀)))
    (fun j hp x hx => by
      by_cases hj : j ∈ b.d.task.signers
      · have := own_past W (hC' j hj) (List.mem_of_getElem? (ha j hj)) (.inl (wave_at h (pre j hj))) x hx; rwa [sa j hj, ← Es j hj] at this
      · have hj' := mem_sdiff.2 ⟨hp, hj⟩
        have := own_past W ((nu j hj').symm ▸ hC) (hu j hj') (.inr (ru j hj')) x hx; rwa [su j hj', ← Eh j hj'] at this) (C.c' g d₄ b.key) i b.r₁.sum b.r₂.sum
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hub
  have ew := sums.1.trans (congrArg₂ (· + ·) (full_sum (E := E) B honK fun j hj => ⟨y₁ j, s₁ j hj, Es j hj ▸ e₁ j hj ▸ (f₁ j hj).padded⟩) hub.1)
  have ex := sums.2.1.trans (congrArg₂ (· + ·) (full_sum (d := d₄) (E := E) B honK fun j hj => ⟨y₂ j, (s₂ j hj).1, Es j hj ▸ e₂ j hj ▸ (f₂ j hj).padded⟩) hub.2.1)
  rw [show (C.ts b.d).filter (C.c' g d₄ b.key · ≠ none) = C.live' g d₄ b.key by rw [Crowd.live', ← Crowd.ts_pre (b.d.pre_cons b.r₁) h.three.ge]] at zero
  simp only [allOf, eh] at zero
  replace zero := (zero ew ex).2
  refine ⟨E, fun j hj => ?_, fun j hj => ⟨u j, hu j hj, su j hj, Prod.ext (nu j hj) (Eh j hj).symm, ru j hj⟩⟩
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (wt j hj)
  refine ⟨c j, a j, k, ha j hj, Up.lookup_mem hk, sa j hj, Prod.ext (na j hj) (Es j hj).symm, da j hj, _, _, _, _, lg j hj, Es j hj ▸ e₁ j hj ▸ (f₁ j hj).padded,
    Es j hj ▸ e₂ j hj ▸ (f₂ j hj).padded, Es j hj ▸ e₃ j hj ▸ (f₃ j hj).padded,
    Es j hj ▸ e₄ j hj ▸ ((l₄ j hj).resolve_right fun ⟨l, sub, no, was⟩ => no ?_).padded, ?_⟩
  swap
  · simp only [List.map_cons, List.map_nil, s₁ j hj, (s₂ j hj).1, (s₂ j hj).2.1, (s₂ j hj).2.2, show b.coordinator E = hubOf b.d.task dep from eh,
      hub.1, hub.2.1, hub.2.2.1, hub.2.2.2]
    rfl
  obtain ⟨v₀, hv₀⟩ := was (all₃ j hj)
  obtain ⟨v, hv, -, mem⟩ := f₃ j hj
  have bd : before (a j).transcript = d₅ := by rw [da j hj]; rfl
  rw [bd] at hv₀ ⊢
  obtain ⟨u', hu'⟩ : ∃ u', l.lookup (j, d₅) = some u' := Option.ne_none_iff_exists'.1 fun e => by simpa using List.lookup_eq_none_iff.1 e _ hv₀
  have same := List.inj_on_of_nodup_map W.shorts.once (sub.subset (Up.lookup_mem hu')) mem rfl
  rw [hu', Option.getD_some, (Prod.mk.inj same).2, (s₂ j hj).2.2, sa j hj, sums.2.2, ← sum_congr rfl e₃, ← Es j hj]
  exact verdict (d := d₅) (E := E) B honK (fun i hi => ⟨by rw [(s₂ i hi).2.1, sa i hi], Es i hi ▸ f₃ i hi⟩) (hub.2.2.1 ▸ zero) hj hv
end MoulinHelped.Short
