import MoulinHelped.Sealed.OnBytes.Proof.CoreSpeak
import MoulinHelped.Sealed.OnBytes.Proof.CoreMoves
import MoulinHelped.Sealed.OnBytes.Proof.CoreBriefNext
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Core.Next
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {g : Fix G} {K : Keys G} {z z' : GameState G} {u : Shelf G} {r₁ : Broadcast G} {T : Task G} {d₀ : Transcript G} {v v₀ prev : Dig} {ts : List ℕ}
  {msg : Bytes} {Y : List Vals} {y δ : Vals} {size : ℕ × ℕ} {own : Bool}

theorem known_eq {b : Books D} (shown : ∀ i j, i ∈ G.corrupt ∨ j ∈ G.corrupt → b.key i j = K.1 (pairOf i j)) (i v S σ) :
    rights g (b.known i v S) σ = .pure (known g K i v S, σ) := by
  refine rights_map List.sum (rights_mapM (v := fun j => let y : Lane := if j ∈ G.corrupt then base g (.keyed (K.1 (pairOf i j)) (.pad v (pairOf i j))) else 0
    if i < j then nth y else -nth y) _ fun j _ => rights_map _ ?_)
  beta_reduce
  split_ifs with c
  · rw [shown i j (.inr c)]; exact rights_cell ..
  · exact rights_pure ..
theorem acts_bind (p : Act D α) (f : α → Act D β) (b σ) : acts g (p >>= f) b σ = (acts g p b σ).bind fun r => acts g (f r.1.1) r.1.2 r.2 :=
  rights_bind (p.run b) (fun r => (f r.1).run r.2) σ
theorem acts_next (n r x) (F : Books D → Books D) (B : Books D) :
    acts g (do let y ← (move (.online (.fastNext n r x)) : Calls G _); modify F; pure (bodyOf y).sum : Act D Vals) B (z, u) =
      (fixed (ora g) (Sessions.core (.online (.fastNext n r x)) z)).map fun q => (((bodyOf q.1).sum, F B), q.2, u) := by
  rw [acts_bind]
  show (rights g (move _ >>= fun a => pure (a, B)) _).bind _ = _
  rw [rights_bind, rights_core (fun _ _ _ e => by cases e), PMF.bind_bind, PMF.bind_map]
  exact congrArg (PMF.bind _) (funext fun q => (PMF.pure_bind ..).trans ((acts_then _ (acts_modify F B _)).trans (acts_pure (bodyOf q.1).sum _ _)))
theorem _root_.MoulinHelped.Sealed.OnBytes.Core.Waits.kept {b n d μ} (h : Waits z r₁ b n d μ) (e : z'.2.runs[n]? = z.2.runs[n]?) (e' : z'.2.fast.waits.lookup n = z.2.fast.waits.lookup n)
    (e'' : z'.2.fast.marks.lookup (b.party, rooted r₁ b.transcript) = z.2.fast.marks.lookup (b.party, rooted r₁ b.transcript)) : Waits z' r₁ b n d μ := by
  obtain ⟨a', p₁, p₂, p₃, p₄, p₅, ⟨k, p₆, p₇⟩, p₈⟩ := h
  exact ⟨a', by rw [Option.mem_def, e]; exact p₁, p₂, p₃, p₄, p₅, ⟨k, by rw [Option.mem_def, e']; exact p₆, p₇⟩, by rw [p₃, e'', ← p₃]; exact p₈⟩
/-- The data of one signer: its load, its run before and after the sum y, the run in the game, the owed part of the term, the last
padded message and the pad with corrupt signers. -/
structure Seat (G : Setup) where (a b₀ b : Phase G) (n : ℕ) (d μ κ : Vals)
/-- Signer j can be fed from the process f. -/
structure Fit' (g : Fix G) (z : GameState G) (r₁ : Broadcast G) (T : Task G) (d₀ : Transcript G) (v v₀ prev : Dig) (ts : List ℕ) (msg : Bytes) (Y : List Vals)
    (y δ : Vals) (size : ℕ × ℕ) (own : Bool) (j : Party G) (f : Proc G × ℕ × Dig × Vals) (s : Seat G) : Prop where
  (before : quickAt (ora g) s.a ts msg Y = some s.b₀) (after : quickAt (ora g) s.a ts msg (y :: Y) = some s.b) (waits : Waits z r₁ s.b₀ s.n s.d s.μ)
  (party : s.a.party = j) (task : s.a.transcript.task = T) (script : rooted r₁ s.b₀.transcript = d₀)
  (size : sizeOf T ts (stepOf s.b) = size) (own : ownOf s.b = own)
  ok : Y.length = 2 → ∀ c, Owns T.signers (sizeOf T ts (stepOf s.b₀)) j c → ((y + δ) c).2 + (s.μ c).2 = 0
  (run : ∃ b' ∈ f.1.memory.phases (f.2.1 + 1), Like s.b b') (phase : f.1.phase f.2.1 = (v₀, v)) (prev : f.2.2.1 = prev)
/-- What the books tell of signer j. -/
def Booked (g : Fix G) (B : Books D) (v v₀ prev : Dig) (δ : Vals) (j : Party G) (f : Proc G × ℕ × Dig × Vals) (s : Seat G) : Prop :=
  B.phases.lookup (v₀, j) = some s.n ∧ B.gap.lookup prev = some δ ∧ (∀ σ, rights g (B.known j v f.1.t.signers) σ = .pure (s.κ, σ)) ∧
    ∀ σ, rights g (B.owed j f.1) σ = .pure (s.d, σ)
variable (hG : G.Ok) (low : (∀ c, (δ c).1 = 0) ∧ (Y.length ≠ 2 → δ = 0))
include hG low
theorem feed_one {j f s} {B : Books D} (gd : Sessions.Good z) (zero : ∀ y ∈ z.2.fast.pads, ∑ j ∈ y.1.task.signers \ G.corrupt, y.2 j = 0)
    (h : Fit' g z r₁ T d₀ v v₀ prev ts msg Y y δ size own j f s) (tl : Booked g B v v₀ prev δ j f s) :
    let dd : Transcript G := ⟨T, { sum := y + δ } :: d₀.past⟩
    ∀ r ∈ (acts g (feeding j f.1 f.2.1 f.2.2.1) B (z, u)).support, ∃ π : Party G → Vals, (∀ π' ∈ z.2.fast.pads.lookup dd, π = π') ∧
      ∑ j ∈ T.signers \ G.corrupt, π j = 0 ∧ let μ' := bodyAt s.b + s.κ + π j
      r.1 = (leaves T.signers size own j μ', { B with waiting := ((v, j), s.n) :: B.waiting, passed := ((prev, j), y) :: B.passed }) ∧ r.2.2 = u ∧
      r.2.1.1 = z.1 ∧ Sessions.Good r.2.1 ∧ Went z.2 r.2.1.2 s.n j dd π μ' ∧ (Y.length ≠ 2 → Waits r.2.1 r₁ s.b s.n s.d μ') := by
  intro dd r mr
  obtain ⟨b', hb, lk⟩ := h.run
  obtain ⟨f₁, k₁, Br⟩ := quick_brief h.after
  obtain ⟨y₁, hd⟩ : ∃ y₁, b'.log.head? = some (f₁, y₁) := by
    have := lk.head; rw [Br.head] at this
    rcases e : b'.log.head? with _ | ⟨f₂, y₁⟩ <;> rw [e] at this <;> cases this
    exact ⟨_, rfl⟩
  have tr : b'.transcript = ⟨T, { sum := y } :: (Y.map (fun y => ({ sum := y } : Broadcast G)) ++ { request := (ts, msg), fast := true } :: s.a.transcript.past)⟩ := by
    rw [lk.transcript, Br.script, h.task]; rfl
  have len : b'.log.length ≠ 1 := by rw [lk.len, Br.len]; simp
  obtain ⟨t₁, t₂, t₃, t₄⟩ := tl
  let x := s.κ + (f₁.body (additiveShares T j (Pi.single .part s.d))).sum - (f₁.body (additiveShares T j 0)).sum
  have e : acts g (feeding j f.1 f.2.1 f.2.2.1) B (z, u) = (fixed (ora g) (Sessions.core (.online (.fastNext s.n { sum := y + δ } x)) z)).map fun q =>
      (((bodyOf q.1).sum, { B with waiting := ((v, j), s.n) :: B.waiting, passed := ((prev, j), y) :: B.passed }), q.2, u) := by
    simp only [feeding, Option.mem_def.1 hb, hd, h.phase, h.prev, tr]
    refine (acts_then _ (acts_get ..)).trans ((acts_then _ (acts_lift _ ((rights_then _ (t₃ _)).trans ((rights_then _ (t₄ _)).trans (rights_pure x _))))).trans ?_)
    simp only [if_neg len, t₁, t₂, Option.getD_some, List.headD_cons]
    refine (acts_next _ _ _ _ B).trans ?_
    have en : (B.phases.lookup ((f.1.phase f.2.1).1, j)).getD 0 = s.n := by rw [h.phase, t₁]; rfl
    have er : (b'.transcript.past.headD {}).sum + (B.gap.lookup f.2.2.1).getD 0 = y + δ := by rw [h.prev, tr, t₂]; rfl
    exact en ▸ er ▸ rfl
  rw [e] at mr
  obtain ⟨q, mq, rfl⟩ := (PMF.mem_support_map_iff ..).1 mr
  have gd' := (good_step hG (.online (.fastNext s.n { sum := y + δ } x)) (y := q.1) (z' := q.2) (.inl rfl) gd mq).1
  rw [core_online] at mq
  obtain ⟨q', mq', rfl⟩ := (PMF.mem_support_map_iff ..).1 mq
  have := fast_next (κ := s.κ) h.before h.after h.waits Br.head low (by rw [h.task, h.party]; exact h.ok) zero
  rw [h.task, h.party, h.script] at this
  obtain ⟨π, p₁, p₂, p₃, p₄, p₅⟩ := this q' mq'
  refine ⟨π, p₁, p₂, ?_, rfl, rfl, gd', p₄, p₅⟩
  rw [p₃, h.size, h.own]; rfl
/-- What the loop over the signers L leaves. -/
structure Gone (z z' : GameState G) (r₁ : Broadcast G) (dd : Transcript G) (Y : List Vals) (L : List (Party G)) (s : Party G → Seat G) (π : Party G → Vals) : Prop where
  (good : Sessions.Good z') (early : z'.1 = z.1) (len : z'.2.runs.length = z.2.runs.length) (tags : z'.2.tags = z.2.tags) (stored : z'.2.stored = z.2.stored)
  (met : z'.2.attemptsSpent = z.2.attemptsSpent) (runs : ∀ e, (∀ j ∈ L, e ≠ (s j).n) → z'.2.runs[e]? = z.2.runs[e]?)
  (waits : ∀ e, (∀ j ∈ L, e ≠ (s j).n) → z'.2.fast.waits.lookup e = z.2.fast.waits.lookup e)
  (marks : ∀ c, (∀ j ∈ L, c ≠ (j, dd)) → z'.2.fast.marks.lookup c = z.2.fast.marks.lookup c)
  (new : ∀ x ∈ z'.2.fast.marks, x ∈ z.2.fast.marks ∨ x.1.2 = dd) (known : ∀ x ∈ z'.2.fast.waits, x ∈ z.2.fast.waits ∨ ∃ j ∈ L, x.1 = (s j).n)
  (pads : ∀ y ∈ z'.2.fast.pads, ∑ j ∈ y.1.task.signers \ G.corrupt, y.2 j = 0)
  fed : Y.length ≠ 2 → ∀ j ∈ L, Waits z' r₁ (s j).b (s j).n (s j).d (bodyAt (s j).b + (s j).κ + π j)
theorem feed_all {f : Party G → Proc G × ℕ × Dig × Vals} {s : Party G → Seat G} (L : List (Party G)) (nd : L.Nodup) (inj : ∀ j ∈ L, ∀ k ∈ L, (s j).n = (s k).n → j = k) {B : Books D} (gd : Sessions.Good z)
    (zero : ∀ y ∈ z.2.fast.pads, ∑ j ∈ y.1.task.signers \ G.corrupt, y.2 j = 0)
    (h : ∀ j ∈ L, Fit' g z r₁ T d₀ v v₀ prev ts msg Y y δ size own j (f j) (s j) ∧ Booked g B v v₀ prev δ j (f j) (s j)) :
    let dd : Transcript G := ⟨T, { sum := y + δ } :: d₀.past⟩
    ∀ r ∈ (acts g (L.mapM fun j => feeding j (f j).1 (f j).2.1 (f j).2.2.1) B (z, u)).support, ∃ π : Party G → Vals, (∀ π' ∈ z.2.fast.pads.lookup dd, π = π') ∧
      ∑ j ∈ T.signers \ G.corrupt, π j = 0 ∧ r.1 = (L.map fun j => leaves T.signers size own j (bodyAt (s j).b + (s j).κ + π j), { B with
        waiting := (L.map fun j => ((v, j), (s j).n)).reverse ++ B.waiting, passed := (L.map fun j => ((prev, j), y)).reverse ++ B.passed }) ∧ r.2.2 = u ∧
      Gone z r.2.1 r₁ dd Y L s π := by
  intro dd
  induction L generalizing z B with
  | nil =>
    intro r mr
    cases (PMF.mem_support_pure_iff ..).1 mr
    refine ⟨(z.2.fast.pads.lookup dd).getD 0, fun π' e => by rw [Option.mem_def.1 e]; rfl, ?_, rfl, rfl, gd, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl,
      fun _ _ => rfl, fun _ => .inl, fun _ => .inl, zero, fun _ => nofun⟩
    rcases e : z.2.fast.pads.lookup dd with _ | π
    · simp
    · obtain ⟨l₁, l₂, e', -⟩ := List.lookup_eq_some_iff.1 e
      exact zero (dd, π) (by rw [e']; simp)
  | cons j L ih =>
    obtain ⟨nj, nd'⟩ := List.nodup_cons.1 nd
    intro r mr
    rw [List.mapM_cons, acts_bind] at mr
    obtain ⟨⟨⟨y₁, B₁⟩, z₁, u₁⟩, m₁, mr⟩ := (PMF.mem_support_bind_iff ..).1 mr
    obtain ⟨π, p₁, p₂, p₃, p₄, p₅, gd₁, wt, fd⟩ := feed_one hG low gd zero (h j (.head _)).1 (h j (.head _)).2 _ m₁
    cases p₃
    have p₄' : u = u₁ := p₄.symm
    subst p₄'
    rw [acts_bind] at mr
    obtain ⟨r₂, m₂, mr⟩ := (PMF.mem_support_bind_iff ..).1 mr
    cases (PMF.mem_support_pure_iff ..).1 mr
    have off (k) (mk : k ∈ L) : (s k).n ≠ (s j).n := fun e => nj (inj k (.tail _ mk) j (.head _) e ▸ mk)
    have mk₁ (c) (n : c ≠ (j, dd)) : z₁.2.fast.marks.lookup c = z.2.fast.marks.lookup c := by rw [wt.marks, List.lookup_cons, beq_false_of_ne n]
    dsimp only at m₂ p₅ gd₁ wt fd ⊢
    obtain ⟨π', q₁, q₂, q₃, q₄, gn⟩ := ih (z := z₁) (B := { B with waiting := ((v, j), (s j).n) :: B.waiting, passed := ((prev, j), y) :: B.passed }) nd' (fun a ma b mb => inj a (.tail _ ma) b (.tail _ mb)) gd₁
      (fun y m => by rw [wt.pads] at m; exact (List.mem_cons.1 m).elim (fun e => e ▸ p₂) (zero y))
      (fun k mk => let F := (h k (.tail _ mk)).1
        ⟨{ F with waits := F.waits.kept (wt.runs _ (off k mk)) (wt.waits _ (off k mk)) (mk₁ _ fun e => nj (by
          obtain ⟨_, _, Br⟩ := quick_brief F.before
          rw [← (Prod.mk.inj e).1, Br.party, F.party]; exact mk)) }, (h k (.tail _ mk)).2⟩) r₂ m₂
    obtain rfl : π' = π := q₁ π (by rw [Option.mem_def, wt.pads, List.lookup_cons, beq_self_eq_true])
    refine ⟨π', p₁, p₂, by rw [q₃]; simp, q₄, gn.good, gn.early.trans p₅, gn.len.trans wt.len, gn.tags.trans wt.tags, gn.stored.trans wt.stored, gn.met.trans wt.met,
      fun e n => (gn.runs e fun k mk => n k (.tail _ mk)).trans (wt.runs e (n j (.head _))),
      fun e n => (gn.waits e fun k mk => n k (.tail _ mk)).trans (wt.waits e (n j (.head _))),
      fun c n => (gn.marks c fun k mk => n k (.tail _ mk)).trans (mk₁ c (n j (.head _))), fun x m => ?_, fun x m => ?_, gn.pads, fun l k mk => ?_⟩
    · refine (gn.new x m).elim (fun m => ?_) .inr
      rw [wt.marks] at m; exact (List.mem_cons.1 m).elim (fun e => .inr (by rw [e])) .inl
    · exact (gn.known x m).elim (fun m => (wt.known x m).elim (fun e => .inr ⟨j, .head _, e⟩) .inl) fun ⟨k, hk, e⟩ => .inr ⟨k, .tail _ hk, e⟩
    · rcases List.mem_cons.1 mk with rfl | mk
      · refine (fd l).kept (gn.runs _ fun a ma => (off a ma).symm) (gn.waits _ fun a ma => (off a ma).symm) (gn.marks _ fun a ma e => nj ?_)
        obtain ⟨_, _, Br⟩ := quick_brief (h k (.head _)).1.after
        rw [← (h k (.head _)).1.party, ← Br.party, (Prod.mk.inj e).1]; exact ma
      · exact gn.fed l k mk
end MoulinHelped.Sealed.OnBytes.Core.Next
