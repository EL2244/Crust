import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreSpeak
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreMarkA
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreBrief
import MoulinHelped.Sealed.OnBytes.Proof.CoreCloseNextB
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Core.Next
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinHelped.Sealed.OnBytes.Core (answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf lastOf echoAt quickAt stepOf bodyAt Same ownOf Brief quick_brief
  lookup_at lookup_ne lookup_mem)
variable {G : Setup} {α β : Type} {W : Wire G}
open MoulinHelped.Sealed.OnBytes.Core (Went fast_next)
variable {g : Fix G} {K : Keys G} {e : Dict G} {z z' : GameState G} {u : Shelf G} {us : Used G} {r₁ : Broadcast G} {T : Task G} {d₀ : Transcript G} {v v₀ prev : Dig}
  {ts : List ℕ} {msg : Bytes} {Y : List Vals} {y δ : Vals} {size : ℕ × ℕ} {own : Bool}
theorem known_eq {b : Books W} (shown : Shows b K) (o : Origin G) (v S σ) : rights g (b.known o.x.i o.ring v S) σ = .pure (known g K o v S, σ) := by
  refine rights_map List.sum (rights_mapM (v := fun j =>
    let y : Lane := (if j ∈ G.corrupt then OnBytes.Core.base (narrow g) (.keyed ((keysOf g K o.x.i o.ring).1 (pairOf o.x.i j)) (.pad v (pairOf o.x.i j))) else 0)
    if o.x.i < j then nth y else -nth y) _ fun j _ => rights_map _ ?_)
  beta_reduce
  split_ifs with c
  · rw [rights_then _ (rights_key shown c ..)]
    have : (keysOf g K o.x.i o.ring).1 (pairOf o.x.i j) = keyAt g K o.x.i j (o.ring j) := by
      unfold keysOf pairOf; dsimp only
      rcases le_total o.x.i j with l | l
      · simp [min_eq_left l, max_eq_right l]
      · by_cases c : j = o.x.i
        · simp [c]
        · simp [min_eq_right l, c]
    rw [this]; exact rights_cell ..
  · exact rights_pure ..
theorem acts_bind (p : Act W α) (f : α → Act W β) (b σ) : acts g (p >>= f) b σ = (acts g p b σ).bind fun r => acts g (f r.1.1) r.1.2 r.2 :=
  rights_bind (p.run b) (fun r => (f r.1).run r.2) σ
theorem acts_next (n r x) (F : Books W → Books W) (B : Books W) (σ) :
    acts g (do let y ← (deed (.onward n r x) : Deeds G _); modify F; pure (bodyOf y).sum : Act W Vals) B σ =
      (rights g (deed (.onward n r x)) σ).map fun q => (((bodyOf q.1).sum, F B), q.2) := by
  rw [acts_bind]
  show (rights g (deed _ >>= fun a => pure (a, B)) _).bind _ = _
  rw [rights_bind, PMF.bind_bind]
  exact congrArg (PMF.bind _) (funext fun q => by
    rw [rights_pure, PMF.pure_bind]; exact (acts_then _ (acts_modify F B _)).trans (acts_pure (bodyOf q.1).sum _ _))
abbrev Stand := @OnBytes.Core.Next.Seat
/-- Signer j can be fed from the process f. -/
structure Fit' (g : Fix G) (z : GameState G) (r₁ : Broadcast G) (T : Task G) (d₀ : Transcript G) (v v₀ prev : Dig) (ts : List ℕ) (msg : Bytes) (Y : List Vals)
    (y δ : Vals) (size : ℕ × ℕ) (own : Bool) (j : Party G) (f : Seat G × ℕ × Dig × Vals) (s : Stand G) : Prop where
  (before : quickAt (ora g) s.a ts msg Y = some s.b₀) (after : quickAt (ora g) s.a ts msg (y :: Y) = some s.b) (waits : Waits z r₁ s.b₀ s.n s.d s.μ)
  (party : s.a.party = j) (task : s.a.transcript.task = T) (script : rooted r₁ s.b₀.transcript = d₀)
  (size : sizeOf T ts (stepOf s.b) = size) (own : ownOf s.b = own)
  ok : Y.length = 2 → ∀ c, Owns T.signers (sizeOf T ts (stepOf s.b₀)) j c → ((y + δ) c).2 + (s.μ c).2 = 0
  (run : ∃ b' ∈ f.1.proc.memory.phases (f.2.1 + 1), Like s.b b') (phase : f.1.proc.phase f.2.1 = (v₀, v)) (prev : f.2.2.1 = prev)
/-- What the books tell of signer j. -/
def Booked (g : Fix G) (B : Books W) (v v₀ prev : Dig) (δ : Vals) (j : Party G) (f : Seat G × ℕ × Dig × Vals) (s : Stand G) : Prop :=
  B.phases.lookup (v₀, j) = some s.n ∧ B.gap.lookup prev = some δ ∧ (∀ σ, rights g (B.known j f.1.ring v f.1.proc.t.signers) σ = .pure (s.κ, σ)) ∧
    ∀ σ, rights g (B.owed j f.1) σ = .pure (s.d, σ)
variable (hG : G.Ok) (low : (∀ c, (δ c).1 = 0) ∧ (Y.length ≠ 2 → δ = 0))
include hG low
theorem feed_one {j f s} {B : Books W} (gd : Tidy e z) (zero : ∀ y ∈ z.2.fast.pads, ∑ j ∈ y.1.task.signers \ G.corrupt, y.2 j = 0)
    (h : Fit' g z r₁ T d₀ v v₀ prev ts msg Y y δ size own j f s) (tl : Booked g B v v₀ prev δ j f s) :
    let dd : Transcript G := ⟨T, { sum := y + δ } :: d₀.past⟩
    ∀ r ∈ (acts g (feeding j f.1 f.2.1 f.2.2.1) B (e, z, u, us)).support, ∃ π : Party G → Vals, (∀ π' ∈ z.2.fast.pads.lookup dd, π = π') ∧
      ∑ j ∈ T.signers \ G.corrupt, π j = 0 ∧ let μ' := bodyAt s.b + s.κ + π j
      r.1 = (leaves T.signers size own j μ', { B with waiting := ((v, j), s.n) :: B.waiting, passed := ((prev, j), y) :: B.passed }) ∧
      ∃ z', r.2 = (e, z', u, us) ∧ z'.1 = z.1 ∧ Tidy e z' ∧ Went z.2 z'.2 s.n j dd π μ' ∧ (Y.length ≠ 2 → Waits z' r₁ s.b s.n s.d μ') := by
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
  have eq : acts g (feeding j f.1 f.2.1 f.2.2.1) B (e, z, u, us) = (rights g (deed (.onward s.n { sum := y + δ } x)) (e, z, u, us)).map fun q =>
      (((bodyOf q.1).sum, { B with waiting := ((v, j), s.n) :: B.waiting, passed := ((prev, j), y) :: B.passed }), q.2) := by
    simp only [feeding, Option.mem_def.1 hb, hd, h.phase, h.prev, tr]
    refine (acts_then _ (acts_get ..)).trans ((acts_then _ (acts_lift _ ((rights_then _ (t₃ _)).trans ((rights_then _ (t₄ _)).trans (rights_pure x _))))).trans ?_)
    simp only [if_neg len, t₁, t₂, Option.getD_some, List.headD_cons]
    refine (acts_next _ _ _ _ B _).trans ?_
    have en : (B.phases.lookup ((f.1.proc.phase f.2.1).1, j)).getD 0 = s.n := by rw [h.phase, t₁]; rfl
    have er : (b'.transcript.past.headD {}).sum + (B.gap.lookup f.2.2.1).getD 0 = y + δ := by rw [h.prev, tr, t₂]; rfl
    exact en ▸ er ▸ rfl
  rw [eq] at mr
  obtain ⟨q, mq, rfl⟩ := (PMF.mem_support_map_iff ..).1 mr
  obtain ⟨s', mq', e₂, gd'⟩ := game_onward gd _ _ _ q mq
  have := fast_next (κ := s.κ) h.before h.after h.waits Br.head low (by rw [h.task, h.party]; exact h.ok) zero
  rw [h.task, h.party, h.script] at this
  obtain ⟨π, p₁, p₂, p₃, p₄, p₅⟩ := this _ mq'
  refine ⟨π, p₁, p₂, ?_, _, e₂, rfl, gd', p₄, p₅⟩
  dsimp only at p₃ ⊢
  rw [p₃, h.size, h.own]; rfl
/-- What the loop over the signers L leaves. -/
structure Gone (e : Dict G) (z z' : GameState G) (r₁ : Broadcast G) (dd : Transcript G) (Y : List Vals) (L : List (Party G)) (s : Party G → Stand G) (π : Party G → Vals) : Prop where
  (good : Tidy e z') (early : z'.1 = z.1) (len : z'.2.runs.length = z.2.runs.length) (tags : z'.2.tags = z.2.tags) (stored : z'.2.stored = z.2.stored)
  (met : z'.2.attemptsSpent = z.2.attemptsSpent) (runs : ∀ e, (∀ j ∈ L, e ≠ (s j).n) → z'.2.runs[e]? = z.2.runs[e]?)
  (waits : ∀ e, (∀ j ∈ L, e ≠ (s j).n) → z'.2.fast.waits.lookup e = z.2.fast.waits.lookup e)
  (marks : ∀ c, (∀ j ∈ L, c ≠ (j, dd)) → z'.2.fast.marks.lookup c = z.2.fast.marks.lookup c)
  (new : ∀ x ∈ z'.2.fast.marks, x ∈ z.2.fast.marks ∨ x.1.2 = dd) (known : ∀ x ∈ z'.2.fast.waits, x ∈ z.2.fast.waits ∨ ∃ j ∈ L, x.1 = (s j).n)
  (pads : ∀ y ∈ z'.2.fast.pads, ∑ j ∈ y.1.task.signers \ G.corrupt, y.2 j = 0)
  fed : Y.length ≠ 2 → ∀ j ∈ L, Waits z' r₁ (s j).b (s j).n (s j).d (bodyAt (s j).b + (s j).κ + π j)
theorem feed_all {f : Party G → Seat G × ℕ × Dig × Vals} {s : Party G → Stand G} (L : List (Party G)) (nd : L.Nodup) (inj : ∀ j ∈ L, ∀ k ∈ L, (s j).n = (s k).n → j = k) {B : Books W} (gd : Tidy e z)
    (zero : ∀ y ∈ z.2.fast.pads, ∑ j ∈ y.1.task.signers \ G.corrupt, y.2 j = 0)
    (h : ∀ j ∈ L, Fit' g z r₁ T d₀ v v₀ prev ts msg Y y δ size own j (f j) (s j) ∧ Booked g B v v₀ prev δ j (f j) (s j)) :
    let dd : Transcript G := ⟨T, { sum := y + δ } :: d₀.past⟩
    ∀ r ∈ (acts g (L.mapM fun j => feeding j (f j).1 (f j).2.1 (f j).2.2.1) B (e, z, u, us)).support, ∃ π : Party G → Vals, (∀ π' ∈ z.2.fast.pads.lookup dd, π = π') ∧
      ∑ j ∈ T.signers \ G.corrupt, π j = 0 ∧ r.1 = (L.map fun j => leaves T.signers size own j (bodyAt (s j).b + (s j).κ + π j), { B with
        waiting := (L.map fun j => ((v, j), (s j).n)).reverse ++ B.waiting, passed := (L.map fun j => ((prev, j), y)).reverse ++ B.passed }) ∧
      ∃ z', r.2 = (e, z', u, us) ∧ Gone e z z' r₁ dd Y L s π := by
  intro dd
  induction L generalizing z B with
  | nil =>
    intro r mr
    rw [List.mapM_nil, acts_pure] at mr
    cases (PMF.mem_support_pure_iff ..).1 mr
    refine ⟨(z.2.fast.pads.lookup dd).getD 0, fun π' e => by rw [Option.mem_def.1 e]; rfl, ?_, rfl, z, rfl, gd, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl,
      fun _ _ => rfl, fun _ => .inl, fun _ => .inl, zero, fun _ => nofun⟩
    rcases e : z.2.fast.pads.lookup dd with _ | π
    · simp
    · obtain ⟨l₁, l₂, e', -⟩ := List.lookup_eq_some_iff.1 e
      exact zero (dd, π) (by rw [e']; simp)
  | cons j L ih =>
    obtain ⟨nj, nd'⟩ := List.nodup_cons.1 nd
    intro r mr
    rw [List.mapM_cons, acts_bind] at mr
    obtain ⟨⟨⟨y₁, B₁⟩, σ₁⟩, m₁, mr⟩ := (PMF.mem_support_bind_iff ..).1 mr
    obtain ⟨π, p₁, p₂, p₃, z₁, p₄, p₅, gd₁, wt, fd⟩ := feed_one hG low gd zero (h j (.head _)).1 (h j (.head _)).2 _ m₁
    cases p₃
    cases p₄
    rw [acts_bind] at mr
    obtain ⟨r₂, m₂, mr⟩ := (PMF.mem_support_bind_iff ..).1 mr
    rw [acts_pure] at mr
    cases (PMF.mem_support_pure_iff ..).1 mr
    have off (k) (mk : k ∈ L) : (s k).n ≠ (s j).n := fun e => nj (inj k (.tail _ mk) j (.head _) e ▸ mk)
    have mk₁ (c) (n : c ≠ (j, dd)) : z₁.2.fast.marks.lookup c = z.2.fast.marks.lookup c := by rw [wt.marks, List.lookup_cons, beq_false_of_ne n]
    dsimp only at m₂ ⊢
    obtain ⟨π', q₁, q₂, q₃, z₂, q₄, gn⟩ := ih (z := z₁) (B := { B with waiting := ((v, j), (s j).n) :: B.waiting, passed := ((prev, j), y) :: B.passed }) nd' (fun a ma b mb => inj a (.tail _ ma) b (.tail _ mb)) gd₁
      (fun y m => by rw [wt.pads] at m; exact (List.mem_cons.1 m).elim (fun e => e ▸ p₂) (zero y))
      (fun k mk => let F := (h k (.tail _ mk)).1
        ⟨{ F with waits := OnBytes.Core.Waits.kept F.waits (wt.runs _ (off k mk)) (wt.waits _ (off k mk)) (mk₁ _ fun e => nj (by
          obtain ⟨_, _, Br⟩ := quick_brief F.before
          rw [← (Prod.mk.inj e).1, Br.party, F.party]; exact mk)) }, (h k (.tail _ mk)).2⟩) r₂ m₂
    obtain rfl : π' = π := q₁ π (by rw [Option.mem_def, wt.pads, List.lookup_cons, beq_self_eq_true])
    refine ⟨π', p₁, p₂, by rw [q₃]; simp, z₂, q₄, gn.good, gn.early.trans p₅, gn.len.trans wt.len, gn.tags.trans wt.tags, gn.stored.trans wt.stored, gn.met.trans wt.met,
      fun e n => (gn.runs e fun k mk => n k (.tail _ mk)).trans (wt.runs e (n j (.head _))),
      fun e n => (gn.waits e fun k mk => n k (.tail _ mk)).trans (wt.waits e (n j (.head _))),
      fun c n => (gn.marks c fun k mk => n k (.tail _ mk)).trans (mk₁ c (n j (.head _))), fun x m => ?_, fun x m => ?_, gn.pads, fun l k mk => ?_⟩
    · refine (gn.new x m).elim (fun m => ?_) .inr
      rw [wt.marks] at m; exact (List.mem_cons.1 m).elim (fun e => .inr (by rw [e])) .inl
    · exact (gn.known x m).elim (fun m => (wt.known x m).elim (fun e => .inr ⟨j, .head _, e⟩) .inl) fun ⟨k, hk, e⟩ => .inr ⟨k, .tail _ hk, e⟩
    · rcases List.mem_cons.1 mk with rfl | mk
      · refine OnBytes.Core.Waits.kept (fd l) (gn.runs _ fun a ma => (off a ma).symm) (gn.waits _ fun a ma => (off a ma).symm) (gn.marks _ fun a ma e => nj ?_)
        obtain ⟨_, _, Br⟩ := quick_brief (h k (.head _)).1.after
        rw [← (h k (.head _)).1.party, ← Br.party, (Prod.mk.inj e).1]; exact ma
      · exact gn.fed l k mk
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Core.Next
