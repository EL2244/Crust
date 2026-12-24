import MoulinHelped.Proof.Fast.CallLateOnward
import MoulinHelped.Proof.Fast.CallLateTake
import MoulinHelped.Proof.GateDoor
open MoulinMajority
noncomputable section
namespace MoulinHelped.ByteBlame.Road.Gate.Help.CallGate
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Keep MoulinHelped.Linking.Mch MoulinHelped.ByteBlame.Road.Help.CallWire
open MoulinHelped.Fast.CallWire (ShortAt keepersL keepersL_old onward_moves replySums sumPieces cut_sums)
variable {G : Setup} {k : Kit G} {g : Fix'} {z : St G} {m : CoordRuns G} {l l' : Link G} {K : Party G → Party G → ℕ} {j : Party G}

theorem muted_short {g : Fix'} {l₀ : Link G} {j : Party G} {c : ℕ} {q : PostCommit G Unit} {w : Option Bytes} {z : St G} {a e}
    (b : Batch l₀.task) (h : WentShort g l₀ K j c q w z) : j ∈ muted z.1 (.reply c a e) := by
  obtain ⟨l', e', x, h1, h2, -⟩ := h
  have bt : Batch l'.task := h1.like.t ▸ b
  cases x
  case sent b' => exact (mutes h2.1 h1.seat bt).1 _ _
  all_goals exact (mutes h2.1 h1.seat bt).1 _ _
variable (F : Facts) (ok : k.Ok) (law : Lawful g) (hz : Good k g z)
include F ok law hz
theorem door_onward {lb : Link G} {K' : Party G → Party G → ℕ} {cb : Party G → ℕ} {o : Party G → OutputShares} {p₀ : ReadyBatch}
    {l₀ l₂ : Link G} {s : Outgoing G OutputShares} {c : Party G → ℕ} {q : Party G → PostCommit G Unit}
    {k' : Party G → Broadcast G → (Party G → Vals) → PostCommit G Unit} (sum : Vals) (b : Batch l₀.task) (hs : l₀.fast = true)
    (tr : l₀.attempts ≠ 0) (n3 : l₀.n < l₀.start + 3) (big : 1 ≤ l₀.n) (h₂ : l₂.task = l₀.task)
    (along : ∀ j ∈ l₀.task.signers \ G.corrupt, ∃ f, (q j).run (oras g) = .send f (k' j) ∧ f.step = s.step ∧ ∀ r a, k' j { r with aux := a } 0 = k' j r 0)
    (went : ∀ j ∈ l₀.task.signers \ G.corrupt, c j ∈ m.1 ∧ ∃ w, WentShort g l₀ K j (c j) (q j) w z)
    (apart : ∀ j ∈ l₀.task.signers \ G.corrupt, ∀ j' ∈ l₀.task.signers \ G.corrupt, j' ≠ j → c j' ≠ c j)
    (hold : ∀ j ∈ lb.task.parties \ G.corrupt, cb j ∈ m.1 ∧ Primed lb K' j (o j) (cb j) p₀ z)
    (sep : ∀ j ∈ l₀.task.signers \ G.corrupt, ∀ j' ∈ lb.task.parties \ G.corrupt, c j ≠ cb j') :
    let l₁ := liveOf l₀ s; let v : View G := { common := replySums l₁ sum }
    Gives k g (gather (keepersL l₂) v false fun j => .reply (c j) v.common []) m z fun y m' z' => Le m m' ∧ Good k g z' ∧
      Grown g z z' ∧ (∀ j ∈ lb.task.parties \ G.corrupt, Primed lb K' j (o j) (cb j) p₀ z') ∧
      ∃ said, Heard (keepersL l₂).task false y.1 said m' ∧ ∀ j ∈ l₀.task.signers \ G.corrupt,
        (said j = none ∧ j ∈ m'.2 ∧ ∃ w, WentShort g l₀ K j (c j) (q j) w z') ∨
        WentShort g (next g l₁ (cutOf l₁ v) v.common) K j (c j) (k' j (heardAs g l₁ (cutOf l₁ v) v.common noWires) 0) (said j) z' := by
  intro l₁ v
  have bt₂ : Batch l₂.task := h₂ ▸ b
  have hk {j} (hj : j ∈ (keepersL l₂).task.parties \ G.corrupt) : j ∈ l₀.task.signers \ G.corrupt :=
    mem_sdiff.2 ⟨h₂ ▸ (keepersL_old bt₂).1 (mem_sdiff.1 hj).1, (mem_sdiff.1 hj).2⟩
  have hk' {j} (hj : j ∈ l₀.task.signers \ G.corrupt) : j ∈ (keepersL l₂).task.parties \ G.corrupt :=
    mem_sdiff.2 ⟨(keepersL_old bt₂).2 (h₂ ▸ (mem_sdiff.1 hj).1), (mem_sdiff.1 hj).2⟩
  have u₁ : Like l₀ l₁ := liveOf_like l₀ s
  have hs₁ : l₁.fast = true := u₁.short.trans hs
  have sums₁ := fields_sums hs₁ (u₁.tries ▸ tr)
  have cut₁ : cutOf l₁ v = ⟨(sumPieces l₁ sum).map fun y => ((y.1.1, y.1.2.1), y.2), []⟩ := by
    show (l₁.cut (replySums l₁ sum) []).getD _ = _
    rw [cut_sums sums₁ sum]; rfl
  have ho {j} (hj : j ∈ l₀.task.signers \ G.corrupt) : j ∈ l₀.task.signers \ G.corrupt := hj
  refine (gather_rule (l := keepersL l₂) (x := fun j => .reply (c j) v.common []) F ok law hz false (fun j => [c j]) (fun _ => True)
    (fun j z => ∃ w, WentShort g l₀ K j (c j) (q j) w z)
    (fun j w _ z => WentShort g (next g l₁ (cutOf l₁ v) v.common) K j (c j)
      (k' j (heardAs g l₁ (cutOf l₁ v) v.common noWires) 0) w z)
    (fun j hj => ⟨fun e he => ?_, fun e he => by simpa [Holds, eq_comm] using he,
      fun j' hj' ne e he he' => apart j (hk hj) j' (hk hj') ne ((List.mem_singleton.1 he).symm.trans (List.mem_singleton.1 he'))⟩)
    (fun j _ z₁ z₂ a a' sp ⟨w, h⟩ => ⟨w, wentShort_keeps _ _ a a' sp h⟩)
    (fun j _ w e z₁ z₂ a a' sp h => wentShort_keeps _ _ a a' (by simpa using sp) h)
    (fun j hj z₁ w z₂ g₁ _ _ _ _ ⟨w₀, pre⟩ mk => ⟨trivial, ?_, nofun⟩) (fun j hj z₁ ⟨w₀, pre⟩ => .inr (muted_short b pre))
    trivial fun j hj => (went j (hk hj)).2).mono
    fun y m' z' ⟨le, g', gr, sp, said, hd, hp⟩ => ⟨le, g', gr, fun j hj => ?_, said, hd, fun j hj => (hp j (hk' hj)).1⟩
  · obtain ⟨w, l', e', x, h1, h2, -⟩ := (went j (hk hj)).2
    rw [List.mem_singleton.1 he]
    refine ⟨(went j (hk hj)).1, ?_⟩
    have : ∃ l'', z.1.links[c j]? = some l'' := by cases x <;> exact ⟨_, h2.1⟩
    obtain ⟨l'', hl⟩ := this
    exact (List.getElem?_eq_some_iff.1 hl).1
  · obtain ⟨f, e1, e2, blind⟩ := along j (hk hj)
    obtain ⟨l', e, x, h1, h2, h3, h4⟩ := pre
    rw [e1] at h3
    obtain ⟨a, ha, a1, a2, ⟨v₀, rfl, hhead⟩, hw⟩ := h3
    obtain ⟨h2a, -⟩ := h2
    have lk : Like { l₁ with digest := l'.digest } (putLink l' { sum := v₀ }) :=
      Like.trans (l' := { l₀ with digest := l'.digest }) ⟨u₁.t.symm, u₁.parts.symm, u₁.rid.symm, rfl, u₁.nu.symm, u₁.audited.symm, u₁.n.symm, u₁.start.symm, u₁.tries.symm, u₁.short.symm⟩
        (h1.like.trans (like_put _))
    have hlv : (putLink l' { sum := v₀ }).live = l₁.live := by
      show l'.live = _; rw [h4 f (k' j) e1, liveOf_live]; simp only [liveAt, e2]
    have fe : (putLink l' { sum := v₀ }).fields = l₁.fields := Help.CallWire.short_fields (l := { l₁ with digest := l'.digest }) lk hlv hs₁
    have sumsL := fields_sums (lk.short.trans hs₁) (by rw [lk.tries]; exact u₁.tries ▸ tr)
    have com : v.common = replySums (putLink l' { sum := v₀ }) sum := by
      show replySums l₁ sum = _; rw [replySums, replySums, fe]
    have pieces : sumPieces (putLink l' { sum := v₀ }) sum = sumPieces l₁ sum := by rw [sumPieces, sumPieces, fe]
    have hcut := cut_sums sumsL sum
    rw [← com, pieces] at hcut
    have op := Road.Help.CallWire.put_open (l := l') (h1.like.short.trans hs) (by rw [h1.like.tries]; exact tr) (by rw [h1.like.n, h1.like.start]; exact n3) { sum := v₀ }
    obtain ⟨fm, -, bad, l'', said', -, t2, t3, t4, t5, t6, -, t7⟩ := F.replies G k g ok law (c j) v.common [] z₁ w z₂ (putLink l' { sum := v₀ }) _ g₁ h2a op
      (by rw [lk.t]; exact u₁.t ▸ b) hcut (fun e he => by rw [listed_sums sums₁] at he; cases he) mk
    have off : l''.attempts ≠ 0 := fun u => tr (h1.like.tries.symm.trans (Eq.trans (show l'.attempts = l''.attempts from by
      rw [t2.tries]; rfl) u))
    rw [deposits_none (by exact fun u => off u.2.1)] at t7
    rw [show (putLink l' { sum := v₀ }).runBelow = .inr e from h1.at'] at t4
    dsimp only [Sum.elim] at t4
    rw [if_pos (lk.short.trans hs₁)] at t4
    obtain ⟨xv, t4⟩ := t4
    obtain ⟨-, len, sa⟩ := onward_moves ha hw t4
    have hr : heardAs g (putLink l' { sum := v₀ }) ⟨(sumPieces l₁ sum).map fun y => ((y.1.1, y.1.2.1), y.2), []⟩ v.common z₁.1 =
        heardAs g l₁ (cutOf l₁ v) v.common noWires := by
      rw [cut₁]; exact ((heardAs_like lk noWires z₁.1).2 (by show l₁.n ≠ 0; rw [u₁.n]; omega))
    have bl (m r) : k' j (marked m r) 0 = k' j r 0 := by cases m; exacts [rfl, blind _ _]
    rw [bl, hr, a1, a2] at sa
    have at₁ : (Keep.moved (putLink l' { sum := v₀ }) z₁.2.1.1 z₂.2.1.1).runBelow = .inr e := (if_neg (by omega)).trans h1.at'
    have e3 : (next g l₁ (cutOf l₁ v) v.common).task = l₀.task := u₁.t
    refine ⟨l'', e, said', ⟨?_, t3.seat.trans h1.seat, t3.keys.trans h1.keys, t5.trans at₁⟩, t7, e3 ▸ sa, fun f' p' e' => ?_⟩
    · rw [cut₁]
      have u := next_like (g := g) (cs := (sumPieces l₁ sum).map fun y => ((y.1.1, y.1.2.1), y.2)) (ps := []) (ps' := []) (common := v.common) lk
      have u' := (moved_still len).trans t2
      exact ⟨u'.t.trans u.t, u'.parts.trans u.parts, u'.rid.trans u.rid, rfl, u'.nu.trans u.nu, u'.audited.trans u.audited, u'.n.trans u.n,
        u'.start.trans u.start, u'.tries.trans u.tries, u'.short.trans u.short⟩
    · obtain ⟨a', b1, -, -, b2⟩ := sa
      rw [e'] at b2
      rw [t6.1, Core.moved_live at₁ b1 b2.1.choose_spec.2, hlv]
      rfl
  · obtain ⟨he, ho'⟩ := hold j hj
    refine primed_keeps _ _ hz gr (fun e' he' => ?_) ho'
    rw [List.mem_singleton.1 he']
    refine sp (cb j) he fun j' hj' u => sep j' (hk hj') j hj ?_
    have : c j' = cb j := by simpa [Holds] using u
    exact this
end MoulinHelped.ByteBlame.Road.Gate.Help.CallGate
