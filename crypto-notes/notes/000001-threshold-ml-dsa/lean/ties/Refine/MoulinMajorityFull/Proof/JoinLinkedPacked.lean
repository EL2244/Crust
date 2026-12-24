import Refine.MoulinMajorityFull.Proof.JoinHelper
import Refine.MoulinMajorityFull.Proof.JoinLinked
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {β : Type} (k : Kit G) (X : Tables) (ch : Pick)

def JoinedH (K : Kem) (out : β → Option Bytes) (s : OnState G) (c : ℕ) (p : Paused G β) : Prop :=
  ∃ rest, MirrorEH K s c p rest ∧ RestQuiet rest ∧
    ∀ m (H : Here G), ∃ v H', ((rest (.last m)).run H).run = pure (.ok (v, H')) ∧ (out v).getD [] = m

theorem JoinedH.reply (hX : Fits k X) {out : β → Option Bytes} {s : OnState G} {c : ℕ} {p : Paused G β}
    (hJ : JoinedH k.K out s c p) (hh : Linking.Helper p.H.l.task p.H.l.party) (h0 : CoreBare s) (common private' : Bytes) (n : ℕ) (h : Host) (a : Option (Option Bytes))
    (f : Feed) (hH : HostIs k h p.H.l.party (s.1.2.2, s.2) f) (hfeed : f.u.length = 3) (hcalls : h.calls + 4 < 2 ^ 64) :
    Agree k out p.H.l.task.attempts h (fun s' p' => JoinedH k.K out s' c p')
      (fun s' _ _ => ∃ l, s'.1.1.links[c]? = some l ∧ l.isOpen = false)
      (wireAt k X ch (.reply c common private') s.1.1 (s.1.2.2, s.2) f)
      (next X (p.prog (some (common, private', n))) ⟨[], some h, [], none, a, false⟩) := by
  obtain ⟨rest, m, hq, hR⟩ := hJ
  exact (reply_early_helper k X ch hX m hh out hR common private' n h a f hH hfeed hcalls h0.1).lift (fun _ => rfl)
    (fun _ m' => ⟨rest, m', hq, hR⟩) fun _ _ u => u

theorem JoinedH.points (hX : Fits k X) {out : β → Option Bytes} {s : OnState G} {c : ℕ} {p : Paused G β}
    (hJ : JoinedH k.K out s c p) (common private' : Bytes) (n : ℕ) (h : Host) (a : Option (Option Bytes)) (f : Feed)
    (hH : HostIs k h p.H.l.party (s.1.2.2, s.2) f) (hfeed : f.u.length = 3) :
    PointsIn X (p.prog (some (common, private', n))) ⟨[], some h, [], none, a, false⟩
      (wireAtT k X ch (.reply c common private') s.1.1 (s.1.2.2, s.2) f).2 := by
  obtain ⟨rest, m, q, -⟩ := hJ
  exact reply_early_points_all0 X k ch hX m.zero common private' n h a f hH hfeed fun e H l u => (q X e H l u).1

theorem JoinedH.stores {out : β → Option Bytes} {d : Duty G} {s : OnState G} {c : ℕ} {p : Paused G β}
    (hJ : JoinedH k.K out s c p) (common private' : Bytes) (n : ℕ) (h : Host) (a : Option (Option Bytes)) (f : Feed) :
    Filed X d s (joined (wireAt k X ch (.reply c common private') s.1.1 (s.1.2.2, s.2) f).2.1) c p common h
      (next X (p.prog (some (common, private', n))) ⟨[], some h, [], none, a, false⟩) := by
  obtain ⟨rest, m, q, -⟩ := hJ
  exact Filing.early_filed0 common private' n h f a m.zero q

variable {view : β → Ending} {d : Duty G} {s : OnState G} {c : ℕ} {p : Paused G β}
variable (hX : Fits k X) (hL : Joined k.K view d s c p) (h0 : CoreBare s) (common private' : Bytes) (n : ℕ) (h : Host) (f : Feed)
  (hH : HostIs k h p.H.l.party (s.1.2.2, s.2) f) (hfeed : f.u.length = 3) (hcalls : h.calls + 4 < 2 ^ 64)
include hX hL h0 hH hfeed hcalls
theorem Joined.fineAll (hk : p.H.l.task.slots ≠ 0) :
    FineAll X c p common private' n h (wireAt k X ch (.reply c common private') s.1.1 (s.1.2.2, s.2) f) := by
  rcases hL with ⟨_, _, m, e, -, _, x, y⟩ | ⟨_, _, _, _, m, -⟩
  · exact reply_early_fine_packed k X ch hX m x (by rw [e]; rfl) _ (fun u => (y u).1) common private' n h f hH hfeed hcalls h0.1 hk
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, hLI, -⟩ := m
    exact absurd hLI.k0 hk
theorem Joined.reply_packed (a : Option (Option Bytes)) (hk : p.H.l.task.slots ≠ 0) :
    Agree k (outOf view) p.H.l.task.attempts h (fun s' p' => Joined k.K view d s' c p') (ReadyAt view c)
      (wireAt k X ch (.reply c common private') s.1.1 (s.1.2.2, s.2) f)
      (next X (p.prog (some (common, private', n))) ⟨[], some h, [], none, a, false⟩) := by
  have ready {γ : Type} {fin : γ → PostCommit G (Option ReadyBatch)} {rest keep s' v H'} (y : EndsBy view keep fin rest)
      (e : EndsAt fin rest c keep s' v H') : ReadyAt view c s' v H' := fun z kp hz => by
    obtain ⟨e0, Hb, a, b⟩ := e
    obtain ⟨rfl, rfl, w, u, t⟩ := y.2 _ _ _ _ z kp a hz
    exact b w _ u t
  have hF := (Joined.fineAll k X ch hX hL h0 common private' n h f hH hfeed hcalls hk).2
  rcases hL with ⟨rest, share, m, e, q, tail, x, y⟩ | ⟨_, _, _, _, m, -⟩
  · refine (reply_early' k X ch hX m x (by rw [e]; rfl) _ (fun u => (y u).1) common private' n h a f hH hfeed hcalls h0.1).lift
      (fun _ => rfl) (fun p' m' => m'.imp (fun m' => ⟨rest, share, m', ?_⟩) fun ⟨keep, m'⟩ => ⟨_, keep, _, _, m', y keep⟩)
      fun _ _ ⟨_, u⟩ => ready (y _) u
    obtain ⟨l, _, _, _, _, hl, hS, r⟩ := m'
    obtain ⟨e2, -, ⟨e1, -⟩ | ⟨-, -, -, hright⟩⟩ := hF l hl r.2.2.2.2.2.2.2.2.2.2.1
    · obtain ⟨new, u, v⟩ := wire_recs k X ch s (.reply c common private') f
      obtain ⟨l₀, _, _, _, _, hl₀, -, -, at', -⟩ := m
      rw [← hS.t, ← hS.party, e1, e2]
      exact ⟨share_grows u e (by rw [v fun ⟨_, _, a, b⟩ => by rw [hl₀] at a; cases a; rw [at'] at b; cases b]; nofun), q, tail, x, y⟩
    · simp [r.2.1] at hright
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, hLI, -⟩ := m
    exact absurd hLI.k0 hk
end Refine.MoulinMajorityFull
