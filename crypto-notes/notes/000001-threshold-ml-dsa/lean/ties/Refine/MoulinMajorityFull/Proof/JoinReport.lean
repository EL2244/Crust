import Refine.MoulinMajorityFull.Proof.JoinLinkedActs
import Refine.MoulinMajorityFull.Proof.JoinReportCore
import Refine.MoulinMajorityFull.Proof.JoinReportSpec
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common Refine.MoulinMajorityFull.Msg Refine.MoulinMajorityFull.Wired
variable {G : Setup} {β : Type} (k : Kit G) (X : Tables) (ch : Pick)

variable {view : β → Ending} {d : Duty G} {s : OnState G} {c : ℕ} {p : Paused G β} (hL : Joined k.K view d s c p)
  (common private' : Bytes) (f : Feed) {key : KeyInfo}
theorem Joined.mirror' {K : Kem} (h : Joined K view d s c p) : (∃ rest, MirrorE K s c p rest) ∨ ∃ (γ : Type) (keep : OutputShares)
    (fin : γ → PostCommit G (Option ReadyBatch)) (rest : Last γ → Run G β), MirrorL K s c p keep (serve d keep) fin rest :=
  h.imp (fun ⟨r, _, m, _⟩ => ⟨r, m⟩) fun ⟨γ, keep, fin, r, m, _⟩ => ⟨γ, keep, fin, r, m⟩
include hL
theorem Joined.stored (h0 : CoreBare s) {j share} :
    let s' := joined (wireAt k X ch (.reply c common private') s.1.1 (s.1.2.2, s.2) f).2.1
    s'.1.2.2.2.stored = (j, key, share) :: s.1.2.2.2.stored → (Awaits s' c key ∧ KeepsOf p.H.l.task key) ∧
      cut (2944, 1280) share = share := by
  intro s' u
  rcases hL.mirror' with ⟨rest, m⟩ | ⟨γ, keep, fin, rest, m⟩
  · obtain ⟨l, e, _, _, _, hl, -, -, hat, -⟩ := m
    have := Cored.wire_same (k := k) (X := X) (ch := ch) s (.reply c common private') f fun ⟨_, _, a, b⟩ => by
      rw [hl] at a; cases a; rw [hat] at b; cases b
    exact absurd (u.symm.trans this) (List.cons_ne_self _ _)
  rcases Reporting.late_cases (X := X) (ch := ch) m common private' 0 ⟨0, [], 0, 0, 0, true, fun _ => none, fun _ => true⟩ f none with
    ⟨v, -⟩ | ⟨l, e, ar, kf, r, lst, l', -, -, ha, hw, -, task, hl', at', z⟩
  · exact absurd (u.symm.trans v) (List.cons_ne_self _ _)
  obtain ⟨o, a', k', x⟩ := Reporting.settle_stored (X := X) (kf r lst) (h0.2 ar (List.mem_of_getElem? ha) kf hw r lst) _
    (List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1) (z ▸ u)
  exact ⟨⟨⟨l', e, a', k', hl', at', (congrArg (·.runs[e]?) z).trans x.1, x.2⟩, task ▸ o.1⟩, o.2⟩
theorem Joined.awaits (h0 : CoreBare s) {j share} :
    let s' := joined (wireAt k X ch (.reply c common private') s.1.1 (s.1.2.2, s.2) f).2.1
    s'.1.2.2.2.stored = (j, key, share) :: s.1.2.2.2.stored → Awaits s' c key ∧ KeepsOf p.H.l.task key :=
  fun u => (Joined.stored k X ch hL common private' f h0 u).1
theorem Joined.share_cut (h0 : CoreBare s) {j share} :
    let s' := joined (wireAt k X ch (.reply c common private') s.1.1 (s.1.2.2, s.2) f).2.1
    s'.1.2.2.2.stored = (j, key, share) :: s.1.2.2.2.stored → cut (2944, 1280) share = share :=
  fun u => (Joined.stored k X ch hL common private' f h0 u).2
theorem Joined.reports (hS : Awaits s c key) (n : ℕ) (h : Host) (a : Option (Option Bytes)) {v L}
    (e : next X (p.prog (some (common, private', n))) ⟨[], some h, [], none, a, false⟩ = .done (.ok v) L) :
    (p.H.l.party, key) ∈ (joined (wireAt k X ch (.reply c common private') s.1.1 (s.1.2.2, s.2) f).2.1).1.2.2.2.reports := by
  obtain ⟨l₀, e₀, a₀, k₀, h1, h2, h3, h4, h5⟩ := hS
  rcases hL.mirror' with ⟨rest, m⟩ | ⟨γ, keep, fin, rest, m⟩
  · obtain ⟨l, e, _, _, _, hl, -, -, hat, -⟩ := m
    rw [h1] at hl; cases hl; rw [h2] at hat; cases hat
  rcases Reporting.late_cases (X := X) (ch := ch) m common private' n h f a with
    ⟨-, v⟩ | ⟨l, e', ar, kf, r, lst, l', hl, hat, ha, hw, seat, -, -, -, z⟩
  · exact absurd e (v _ _)
  rw [h1] at hl; cases hl; rw [h2] at hat; cases hat; rw [h3] at ha; cases ha; rw [h4] at hw; cases hw
  obtain ⟨k', u⟩ := h5 r lst
  rw [z, u, ← seat]
  exact Reporting.settle_reports (a := { a₀ with wait := none, transcript := _ })
    (List.getElem?_set_self (List.getElem?_eq_some_iff.1 h3).1) key k'
end Refine.MoulinMajorityFull
