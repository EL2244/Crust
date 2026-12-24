import MoulinMajority.Sealed.Identify.Proof.FindHitBase
import MoulinMajority.Sealed.Proof.CoreFrame
import MoulinMajority.Proof.Findings.FamilyJoin
/-! # A ripe shot names a doomed session of the game -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Hit
open Classical Finset Function Common Common.Threshold MoulinMajority.Sealed.Core
open MoulinMajority.Sessions (types Batch mine)
open MoulinMajority.Find (BadOf totalsOf)
open Shared.Games Moulin.Proof
variable {G : Setup} {V : Type} {D : Form G V} {w : Core.Both D} {m : ℕ} {t : Task G} {rid : Dig}

/-- While a signer has taken no reply to round 2, the run of the game of each honest party that dealt waits for this reply. -/
theorem waiting (J : w.Inv m) (A : Core.Apart w.s.seen) {g j : Party G} (hg : g ∈ t.signers \ G.corrupt) (quiet : 1 ∉ ages w.S.log g rid)
    {x v} (at' : w.At j t x v []) (e : x.rid = rid) (kn : w.Known t x) {b} (hb : (w.A t x []).2.batch = some b) :
    ∃ root, w.B.roots.lookup rid = some (t, root) ∧ ∃ a ∈ w.z.1.runs, a.party = j ∧ a.transcript.sid = some (sidOf t root rid) ∧
      a.transcript.past.length = 1 ∧ a.wait.isSome ∧ w.z.1.own a = b.own := by
  obtain ⟨xi, hj, ad, tie⟩ := at'
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 ((J.runs.dealt _).1 kn.1)
  rw [e, xi] at hp
  obtain ⟨t', root, x', v', H, rt, -, at', e', -, rest⟩ := J.runs.base _ _ _ hp
  obtain rfl : t' = t := (at'.2.2.2.rid A tie (e'.trans e.symm)).1
  have g' := mem_sdiff.1 hg
  have free : w.B.failed.lookup (rid, j) = none := by
    rcases u : w.B.failed.lookup (rid, j) with _ | κ
    · rfl
    obtain ⟨-, t₁, n₁, s₁, -, -, -, wh⟩ := J.records.failed _ _ _ u
    obtain ⟨n₂, -, s₂, -⟩ := tie.named
    rw [e] at s₂
    obtain rfl : t₁ = t' := (Hashed.rid.inj (A.eq s₁ s₂)).1
    obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 (wh g (mem_sdiff.2 ⟨signers_sub g'.1, g'.2⟩))
    obtain ⟨_, _, _, _, -, -, -, -, -, -, -, -, aged, -⟩ := J.records.fail _ _ _ hf
    exact (quiet (aged 1 (by omega))).elim
  obtain ⟨op, sent, -, rest⟩ := rest free
  obtain rfl : H = [] := op.resolve_right fun wh => by
    obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 (wh g (mem_sdiff.2 ⟨(show t'.signers ⊆ _ by unfold taggers; split; exacts [subset_rfl, signers_sub]) g'.1, g'.2⟩))
    obtain ⟨_, x₁, _, _, a₁, -, -, -, -, aged, -⟩ := J.records.view _ _ _ hf
    rw [(a₁.2.2.2.across A at'.2.2.2).2.1, e'] at aged
    exact quiet (aged 1 (by simp))
  have lock : 16 ≤ lockAt t' := by unfold lockAt; split <;> omega
  split_ifs at rest with rd
  · obtain ⟨r, _, _, -, y, -⟩ := rest
    have := (ready_stage (at'.1.symm ▸ at'.2.2.1) sent y).1
    simp only [List.length_nil] at this; omega
  have same : w.A t' x' [] = w.A t' x [] := by
    show batchAt D w.g w.K w.S.recs t' x' [] = batchAt D w.g w.K w.S.recs t' x []
    simp only [batchAt, at'.1, xi, e, e']
  have own := (owned_at (D := D) (g := w.g) (K := w.K) (recs := w.S.recs) (t := t') (x := x) (H := []) (xi.symm ▸ ad)).1 b hb
  rw [same] at rest
  have sent' : w.Sent t' x [] := by obtain ⟨y, u⟩ := sent; exact ⟨y, (congrArg (·.1.1) same).symm.trans u⟩
  rcases (stage_at (D := D) (g := w.g) (K := w.K) (xi.symm ▸ ad) []).2 with ⟨-, p₀, a, s, k, ba, tr, wt, -⟩ | ⟨l, -⟩ | ⟨l, -⟩ | ⟨n, -⟩
  · obtain rfl : a = b := Option.some.inj (ba.symm.trans hb)
    have mir := rest.2.1
    simp only [Mirror, show (w.A t' x []).2.phases 0 = none from p₀, hb] at mir
    obtain ⟨-, a', ma, pa, ta, -, wa, oa, -⟩ := mir
    refine ⟨root, rt, a', List.mem_of_getElem? ma, pa.trans (own.trans xi), ?_, ?_, by rw [wa, wt]; rfl, oa⟩
    · rw [ta, tr]; rfl
    · rw [ta, tr]; rfl
  · simp only [List.length_nil] at l; omega
  · simp only [List.length_nil] at l; omega
  · obtain ⟨y, u⟩ := sent'; exact (n y u).elim

theorem carried : Carried := fun G V D w m s _ J A ⟨_, hb, few, ⟨g, hg, quiet⟩, b, procs, bad⟩ => by
  have each' (j) (hj : j ∈ s.t.parties \ G.corrupt) : ∃ root, w.B.roots.lookup s.h.rid = some (s.t, root) ∧ ∃ a ∈ w.z.1.runs, a.party = j ∧
      a.transcript.sid = some (sidOf s.t root s.h.rid) ∧ a.transcript.past.length = 1 ∧ a.wait.isSome ∧ w.z.1.own a = (b j).own := by
    obtain ⟨a, pa, live, ta, ra, da, ba⟩ := procs j hj
    rcases J.procs j (mem_sdiff.1 hj).2 (s.c j) with ⟨u, -⟩ | ⟨a₁, a', u, -, -, -, -, ok⟩
    · cases u.symm.trans pa
    obtain rfl : a₁ = a := Option.some.inj (u.symm.trans pa)
    rcases ok (.inl live) with e | ⟨H, at', -, kn, past, -, mem⟩
    · rw [e] at ba; cases ba
    obtain rfl : H = [] := by
      simp only [Proc.depth, ba, Option.isSome_some, if_true, past, List.length_map] at da
      exact List.length_eq_zero_iff.1 (by omega)
    have hb' : (w.A a₁.t (a₁.sown j) []).2.batch = some (b j) := mem.elim (fun u => u.1 ▸ ba) fun u => u.2.2.1 ▸ ba
    rw [ta] at at' kn hb'
    exact waiting J A hg quiet at' ra kn hb'
  have g' := mem_sdiff.1 hg
  obtain ⟨root, rt, -⟩ := each' g (mem_sdiff.2 ⟨signers_sub g'.1, g'.2⟩)
  have all (j) : ∃ a : PrepRun G, j ∈ s.t.parties \ G.corrupt → a ∈ w.z.1.runs ∧ a.party = j ∧ a.transcript.sid = some (sidOf s.t root s.h.rid) ∧
      a.transcript.past.length = 1 ∧ a.wait.isSome ∧ w.z.1.own a = (b j).own := by
    by_cases hj : j ∈ s.t.parties \ G.corrupt
    · obtain ⟨root', rt', a, u⟩ := each' j hj
      obtain rfl : root' = root := (Prod.mk.inj (Option.some.inj (rt'.symm.trans rt))).2
      exact ⟨a, fun _ => u⟩
    · obtain ⟨_, -, a, -⟩ := each' g (mem_sdiff.2 ⟨signers_sub g'.1, g'.2⟩)
      exact ⟨a, fun u => (hj u).elim⟩
  choose a ha using all
  refine ⟨s.t, root, rt, hb, few, a, fun j hj => ⟨(ha j hj).1, (ha j hj).2.1, (ha j hj).2.2.1, (ha j hj).2.2.2.1, (ha j hj).2.2.2.2.1⟩, ?_⟩
  have hn : s.t.receivers = ∅ := by obtain ⟨-, S, key, K, e⟩ := hb; rw [e]; rfl
  show BadOf s.t (totalsOf s.t _)
  rw [Find.totalsOf_congr hn (o' := fun j => { (b j).own with received := Split.handedAt s j }) fun j hj => by rw [(ha j hj).2.2.2.2.2]]
  exact bad
end MoulinMajority.Sealed.Identify.Hit
