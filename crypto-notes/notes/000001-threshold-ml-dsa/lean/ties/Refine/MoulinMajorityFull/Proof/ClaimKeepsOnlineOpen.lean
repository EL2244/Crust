import Refine.MoulinMajorityFull.Proof.ClaimKeepsOnlineGate
import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyRelay
import Refine.MoulinMajorityFull.Proof.ClaimKeepsStartHedge
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {β : Type} {X : Tables}

def onlineAfter (s : St G) (h : Party G) (p : Proc G) (b : Handle) (rd : ReadyOf G) (ts m : Bytes) : Option Bytes → Shown × St G
  | some msg => let n := p.started + 1
    (.started (some (p.number, n)) (leaving msg), { s.put h { p with
      runs := (n, { c := s.links, party := rd.party, kind := 5, owner := b.2, parts := rd.parts, msg := m, attempts := ts.length - 1, named := rd.named, slots := rd.slots, w := rd.w, passed := rd.passed }) :: p.runs,
      started := n } with links := s.links + 1 })
  | none => (no, s)

theorem online_wp_open {k : Kit G} {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {s : St G} {h : Party G} {p : Proc G}
    {c : ℕ} {b : Handle} {o : Bytes} (d : Hosts G) (b0 : Lower k last) (l0 : List Point) (rd : ReadyOf G) (rid ts m : Bytes)
    (h1 : (if p.dead ∨ b.1 ≠ p.number then none else p.ready.lookup b.2) = some rd) (h2 : decodeParts o = some [rid, ts, m])
    (h3 : rd.sid = rid ∧ (rd.named, m) ∈ p.approved) (τ : Trace G) (hτ : d.traces[rd.c]? = some τ)
    (hneed : τ.live = true ∧ τ.joins = false ∧ (k.host τ.party, τ.r.name, m) ∈ d.approved) :
    WpRun k last X (s.sign h p c b o) (d, b0, l0) fun r z' => ∃ q y b3 l3,
      LowerAct k last X (.sign rd.c o) (b0.hedged p.hedge c, l0 ++ q) y (b3, l3) ∧
      z' = ({ d with opened := (τ.party, m) :: d.opened, traces := if Option.isSome y then d.traces ++ [τ] else d.traces }, b3, l3) ∧
      r = onlineAfter s h p b rd ts m y := by
  unfold St.sign
  simp only [h1, h2]
  rw [wpRun_bind]
  unfold approvalRead hashing
  rw [wpRun_map, wpRun_map, wpRun_real]
  rintro r1 ⟨d1, b1, l1⟩ hg
  obtain ⟨-, rfl, rfl, q, rfl⟩ := gateRun_fn hg
  rw [if_pos h3, wpRun_bind, wpRun_real]
  rintro r2 ⟨d2, b2, l2⟩ hh
  obtain ⟨rfl, rfl, rfl⟩ := gateRun_hedged hh
  rw [wpRun_bind, wpRun_real]
  rintro y ⟨d3, b3, l3⟩ hw
  obtain ⟨hl, rfl⟩ := gateRun_online τ rid ts m hτ (by rw [h2]) hneed hw
  cases y with
  | some msg => rw [wpRun_pure]; exact ⟨q, some msg, b3, l3, hl, rfl, rfl⟩
  | none => rw [wpRun_pure]; exact ⟨q, none, b3, l3, hl, rfl, rfl⟩
theorem decodeParts_part_le {d : Bytes} {l : List Bytes} (h : decodeParts d = some l) {x : Bytes} (hx : x ∈ l) :
    x.length ≤ d.length := by
  unfold decodeParts at h
  split_ifs at h with he
  cases h
  rw [← he.choose_spec]
  rw [encode_form, List.length_flatMap]
  refine le_trans ?_ (List.le_sum_of_mem (List.mem_map.2 ⟨x, hx, rfl⟩))
  simp only [List.length_cons, List.length_append, List.length_reverse]
  omega

end Refine.MoulinMajorityFull
