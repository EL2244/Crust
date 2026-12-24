import Refine.MoulinMajorityFull.Proof.ClaimKeepsOnlineOpen
import Refine.MoulinMajorityFull.Proof.ClaimUnsignedCoreFed
open Refine.MoulinMajorityFull.Opening Moulin.Proof.Box MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
open Refine.MoulinMajorityFull.Opening (WireP WireQ)
variable {G : Setup} {α β : Type}

theorem gateRun_online_none {k : Kit G} {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {X : Tables} {c : ℕ} {o : Bytes}
    {d d' : Hosts G} {b b' : Lower k last} {l l' : List Point} {r : ByteMove.Reply (G := G) (.sign c o)}
    (hn : ¬ ∃ τ a a' m, d.traces[c]? = some τ ∧ decodeParts o = some [a, a', m] ∧ τ.live = true ∧ τ.joins = false ∧
      (k.host τ.party, τ.r.name, m) ∈ d.approved)
    (h : GateRun k last X (.inl (.inr (.sign c o))) (d, b, l) r (d', b', l')) : r = none ∧ b' = b := by
  have W : WpA (LowerAct k last X) (Approvals.act k (ByteMove.sign c o)) d (b, l) fun r' _ z'' => r' = none ∧ z''.1 = b := by
    simp only [Approvals.act]
    rw [wpA_get_bind]
    split
    · next _ τ a a' m heq =>
      simp only [Prod.mk.injEq] at heq
      obtain ⟨hτ, hdec⟩ := heq
      rw [wpA_bind, wpA_need]
      refine ⟨fun hc => absurd ⟨τ, a, a', m, hτ, hdec, hc.1, by simpa using hc.2.1, hc.2.2⟩ hn, fun _ => ⟨rfl, rfl⟩⟩
    · rw [wpA_failure]; exact ⟨rfl, rfl⟩
  exact W r d' (b', l') h

theorem online_wp_none {k : Kit G} {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {X : Tables} {s : St G} {h : Party G}
    {p : Proc G} {c : ℕ} {b : Handle} {o : Bytes} (d : Hosts G) (b0 : Lower k last) (l0 : List Point) (rd : ReadyOf G)
    (rid ts m : Bytes) (h1 : (if p.dead ∨ b.1 ≠ p.number then none else p.ready.lookup b.2) = some rd)
    (h2 : decodeParts o = some [rid, ts, m]) (h3 : rd.sid = rid ∧ (rd.named, m) ∈ p.approved)
    (hn : ¬ ∃ τ a a' m', d.traces[rd.c]? = some τ ∧ decodeParts o = some [a, a', m'] ∧ τ.live = true ∧ τ.joins = false ∧
      (k.host τ.party, τ.r.name, m') ∈ d.approved) :
    WpRun k last X (s.sign h p c b o) (d, b0, l0) fun _ z' => z'.2.1 = b0.hedged p.hedge c := by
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
  obtain ⟨rfl, rfl⟩ := gateRun_online_none hn hw
  rw [wpRun_pure]

variable (k : Kit G) (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (X : Tables)

def OnlineP {N : ℕ} {fin : α → St G → Dn G β} {out : β → D G (Bool × Win)} (t : Beside k N fin out last) (h : Party G)
    (b : Handle) (o : Bytes) (r : Shown) (τ : Tag G) : Prop :=
  (∃ r' y, r = .started (some r') y) ∧ ∃ p rd, t.st.procs h = some p ∧ b.1 = p.number ∧ p.dead = false ∧
    p.ready.lookup b.2 = some rd ∧ OnlineAt t.below.1.1 t.state rd.c o τ.2.1 (decodeParts o |>.getD [] |>.getD 2 []) (some τ.1)
def OnlineQ {N : ℕ} {fin : α → St G → Dn G β} {out : β → D G (Bool × Win)} (t : Beside k N fin out last) (h : Party G)
    (b : Handle) (o : Bytes) (y : ℕ × Transcript G × Bytes × Bytes) : Prop :=
  ∃ p rd, t.st.procs h = some p ∧ b.1 = p.number ∧ p.dead = false ∧ p.ready.lookup b.2 = some rd ∧
    OnlineAt t.below.1.1 t.state rd.c o y.2.1 y.2.2.1 none ∧ Opening.KeyAt t.below.1.1 t.state rd.c y

theorem fed_open_online (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win)) (h : Party G) (b : Handle)
    (o : Bytes) (f : Fault) (c : ℕ) (u : Fin 3 → Sixty) (t : Beside k N fin out last) (hc : WaitsClean t.state) :
    ∀ res ∈ ((fedQ k N fin out last).step X (.ask h (.openSigning b o) f c) u t).support,
      WaitsClean (Beside.state (k := k) (N := N) res.2.1) ∧
      OpenNew t.state (Beside.state (k := k) (N := N) res.2.1) (OnlineP k last t h b o res.1) (OnlineQ k last t h b o) := by
  intro res hres
  by_cases hw : OnlineStarts k N t.st h b o
  swap
  · have v := fed_open_unstarted k last X N fin out h b o f c u t hc hw res hres
    exact ⟨v.1, v.2.mono (fun _ h => h.elim) fun _ h => h.elim⟩
  obtain ⟨s', d', b', hpath, e⟩ := fed_path k N fin out last X _ u t res hres
  rw [e]
  obtain ⟨p, rd, rid, ts, m, hp, hpass, hdead, hnum, hl, h2, h3r, h3a⟩ := hw
  change Approvals.Path _ (t.st.ask k N h (.openSigning b o) f c) _ _ _ at hpath
  unfold St.ask at hpath
  rw [hp] at hpath
  dsimp only at hpath
  split_ifs at hpath with hcond
  swap
  · obtain ⟨-, e2⟩ := hpath
    obtain ⟨-, rfl, -⟩ := Prod.mk.inj e2 |>.imp id fun x => Prod.mk.inj x
    exact ⟨hc, OpenNew.refl _ _ _⟩
  have h1 : (if ({ p with calls := p.calls + 1 } : Proc G).dead ∨ b.1 ≠ ({ p with calls := p.calls + 1 } : Proc G).number
      then none else ({ p with calls := p.calls + 1 } : Proc G).ready.lookup b.2) = some rd := by
    rw [if_neg (by simp [hdead, hnum])]; exact hl
  by_cases hneed : ∃ τ a a' m', t.held.traces[rd.c]? = some τ ∧ decodeParts o = some [a, a', m'] ∧ τ.live = true ∧
      τ.joins = false ∧ (k.host τ.party, τ.r.name, m') ∈ t.held.approved
  · obtain ⟨τ, a, a', m', hτ, hdec', hlive, hj, happ⟩ := hneed
    have hmm : m' = m := by rw [h2] at hdec'; simp at hdec'; exact hdec'.2.2.symm
    subst hmm
    obtain ⟨q, y, b3, l3, hla, hz, hr⟩ := online_wp_open (X := X) (s := t.st.put h { p with calls := p.calls + 1 }) (c := c)
      t.held (feedBelow t u) [] rd rid ts m' h1 h2 ⟨h3r, h3a⟩ τ hτ ⟨hlive, hj, happ⟩ _ _ hpath
    obtain ⟨-, rfl, -⟩ : d' = _ ∧ b' = b3 ∧ res.2.2 = l3 := by simpa only [Prod.mk.injEq] using hz
    have v := lowerAct_open k last X (.sign rd.c o) ((feedBelow t u).hedged p.hedge c) _ y b' l3 hla hc
    refine ⟨v.1, v.2.mono (fun τ' hP => ⟨?_, p, rd, hp, hnum, hdead, hl, hP.2⟩) fun y' hQ => ⟨p, rd, hp, hnum, hdead, hl, hQ⟩⟩
    obtain ⟨msg, rfl⟩ := Option.isSome_iff_exists.1 hP.1
    simp only [onlineAfter, Prod.mk.injEq] at hr
    exact ⟨_, _, hr.1⟩
  · have hz := online_wp_none (X := X) (s := t.st.put h { p with calls := p.calls + 1 }) (c := c) t.held (feedBelow t u) []
      rd rid ts m h1 h2 ⟨h3r, h3a⟩ hneed _ _ hpath
    simp only at hz
    subst hz
    exact ⟨hc, OpenNew.refl _ _ _⟩
end Refine.MoulinMajorityFull
