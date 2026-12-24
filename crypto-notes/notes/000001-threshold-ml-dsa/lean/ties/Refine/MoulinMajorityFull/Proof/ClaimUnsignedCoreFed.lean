import Refine.MoulinMajorityFull.Proof.ClaimKeepsRunWire
import Refine.MoulinMajorityFull.Proof.ClaimUnsignedCoreOnline
import Refine.MoulinMajorityFull.Proof.ClaimUnsignedCoreRelay
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
open Refine.MoulinMajorityFull.Opening (WireP WireQ wire_open)
variable {G : Setup} {α β γ : Type}

theorem path_keepsA {Q σ : Type} {R : Q → Type} {act : (x : Q) → σ → R x → σ → Prop} {A : Q → Prop} {I : σ → Prop}
    (hI : ∀ x z r z', A x → act x z r z' → I z → I z') {p : Prog Q R γ} (hA : AsksOnly A p) {z z' : σ} {b : γ}
    (hp : Approvals.Path act p z b z') (h : I z) : I z' := by
  induction p generalizing z with
  | ret a => obtain ⟨-, rfl⟩ := hp; exact h
  | draw _ k ih => obtain ⟨c, hc⟩ := hp; exact ih c (hA c) hc h
  | ask x k ih => obtain ⟨y, z1, ha, hc⟩ := hp; exact ih y (hA.2 y) hc (hI x z y z1 hA.1 ha h)

variable (k : Kit G) (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (X : Tables)

abbrev coreOf (b : Lower k last) : State G := b.1.2.2.2

theorem lowerAct_open (x : ByteMove G) (b : Lower k last) (l : List Point) (r : x.Reply) (b' : Lower k last) (l' : List Point)
    (h : LowerAct k last X x (b, l) r (b', l')) (hc : WaitsClean (coreOf k last b)) :
    WaitsClean (coreOf k last b') ∧
      OpenNew (coreOf k last b) (coreOf k last b') (WireP b.1.1 (coreOf k last b) x r) (WireQ b.1.1 (coreOf k last b) x) := by
  obtain ⟨ch, -, pts, hby, -⟩ := lowerAct_by k last X x b l r b' l' h
  have e := lowerBy_wireAt' k last X ch x b 0
  rw [hby] at e
  obtain ⟨e1, e2⟩ := e
  have u := wire_open (k := k) (X := X) (ch := fun n _ p => ch n p) x b.1.1 (b.1.2.2, b.2.1.1, b.2.2) ⟨b.2.1.2, 0⟩ hc
  simp only at e1 e2
  subst e1 e2
  exact u

theorem wireP_nw {w : Wires G} {s : State G} {x : ByteMove G} (hx : NoOnlineR x) (r : x.Reply) (τ : Tag G) : ¬ WireP w s x r τ := by
  cases x with
  | sign c d => exact absurd rfl (hx c d)
  | _ => exact id
theorem wireQ_nw {w : Wires G} {s : State G} {x : ByteMove G} (hx : NoOnlineR x) (y) : ¬ WireQ w s x y := by
  cases x with
  | sign c d => exact absurd rfl (hx c d)
  | _ => exact id

theorem gateRun_open (y : Call G ⊕ Empty) (hy : RNW y) (z : Hosts G × Lower k last × List Point) (r)
    (z' : Hosts G × Lower k last × List Point) (h : GateRun k last X y z r z') (hc : WaitsClean (coreOf k last z.2.1)) :
    WaitsClean (coreOf k last z'.2.1) ∧ OpenNew (coreOf k last z.2.1) (coreOf k last z'.2.1) (fun _ => False) (fun _ => False) := by
  rcases y with y | e
  · have hnw : DutyNW y := by
      rcases y with w | x
      · exact fun c d e => by cases e
      · exact fun c d e => hy c d (by cases e; rfl)
    refine path_keepsA (I := fun b : Lower k last × List Point => WaitsClean (coreOf k last b.1) ∧
      OpenNew (coreOf k last z.2.1) (coreOf k last b.1) (fun _ => False) (fun _ => False)) ?_ (answer_nw k y hnw z.1) h
      ⟨hc, OpenNew.refl _ _ _⟩
    rintro x ⟨b1, l1⟩ r2 ⟨b2, l2⟩ hx ha ⟨i, m⟩
    have u := lowerAct_open k last X x b1 l1 r2 b2 l2 ha i
    exact ⟨u.1, m.trans (u.2.mono (fun τ p => wireP_nw hx r2 τ p) fun q p => wireQ_nw hx q p)⟩
  · exact e.elim

theorem fed_open (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win)) (x : Move G)
    (hx : ∀ h b o f c, x ≠ .ask h (.openSigning b o) f c) (u : Fin 3 → Sixty) (t : Beside k N fin out last) (hc : WaitsClean t.state) :
    ∀ res ∈ ((fedQ k N fin out last).step X x u t).support, WaitsClean (Beside.state (k := k) (N := N) res.2.1) ∧
      OpenNew t.state (Beside.state (k := k) (N := N) res.2.1) (fun _ => False) (fun _ => False) := by
  intro res hres
  obtain ⟨s', d', b', hpath, e⟩ := fed_path k N fin out last X x u t res hres
  rw [e]
  exact (path_keepsA (I := fun z : Hosts G × Lower k last × List Point => WaitsClean (coreOf k last z.2.1) ∧
      OpenNew t.state (coreOf k last z.2.1) (fun _ => False) (fun _ => False))
    (fun y z r z' hy ha i => let u := gateRun_open k last X y hy z r z' ha i.1; ⟨u.1, i.2.trans u.2⟩)
    (relay_nw k N fin x hx t.st) hpath ⟨hc, OpenNew.refl _ _ _⟩)

def OnlineStarts (k : Kit G) (N : ℕ) (s : St G) (h : Party G) (b : Handle) (o : Bytes) : Prop :=
  ∃ p rd rid ts m, s.procs h = some p ∧ s.Passes k N h p (.openSigning b o) ∧ p.dead = false ∧ b.1 = p.number ∧
    p.ready.lookup b.2 = some rd ∧ decodeParts o = some [rid, ts, m] ∧ rd.sid = rid ∧ (rd.named, m) ∈ p.approved

theorem online_ask_nw (N : ℕ) (s : St G) (h : Party G) (b : Handle) (o : Bytes) (f : Fault) (c : ℕ)
    (hn : ¬ OnlineStarts k N s h b o) : AsksOnly (RNW (G := G)) (s.ask k N h (.openSigning b o) f c) := by
  unfold St.ask
  cases hp : s.procs h with
  | none => trivial
  | some p =>
    dsimp only
    split_ifs with hpass
    · show AsksOnly _ ((s.put h { p with calls := p.calls + 1 }).sign h { p with calls := p.calls + 1 } c b o)
      unfold St.sign
      split
      · next rd rid ts m hm1 hm2 =>
        refine asksOnly_bind _ _ (rn_approvalRead _ _) fun _ => ?_
        split_ifs with hc
        · exfalso
          apply hn
          split_ifs at hm1 with hd
          simp only [not_or, not_not] at hd
          exact ⟨p, rd, rid, ts, m, hp, hpass.1, by simpa using hd.1, hd.2, hm1, hm2, hc.1, hc.2⟩
        · exact rn_pure
      · exact rn_pure
    · exact rn_pure

theorem fed_open_unstarted (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win)) (h : Party G) (b : Handle)
    (o : Bytes) (f : Fault) (c : ℕ) (u : Fin 3 → Sixty) (t : Beside k N fin out last) (hc : WaitsClean t.state)
    (hn : ¬ OnlineStarts k N t.st h b o) :
    ∀ res ∈ ((fedQ k N fin out last).step X (.ask h (.openSigning b o) f c) u t).support, WaitsClean (Beside.state (k := k) (N := N) res.2.1) ∧
      OpenNew t.state (Beside.state (k := k) (N := N) res.2.1) (fun _ => False) (fun _ => False) := by
  intro res hres
  obtain ⟨s', d', b', hpath, e⟩ := fed_path k N fin out last X _ u t res hres
  rw [e]
  exact (path_keepsA (I := fun z : Hosts G × Lower k last × List Point => WaitsClean (coreOf k last z.2.1) ∧
      OpenNew t.state (coreOf k last z.2.1) (fun _ => False) (fun _ => False))
    (fun y z r z' hy ha i => let u := gateRun_open k last X y hy z r z' ha i.1; ⟨u.1, i.2.trans u.2⟩)
    (online_ask_nw k N t.st h b o f c hn) hpath ⟨hc, OpenNew.refl _ _ _⟩)
end Refine.MoulinMajorityFull
