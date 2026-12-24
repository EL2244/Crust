import Refine.MoulinMajorityFull.Proof.ClaimKeeps
import Refine.MoulinMajorityFull.Proof.ClaimKeepsRunPath
open Common.Hop Moulin.Proof.Box MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β : Type}

abbrev Lower (k : Kit G) (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) := (onBytesFed k last).σ
def toPointB (k : Kit G) (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) :
    (z : (onBytesFed k last).Z) → Prog Point Point.Ans ((onBytesFed k last).V z)
  | .inl (.inl e) => e.elim
  | .inl (.inr (.inl e)) => e.elim
  | .inl (.inr (.inr z)) => Prog.ask (Sum.inl z : Point) Prog.ret
  | .inr (.inl f) => Prog.ask (Sum.inr f : Point) Prog.ret
  | .inr (.inr e) => e.elim
def LowerAct (k : Kit G) (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (X : Tables) (x : ByteMove G)
    (b : Lower k last × List Point) (r : x.Reply) (b' : Lower k last × List Point) : Prop :=
  ∃ pts, ((r, b'.1), pts) ∈ (tracedAt X.pt ((raise ((onBytesFed k last).host x b.1)).via (toPointB k last))).support ∧
    b'.2 = b.2 ++ pts
def GateRun (k : Kit G) (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (X : Tables) :
    (y : Approvals.Call G ⊕ Empty) → Hosts G × Lower k last × List Point → Two (Reply (G := G)) Nothing y →
      Hosts G × Lower k last × List Point → Prop
  | .inl x, z, r, z' => Approvals.Path (LowerAct k last X) (Approvals.answer k x z.1) z.2 (r, z'.1) z'.2
  | .inr e, _, _, _ => e.elim

section
variable {k : Kit G} {N : ℕ} {fin : α → St G → Dn G β} {out : β → D G (Bool × Win)}
  {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool}
def feedBelow (t : Beside k N fin out last) (u : Fin 3 → Sixty) : Lower k last := (t.2.2.1, (t.2.2.2.1, List.ofFn u), t.2.2.2.2)
def unfeed (b : Lower k last) : (above k last).σ × Safe G × KemState G := (b.1, b.2.1.1, b.2.2)
end

theorem fed_path (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
    (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (X : Tables) (x : Move G) (u : Fin 3 → Sixty)
    (t : Beside k N fin out last) :
    ∀ res ∈ ((fedQ k N fin out last).step X x u t).support, ∃ (s' : St G) (d' : Hosts G) (b' : Lower k last),
      Approvals.Path (GateRun k last X) (St.host k N x t.st) (t.held, feedBelow t u, []) (res.1, s') (d', b', res.2.2) ∧
      res.2.1 = (s', d', unfeed b') := by
  intro res hres
  have e1 : (fedQ k N fin out last).step X x u t =
      (tracedAt X.pt ((besideProg k (relayPlain k N fin) out last).step x u t)).map (fun r => (r.1.1, r.1.2, r.2)) := rfl
  rw [e1] at hres
  obtain ⟨⟨⟨rep, tb⟩, pts⟩, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hres
  have e2 : (besideProg k (relayPlain k N fin) out last).step x u t =
      (fun r => (r.1, feedOut k (relayPlain k N fin) out last r.2)) <$>
        (raise ((besideOn k (relayPlain k N fin) out last).host x
          (feedIn k (relayPlain k N fin) out last t (List.ofFn u)))).via (toPoint k (relayPlain k N fin) out last) := rfl
  rw [e2] at hr
  obtain ⟨a, ha, hrt⟩ := tracedAt_map_mem X.pt _ _ _ _ hr
  have ha1 := tracedAt_via_via_mem X.pt _ (toPoint k (relayPlain k N fin) out last) _ a pts ha
  have e3 : (besideOn k (relayPlain k N fin) out last).host x (feedIn k (relayPlain k N fin) out last t (List.ofFn u)) =
      (fun r => (r.1.1, r.1.2, r.2)) <$> (St.host k N x t.st).serve
        (((approvalLayer k out).comp (onBytesFed k last)).inner Nothing) (t.held, feedBelow t u) := rfl
  have ha2 := tracedAt_mem_of_eq X.pt (congrArg (Prog.via _) e3) a pts ha1
  have ha3 := tracedAt_mem_of_eq X.pt (via_map _ _ _) a pts ha2
  obtain ⟨a', ha', rfl⟩ := tracedAt_map_mem X.pt _ _ _ _ ha3
  have hp := tracedAt_serve_via_mem X.pt _ _ (St.host k N x t.st) (t.held, feedBelow t u) [] a' pts ha'
  simp only [List.nil_append] at hp
  simp only at hrt
  obtain ⟨rfl, rfl⟩ := hrt
  refine ⟨a'.1.2, a'.2.1, a'.2.2, ?_, rfl⟩
  refine path_mono _ (GateRun k last X) (fun z : (Hosts G × Lower k last) × List Point => (z.1.1, z.1.2, z.2)) ?_ _ _ _ _ hp
  rintro (dc | e) z r z' ⟨q, hq, hl⟩
  · have hq1 := tracedAt_mem_of_eq X.pt (via_right _ _) _ _ hq
    have e4 : ((approvalLayer k out).comp (onBytesFed k last)).host dc z.1 = (fun r => (r.1.1, r.1.2, r.2)) <$>
        ((approvalLayer k out).host dc z.1.1).serve ((onBytesFed k last).inner Nothing) z.1.2 := rfl
    have hq2 := tracedAt_mem_of_eq X.pt (congrArg (Prog.via _) e4) _ _ hq1
    have hq3 := tracedAt_mem_of_eq X.pt (via_map _ _ _) _ _ hq2
    obtain ⟨a2, ha2, e5⟩ := tracedAt_map_mem X.pt _ _ _ _ hq3
    have hp2 := tracedAt_serve_via_mem X.pt _ _ ((approvalLayer k out).host dc z.1.1) z.1.2 z.2 a2 q ha2
    have hp3 := path_via_inl _ (Approvals.answer k dc z.1.1) _ _ _ hp2
    have e6 : z'.1 = (a2.1.2, a2.2) := congrArg Prod.snd e5
    have e7 : r = a2.1.1 := congrArg Prod.fst e5
    subst e7
    show Approvals.Path (LowerAct k last X) (Approvals.answer k dc z.1.1) (z.1.2, z.2) (a2.1.1, z'.1.1) (z'.1.2, z'.2)
    rw [e6, hl]
    refine path_mono _ (LowerAct k last X) id ?_ _ _ _ _ hp3
    rintro y w r' w' ⟨q', hq', hl'⟩
    refine ⟨q', ?_, hl'⟩
    have h1 := tracedAt_mem_of_eq X.pt (via_right _ _) _ _ hq'
    refine tracedAt_mem_of_eq X.pt ?_ _ _ h1
    refine Eq.trans ?_ (via_via _ _ _).symm
    refine congrArg (fun φ => Prog.via φ ((onBytesFed k last).host y w.1)) (funext fun v => ?_)
    rcases v with e | zB
    · exact e.elim
    · rcases zB with ((e | e | z) | f | e)
      · exact e.elim
      · exact e.elim
      · rfl
      · rfl
      · exact e.elim
  · exact e.elim

end Refine.MoulinMajorityFull
