import LedgerRules.NodeOrderWithEnds
import LedgerRules.ViewWireEnds
import LedgerRules.ServiceWireEnds
/-! The check on the built files (unsplit hash), plain and read with ends: any words, hash and order. -/
namespace LedgerRules.ChainCircuits.BuiltFileCheck
open Safe List
variable {P : Par} {Hs : Hist} {two em : Bool} {d m R : Nat} {cap : Option Nat}
abbrev Lists (P Hs) := (W : Type) → [DecidableEq W] → (o : Ops W) → SC o P Hs
def list (Y : X.Kind P Hs) (S : Lists P Hs) (W : Type) [DecidableEq W] (o : Ops W) (E : Env W) (ms : List (Move (Y.design W o))) : List (Safe.Call W) :=
  match run E (World.start (Y.design W o)) ms with
  | none => [] | some w => X.runB (X := Y W o) (S W o) E w (ghost E ms) ++ (wits w).flatMap ((Y W o).wit (S W o))
def calls (Y : X.Kind P Hs) (S : Lists P Hs) : Finder Y.design := fun W _ o E ms => (list Y S W o E ms).map fun a => .h a.1 a.2
def Owes (S : Lists P Hs) : Prop := ∀ W [DecidableEq W] (o : Ops W), NumInj o → StrictTotal o.lt →
  (∃ N : Slot o P Hs, N.sc = S W o) ∧ ∃ law : Law o P Hs, DeclP law ∧ PubLaw o P Hs
theorem cls {Y : X.Kind P Hs} {S} (hP : P.Ok) (ow : Owes S) {mde} (L : ∀ W [DecidableEq W] o, Variants.Lv (Y W o))
    (pc : ∀ W [DecidableEq W] o E Q ms w (law : Law o P Hs), DeclP law → PubLaw o P Hs → EnvOk o E → Knows o E Q → run E (World.start (Y.design W o)) ms = some w →
      win mde E w .prune = false ∧ win mde E w .canon = false) (g : Game) (h : g.classI = true) : MeetsAll Y.design mde g 0 (2 ^ 256) 1 (calls Y S) :=
  MeetsK.all (D := Y.design) (calls := list Y S) fun W _ o E Q ev kn ms w r nc => by
    simp only [list, r] at nc
    obtain ⟨⟨N, e⟩, law, dp, pl⟩ := ow W o ev.num ev.ord
    rw [← e] at nc
    rcases (by revert h; cases g <;> decide : g ∈ .graft :: integrity ∨ g = .faithful ∨ g = .prune ∨ g = .canon) with u | rfl | rfl | rfl
    · exact X.no_win (N := N) (L W o).like ⟨nc, ev.num, hP⟩ (Subset.refl _) (run_inv r) ev mde g u
    · exact Variants.no_faithful (L W o) hP law.toSound (run_inv r)
    · exact (pc W o E Q ms w law dp pl ev kn r).1
    · exact (pc W o E Q ms w law dp pl ev kn r).2
def sQuad (P two d m R) : Lists P (hQuad P two false d m R) := fun _ _ o => hQuadAll o P two false d m R
def sE (P two d m R) : Lists P (hQuad P two false d m R).ended := fun _ _ o => let S := hQuadAll (oE o) P two false d m R; ⟨S.nfC, S.chkC, S.fileC, S.aC, S.gC⟩
theorem owesQuad (h : P.QuadOk two false d m R) : Owes (sQuad P two d m R) := fun _ _ o n t =>
  have ⟨hl, hm, hw, _⟩ := hQuad_start h.start; have ho := ord_of t
  ⟨⟨.plain (hQuad_soundW h.ok h.start ho n (split_plain _ _)) (by rw [h.live.vt]; rfl), rfl⟩, hQuad_law o h.ok hl d m R ho n (split_plain _ _) hm hw, hQuad_prune h.ok hl ho n _ hm hw h.wid.1, hQuad_pub ..⟩
theorem owesE (h : P.QuadOk two false d m R) : Owes (sE P two d m R) := fun _ _ o n t =>
  have t' := (oE_ok t fun e => absurd (n 0 (limbs (0 - 1) (0 - 1) (0 - 1) (0 - 1)) (by decide) (by decide) e) (by decide)).1
  let ⟨_, law, a, b⟩ := owesQuad h _ (oE o) n t'
  ⟨⟨.plain (hQuad_soundW (o := oE o) h.ok h.start (ord_of t') n (split_plain _ _)).ended (by rw [h.live.vt]; rfl), rfl⟩, law.ended, a.ended, b.ended⟩
variable {S : Lists P Hs} (hP : P.Ok) (nv : P.vt = .empty) (ow : Owes S) (mde : Mode) (g : Game) (h : g.classI = true)
include hP nv ow h
theorem node : MeetsAll (node P Hs em cap) mde g 0 (2 ^ 256) 1 (calls (Nd.kind P Hs em cap) S) :=
  cls hP ow (fun _ _ _ => Variants.lvV.prof cap) (fun _ _ _ _ _ _ _ law dp pl ev kn r =>
    ⟨Variants.PrivateDiskNode.run_prune (Variants.lvV.prof cap) hP law dp pl (virtPub_empty nv) kn r, Variants.PrivateDiskNode.no_canon ev (run_inv r)⟩) g h
theorem rec_view : MeetsAll (nodeC P Hs em) mde g 0 (2 ^ 256) 1 (calls (Vw.kind P Hs em) S) :=
  cls hP ow (fun _ _ _ => Variants.lvV) (fun _ _ _ _ _ _ _ law dp pl ev kn r =>
    ⟨Variants.RecursiveViewGames.run_prune Variants.lvV hP law dp pl (virtPub_empty nv) kn r, Variants.RecursiveViewGames.no_canon ev (run_inv r)⟩) g h
theorem served [SvOrd] : MeetsAll (nodeS P Hs em) mde g 0 (2 ^ 256) 1 (calls (BuiltSlotGames.kind P Hs em) S) :=
  cls hP ow (fun _ _ _ => Variants.lvL) (fun _ _ _ _ _ _ _ law dp pl ev kn r =>
    ⟨Variants.ServiceViewGames.run_prune Variants.lvL hP law dp pl (virtPub_empty nv) kn r, Variants.ServiceViewGames.no_canon ev (run_inv r)⟩) g h
end LedgerRules.ChainCircuits.BuiltFileCheck
#print axioms LedgerRules.ChainCircuits.BuiltFileCheck.owesE
#print axioms LedgerRules.ChainCircuits.BuiltFileCheck.node
#print axioms LedgerRules.ChainCircuits.BuiltFileCheck.served
