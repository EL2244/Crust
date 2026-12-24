import Coordinator.Pit
import Moulin.Hear
import MoulinProg.ODef
/-! Claims and findings on the specification. -/
namespace Threshold.Moulin.Out.F
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
noncomputable section
variable (o : Ops) (U : Setup) (s : Sheet) (hon : Place → Prop) (D : PhaseCoord)

/-- i has a claim of kind k on u; the claim with a name and a fingerprint; its ticket. -/
def Said (i u : Place) (k : Nat) : Prop := i ∈ s.S ∧ u ∈ s.peers i ∧ k < 6 ∧ (D.partySlot i).said k u ∧ (k = 0 ∨ D.picks ≠ [])
def stOf (i u : Place) (k : Nat) (nm : Y) (fp : Bytes) : Claim :=
  let th2 := pubH o (.view (s.th1 o) .nil); let e := (common s D (k - 1)).ents u
  if k = 0 then ⟨nm, i, u, fp, .view (s.th1 o) none, (o.ro (.key (vtag s D u i) (.thash (s.th1 o) u i))).take 64⟩
  else if k = 1 then ⟨nm, i, u, fp, .echo th2 .wListed e, etag s D 0 u i⟩
  else if k = 2 then ⟨nm, i, u, fp, .echo (pubH o (.view th2 (common s D 0))) (.gv D.picks) e, etag s D 1 u i⟩
  else ⟨nm, i, u, fp, .term s.rid (phNo s.I) (k - 3) (e.p.headD 0), encP (term s D i (k - 3) u)⟩
def tkOf (i u : Place) (k : Nat) : Bytes := if k < 3 then [] else slab ((D.partySlot i).tick (k - 3) u) 0 32
/-- No false view tag that the coordinator has kept is hashed as the true one. -/
def Hashes (P : Place → Option SP) : Prop := ∀ i ∈ s.S, ∀ Q, hon i → P i = some Q → UpS U Q → ∀ u ∈ s.peers i,
  let x := derive o (Q.pk u) (.vtag u i (s.th1 o) none); let hd := fun y => (o.ro (.key y (.thash (s.th1 o) u i))).take 64
  hd (vtag s D u i) = hd x → vtag s D u i = x
/-- Private values come from the pair keys, and challenges are ternary. -/
def Extras (P : Place → Option SP) : Prop := (∀ i ∈ s.S, ∀ Q, hon i → P i = some Q → UpS U Q → JPf.Priv o U Q s.rid) ∧
  ∀ y n, n < 256 → -1 ≤ (o.E.chal y).coeff n ∧ (o.E.chal y).coeff n ≤ 1
/-- Each claim has its form, is true at an honest sender, and can be made by an honest owner if the value is false. -/
def Sound' (P : Place → Option SP) : Prop := ∀ i u k, Said s D i u k → ∀ nm fp, Octs 64 fp → let st := stOf o s D i u k nm fp
  (ClaimOk st ∧ Small st.ty ∧ st.Form) ∧ (hon u → ∃ Q, P u = some Q ∧ UpS U Q ∧ Agrees o (Q.pk i) st) ∧
  (hon i → ∃ Q, P i = some Q ∧ UpS U Q ∧ IsBytes (tkOf D i u k) ∧ Ticketed o (Q.pk u) st (tkOf D i u k) ∧ (k ∉ [1, 2] → ¬ Agrees o (Q.pk u) st))
/-- The holders that the report neither names nor counts as late. -/
def clear (told : Bytes) : List Place := s.S.filter fun i => told.getD (4 + s.S.idxOf i) 0 = 0 ∧ told.getD (132 + s.S.idxOf i) 0 = 0
/-- **The claims on the specification.** -/
def Found : Prop := ∀ o U s hon X P b (l : List Move), Base o U s hon P b → Extras o U s hon P →
  let t := l.foldl (Pit.move o U s hon X) (.start s P); let Z := clear s t.told; Calm o U s hon P t.D → Hashes o U s hon t.D P →
  Sound' o U s hon t.D P ∧ (X.Nodup → t.kept = true → (∀ i ∈ X, i ∈ s.S ∧ hon i) →
    (∀ i ∈ X, ∀ k Q nm, ∀ fp : Place → Bytes, P i = some Q → (∀ u, Octs 64 (fp u)) →
      (s.S.filter fun u => Said s t.D i u k ∧ Agrees o (Q.pk u) (stOf o s t.D i u k nm (fp u))).length < 2 * s.f) ∧
    (2 * s.f < X.length → t.told.getD 2 0 ≠ 0 → WideS s Z → (∀ i ∈ X, ∀ u ∈ Z, ¬ Said s t.D i u 0) → t.told.getD 1 0 ≠ 0 ∧
      ∀ i ∈ Z, back s.I (t.told.headD 0) ≠ [] → t.told.getD (388 + s.S.idxOf i) 0 = 0 →
        (∃ k ∈ [0, 3, 4, 5], ∃ u ∈ Z, Said s t.D i u k) ∨ ∃ k ∈ [1, 2], ∀ u ∈ X, Said s t.D i u k))
end
end Threshold.Moulin.Out.F
