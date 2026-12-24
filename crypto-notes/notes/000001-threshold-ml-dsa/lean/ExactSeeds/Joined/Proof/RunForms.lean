import ExactSeeds.Joined.Proof.RelNames
import ExactSeeds.Shares.Proof.SumsReadsView
/-! The forms, rows and checks of one attempt, on two hands under other names. -/
noncomputable section
namespace ExactSeeds.Joined.Proof
open Classical Finset Function Common
open Shares Shares.Engine
open Shares.Proof.Setup.Congr (Gated not_gated)

variable {Γ : Profile} {G : Engine Γ} {A : Mat} {s s' : G.Seen} {p p' : G.Hand} {one : Bool} {c : Rg}

/-- Two hands agree on masks, on the key, and on the wires that the forms read of an attempt and its parts. -/
structure Match (s s' : G.Seen) (p p' : G.Hand) : Prop where
  same : nameless s' = nameless s
  mask : p'.mask = p.mask
  top : ∀ k i, p'.wire .two (.top s'.name k i) = p.wire .two (.top s.name k i)
  rows : ∀ (x : Seat Γ.σ) n, n < 34 → p'.wire .two (.rows (s'.owner x.1) x.1 x.2 n) = p.wire .two (.rows (s.owner x.1) x.1 x.2 n)
  columns : ∀ (x : Seat Γ.σ) n, n < 32 →
    p'.wire .two (.columns (s'.owner x.1) x.1 x.2 n) = p.wire .two (.columns (s.owner x.1) x.1 x.2 n)
  lam : ∀ x : Seat Γ.σ, p'.wire .two (.lam (s'.owner x.1) x.1 x.2) = p.wire .two (.lam (s.owner x.1) x.1 x.2)
  a : ∀ (x : Seat Γ.σ) (n : Fin x.1.height),
    p'.wire .short (.a (s'.owner x.1) x.1 x.2 n) = p.wire .short (.a (s.owner x.1) x.1 x.2 n)
  b : ∀ (x : Seat Γ.σ) n, n < x.1.width → p'.wire .short (.b (s'.owner x.1) x.1 x.2 n) = p.wire .short (.b (s.owner x.1) x.1 x.2 n)
  zeta : ∀ x : Seat Γ.σ, p'.wire .short (.zeta (s'.owner x.1) x.1 x.2) = p.wire .short (.zeta (s.owner x.1) x.1 x.2)
  short₁ : ∀ i, p'.wire .short (.key₁ i) = p.wire .short (.key₁ i)
  short₂ : ∀ i, p'.wire .short (.key₂ i) = p.wire .short (.key₂ i)
  long₁ : ∀ i, p'.wire .long (.key₁ i) = p.wire .long (.key₁ i)
  long₂ : ∀ i, p'.wire .long (.key₂ i) = p.wire .long (.key₂ i)
  kept : ∀ i, p'.wire .long (.kept s'.kept i) = p.wire .long (.kept s.kept i)
  fresh : ∀ i, p'.wire .long (.fresh s'.fresh i) = p.wire .long (.fresh s.fresh i)
/-- Two hands agree on the gate. -/
def Gates (s s' : G.Seen) (p p' : G.Hand) : Prop := ∀ k, p'.wire .long (.gate s'.gate k) = p.wire .long (.gate s.gate k)

section Fields
variable (h : nameless s' = nameless s)
include h
theorem same_tag : s'.tag = s.tag := (congrArg Seen.tag h :)
theorem same_ct : s'.ct = s.ct := (congrArg Seen.ct h :)
theorem same_c : s'.c = s.c := (congrArg Seen.c h :)
theorem same_doubt : s'.doubt = s.doubt := (congrArg Seen.doubt h :)
theorem same_got : s'.got = s.got := (congrArg Seen.got h :)
theorem same_wt : s'.wt = s.wt := (congrArg Seen.wt h :)
theorem same_z : s'.z = s.z := (congrArg Seen.z h :)
end Fields

namespace Match
variable (h : Match s s' p p')
include h
theorem shifts : s'.shifts p' = s.shifts p := by
  funext P; cases P <;> simp only [Seen.shifts, h.short₁, h.short₂, same_c h.same]
theorem inner (x n) : s'.inner p' x n = s.inner p x n := by
  simp only [Seen.inner, h.shifts]
  exact sum_congr rfl fun i hi => by rw [h.b x i (mem_range.1 hi)]
theorem fetched (x n) : s'.fetched p' x n = s.fetched p x n := by simp only [Seen.fetched, h.mask, same_got h.same]
theorem markPair (x i) : s'.markPair p' x i = s.markPair p x i := by
  simp only [Seen.markPair, same_got h.same]
  rcases e : (mixed (s.got (.plain .short (.shift x))))[i.val]? with _ | n
  · rfl
  · have l : n < 34 := List.mem_range.1 (List.mem_filter.1 (List.mem_of_getElem? e)).1
    simp only [Option.map_some, Option.getD_some, h.rows x n l]
    exact congrArg _ (sum_congr rfl fun j hj => h.columns x j (mem_range.1 (mem_filter.1 hj).1))
theorem nonce : s'.nonce p' = s.nonce p := by funext i; simp only [Seen.nonce, h.kept, h.fresh]
theorem cross (early : Bool) : ∀ c x, s'.cross p' early c x = s.cross p early c x
  | .two, .top .. => rfl
  | .two, .mark x => by simp only [Seen.cross, h.markPair]
  | .short, .fetch .. => h.inner ..
  | .short, .shift x => by simp only [Seen.cross, h.a, h.inner, h.fetched]
  | .long, _ => rfl
theorem masked : ∀ c x, p'.masked c x = p.masked c x
  | .two, _ => rfl
  | .short, .fetch .. => by simp only [Hand.masked, h.mask]
  | .short, .shift _ => rfl
  | .long, _ => rfl
theorem line : ∀ c x, (Gated c x → Gates s s' p p') → s'.line A p' c x = s.line A p c x
  | .two, .top .., _ => h.top ..
  | .two, .mark x, _ => by
    simp only [Seen.line, h.lam, same_got h.same]
    exact congrArg _ (sum_congr rfl fun n hn => h.rows x n (mem_range.1 (mem_filter.1 hn).1))
  | .short, .fetch .., _ => rfl
  | .short, .shift x, _ => h.zeta ..
  | .long, .low k, g => by simp only [Seen.line, Seen.tops, h.nonce, h.long₂, g trivial k, same_got h.same, same_c h.same]
  | .long, .band k, g => by simp only [Seen.line, g trivial k, same_doubt h.same]
  | .long, .release i, _ => by simp only [Seen.line, h.nonce, h.long₁, same_c h.same]
theorem rest (c x) (g : Gated c x → Gates s s' p p') : s'.rest A p' c x = s.rest A p c x := by
  simp only [Seen.rest, h.line c x g, h.masked, same_got h.same]
theorem row (c x) (g : Gated c x → Gates s s' p p') : s'.row A p' c x = s.row A p c x := by
  simp only [Seen.row, h.rest c x g, h.cross]
theorem factors : ∀ c x, s'.factors p' c x = s.factors p c x
  | .two, (x, i) => by simp only [Seen.factors, h.markPair, same_wt h.same]
  | .short, .inl ⟨T, i⟩ => by
    simp only [Seen.factors, h.shifts, same_wt h.same]
    exact congrArg (·, _) (sum_congr rfl fun j _ => by rw [h.b ⟨T, j⟩ i i.2])
  | .short, .inr ⟨x, n⟩ => by simp only [Seen.factors, h.a, h.fetched, same_wt h.same]
theorem batch (n : c ≠ .long) : s'.batch A p' one c = s.batch A p one c := by
  simp only [Seen.batch, h.mask, h.factors, same_wt h.same, fun x => h.rest (A := A) c x fun g => absurd g (not_gated n x)]
theorem levelWire (c t) : s'.levelWire p' c t = s.levelWire p c t := by
  funext m; simp only [Seen.levelWire, h.mask, same_got h.same]
theorem folded (n : c ≠ .long) : ∀ t, s'.folded A p' one c t = s.folded A p one c t
  | 0 => h.batch n
  | t + 1 => by simp only [Seen.folded, folded n t, h.levelWire, same_z h.same]
theorem term_plain (x) (g : Gated c x → Gates s s' p p') : s'.term A p' one (.plain c x) = s.term A p one (.plain c x) := by
  simp only [Seen.term, h.cross, h.line c x g, h.masked]
theorem term_level (n : c ≠ .long) (t m) : s'.term A p' one (.level c t m) = s.term A p one (.level c t m) := by
  simp only [Seen.term, h.folded n, h.mask]
theorem term_opened (n : c ≠ .long) : s'.term A p' one (.opened c) = s.term A p one (.opened c) := by
  simp only [Seen.term, h.folded n]
theorem tested {k : Check} (g : ∀ x : Place Γ.σ c, Covers (Γ.fast && one) k c x → Gated c x → Gates s s' p p') (w i) :
    s'.tested A p' one k w c i = s.tested A p one k w c i := by
  unfold Seen.tested
  by_cases f : Folds Γ k c
  · rw [if_pos f, if_pos f, h.folded f.2.2, same_got h.same]
  · rw [if_neg f, if_neg f]
    exact if_congr Iff.rfl (sum_congr rfl fun x hx => by rw [h.row c x (g x (mem_filter.1 hx).2)]) rfl
end Match
end ExactSeeds.Joined.Proof
