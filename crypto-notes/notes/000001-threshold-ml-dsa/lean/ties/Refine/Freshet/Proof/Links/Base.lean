import Refine.Freshet.Statement.Prepare.Finder
import Refine.Freshet.Proof.Carry.Top
/-! # The run on the vault, and states without secrets -/
noncomputable section
namespace Refine.Freshet.Whole.Links
open Aeneas Aeneas.Std Common Rust freshet Spec Prepare Classical Function
open Refine.Nilas (label)
open Refine.RangeKeys (Strings)
open Refine.RangeKeys.Spec (Vals cut zeros pack numbers)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
open _root_.RangeKeys (leaves_any leaves_map leaves_bind leaves_mono)
open scoped ENNReal
variable [Lock] {Y : Setting}
open Whole.Frame Hid

/-! ## The law of a program on the vault -/
section Law
variable {α β : Type} (T : Y.Table) (a : Rho × Mat) (k : Pairs Y)
def above (p : Above Y α) (m : Dealing.State Y.G) (v : Vault Y) : PMF ((α × Dealing.State Y.G) × Vault Y) :=
  Common.fixed T ((p.serve (lower a k) m).serve opened v)
theorem above_pure (x : α) (m v) : above T a k (pure x) m v = PMF.pure ((x, m), v) := rfl
theorem above_bind (p : Above Y β) (f : β → Above Y α) (m v) :
    above T a k (p >>= f) m v = (above T a k p m v).bind fun r => above T a k (f r.1.1) r.1.2 r.2 := by
  simp only [above, serve_seq, Fix.bind]
theorem above_map (f : β → α) (p : Above Y β) (m v) :
    above T a k (f <$> p) m v = (above T a k p m v).map fun r => ((f r.1.1, r.1.2), r.2) := by
  simp only [above, serve_map, Fix.map]
theorem above_sample (l : PMF α) (m v) : above T a k (sample l) m v = l.map fun x => ((x, m), v) := rfl
theorem above_keep (x : Call Y) (m v) : above T a k (keep x) m v = (Common.fixed T (vault x v)).map fun r => ((r.1, m), r.2) := by
  simp only [above, keep, serve_call, lower, serve_map, opened, Fix.map]
theorem passing {Q : Type} {R : Q → Type} (p : Prog Q R α) (v : Vault Y) :
    (p.via fun z => (call (R := Two R Call.Reply) (.inl z) : User Y Q R _)).serve opened v = (·, v) <$> p := by
  rw [serve_via]
  simp only [serve_call, opened]
  rw [serve_still, via_self]
theorem above_up (p : Below Y α) (m v) : above T a k (up p) m v = (below T a k p m).map (·, v) := by
  rw [above, below, ← Fix.map, ← passing, via_serve, up, serve_via]
  refine congrArg (fun h => Common.fixed T (Prog.serve opened (Prog.serve h p m) v)) (funext₂ fun c m => ?_)
  rw [serve_call]
  rcases c with y | ⟨i, b⟩
  · rw [lower, beneath, via_via]
    exact congrArg (Prog.via · _) (funext fun z => by cases z <;> rfl)
  · rfl
end Law

omit [Lock] in
/-- A bound on one side by the sum of two others, along two couplings. -/
theorem three {α β γ : Type} {S : α → β → Prop} {S' : β → γ → Prop} {p : PMF α} {q : PMF β} {r : PMF γ} (c : Coupled S 1 0 p q)
    (c' : Coupled S' 1 0 q r) {F : α → ℝ≥0∞} {G : β → ℝ≥0∞} {K : γ → ℝ≥0∞} (h1 : ∀ x, F x ≤ 1)
    (h : ∀ x y, S x y → F x ≤ G y ∨ ∀ z, S' y z → F x ≤ G y + K z) : mean p F ≤ mean q G + mean r K := by
  let H (y : β) := min 1 (⨅ z : {z // S' y z}, K z)
  have e := c F (fun y => G y + H y) h1 fun x y s => by
    rcases h x y s with d | d
    · exact d.trans le_self_add
    · rw [← tsub_le_iff_left]
      exact le_min (tsub_le_self.trans (h1 x)) (le_iInf fun z => tsub_le_iff_left.2 (d z z.2))
  have e' := c' H K (fun _ => min_le_left ..) fun y z s => (min_le_right ..).trans (iInf_le (fun z : {z // S' y z} => K z) ⟨z, s⟩)
  rw [one_mul, add_zero] at e e'
  rw [mean_add] at e
  exact e.trans (add_le_add le_rfl e')

/-! ## States without secrets -/
def veil (s : List Bytes) : List Bytes := s.mapIdx fun i x => if Fair Y i then Y.O.kemKey x else x
def pkOf (O : Oracles) (once : Bytes) : Bytes := ((oneTime O once).toOption.map (·.1)).getD []
def stripE (x : DealEchoed) : DealEchoed := { x with held := bare (Y := Y) x.session x.held }
def stripS (x : Spared) : Spared := { x with earlier := stripE (Y := Y) x.earlier }
def stripL : Local → Local
  | .greeted x => .greeted { x with once := pkOf Y.O x.once }
  | .joined x => .joined { x with once := pkOf Y.O x.once, seeds := veil (Y := Y) x.seeds }
  | .dealt x => .dealt { x with seeds := veil (Y := Y) x.seeds, held := bare (Y := Y) x.session x.held }
  | .checked x => .checked { x with held := bare (Y := Y) x.session x.held }
  | .echoed x => .echoed (stripE (Y := Y) x)
  | .spared x => .spared (stripS (Y := Y) x)
  | .planned x => .planned { x with earlier := stripS (Y := Y) x.earlier }
  | .opened x => .opened { x with links := bareLinks (Y := Y) x.session x.links }
  | x => x
def stripN (n : Notes Y) : Notes Y := wiped { n with seeds := veil (Y := Y) n.seeds }
def stripH (H : Hall Y Local) : Hall Y Local :=
  ⟨fun κ l => stripL (Y := Y) (H.proc κ l), H.pool.map fun e => (e.1, stripL (Y := Y) e.2), H.names⟩
def strip (t : Kept Y) : Kept Y := { t with hall := stripH t.hall, notes := fun κ i => stripN (t.notes κ i) }
def stripV (v : Served Y) : Served Y := (stripL (Y := Y) v.1, v.2.1, v.2.2.1, v.2.2.2.1, strip v.2.2.2.2)

variable {g : Group} {κ : Fin Y.U} {l : Party Y} {R R' : Fresh Y} {t : Kept Y} {c : Ask} {x x' : Local} {H : Hall Y Local}
theorem fair_iff (j : Party Y) : Fair Y j ↔ j ∉ Y.C := ⟨fun ⟨_, h, e⟩ => Fin.ext e ▸ h, fun h => ⟨j, h, rfl⟩⟩
theorem strip_idle : stripL (Y := Y) x = .idle ↔ x = .idle := by cases x <;> simp [stripL]
theorem enter_strip : (stripH H).enter id .idle .gone κ l c = stripL (Y := Y) (H.enter id .idle .gone κ l c) := by
  cases c <;> try rfl
  rename_i h _
  simp only [Hall.enter, stripH, id, strip_idle, List.getElem?_map]
  split
  · cases H.pool[h]? with
    | none => rfl
    | some e => by_cases h : e.1 = l <;> simp [Option.filter, h, stripL]
  · rfl
theorem admits_strip : (stripH H).Admits κ c (stripL (Y := Y) x) ↔ H.Admits κ c x := by
  cases c <;> cases x <;> rfl
theorem put_strip : (stripH H).put κ l (stripL (Y := Y) x) = stripH (H.put κ l x) := by
  refine congrArg (fun P => (⟨P, _, _⟩ : Hall Y Local)) (funext₂ fun κ' j => ?_)
  by_cases e : (κ', j) = (κ, l)
  · cases e; simp only [Hall.put, update_self]
  · simp only [Hall.put, update_away _ _ e]; rfl
theorem leave_strip : (stripH H).leave id .gone κ l (stripL (Y := Y) x) c = stripH (H.leave id .gone κ l x c) := by
  cases c <;> try exact put_strip
  · simp [Hall.leave, stripH]
  rename_i h _
  have e : ((stripH H).proc κ l = .idle ∧ ∃ e ∈ (stripH H).pool[h]?, e.1 = l) ↔ H.proc κ l = .idle ∧ ∃ e ∈ H.pool[h]?, e.1 = l := by
    simp [stripH, strip_idle]
  simp only [Hall.leave, id, e]
  split
  swap; · rfl
  have p : ({ stripH H with pool := (stripH H).pool.set h (l, .gone) } : Hall Y Local) = stripH { H with pool := H.pool.set h (l, .gone) } := by
    simp only [stripH, List.map_set]; rfl
  cases x <;> try exact p
  simp only [stripL, p]
  exact congrArg (fun K : Hall Y Local => ({ K with names := _ } : Hall Y Local)) (put_strip (x := .joined _))
theorem after_strip (n : Notes Y) (got y) (h : Deals x c x' → R'.seed = R.seed ∧ R'.grain = R.grain ∧ R'.leaf = R.leaf) :
    wiped ((stripN n).after g l R' got (stripL (Y := Y) x) c (stripL (Y := Y) x') y) = stripN (n.after g l R got x c x' y) := by
  have idem (n : Notes Y) : wiped (wiped n) = wiped n := by simp only [wiped, Option.map_map]; rfl
  have same (n' : Notes Y) (h : n'.links = (wiped n).links) : wiped n' = { n' with links := (wiped n).links } := by
    simp only [wiped, h, Option.map_map]; rfl
  cases x <;> cases x' <;> try (cases c <;> first | exact idem _ | exact same _ rfl)
  case joined.dealt =>
    cases c <;> try exact idem _
    obtain ⟨h1, h2, h3⟩ := h ⟨_, _, _, rfl, rfl, rfl⟩
    simp only [Notes.after, stripL, stripN, wiped, h1, h2, h3, Option.map_some]
  case dealt.dealt =>
    cases c <;> try exact idem _
    simp only [Notes.after, stripL]
    split
    · split <;> first | exact idem _ | exact same _ rfl
    · exact idem _

end Refine.Freshet.Whole.Links
