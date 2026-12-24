import Gyre.Records.Proof.TypedSame
import Gyre.Records.Proof.TypedAll
/-! # The mark of a newcomer with typed inputs goes down to the newcomer with ideal digests: single moves -/
noncomputable section
namespace Gyre.Records.Typed.Givers
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Suite)
open Gyre.Reshare (Committee pick)
open Gyre.Keyed (Nil closed Digest Long)
open Gyre.Records.Givers (OnDegree misread)
open scoped ENNReal
set_option linter.unusedSectionVars false

theorem onDegree_of {p : Setup} {c : Committee p} {got : Party p → Option (List Fq)} (h : ∀ i ∉ p.C, got i = none) : OnDegree c got :=
  ⟨0, fun _ => ⟨by funext e; simp [Committee.cut], fun i hi v hv => by rw [h i hi] at hv; cases hv⟩⟩

variable {p : Setup} {α : Type} {π : Primitives} [Inhabited π.kem.CT] [Inhabited π.kem.EK]
variable {mat : Rho → Vec 6 Fq → List Fq} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {g : Tables p π} {z z' : Seeds p.N π}
  {enc : Use × Digest → Bytes} {enc₀ : Records.Text p π.bare → Bytes}
variable {s : State p π} {b : Book p.N π} {r : Rec p π} {d : Desk p π} {t : Records.State p π.bare} {b₀ : Book p.N π.bare} {m m₀ : Prop}
variable (Γ H E enc₀ g z) in
/-- The game below the extractor with its mark, on fixed tables. -/
def host3 : (x : (Records.In p π.bare ⊕ Records.Move p π.bare) ⊕ In p π) → (Records.State p π.bare × Prop) × Book p.N π.bare →
    PMF (Under p π x × (Records.State p π.bare × Prop) × Book p.N π.bare) :=
  fixedly g.2 (under (fixedly g.1 (svc (lower z))) (Records.Givers.marked enc₀ Γ H E))
theorem calm_misread (x) : Calm true (misread enc₀ t x) := by
  unfold misread; split
  exacts [(Receive.calm_arrive ..).map _, trivial]
theorem host3_inl (x) : host3 Γ H E g z enc₀ (.inl x) ((t, m₀), b₀) =
    (host2 Γ H E enc₀ g z (.inl x) (t, b₀)).map fun y => (y.1, (y.2.1, m₀ ∨ evR g z b₀ (misread enc₀ t x)), y.2.2) := by
  show (lawR g z (misread enc₀ t x >>= _) b₀).map _ = ((lawR g z _ b₀).map _).map _
  rw [lawR_then, lawR_calm (calm_misread x), PMF.pure_bind, lawR, lawWith_map, PMF.map_comp, PMF.map_comp]; rfl
theorem law3_abs {β : Type} (c : Prog _ (Under p π) β) : (lawWith (host3 Γ H E g z enc₀) c ((t, m₀), b₀)).map (fun y => (y.1, y.2.1.1, y.2.2)) =
    lawWith (host2 Γ H E enc₀ g z) c (t, b₀) :=
  lawWith_abs (fun w : (Records.State p π.bare × Prop) × Book p.N π.bare => (w.1.1, w.2)) (fun x ⟨⟨t, m₀⟩, b₀⟩ => by
    rcases x with x | x
    · rw [host3_inl, PMF.map_comp]; exact PMF.map_id _
    · exact PMF.pure_map _ _) c _
theorem law3_stays {β : Type} (c : Prog _ (Under p π) β) {w : (Records.State p π.bare × Prop) × Book p.N π.bare} (h : w.1.2) : ∀ y ∈ (lawWith (host3 Γ H E g z enc₀) c w).support, y.2.1.2 :=
  lawWith_inv (Inv := fun w : (Records.State p π.bare × Prop) × Book p.N π.bare => w.1.2) (fun x ⟨⟨t, m₀⟩, b₀⟩ h y hy => by
    rcases x with x | x
    · rw [host3_inl] at hy
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
      exact .inl h
    · cases (PMF.mem_support_pure_iff ..).1 hy; exact h) c h
theorem law3_get {β : Type} (f : Desk p π → Ex p π β) (w) :
    lawWith (host3 Γ H E g z enc₀) ((get >>= f) d) w = lawWith (host3 Γ H E g z enc₀) (f d d) w := rfl
theorem bad_stays (F : Fine Γ z z' enc enc₀) (nb : r.2.bad) (c : Code p π α) : ∀ y ∈ (law1 mat Γ H E g z c (b, r)).support, y.2.2.2.bad :=
  lawWith_inv (h := host1 mat Γ H E g z) (Inv := fun u => u.2.2.bad) (fun x u hu a ha => by
    rcases x with x | x
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha; exact hu
    · rw [host1, PMF.mem_support_pure_iff] at ha; subst ha; exact (next_later F.keeps _ _).bad hu) c (s := (b, r)) nb
variable (mat Γ H E g z enc s b r) in
/-- The move makes a newcomer read vectors of honest givers that disagree, and the record is not bad after its checks. -/
def Off : In p π ⊕ Move p π → Prop
  | .inr (.receive j who key c links sid V gifts n) =>
    let y := ev mat Γ H E g z b (welcome enc s.seeds (s.disk.map (·.1)) j (who.seated z.public) key (c.seated z.public) links sid V gifts n) r
    ¬ y.2.2.bad ∧ ∃ a ∈ y.1, ¬ OnDegree (who.seated z.public).com
      (Receive.reading g z b y.2.1 a (who.seated z.public).com (num (c.seated z.public).com j) sid V)
  | _ => False
/-- Only such a move sets the mark above. -/
theorem above (F : Fine Γ z z' enc enc₀) (x) : ∀ y ∈ (law1 mat Γ H E g z (marked enc mat Γ H E z.public x (s, m)) (b, r)).support,
    ¬ y.2.2.2.bad → y.1.2.2 → m ∨ Off mat Γ H E g z enc s b r x := by
  have plain (x) : ∀ y ∈ (law1 mat Γ H E g z ((fun y => (y.1, y.2, m)) <$> answer enc mat Γ H E z.public x s) (b, r)).support,
      ¬ y.2.2.2.bad → y.1.2.2 → m ∨ Off mat Γ H E g z enc s b r x := fun y hy _ k => by
    obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hy; exact .inl k
  rcases x with x | mv
  · exact plain _
  cases mv
  case receive j who key c links sid V gifts n =>
    intro y hy nb k
    simp only [marked, Off] at hy ⊢
    rw [law1_step (o := false) (Receive.calm_welcome ..)] at hy
    have good := fun q => nb (bad_stays F q _ y hy)
    generalize ev mat Γ H E g z b (welcome ..) r = w at hy good ⊢
    obtain ⟨_ | a, r'⟩ := w
    · cases (PMF.mem_support_pure_iff ..).1 hy; exact .inl k
    dsimp only at hy good ⊢
    rw [law1_step (o := true) ?calm, ev_each (v := Receive.reading g z b r'.1 a (who.seated z.public).com (num (c.seated z.public).com j) sid V) b fun i => by
      unfold Receive.reading; cases a.gifts i <;> rfl] at hy
    case calm => exact .each fun _ => .elim trivial fun _ => ⟨rfl, fun _ => ⟨by intros _ _ _ _; simp, fun _ => trivial⟩⟩
    dsimp only at hy
    generalize pick _ _ _ = o at hy
    refine Or.imp_right (fun q => ⟨good, a, rfl, q⟩) ?_
    cases o
    · cases (PMF.mem_support_pure_iff ..).1 hy; exact k
    · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hy; exact k
  all_goals exact plain _
/-- Such a move sets the mark below. -/
theorem beneath (F : Fine Γ z z' enc enc₀) (h : Rel mat Γ H E g z enc enc₀ s (b, r) d t b₀) {x} (o : Off mat Γ H E g z enc s b r x) :
    ∀ y ∈ (lawWith (host3 Γ H E g z enc₀) (respond z' enc mat Γ H E x d) ((t, m₀), b₀)).support, y.2.1.2 := by
  rcases x with x | mv
  · exact o.elim
  cases mv <;> try exact o.elim
  rename_i j who key c links sid V gifts cs
  obtain ⟨nb, a, ha, off⟩ := o
  have calm := Receive.calm_welcome (o := false) (enc := enc) s.seeds (s.disk.map (·.1)) j (who.seated z.public) key (c.seated z.public) links sid V gifts cs
  have A := Receive.post_welcome (b := b) F h.good _ _ _ _ _ _ _ _ _ _ _ nb a ha
  have h' := h.ev F calm nb
  have own := law2_own (mat := mat) (H := H) (E := E) F calm h.books h.core (t, b₀)
  generalize ev mat Γ H E g z b (welcome ..) r = w at ha off A h' own
  obtain ⟨_, r'⟩ := w
  cases ha
  intro y hy
  unfold respond mimic at hy
  rw [law3_get] at hy
  simp only [h.desk.1, h.desk.2, F.pub] at hy
  obtain ⟨⟨⟨a', d'⟩, ⟨t', m₁⟩, b₁⟩, hw, hz⟩ := mem_lawWith_seq.1 hy
  clear hy
  have := (PMF.mem_support_map_iff (fun y => (y.1, y.2.1.1, y.2.2)) ..).2 ⟨_, hw, rfl⟩
  rw [(law3_abs _).trans own] at this
  cases (PMF.mem_support_pure_iff ..).1 this
  dsimp only at hz
  erw [law3_get] at hz
  dsimp only at hz
  generalize hf : Option.filter _ _ = φ at hz
  rcases φ with _ | ⟨B, W⟩
  · refine (off (onDegree_of fun i hi => ?_)).elim
    rcases hg : a.gifts i with _ | u
    · rw [Receive.reading, hg]; rfl
    obtain ⟨B, W, _, _, _, q₁, q₂, q₃, -⟩ := Receive.giver F h' A hi hg
    simp [q₁, q₂, q₃] at hf
  simp only [Option.filter_eq_some_iff, decide_eq_true_eq] at hf
  obtain ⟨old, R, n, hB, hc, hg, -⟩ := Receive.arrives F h' A rfl rfl hf.2.1 hf.1 hf.2.2
  obtain ⟨u, hu, hy⟩ := mem_lawWith_seq.1 hz
  refine law3_stays _ ?_ y hy
  obtain ⟨w, hw', e⟩ := (PMF.mem_support_bind_iff ..).1 hu
  clear hu
  cases (PMF.mem_support_pure_iff ..).1 e
  erw [host3_inl] at hw'
  obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hw'
  refine .inr ?_
  simp only [misread, evR_map]
  exact ⟨_, hg, by rw [hB]; exact (show old.record.com = _ from hc) ▸ off⟩
end Gyre.Records.Typed.Givers
