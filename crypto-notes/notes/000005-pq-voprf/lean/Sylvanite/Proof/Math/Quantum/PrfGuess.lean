import Sylvanite.Proof.Math.Quantum.PrfGuessColl
import Sylvanite.Proof.Math.Protocol.Omu.Hybrid
/-!
The first experiment succeeds rarely when the symbols of the key are uniform. The tests of both experiments are
bounded, with tag-hash clashes counted by `clashErr`.
-/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Suite.QPrf
open Quantum Params
open Sylvanite.Comp hiding pure
variable {S : Suite} {u : ℕ} {QR : Type} {RR : QR → Type} {M : Reg (Q S QR)} {α β : Type}
  [DecidableEq QR] [∀ q, Nonempty (RR q)] (K : Keys S u) (H : ∀ q, R S RR q)
  (G : Syms S u) (i : Fin u) {ε₁ εT : ℝ≥0∞}

/-- A tag and those with a revealed point. -/
def tags (s : St S u) (t : S.H.Tag) : List (Grp S u) := (i, t) :: s.rev.map (·.1.1)

def tags1 (o : Option (WX S u RR M) × M.W) : List (Grp S u) :=
  match o.1.bind (·.point K o.2) with
  | some (s, .inl (.h2 _ t ..)) => tags i s t
  | some (s, .inl (.hc _ t ..)) => tags i s t
  | _ => []

def tags2 : Option (WX S u RR M) → List (Grp S u)
  | some (.srv (.hide s y)) => tags i s y.tag
  | _ => []

variable {i}
theorem apart (hS : S.H.Spread ε₁ εT) {η n} {s : St S u} {ρ t} (h : Held i η n s ρ)
    (hc : ¬ Clash η (n + 1) (tags i s t)) : Apart i η s t := fun t' a h1 h2 h3 => by
  by_contra hne
  refine hc ⟨fun he => hne ((hS.untagged he).elim _ _), ?_⟩
  rw [List.take_of_length_le (by simpa [tags] using h.len)]
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 h1
  obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 hv
  exact ⟨(i, t), by simp [tags], (i, t'), by simp [tags, e], by simpa using Ne.symm hne, h2, h3.symm⟩

theorem held_point {η n} {x : WX S u RR M} {ρ w s q} (h : AtW i η n x ρ)
    (e : x.point K w = some (s, q)) : Held i η n s ρ := by
  rcases x with I | ⟨s, q⟩ | ⟨s, q⟩ | (_ | _ | _ | _ | _ | _ | _)
  all_goals simp only [WX.point, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq,
    reduceCtorEq] at e
  · obtain ⟨_, -, rfl, -⟩ := e; exact h
  · obtain ⟨rfl, -⟩ := e; exact h
  · obtain ⟨rfl, -⟩ := e; exact h

variable (hl : ∀ e, 0 < e → e < 2 ^ S.P.f → Nat.Coprime e S.P.l)
include hl

theorem chunks_le {η} {s : St S u} {ρ} (hT : Tracks i η s ρ) {x : Sess S u} (hi : x.i = i)
    (hA : Apart i η s x.tag) (hh : S.H.toH (η (i, x.tag)) = some x.h) (hp : s.Pending x) (c) :
    Pr (UF S) (fun F => trueChunks (coe' (ρ.overlay F)) x = c) ≤ (S.P.l : ℝ≥0∞)⁻¹ := by
  let K : Keys S u := ⟨fun _ => Classical.arbitrary _, fun _ => ⟨⟨0, 0, 0⟩, 0⟩⟩
  refine le_trans (Privacy.Pr_mono _ fun F _ e => ?_)
    (hc_le (QR := Unit) hl K (fun _ _ => 0) hT hi hA hh hp (hcIn K x c))
  subst hi e
  simp only [hcTrue, withKey, Function.update_self]; rfl

theorem win1_le (hS : S.H.Spread ε₁ εT) {η : Eta S u} {n} {o : Option (WX S u RR M) × M.W} {ρ}
    (h : ∀ x, o.1 = some x → AtW i η.1 n x ρ) (hc : ¬ Clash η.1 (n + 1) (tags1 K i o)) :
    Pr (UF S) (fun F => Win1 K η i (coe' (ρ.overlay F)) o.1 o.2) ≤ (S.P.l : ℝ≥0∞)⁻¹ := by
  have z : ∀ {E : (S.SymQ → S.P.Mu) → Prop}, (∀ F, ¬ E F) → Pr (UF S) E ≤ (S.P.l : ℝ≥0∞)⁻¹ :=
    fun h => (pr_eq_zero fun F _ => h F).le.trans zero_le
  unfold Win1
  cases e : o.1.bind (·.point K o.2) with
  | none => exact z (by simp)
  | some p =>
    obtain ⟨s, q⟩ := p
    obtain ⟨x, hx, hp⟩ := Option.bind_eq_some_iff.1 e
    have hH := held_point K (h x hx) hp
    simp only [tags1, e] at hc
    simp only [Option.some.injEq, exists_eq_left']
    rcases q with (_ | _ | _ | _ | ⟨kid, t, ct, y, c⟩ | ⟨kid, t, x, v⟩) | _
    all_goals try exact z fun _ => id
    · cases es : s.sess i t ct with
      | none => exact z (by simp [Hit, es])
      | some x =>
        have h1 := List.mem_of_find?_eq_some es
        obtain ⟨h2, rfl, -⟩ : x.i = i ∧ x.tag = t ∧ x.ct = ct := by simpa using List.find?_some es
        by_cases hp : s.Pending x
        swap; · exact z (by simp [Hit, es, hp])
        refine le_trans (Privacy.Pr_mono _ fun F _ e => ?_)
          (chunks_le hl hH.tracks h2 (apart hS hH hc) (h2 ▸ hH.hash x h1) hp c)
        obtain ⟨-, x', a, -, -, b⟩ := e
        cases es.symm.trans a; exact b
    · refine le_trans (Privacy.Pr_mono _ fun F _ e => ⟨?_, e.2.2.2⟩)
        (h2_le (fun _ _ => 0) hH.tracks (apart hS hH hc) (η.2 (i, t, x)) v)
      simpa only [Correct, withKey, Function.update_self] using e.2.2.1

theorem win2_le (hS : S.H.Spread ε₁ εT) {η n} {x : Option (WX S u RR M)} {ρ} (l : Chunks S)
    (h : ∀ y, x = some y → AtW i η n y ρ) (hc : ¬ Clash η (n + 1) (tags2 i x)) :
    Pr (UF S) (fun F => Win2 i (coe' (ρ.overlay F)) x l) ≤ l.card * (S.P.l : ℝ≥0∞)⁻¹ := by
  by_cases hx : ∃ s y, x = some (.srv (.hide s y)) ∧ y.i = i ∧ s.Pending y
  swap; · exact (pr_eq_zero fun F _ ⟨s, y, a, b, c, _⟩ => hx ⟨s, y, a, b, c⟩).le.trans zero_le
  obtain ⟨s, y, rfl, hi, hp⟩ := hx
  obtain ⟨hH, hh⟩ := h _ rfl
  have := Hidden.Valid.finset (M := fun _ : S.SymQ => S.P.Mu) (ρ := ρ.get) l
    (φ := fun c F => trueChunks (coe' F) y = c) fun c _ =>
    chunks_le hl hH.tracks hi (apart hS hH hc) (hi ▸ hh) hp c
  refine le_trans (Privacy.Pr_mono _ fun F _ ⟨s', y', a, _, _, b⟩ => ?_) this
  cases a
  exact ⟨_, b, rfl⟩

variable {B : Adv S u RR M α} {T qE qV : ℕ}

/-- The bound on collisions of tag hashes. -/
noncomputable def clashErr (S : Suite) (εT : ℝ≥0∞) (T qE qV : ℕ) : ℝ≥0∞ :=
  8 * ((T + qE + qV + (qE * S.P.nMain + 1) : ℕ) : ℝ≥0∞) ^ 3 * εT

omit hl in
theorem avg_le {n} [NeZero n] {a b : ℝ≥0∞}
    (f c : (S.SymQ → S.P.Mu) → Outs S u → Eta S u → Fin n → ℝ≥0∞)
    (h : ∀ Z η k, Ex (UF S) (f · Z η k) ≤ a + Ex (UF S) (c · Z η k))
    (hc : ∀ F Z η₁ k, Ex (PMF.uniformOfFintype _) (fun η => c F Z (η, η₁) k) ≤ b) :
    (Ex (UF S) fun F => Ex (PMF.uniformOfFintype _) fun Z => Ex (PMF.uniformOfFintype _) fun η =>
      Ex (PMF.uniformOfFintype _) fun k => f F Z η k) ≤ a + b := by
  rw [Hidden.ex_comm]
  refine ex_le_of_le _ fun Z _ => ?_
  simp only [Hidden.ex_comm _ (PMF.uniformOfFintype (Fin n))]
  refine ex_le_of_le _ fun k _ => ?_
  rw [Hidden.ex_comm]
  refine (ex_mono _ fun η _ => h Z η k).trans ?_
  rw [ex_add, ex_const, Hidden.ex_comm]
  refine add_le_add le_rfl (ex_le_of_le _ fun F _ => ?_)
  rw [ex_unif_prod, Hidden.ex_comm]
  exact ex_le_of_le _ fun η₁ _ => hc F Z η₁ k

omit hl in
theorem avg_le' {n} [NeZero n] {a b : ℝ≥0∞}
    (f c : (S.SymQ → S.P.Mu) → Outs S u → Eta S u → Fin n → ℝ≥0∞) (d : Outs S u → Eta S u → Fin n → ℝ≥0∞)
    (h : ∀ Z η k, Ex (UF S) (f · Z η k) ≤ d Z η k + Ex (UF S) (c · Z η k))
    (hd : ∀ Z η, Ex (PMF.uniformOfFintype _) (d Z η) ≤ a)
    (hc : ∀ F Z η₁ k, Ex (PMF.uniformOfFintype _) (fun η => c F Z (η, η₁) k) ≤ b) :
    (Ex (UF S) fun F => Ex (PMF.uniformOfFintype _) fun Z => Ex (PMF.uniformOfFintype _) fun η =>
      Ex (PMF.uniformOfFintype _) fun k => f F Z η k) ≤ a + b := by
  have := avg_le (a := 0) c c (fun _ _ _ => le_add_self) hc
  rw [Hidden.ex_comm] at this ⊢
  simp only [Hidden.ex_comm (UF S) (PMF.uniformOfFintype (Eta S u)),
    Hidden.ex_comm (UF S) (PMF.uniformOfFintype (Fin n)), zero_add] at this ⊢
  refine (ex_mono _ fun Z _ => ex_mono _ fun η _ => ex_mono _ fun k _ => h Z η k).trans ?_
  simp only [ex_add]
  exact add_le_add (ex_le_of_le _ fun Z _ => ex_le_of_le _ fun η _ => hd Z η) this

omit hl in
open Classical in
theorem clash2_le (hS : S.H.Spread ε₁ εT) (hB : Bounded B T qE qV) (F Z η₁ k) :
    Ex (PMF.uniformOfFintype _) (fun η => wp ((pre2 K Z (η, η₁) G i B k).sim (eK K H (coe' F)) [])
      (Quantum.out fun o => if Clash η (qE * S.P.nMain + 1) (tags2 i o.1.1) then 1 else 0)
      (start _ _)) ≤ clashErr S εT T qE qV := by
  refine le_trans (ex_mono _ fun η _ => ?_) (clash_le K H (coe' F) hS
      (c := fun η => upTo K Z (η, η₁) G i w2 B k) (fun η => meas_upTo K Z G i _ _ _)
      (local_upTo K H _ Z η₁ G i hB _ k) (tags2 i) _)
  rw [pre2, wp_sim_bind]
  refine wp_mono _ (fun o φ => ?_) _
  rw [wp_sim_map]
  exact wp_mul_nsq_le (Sub.sim (eK_sub K H (coe' F)) (ecall K (.inl (.inr (knownChunks o.1)))) o.2)
      (if Clash η (qE * S.P.nMain + 1) (tags2 i o.1) then 1 else 0) φ

open Classical in
theorem exp1_le (hS : S.H.Spread ε₁ εT) (hB : Bounded B T qE qV) (n) [NeZero n]
    (ht : ∀ η g x (w : M.W),
      (test1 (RR := RR) K η i x w).eval g = PMF.pure (decide (Win1 K η i g x w))) :
    Ex (UF S) (fun F => (exp1 K G i B n).winAt K H (coe' F)) ≤
      (S.P.l : ℝ≥0∞)⁻¹ + clashErr S εT T qE qV := by
  refine avg_le (fun F Z η k => EProg.winAt K (pre1 K Z η G i B k >>= fun o =>
      syms K (test1 K η i o.1 o.2)) H (coe' F)) _ (fun Z η k => win_le K H
    (Win := fun g o => Win1 K η i g o.1 o.2) (fun o g => ht η g o.1 o.2)
    (bad := fun o => Clash η.1 (qE * S.P.nMain + 1) (tags1 K i o)) ?_) fun F Z η₁ k => ?_
  · rw [pre1, sim_bind, always_bind]
    refine (upTo_always K H Z η G i hB _ k).mono fun o φ h => ?_
    erw [sim_bind, always_bind]
    refine (keep_asked K H (Cost.ask _) _ _).mono fun o' φ' e => ?_
    exact (Classical.em _).imp_right fun hc => .inr (win1_le K hl hS (e ▸ h.1) hc)
  · refine clash_le K H _ hS (c := fun η => pre1 K Z (η, η₁) G i B k) (fun η =>
      (meas_upTo K Z G i _ _ _).bind (m := 0) fun _ => (Cost.ask _).bind (m := 0) fun _ => .pure _ _)
      ?_ _ _
    simp only [pre1, subst_bind]
    exact (local_upTo K H _ Z η₁ G i hB _ k).bind (m := 0) fun _ => .const
      (cost_toG K H _ ((Cost.ask _).bind (m := 0) fun _ => .pure _ _))

end Sylvanite.Suite.QPrf
