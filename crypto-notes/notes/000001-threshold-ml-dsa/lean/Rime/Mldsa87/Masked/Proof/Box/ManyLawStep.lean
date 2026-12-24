import Common.Hops.Proof.Basic
import Common.Tools.Prog
import Rime.Mldsa87.Masked.Proof.Box.ManySpec
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Core.Many
open Classical Finset Function Shared.Games Common
open Rime.Mldsa87.MaskedForm.Constants (Table flagLaw Picked)
open Rime.Mldsa87.Constants (wide onCoset centre)
open Rime.Constants (coin after)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} (C' : PieceSet (Masked.setting ρ W))
abbrev Held (ρ : Row) (W : World ρ.n) := State ρ W (Content ρ W)
abbrev Plan := Option Pick × List Bool × Option (Vec 7 Fq)
def wLaw (ρ : Row) (l : Law) (A : Mat) : PMF (Vec 8 Fq) := if l = .real then (wide 1 ρ.V 0).map (image A) else unif _
def one (ρ : Row) (l : Law) (k : Start) (key : Vec 8 Fq) (mu : Dig) (C : Cells) {h : ℕ} (N : Fin h → Pair) (w : Fin h → Vec 8 Fq)
    (o : Fin 8 → Out) : PMF Plan :=
  (pickOn k.g ρ.hidden key mu C o).elim (pure (none, [], none)) fun p => (some p, ·) <$> planLaw (ρ := ρ) l k.A p.c N w
def Content.put (c : Content ρ W) (i : Fin ρ.n) (w : Fin ρ.K → Vec 8 Fq) : Content ρ W := { c with w := update c.w i (some w) }
def Content.done (c : Content ρ W) (p : Fin ρ.K → Plan) : Content ρ W := { c with plan := some p }
def Content.sign (c : Content ρ W) (i : Fin ρ.n) : Content ρ W := { c with signed := insert i c.signed, spoilt := c.plan.isNone }
def Held.swap (s : Held ρ W) (m : ℕ) (c : Content ρ W) : Held ρ W := { s with contents := s.contents.set m c }
def Held.write (s : Held ρ W) (t : Cover) : Held ρ W := { s with set := t }
def Content.Last (c : Content ρ W) : Prop := ¬ c.spoilt ∧ ∀ j ∈ c.honest, (c.w j).isSome
def bound' (l : Law) (s : Held ρ W) (key : Vec 8 Fq) (m : ℕ) (c : Content ρ W) (off : Masked.Wraps ρ) (w : Fin ρ.K → Vec 8 Fq) :
    P (Option (Fin ρ.K → High) × Held ρ W) :=
  if c.Last then
    .draw (unif (Fin ρ.K → Fin 8 → Out)) fun o => .draw (each ρ.K fun k => one ρ l s.k key c.mu (cellsAt s.k.A ρ.t ρ.hidden (off k) (w k))
      (fun j => shareOf ((s.shares (c.member j)).getD 0) (c.member j) c.S) (fun j => (c.w (c.member j)).elim 0 (· k)) (o k)) fun p =>
      .ret (some fun k => cellOf (w k),
        (s.swap m (c.done p)).write (s.set.puts (fun k => points c.mu (cellsAt s.k.A ρ.t ρ.hidden (off k) (w k))) o))
  else .ret (some fun k => cellOf (w k), s.swap m c)
theorem staged_bind (m : ℕ) (i : Fin ρ.n) (off : Masked.Wraps ρ) (s : Held ρ W) :
    (∀ l, staged C' l (.bind m i off) s = pure (none, s)) ∨ ∃ c key, s.contents[m]? = some c ∧ ¬ s.lost ∧ i ∈ c.honest ∧ c.w i = none ∧
      ∀ l, staged C' l (.bind m i off) s = .draw (each ρ.K fun _ => wLaw ρ l s.k.A) fun w => bound' l s key m (c.put i w) off w := by
  obtain ⟨k, asked, _ | img, shares, lost, contents, set⟩ := s
  · exact .inl fun l => rfl
  rcases hc : contents[m]? with _ | c
  · exact .inl fun l => by simp only [staged, hc]
  by_cases h : ¬ lost ∧ i ∈ c.honest ∧ c.w i = none
  · refine .inr ⟨c, ∑ C, img C, rfl, h.1, h.2.1, h.2.2, fun l => ?_⟩
    simp only [staged, hc, if_pos h]
    refine congrArg (Prog.draw _) (funext fun w => ?_)
    unfold bound'
    change @ite _ _ (_) _ _ = _
    by_cases e : (c.put i w).Last
    · rw [if_pos e]; refine Eq.trans (if_pos ?_) rfl; exact e
    · rw [if_neg e]; refine Eq.trans (if_neg ?_) rfl; exact e
  · exact .inl fun l => by simp only [staged, hc, if_neg h]
theorem staged_sign (m : ℕ) (i : Fin ρ.n) (c₀ : Fin ρ.K → Option Out) (s : Held ρ W) :
    (∀ l, staged C' l (.sign m i c₀) s = pure (none, s)) ∨ ∃ c w E, s.contents[m]? = some c ∧ c.w i = some w ∧ s.shares i = some E ∧
      i ∉ c.signed ∧ ((c.plan.isSome ∧ ∃ r, ∀ l, staged C' l (.sign m i c₀) s = pure (r, s.swap m (c.sign i))) ∨
      (c.plan = none ∧ ∀ l, staged C' l (.sign m i c₀) s = .draw (each ρ.K fun k => (steered c₀ k).elim (pure false) fun ch =>
        flag (ρ := ρ) l s.k.A ch (shareOf E i c.S) (w k)) fun f => .ret (some fun k => (none, f k, none), s.swap m (c.sign i)))) := by
  rcases hc : s.contents[m]? with _ | c
  · exact .inl fun l => by simp only [staged, hc]
  rcases hw : c.w i with _ | w
  · exact .inl fun l => by simp only [staged, hc, hw]
  rcases hE : s.shares i with _ | E
  · exact .inl fun l => by simp only [staged, hc, hw, hE]
  by_cases hs : i ∈ c.signed
  · exact .inl fun l => by simp only [staged, hc, hw, hE, hs, decide_true]
  refine .inr ⟨c, w, E, rfl, hw, rfl, hs, ?_⟩
  rcases hp : c.plan with _ | p
  · exact .inr ⟨rfl, fun l => by simp only [staged, hc, hw, hE, hs, decide_false, hp, Held.swap, Content.sign]; rfl⟩
  · exact .inl ⟨rfl, _, fun l => by simp only [staged, hc, hw, hE, hs, decide_false, hp, Held.swap, Content.sign]; rfl⟩

variable (cw cf cp : ℝ)
def Content.bounds (c : Content ρ W) : Finset (Fin ρ.n) := univ.filter fun i => (c.w i).isSome
def Content.charge (c : Content ρ W) : ℝ := ρ.K * (#c.bounds * cw + if c.plan.isSome then cp else #c.signed * cf)
def Held.total (s : Held ρ W) : ℝ := (s.contents.map (Content.charge cw cf cp)).sum
theorem sum_set {κ : Type} (f : κ → ℝ) {l : List κ} {m : ℕ} {c : κ} (h : l[m]? = some c) (c' : κ) :
    ((l.set m c').map f).sum = (l.map f).sum - f c + f c' := by
  induction l generalizing m with
  | nil => simp at h
  | cons x l ih =>
    cases m with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; simp; ring
    | succ m => simp only [List.getElem?_cons_succ] at h; simp only [List.set_cons_succ, List.map_cons, List.sum_cons, ih h]; ring
theorem total_swap {s : Held ρ W} {m : ℕ} {c : Content ρ W} (h : s.contents[m]? = some c) (c' : Content ρ W) :
    (s.swap m c').total cw cf cp = s.total cw cf cp - c.charge cw cf cp + c'.charge cw cf cp := sum_set _ h c'
theorem charge_put {c : Content ρ W} {i : Fin ρ.n} (h : c.w i = none) (w : Fin ρ.K → Vec 8 Fq) :
    (c.put i w).charge cw cf cp = c.charge cw cf cp + ρ.K * cw := by
  have : (c.put i w).bounds = insert i c.bounds := by
    ext j; rw [mem_insert, Content.bounds, Content.bounds, mem_filter, mem_filter]
    by_cases e : j = i <;> simp [Content.put, e]
  have e : (c.put i w).charge cw cf cp = ρ.K * (#(c.put i w).bounds * cw + if c.plan.isSome then cp else #c.signed * cf) := rfl
  rw [e, this, card_insert_of_notMem (by simp [Content.bounds, h]), Content.charge]; push_cast; ring
theorem charge_done {c : Content ρ W} (h : c.plan = none) (h' : c.signed = ∅) (p : Fin ρ.K → Plan) :
    (c.done p).charge cw cf cp = c.charge cw cf cp + ρ.K * cp := by
  have : (c.done p).bounds = c.bounds := rfl
  rw [Content.charge, this]; simp [Content.charge, Content.done, h, h']; ring
theorem charge_sign {c : Content ρ W} {i : Fin ρ.n} (h : i ∉ c.signed) :
    (c.sign i).charge cw cf cp = c.charge cw cf cp + if c.plan.isSome then 0 else ρ.K * cf := by
  have : (c.sign i).bounds = c.bounds := rfl
  rw [Content.charge, this]
  simp only [Content.charge, Content.sign, card_insert_of_notMem h]; split_ifs <;> push_cast <;> ring

structure Content.Ok (c : Content ρ W) : Prop where
  bound : ∀ i, (c.w i).isSome → i ∈ c.honest
  signed : c.signed ⊆ c.honest
  whole : c.plan.isSome → ∀ j ∈ c.honest, (c.w j).isSome
  clean : ¬ c.spoilt → c.plan = none → c.signed = ∅
structure Held.Ok (φ : Figures) (s : Held ρ W) : Prop where
  good : φ.Good s.k.A ∧ φ.Even s.k.g ∨ s.lost ∧ ∀ c ∈ s.contents, ∀ i, c.w i = none
  checked : ∀ i E, s.shares i = some E → ∀ S : SignerSet (Masked.setting ρ W), i ∈ S.1 → keyCheck ρ.nb ρ.nom ρ.tilt ρ.off (shareOf E i S)
  few : s.contents.length ≤ W.qS
  loaded : s.contents ≠ [] → ∀ i ∉ W.C, (s.shares i).isSome
  each : ∀ c ∈ s.contents, c.Ok
variable {φ : Figures} {s : Held ρ W}
theorem Held.Ok.swap (H : s.Ok φ) {m : ℕ} {c c' : Content ρ W} (h : s.contents[m]? = some c) (ok : c'.Ok)
    (g : φ.Good s.k.A ∧ φ.Even s.k.g) : (s.swap m c').Ok φ :=
  ⟨.inl g, H.checked, by simpa [Held.swap] using H.few, fun _ => H.loaded (List.ne_nil_of_mem (List.mem_of_getElem? h)),
    fun x hx => (List.mem_or_eq_of_mem_set hx).elim (H.each x) fun e => e ▸ ok⟩
theorem Held.Ok.write (H : s.Ok φ) (t : Cover) : (s.write t).Ok φ := ⟨H.good, H.checked, H.few, H.loaded, H.each⟩
theorem Content.Ok.put {c : Content ρ W} (H : c.Ok) {i : Fin ρ.n} (hi : i ∈ c.honest) (w : Fin ρ.K → Vec 8 Fq) : (c.put i w).Ok := by
  refine ⟨fun j hj => ?_, H.signed, fun hp j hj => ?_, H.clean⟩
  · by_cases e : j = i
    · exact e ▸ hi
    · exact H.bound j (by simpa [Content.put, e] using hj)
  · by_cases e : j = i <;> simp [Content.put, e, H.whole hp j hj]
theorem Content.Ok.done {c : Content ρ W} (H : c.Ok) (l : c.Last) (p : Fin ρ.K → Plan) : (c.done p).Ok :=
  ⟨H.bound, H.signed, fun _ => l.2, fun _ h => by simp [Content.done] at h⟩
theorem Content.Ok.sign {c : Content ρ W} (H : c.Ok) {i : Fin ρ.n} (hi : i ∈ c.honest) : (c.sign i).Ok :=
  ⟨H.bound, insert_subset hi H.signed, H.whole, fun h h' => by simp [Content.sign] at h h'; simp [h'] at h⟩
theorem Held.Ok.lose (H : s.Ok φ) : Held.Ok φ { s with lost := true } :=
  ⟨H.good.imp_right fun g => ⟨rfl, g.2⟩, H.checked, H.few, H.loaded, H.each⟩
theorem Held.Ok.share (H : s.Ok φ) {i : Fin ρ.n} {E : Pieces ρ W}
    (h : ∀ S : SignerSet (Masked.setting ρ W), i ∈ S.1 → keyCheck ρ.nb ρ.nom ρ.tilt ρ.off (shareOf E i S)) :
    Held.Ok φ { s with shares := update s.shares i (some E) } := by
  refine ⟨H.good, fun j E' e S hS => ?_, H.few, fun n j hj => ?_, H.each⟩ <;> by_cases e' : j = i
  · subst e'; simp only [update_self, Option.some.injEq] at e; subst e; exact h S hS
  · exact H.checked j E' (by simpa [e'] using e) S hS
  · simp [e']
  · simpa [e'] using H.loaded n j hj
theorem Held.Ok.live (H : s.Ok φ) (h : ¬ s.lost) : φ.Good s.k.A ∧ φ.Even s.k.g := H.good.resolve_right fun g => h g.1
theorem Held.Ok.used (H : s.Ok φ) {c : Content ρ W} (hc : c ∈ s.contents) {i w} (h : c.w i = some w) :
    φ.Good s.k.A ∧ φ.Even s.k.g := H.good.resolve_right fun g => by simp [g.2 c hc i] at h
theorem keeps (l : Law) (x : Sums.Call ρ W) (H : s.Ok φ) : Leaves (fun r => Held.Ok φ r.2) (staged C' l x s) := by
  cases x with
  | f y => exact Hop.leaves_map _ fun _ => H
  | tries => exact ⟨H.good, H.checked, H.few, H.loaded, H.each⟩
  | deal img =>
    show Held.Ok φ (deal C' img s).2
    unfold deal; split_ifs
    exacts [⟨H.good, H.checked, H.few, H.loaded, H.each⟩, H]
  | load i E =>
    show Held.Ok φ (load C' i E s).2
    unfold load; split
    · dsimp only; split_ifs with h₁ h₂ h₃ h₄
      exacts [H.share h₃.2, H.lose, H.share h₄.2, H.lose, H]
    · exact H
  | start S mu =>
    show Held.Ok φ (start _ s).2
    unfold start; split_ifs with h
    · refine ⟨H.good.imp_right fun g => ⟨g.1, fun c hc => ?_⟩, H.checked, by simpa using h.1, fun _ => h.2, fun c hc => ?_⟩
      · exact (List.mem_append.1 hc).elim (g.2 c) fun e => by rw [List.mem_singleton.1 e]; exact fun _ => rfl
      · exact (List.mem_append.1 hc).elim (H.each c) fun e => by
          rw [List.mem_singleton.1 e]; exact ⟨fun _ h => by simp at h, empty_subset _, fun h => by simp at h, fun _ _ => rfl⟩
    · exact H
  | bind m i off =>
    rcases staged_bind C' m i off s with e | ⟨c, key, hc, hl, hi, hw, e⟩ <;> rw [e]
    · exact H
    intro w
    have ok := (H.each c (List.mem_of_getElem? hc)).put hi w
    dsimp only [bound']; split_ifs with h
    · exact fun o p => (H.swap hc (ok.done h p) (H.live hl)).write _
    · exact H.swap hc ok (H.live hl)
  | sign m i c₀ =>
    rcases staged_sign C' m i c₀ s with e | ⟨c, w, E, hc, hw, hE, hs, e⟩
    · rw [e]; exact H
    have hm := List.mem_of_getElem? hc
    have := H.swap hc ((H.each c hm).sign ((H.each c hm).bound i (by simp [hw]))) (H.used hm hw)
    rcases e with ⟨-, r, e⟩ | ⟨-, e⟩ <;> rw [e]
    exacts [this, fun _ => this]
end Rime.Mldsa87.MaskedForm.Core.Many
