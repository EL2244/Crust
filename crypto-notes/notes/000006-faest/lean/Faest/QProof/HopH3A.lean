import Faest.QProof.BBBV2
import Faest.QProof.Games
/-! Abstract signers for the `H₃` step. -/
namespace Faest.H3
open Ctx
variable {C : Ctx} {d : Nat} {α σ τ X : Type}

theorem le_eq' {a b : Rat} (h : a = b) : a ≤ b := h ▸ Rat.le_refl
theorem V_le {H : Fn C.P.M} {Rl : σ → τ → Prop} {sg : Sg σ} {sg' : Sg τ} (ok : SgOK sg')
    (h : ∀ msg s s' F F', Rl s s' → (∀ r t, Rl r.2 t → F r ≤ F' (r.1, t)) → (∀ r, 0 ≤ F' r) →
      sg msg s F ≤ sg' msg s' F') {K : α → σ → QState d → Rat}
    {K' : α → τ → QState d → Rat} (hK' : KOK K') (hK : ∀ a s s' ψ, Rl s s' → K a s ψ ≤ K' a s' ψ)
    (p : QProg C.WSig C.P.M d α) (s s' ψ) (hr : Rl s s') : V H sg p s ψ K ≤ V H sg' p s' ψ K' := by
  induction p generalizing s s' ψ with
  | pure a => exact hK a s s' ψ hr
  | unif n k ih => exact avg_mono fun i => ih i s s' ψ hr
  | query q k ih =>
    cases q with
    | ro x => exact ih _ s s' ψ hr
    | sign msg => exact h msg s s' _ _ hr (fun r t hr => ih _ _ _ ψ hr) fun r => (V_range ok hK' _ _ _).1
  | gate U _ k ih => exact ih s s' _ hr
  | measure b k ih => have := ih true s s' (cut b true ψ) hr; have := ih false s s' (cut b false ψ) hr; simp only [V]; grind
  | qquery x put hk k ih => exact ih s s' _ hr

abbrev Tv (C : Ctx) := BitVec (C.P.lam + 128)
abbrev Hist (C : Ctx) := List ((C.Mu × C.Key) × Tv C)
abbrev St2 (C : Ctx) := C.Log × Hist C

structure Base (C : Ctx) where
  mu : Bits → C.Mu
  SR : C.Mu → Tv C → Option Bits × C.Ch1 × C.Ch2

variable (B : Base C)
def out (msg : Bits) (s : C.Log) (t : Tv C) : Option Bits × C.Log :=
  ((B.SR (B.mu msg) t).1, (msg, B.mu msg, (B.SR (B.mu msg) t).2.1, (B.SR (B.mu msg) t).2.2, (B.SR (B.mu msg) t).1) :: s)
def cnt (s : C.Log) (μ : C.Mu) : Nat := s.countP fun r => r.2.1 == μ

def sgT [Enum X] (t : X → C.Mu → Tv C) : Sg C.Log := fun msg s F => avg fun x => F (out B msg s (t x (B.mu msg)))
theorem sgT_ok [Enum X] [Nonempty X] (t : X → C.Mu → Tv C) : SgOK (sgT B t) := fun _ _ _ _ _ h =>
  ⟨avg_nonneg fun _ => (h _).1, avg_le fun _ => (h _).2⟩

abbrev Use (C : Ctx) (X : Type) := X → C.Mu → Hist C → Option (Tv C × Hist C)
def stepW (u : Use C X) (x : X) : Stp (St2 C) := fun msg s =>
  (u x (B.mu msg) s.2).map fun r => ((out B msg s.1 r.1).1, (out B msg s.1 r.1).2, r.2)
def NC (s : C.Log) (msg : Bits) : Prop := ∀ r ∈ s, r.2.1 = B.mu msg → r.1 = msg
open Classical in
noncomputable def stpTab {n : Nat} (u : Use C X) (T : C.Mu × Fin n → X) : Stp (St2 C) := fun msg s =>
  if h : cnt s.1 (B.mu msg) < n ∧ NC B s.1 msg then stepW B u (T (B.mu msg, ⟨_, h.1⟩)) msg s else none
open Classical in
noncomputable def sgAvg [Enum X] (n : Nat) (u : Use C X) : Sg (St2 C) := fun msg s F =>
  if cnt s.1 (B.mu msg) < n ∧ NC B s.1 msg then avg fun x => dsg (stepW B u x) msg s F else 0

theorem stepW_log {u : Use C X} {x msg s r} (h : stepW B u x msg s = some r) :
    ∃ t hs, u x (B.mu msg) s.2 = some (t, hs) ∧ r = ((out B msg s.1 t).1, (out B msg s.1 t).2, hs) := by
  unfold stepW at h
  cases e : u x (B.mu msg) s.2 with
  | none => simp [e] at h
  | some y => rw [e] at h; exact ⟨y.1, y.2, rfl, (Option.some.inj h).symm⟩
theorem cnt_out (msg s t μ) : cnt (out B msg s t).2 μ = cnt s μ + if B.mu msg = μ then 1 else 0 := by
  simp [cnt, out, List.countP_cons]

/-- The run reads only table entries that are still ahead. -/
theorem tab_future {H : Fn C.P.M} {n} (u : Use C X) {T T' : C.Mu × Fin n → X} (K : α → St2 C → QState d → Rat)
    (p : QProg C.WSig C.P.M d α) (s : St2 C) (ψ) (h : ∀ i, cnt s.1 i.1 ≤ i.2.val → T i = T' i) :
    V H (dsg (stpTab B u T)) p s ψ K = V H (dsg (stpTab B u T')) p s ψ K := by
  induction p generalizing s ψ with
  | pure a => rfl
  | unif j k ih => exact avg_congr fun i => ih i s ψ h
  | query q k ih =>
    cases q with
    | ro x => exact ih _ s ψ h
    | sign msg =>
      simp only [V, ans, dsg, stpTab]
      split
      · rename_i c
        rw [← h (B.mu msg, ⟨_, c.1⟩) (Nat.le_refl _)]
        cases e : stepW B u (T (B.mu msg, ⟨_, c.1⟩)) msg s with
        | none => rfl
        | some r =>
          obtain ⟨t, hs, _, rfl⟩ := stepW_log B e
          exact ih _ _ ψ fun i hi => h i (by rw [cnt_out] at hi; omega)
      · rfl
  | gate U _ k ih => exact ih s _ h
  | measure b k ih => simp only [V]; rw [ih true s _ h, ih false s _ h]
  | qquery x put hk k ih => exact ih s _ h

theorem tab_avg [Enum X] [Nonempty X] {H : Fn C.P.M} {n} (u : Use C X) (K : α → St2 C → QState d → Rat)
    (p : QProg C.WSig C.P.M d α) (s : St2 C) (ψ) :
    avg (fun T : C.Mu × Fin n → X => V H (dsg (stpTab B u T)) p s ψ K) = V H (sgAvg B n u) p s ψ K := by
  induction p generalizing s ψ with
  | pure a => exact avg_const _
  | unif j k ih => simp only [V]; rw [avg_comm]; exact avg_congr fun i => ih i s ψ
  | query q k ih =>
    cases q with
    | ro x => exact ih _ s ψ
    | sign msg =>
      simp only [V, ans, sgAvg]
      split
      · rename_i c
        rw [avg_upd (B.mu msg, (⟨_, c.1⟩ : Fin n)), avg_comm]
        refine avg_congr fun x => ?_
        simp only [dsg, stpTab, dite_eq_left c, upd_same]
        cases e : stepW B u x msg s with
        | none => exact avg_const _
        | some r =>
          obtain ⟨t, hs, _, rfl⟩ := stepW_log B e
          simp only [Option.elim]
          rw [← ih]
          refine avg_congr fun T => tab_future B u K _ _ ψ fun i hi => upd_ne _ _ ?_
          rintro rfl
          rw [cnt_out] at hi; simp at hi; omega
      · rename_i c; simp only [dsg, stpTab, dite_eq_right c]; exact avg_const _
  | gate U _ k ih => exact ih s _
  | measure b k ih => simp only [V, avg_add]; rw [ih true, ih false]
  | qquery x put hk k ih => exact ih s _

theorem noClash_cons {r} {s : C.Log} (h : C.noClash s = false) : C.noClash (r :: s) = false := by
  cases e : C.noClash (r :: s)
  · rfl
  · rw [← h]; symm
    simp only [noClash, List.all_eq_true] at e ⊢
    exact fun a ha b hb => e a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)

theorem doomed [Enum X] {H : Fn C.P.M} (t : X → C.Mu → Tv C) {K : α → C.Log → QState d → Rat}
    (hK : ∀ a s ψ, C.noClash s = false → K a s ψ = 0) (p : QProg C.WSig C.P.M d α) (s ψ)
    (h : C.noClash s = false) : V H (sgT B t) p s ψ K = 0 := by
  induction p generalizing s ψ with
  | pure a => exact hK a s ψ h
  | unif j k ih => simp only [V, ih _ s ψ h, avg_zero]
  | query q k ih =>
    cases q with
    | ro x => exact ih _ s ψ h
    | sign msg =>
      simp only [V, ans, sgT]
      exact (avg_congr (g := fun _ => 0) fun x => ih _ _ ψ (noClash_cons h)).trans avg_zero
  | gate U _ k ih => exact ih s _ h
  | measure b k ih => simp only [V, ih _ s _ h]; grind
  | qquery x put hk k ih => exact ih s _ h

def cm (s : C.Log) (msg : Bits) : Nat := s.countP fun r => r.1 == msg

theorem clash_of {s : C.Log} {msg t} (h : cm s msg < cnt s (B.mu msg)) : C.noClash (out B msg s t).2 = false := by
  cases e : C.noClash (out B msg s t).2
  · rfl
  · refine absurd (List.countP_mono_left fun r hr hm => ?_) (Nat.not_le.2 h)
    simp only [noClash, List.all_eq_true] at e
    have := e r (List.mem_cons_of_mem _ hr) _ (List.mem_cons_self ..)
    simp_all

theorem clash_nc {s : C.Log} {msg t} (h : ¬ NC B s msg) : C.noClash (out B msg s t).2 = false := by
  cases e : C.noClash (out B msg s t).2
  · rfl
  · refine absurd (fun r hr hm => ?_) h
    simp only [noClash, List.all_eq_true] at e
    have := e r (List.mem_cons_of_mem _ hr) _ (List.mem_cons_self ..)
    simp_all

def uR (t : X → C.Mu → Tv C) : Use C X := fun x μ h => some (t x μ, h)

theorem real_le [Enum X] [Nonempty X] {H : Fn C.P.M} (t : X → C.Mu → Tv C) {n : Nat}
    {K : α → C.Log → QState d → Rat} (hK : ∀ a s ψ, C.noClash s = false → K a s ψ = 0)
    (p : QProg C.WSig C.P.M d α) (s : St2 C) (ψ)
    (hr : ∀ msg, p.AtMost (WQ.isSignOf msg) (fun _ => false) (n - cm s.1 msg)) :
    V H (sgT B t) p s.1 ψ K ≤ V H (sgAvg B n (uR t)) p s ψ (fun a s => K a s.1) := by
  induction p generalizing s ψ with
  | pure a => exact Rat.le_refl
  | unif j k ih => exact avg_mono fun i => ih i s ψ fun msg => hr msg i
  | query q k ih =>
    cases q with
    | ro x => exact ih _ s ψ fun msg => (ite_eq_right (by simp [WQ.isSignOf])).mp (hr msg) _
    | sign msg =>
      have h1 := ((ite_eq_left (by simp [WQ.isSignOf])).mp (hr msg)).1
      simp only [V, ans]
      rw [sgT, sgAvg]
      split
      · refine avg_mono fun x => ih (out B msg s.1 (t x (B.mu msg))).1 ((out B msg s.1 (t x (B.mu msg))).2, s.2) ψ
          fun m => ?_
        by_cases e : msg = m
        · subst e
          have := ((ite_eq_left (by simp [WQ.isSignOf])).mp (hr msg)).2 (out B msg s.1 (t x (B.mu msg))).1
          simpa [cm, out, List.countP_cons, Nat.sub_add_eq] using this
        · have := (ite_eq_right (by simp [WQ.isSignOf, e])).mp (hr m) (out B msg s.1 (t x (B.mu msg))).1
          simpa [cm, out, List.countP_cons, e] using this
      · rename_i c
        refine le_eq' ((avg_congr (g := fun _ => 0) fun x => doomed B _ hK _ _ ψ ?_).trans avg_zero)
        by_cases nc : NC B s.1 msg
        · exact clash_of B (by have : ¬ cnt s.1 (B.mu msg) < n := fun l => c ⟨l, nc⟩; omega)
        · exact clash_nc B nc
  | gate U h k ih => exact ih s _ hr
  | measure b k ih =>
    have := ih true s (cut b true ψ) fun m => hr m _
    have := ih false s (cut b false ψ) fun m => hr m _
    simp only [V]; grind
  | qquery x put hk k ih => exact ih s _ fun m => (ite_eq_right (by simp)).mp (hr m)

/-! The signer behind `memo`. -/
abbrev Mem (C : Ctx) := List ((Bits × C.Key) × Option Bits)
def sgM [Enum X] (ρf : X → C.Key) (sg : Sg σ) : Sg (σ × Mem C) := fun msg s F =>
  avg fun x => match s.2.lookup (msg, ρf x) with
    | some o => F (o, s)
    | none => sg msg s.1 fun r => F (r.1, r.2, ((msg, ρf x), r.1) :: s.2)
theorem sgM_ok [Enum X] [Nonempty X] (ρf : X → C.Key) {sg : Sg σ} (ok : SgOK sg) : SgOK (sgM ρf sg) :=
  fun msg s F c hc h => by
    have : ∀ x, 0 ≤ (match s.2.lookup (msg, ρf x) with
        | some o => F (o, s)
        | none => sg msg s.1 fun r => F (r.1, r.2, ((msg, ρf x), r.1) :: s.2)) ∧
        (match s.2.lookup (msg, ρf x) with
        | some o => F (o, s)
        | none => sg msg s.1 fun r => F (r.1, r.2, ((msg, ρf x), r.1) :: s.2)) ≤ c := fun x => by
      split
      · exact h _
      · exact ok _ _ _ c hc fun _ => h _
    exact ⟨avg_nonneg fun x => (this x).1, avg_le fun x => (this x).2⟩

def uM (ρf : X → C.Key) : Use C (X × C.Ans) := fun y μ h => match h.lookup (μ, ρf y.1) with
  | some t => some (t, h)
  | none => some (y.2.setWidth _, ((μ, ρf y.1), y.2.setWidth _) :: h)

def ent (msg : Bits) (t : Tv C) : Bits × C.Mu × C.Ch1 × C.Ch2 × Option Bits :=
  (msg, B.mu msg, (B.SR (B.mu msg) t).2.1, (B.SR (B.mu msg) t).2.2, (B.SR (B.mu msg) t).1)

structure RM (s : St2 C) (s' : C.Log × Mem C) : Prop where
  set : ∀ e, e ∈ s.1 ↔ e ∈ s'.1
  mu : ∀ r ∈ s.1, r.2.1 = B.mu r.1
  hit : ∀ msg ρ t, NC B s.1 msg → s.2.lookup (B.mu msg, ρ) = some t →
    s'.2.lookup (msg, ρ) = some (B.SR (B.mu msg) t).1 ∧ ent B msg t ∈ s.1
  miss : ∀ msg ρ, s.2.lookup (B.mu msg, ρ) = none → s'.2.lookup (msg, ρ) = none

theorem lk_ne {κ ν : Type} [BEq κ] [LawfulBEq κ] {a b : κ} (h : a ≠ b) (v : ν) (l) :
    List.lookup a ((b, v) :: l) = l.lookup a := by
  rw [List.lookup_cons, show (a == b) = false by simpa using h]

theorem memo_avg [Enum X] [Nonempty X] (hM : C.P.lam + 128 ≤ C.P.M) (ρf : X → C.Key) {n} (G : Fn C.P.M)
    {K : α → C.Log → QState d → Rat} (hK : KOK K)
    (hs : ∀ a s s' ψ, (∀ e, e ∈ s ↔ e ∈ s') → K a s ψ = K a s' ψ) (p : QProg C.WSig C.P.M d α) (ψ) :
    V G (sgAvg B n (uM ρf)) p ([], []) ψ (fun a s => K a s.1) ≤
      V G (sgM ρf (sgT B fun (t : Tv C) _ => t)) p ([], []) ψ fun a s => K a s.1 := by
  refine V_le (Rl := RM B) (sgM_ok _ (sgT_ok B _)) ?_ (fun a s => hK a s.1)
    (fun a s s' ψ r => le_eq' (hs _ _ _ _ r.set)) p _ _ ψ ⟨fun _ => Iff.rfl, fun _ h => (List.not_mem_nil h).elim, fun _ _ _ _ h => by simp at h, fun _ _ _ => rfl⟩
  intro msg s s' F F' r h h0
  unfold sgAvg; split
  · rename_i c
    rw [avg_prod, sgM]
    refine avg_mono fun x => ?_
    have nc : ∀ {m e}, NC B (e :: s.1) m → NC B s.1 m := fun h r hr => h r (List.mem_cons_of_mem _ hr)
    have mu' : ∀ t, ∀ r ∈ ent B msg t :: s.1, r.2.1 = B.mu r.1 := fun t r hr => by
      rcases List.mem_cons.1 hr with rfl | hr
      · rfl
      · exact ‹RM B s s'›.mu r hr
    cases e : s.2.lookup (B.mu msg, ρf x) with
    | some t =>
      have ⟨h1, h2⟩ := r.hit msg _ t c.2 e
      simp only [dsg, stepW, uM, e, h1, Option.map, Option.elim, avg_const]
      refine h ((out B msg s.1 t).1, (out B msg s.1 t).2, s.2) s' ⟨fun y => ?_, mu' t, fun m ρ t' n l => ?_, r.miss⟩
      · rw [← r.set]
        exact ⟨fun m => (List.mem_cons.1 m).elim (fun e => e ▸ h2) id, List.mem_cons_of_mem _⟩
      · exact ⟨(r.hit m ρ t' (nc n) l).1, List.mem_cons_of_mem _ (r.hit m ρ t' (nc n) l).2⟩
    | none =>
      simp only [dsg, stepW, uM, e, r.miss _ _ e, Option.map, Option.elim, sgT]
      rw [← Reg.setWidth hM fun t => F' ((out B msg s'.1 t).1, (out B msg s'.1 t).2,
        ((msg, ρf x), (out B msg s'.1 t).1) :: s'.2)]
      refine avg_mono fun a => h (_, (out B msg s.1 _).2, _) (_, _) ⟨fun y => ?_, mu' _, fun m ρ t' n l => ?_, fun m ρ l => ?_⟩
      · simp only [out, List.mem_cons, r.set]
      · by_cases k : (B.mu m, ρ) = (B.mu msg, ρf x)
        · obtain ⟨k1, rfl⟩ := Prod.mk.inj k
          obtain rfl : msg = m := n _ (List.mem_cons_self ..) k1.symm
          simp only [List.lookup_cons_self, Option.some.injEq] at l ⊢
          subst l
          exact ⟨rfl, List.mem_cons_self ..⟩
        · rw [lk_ne k] at l
          have := r.hit m ρ t' (nc n) l
          refine ⟨?_, List.mem_cons_of_mem _ this.2⟩
          rw [lk_ne (fun z => k (by obtain ⟨rfl, rfl⟩ := Prod.mk.inj z; rfl))]; exact this.1
      · by_cases k : (B.mu m, ρ) = (B.mu msg, ρf x)
        · rw [k, List.lookup_cons_self] at l; cases l
        · rw [lk_ne k] at l
          rw [lk_ne (fun z => k (by obtain ⟨rfl, rfl⟩ := Prod.mk.inj z; rfl))]; exact r.miss m ρ l
  · refine avg_nonneg fun x => ?_
    split
    · exact h0 _
    · exact avg_nonneg fun _ => h0 _

end Faest.H3
