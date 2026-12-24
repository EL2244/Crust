import Gyre.Records.Quantum.Proof.HideStep
import Gyre.Records.Quantum.Proof.ConcealTop
import Gyre.Records.Quantum.Proof.Lazy
/-! # A whole run of world false beside a run on the shifted tables

The second run has a host that never stops, and whose honest code reads the private table for a mask or a gift only where the key
comes from a link. So it does not test whether another key meets a hidden one. The two runs give a player the same replies until the
first run stops or shows a moved value, and such a run stays so. -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Common.Threshold.Witness Gyre.Circuit Classical Finset Prog
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open scoped BigOperators ENNReal
variable {p : Setup} {π : Primitives} {α : Type}

section General
variable {Q Z σ : Type} {R : Q → Type} {V : Z → Type} {h h' : (x : Q) → σ → Prog Z V (R x × σ)} {g g' : (z : Z) → V z}
  {L : σ → σ → Prop} {D : σ → Prop}
theorem serve_stays (stay : ∀ x s, D s → ∀ y ∈ (fixed g (h x s)).support, D y.2) (P : Prog Q R α) :
    ∀ s, D s → ∀ r ∈ (fixed g (P.serve h s)).support, D r.2 := by
  induction P with
  | ret a => intro s hs r hr; obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact hs
  | draw q k ih => intro s hs r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b s hs r hb
  | ask x k ih =>
    intro s hs r hr
    rw [Prog.serve, Common.fixed_bind'] at hr
    obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ih y.1 y.2 (stay x s hs y hy) r hb
/-- Two hosts on two tables serve a program alike until the first run is given up. -/
theorem serve_coupled (stay : ∀ x s, D s → ∀ y ∈ (fixed g (h x s)).support, D y.2)
    (step : ∀ x s s', L s s' → Coupled (fun y y' => (y.1 = y'.1 ∧ L y.2 y'.2) ∨ D y.2) 1 0 (fixed g (h x s)) (fixed g' (h' x s')))
    (P : Prog Q R α) : ∀ s s', L s s' →
    Coupled (fun r r' => (r.1 = r'.1 ∧ L r.2 r'.2) ∨ D r.2) 1 0 (fixed g (P.serve h s)) (fixed g' (P.serve h' s')) := by
  induction P with
  | ret a => exact fun s' s hs => Coupled.pure (.inl ⟨rfl, hs⟩)
  | draw q k ih =>
    exact fun s' s hs => (Coupled.bind (k₂ := 1) (ε₂ := 0) (Coupled.refl q) fun a b e => e ▸ ih a s' s hs).mono
      (fun _ _ => id) (by simp) (by simp)
  | ask x k ih =>
    intro s' s hs
    rw [Prog.serve, Prog.serve, Common.fixed_bind', Common.fixed_bind']
    refine (Coupled.bind (k₂ := 1) (ε₂ := 0) (step x s' s hs) fun y' y e => ?_).mono (fun _ _ => id) (by simp) (by simp)
    rcases e with ⟨e, l⟩ | d
    · rw [e]; exact ih y.1 y'.2 y.2 l
    · exact Coupled.of_supports fun r' hr _ _ => .inr (serve_stays stay _ _ d r' hr)
end General

/-- A read of the private table outside `ψ` goes to the adversary's table. -/
def redirect (ψ : In p π → Prop) : (x : Late.In (kinds p π) ⊕ Side p π) → Tabs p π (Two Late.In.Out Side.Out x)
  | .inr (.inr (.inl x)) => if ψ x then priv x else side (.inl x)
  | y => call y
theorem fixed_redirect (T : Table p π) (ψ : In p π → Prop) (c : Tabs p π α) : fixed T (c.via (redirect ψ)) = fixed (T.blind ψ) c := by
  induction c with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask y k ih =>
    refine .trans ?_ (ih (T.blind ψ y))
    rcases y with y | x | x | a
    · rfl
    · rfl
    · show fixed T ((redirect ψ _).bind _) = _
      simp only [redirect, Table.blind]
      split <;> rfl
    · rfl
theorem fixed_read (z : Seeds p.N π) (T : Table p π) (s : HState p π) (x : In p π) :
    fixed T ((·, s) <$> hread z false s x) = PMF.pure (evalT T (hread z false s x), s) := by
  rw [fixed_map, fixed_evalT T (noDraw_hread ..), PMF.pure_map]

variable [Inhabited π.kem.EK] (z : Seeds p.N π) (ω : Late.Draws (kinds p π)) (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq)
  (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
/-- The host of the second run. -/
def ghost : (x : Hide.Call (Move p π) (In p π)) → HState p π →
    Tabs p π (Hide.Call.Reply (fun _ : Move p π => Sent p π) In.Out x × HState p π)
  | .send mv, s => (fun y => (y.1, s.1, y.2)) <$>
      (moveAt 1 (withU z s.1) ω enc mat Γ H E mv s.2.1 s.2.2).via (redirect (Linked z s.2.1 mv))
  | .ask x, s | .look x, s => (·, s) <$> hread z false s x
/-- The invariant at a state of the host. -/
def SoundH (T : Table p π) (s : HState p π) : Prop := Sound T (withU z s.1) (nth ω.2) ((1 : Stage) = 3) enc s.2.1 s.2.2
/-- The second run is at the shifted state, and the shift moves nothing shown. -/
def Beside (δ : Shift p π) (T : Table p π) (s s' : HState p π) : Prop :=
  s' = δ.hst s ∧ ¬ Stopped (withU z s.1) s.2 ∧ SoundH z ω enc T s ∧ δ.Live s.2.1
/-- The run has stopped, or it shows a moved value. -/
def Gone (δ : Shift p π) (T : Table p π) (s : HState p π) : Prop := Stopped (withU z s.1) s.2 ∨ SoundH z ω enc T s ∧ ¬ δ.Live s.2.1
/-- The reply and the state of the host after a move. -/
def settle (s : Mem p π × Log p π) (y : Sent p π × Mem p π × Log p π) : Sent p π × Mem p π × Log p π :=
  if Clash y.2.2 ∨ Touch z y.2.1.book then ({}, { s.1 with book := y.2.1.book }, y.2.2) else y
theorem host_move (mv : Move p π) {s : Mem p π × Log p π} (hc : ¬ Stopped z s) :
    host 1 z ω enc mat Γ H E (.inr mv) s = settle z s <$> moveAt 1 z ω enc mat Γ H E mv s.1 s.2 := if_neg hc
theorem host_keeps (mv : Move p π) (s : Mem p π × Log p π) : Leaves (fun y => Keeps s.1 y.2.1) (host 1 z ω enc mat Γ H E (.inr mv) s) := by
  by_cases hc : Stopped z s
  · exact leaves_mono _ (host_stays ω enc mat Γ H E 1 z (.inr mv) s hc) fun y e => e ▸ Keeps.refl _
  rw [host_move z ω enc mat Γ H E mv hc]
  refine leaves_map _ _ (leaves_mono _ (move_keeps mat Γ H E mv) fun y k => ?_)
  unfold settle
  split
  exacts [Keeps.refl _, k]

variable {enc ω z} (kept : Kept) (fair : Fair p π enc) (hz : Apart z) (hω : Function.Injective ω.2) (δ : Shift p π)
include kept fair hz hω
theorem host_sound {T : Table p π} {u : LinkKeys π} {s : Mem p π × Log p π} (S : SoundH z ω enc T (u, s)) {mv : Move p π} {y}
    (hy : y ∈ (fixed T (host 1 (withU z u) ω enc mat Γ H E (.inr mv) s)).support) : Stopped (withU z u) y.2 ∨ SoundH z ω enc T (u, y.2) :=
  or_assoc.2 ((support_of_onT (kept p π 1 (withU z u) ω enc mat Γ H E T (.inr mv) s fair.2.2.2 hω hz) hy).2.2 S)
theorem gone_stays (T : Table p π) (x) (s : HState p π) (hs : Gone z ω enc δ T s) :
    ∀ y ∈ (fixed T ((hostH z ω enc mat Γ H E).answer false x s)).support, Gone z ω enc δ T y.2 := by
  have read (x : In p π) : ∀ y ∈ (fixed T ((·, s) <$> hread z false s x)).support, Gone z ω enc δ T y.2 := fun y hy => by
    rw [fixed_read] at hy; obtain rfl := (PMF.mem_support_pure_iff ..).1 hy; exact hs
  cases x with
  | ask x => exact read x
  | look x => exact read x
  | send mv =>
    intro y hy
    change y ∈ (fixed T (hsend z ω enc mat Γ H E mv s)).support at hy
    rw [hsend, fixed_map] at hy
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    rcases hs with hc | ⟨S, hL⟩
    · exact .inl (leaves_support _ _ (host_stays ω enc mat Γ H E 1 _ (.inr mv) s.2 hc) w hw ▸ hc)
    · exact (host_sound mat Γ H E kept fair hz hω S hw).imp id fun S' =>
        ⟨S', fun h => hL ((leaves_support _ _ (host_keeps _ ω enc mat Γ H E mv s.2) w hw).live h)⟩
theorem beside_step (hd : DriveSim) (hl : DealSim) (T : Table p π) (x) (s s' : HState p π) (hs : Beside z ω enc δ T s s') :
    Coupled (fun y y' => (y.1 = y'.1 ∧ Beside z ω enc δ T y.2 y'.2) ∨ Gone z ω enc δ T y.2) 1 0
      (fixed T ((hostH z ω enc mat Γ H E).answer false x s)) (fixed (δ.table z T) (ghost z ω enc mat Γ H E x s')) := by
  have read (x : In p π) : Coupled (fun y y' => (y.1 = y'.1 ∧ Beside z ω enc δ T y.2 y'.2) ∨ Gone z ω enc δ T y.2) 1 0
      (fixed T ((·, s) <$> hread z false s x)) (fixed (δ.table z T) ((·, s') <$> hread z false s' x)) := by
    rw [fixed_read, fixed_read]
    refine Coupled.pure (.inl ⟨?_, hs⟩)
    obtain ⟨rfl, -, -, hL⟩ := hs
    have e := adv_read δ z T s.1 0 (all := false = true ∧ ¬ Stopped (withU z s.1) s.2)
      (all' := false = true ∧ ¬ Stopped (withU z (δ.hst s).1) (δ.hst s).2) (fun h => by cases h.1) (fun h => by cases h.1) hL x
    cases x <;> exact e.symm
  cases x with
  | ask x => exact read x
  | look x => exact read x
  | send mv =>
    obtain ⟨rfl, hc, S, hL⟩ := hs
    obtain ⟨u, m, l⟩ := s
    change Coupled _ 1 0 (fixed T (_ <$> host 1 (withU z u) ω enc mat Γ H E (.inr mv) (m, l)))
      (fixed _ (_ <$> (moveAt 1 (withU z (δ.uni u)) ω enc mat Γ H E mv (δ.mem m) l).via (redirect (Linked z (δ.mem m) mv))))
    rw [fixed_map, fixed_map, fixed_redirect, Shift.linked_mem]
    have c : Coupled (fun y y' => (y.1 = y'.1 ∧ y'.2 = (δ.mem y.2.1, y.2.2) ∧ ¬ Stopped (withU z u) y.2) ∨ Stopped (withU z u) y.2 ∨
        ¬ δ.Live y.2.1) 1 0 (fixed T (host 1 (withU z u) ω enc mat Γ H E (.inr mv) (m, l)))
        (fixed ((δ.table z T).blind (Linked z m mv)) (moveAt 1 (withU z (δ.uni u)) ω enc mat Γ H E mv (δ.mem m) l)) := by
      rw [host_move _ ω enc mat Γ H E mv hc, fixed_map, ← PMF.map_id (fixed (Table.blind _ _) _)]
      refine Coupled.map ((Coupled.turn (move_coupled mat Γ H E hd hl δ z u fair hz S hL mv)).mono (fun y y' r => ?_) le_rfl le_rfl)
      unfold settle
      split
      · exact .inr (.inl ‹_›)
      · rename_i n
        rcases r with ⟨e₁, e₂, e₃⟩ | r | r | r
        exacts [.inl ⟨e₁.symm, Prod.ext e₂ e₃, n⟩, (n (.inl r)).elim, (n (.inr r)).elim, .inr (.inr r)]
    refine Coupled.map ((Coupled.on_support c).mono ?_ le_rfl le_rfl)
    rintro y y' ⟨r, hy⟩
    rcases host_sound mat Γ H E kept fair hz hω S hy with K | K
    · exact .inr (.inl K)
    by_cases l' : δ.Live y.2.1
    swap
    · exact .inr (.inr ⟨K, l'⟩)
    rcases r with ⟨e₁, e₂, n⟩ | r | r
    exacts [.inl ⟨e₁, Prod.ext rfl e₂, n, K, l'⟩, .inr (.inl r), (r l').elim]
/-- The two runs from the start. -/
theorem run_coupled (hd : DriveSim) (hl : DealSim) (T : Table p π) (u : LinkKeys π)
    (P : Hide.Player (fun _ : Move p π => Sent p π) (In.Out (p := p) (π := π)) α) :
    Coupled (fun r r' => (r.1 = r'.1 ∧ Beside z ω enc δ T r.2 r'.2) ∨ Gone z ω enc δ T r.2) 1 0
      (fixed T (P.serve ((hostH z ω enc mat Γ H E).answer false) (u, .empty, [])))
      (fixed (δ.table z T) (P.serve (ghost z ω enc mat Γ H E) (δ.uni u, .empty, []))) := by
  by_cases hc : Stopped (withU z u) (Mem.empty (p := p) (π := π), [])
  · exact Coupled.of_supports fun r hr _ _ => .inr
      (serve_stays (gone_stays mat Γ H E kept fair hz hω δ _) P (u, .empty, []) (.inl hc) r hr)
  · exact serve_coupled (gone_stays mat Γ H E kept fair hz hω δ _) (beside_step mat Γ H E kept fair hz hω δ hd hl T) P _ _
      ⟨rfl, hc, sound_empty .., fun _ _ _ ⟨_, h, _⟩ => (nomatch h), fun _ h => (nomatch h), fun _ _ ⟨_, h, _⟩ => nomatch h⟩
end Gyre.Records.Typed.Lifted
