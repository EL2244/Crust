import Common.Hops.Proof.HiddenRelay
import Rime.Estimates.Repair.Proof.ToolManyBase
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.ManyPf
open Classical Function Shared.Games Common
open Common.Hop.Key (lv lv_le_one avg_mono avg_const ind_le)
open scoped ENNReal
variable {N P H X α σ : Type} {Y : X → Type} (places : X → List P) (pos : H → P)

abbrev Up (N : Type) (Y : X → Type) := Hide.Call.Reply (Many.Call.Reply (N := N) Y places pos) (At N Y)
def pass : (c : Many.Call N places pos) → Prog _ (Up places pos N Y) (c.Reply Y places pos)
  | .ask x ns => .ask (.ask (x, ns)) .ret
  | c => .ask (.send c) .ret
def relay : Relay (Frame.Reply (Q := Many.Call N places pos) (α := Bool) (Many.Call.Reply Y places pos) Unit)
    (Up places pos N Y) where
  σ := Unit
  Z := Empty
  V := Nothing
  ν e := e.elim
  start := ()
  answer
    | .start, s => .ret ((), s)
    | .call (.ask x ns), s => .ask (.inl (.ask (x, ns))) fun y => .ret (y, s)
    | .call (.eval x ns ok), s => .ask (.inl (.send (.eval x ns ok))) fun y => .ret (y, s)
    | .call (.reveal h), s => .ask (.inl (.send (.reveal h))) fun y => .ret (y, s)
    | .finish b, s => .ret (b, s)
theorem relay_run (B : Caller (Many.Call.Reply (N := N) Y places pos)) :
    (relay places pos).run (framed B) = (B ()).via (pass places pos) := by
  rw [Relay.run_eq]
  show (relay places pos).go (((B ()).serve (fun x _ => .ask (Frame.call x) fun r => .ret (r, ())) ()).bind
    fun a => .ask (.finish a.1) .ret) () (fun _ => none) = _
  induction B () with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask c k ih => rcases c with _ | _ | _ <;> exact congrArg _ (funext ih)
theorem relay_fits (B : Caller (Many.Call.Reply (N := N) Y places pos)) {o : Many.Call N places pos → Bool}
    {a c : Hide.Call (Many.Call N places pos) (X × List N) → Bool} (o₁ : ∀ x ns, o (.ask x ns) = true)
    (o₂ : ∀ x ns ok, o (.eval x ns ok) = false) (o₃ : ∀ h, o (.reveal h) = false) (ha : ∀ p, a (.ask p) = true)
    (hc : ∀ m, c (.send m) = false) : (relay (Y := Y) places pos).Fits (Frame.mark o) a c (framed B) 1 0 := by
  refine fits_of_own _ ?_ ?_
  · rintro (_ | (⟨x, ns⟩ | _ | _) | _) s u <;> simp only [Frame.mark, o₂, o₃, Bool.false_eq_true] at u
    exact ⟨.ask (.inl (.ask (x, ns))) .ret, ⟨ha _, one_pos, fun _ => trivial⟩, rfl⟩
  · induction framed B with
    | ret a => trivial
    | draw p k ih => exact fun b _ => ih b
    | ask x k ih =>
      unfold Law.Own
      rcases x with _ | (_ | _ | _) | _ <;> simp only [Frame.mark, o₁, o₂, o₃, Bool.false_eq_true, if_true, if_false]
      exacts [ih _, ih, ⟨(congrArg Bool.toNat (hc _)).le, fun r => by rw [Nat.zero_sub]; exact ih r⟩,
        ⟨(congrArg Bool.toNat (hc _)).le, fun r => by rw [Nat.zero_sub]; exact ih r⟩, ih _]
theorem serve_pass {h : (c : Hide.Call (Many.Call N places pos) (X × List N)) → σ → Code N H Y (Up places pos N Y c × σ)}
    {h' : (c : Many.Call N places pos) → σ → Code N H Y (c.Reply Y places pos × σ)}
    (e₁ : ∀ x ns, h (.ask (x, ns)) = h' (.ask x ns)) (e₂ : ∀ x ns ok, h (.send (.eval x ns ok)) = h' (.eval x ns ok))
    (e₃ : ∀ g, h (.send (.reveal g)) = h' (.reveal g)) (p : Prog _ (Many.Call.Reply (N := N) Y places pos) α) :
    ∀ s, (p.via (pass places pos)).serve h s = p.serve h' s := by
  induction p with
  | ret a => exact fun _ => rfl
  | draw p k ih => exact fun s => congrArg _ (funext fun b => ih b s)
  | ask c k ih =>
    intro s
    rcases c with _ | _ | _ <;> rw [Prog.serve]
    · rw [← e₁]; exact congrArg (Prog.bind _) (funext fun r => ih r.1 r.2)
    · rw [← e₂]; exact congrArg (Prog.bind _) (funext fun r => ih r.1 r.2)
    · rw [← e₃]; exact congrArg (Prog.bind _) (funext fun r => ih r.1 r.2)
variable [Fintype N] [Nonempty N] [Fintype H] (ν : (x : X) → PMF (Y x))
omit [Fintype H] in
theorem box_eq (s : σ) (h : (c : Many.Call N places pos) → σ → Code N H Y (c.Reply Y places pos × σ))
    (B : Caller (Many.Call.Reply (N := N) Y places pos)) : (Hop.box (Many.Cell.law ν) s h fun _ => True).chance B =
      (lv (Many.Cell.law ν) h (fun a _ => indB a) (B ()) s fun _ => none).toReal := by
  rw [Hop.box, chance_on, ← Key.lazy_end (out := fun a _ => a)]
  simp only [decide_true, Bool.and_true]; rfl
omit [Fintype N] [Nonempty N] [Fintype H] in
theorem stays (b : Bool) (f : H → N) (p : Prog _ (Up places pos N Y) α) :
    ∀ l, Leaves (fun r => r.2.1 = f) (p.serve (world places pos b) (f, l)) := by
  induction p with
  | ret a => exact fun _ => rfl
  | draw q k ih => exact fun l b => ih b l
  | ask c k ih =>
    intro l
    rcases c with (⟨x, ns⟩ | _ | h) | p | p
    · exact fun y => ih y l
    · exact fun y => ih y l
    · show Leaves _ ((send places pos (.reveal h) (f, l)).bind _)
      rw [send]; split <;> exact ih _ _
    · exact fun y => ih y l
    · exact fun y => ih y l
def wide (a : Bool) (s : (H → N) × List (H × N)) : Bool := a || decide (¬ Injective s.1)
theorem wide_eq (b : Bool) (f : H → N) (p : Prog _ (Up places pos N Y) Bool) (l T) :
    lv (Many.Cell.law ν) (world places pos b) (fun a s => indB (wide a s)) p (f, l) T =
      lv (Many.Cell.law ν) (world places pos b) (fun a _ => indB (wide a (f, l))) p (f, l) T := by
  have (r) (m : r ∈ (lazy (Many.Cell.law ν) (p.serve (world places pos b) (f, l)) T).support) :
      wide r.1 r.2 = wide r.1 (f, l) := by
    rw [lazy_eq_map, PMF.mem_support_map_iff] at m
    obtain ⟨u, m, rfl⟩ := m
    simp only [wide, leaves_of_path (stays places pos b f p l) u m]
  exact le_antisymm (avg_le_avg fun r m => (congrArg indB (this r m)).le)
    (avg_le_avg fun r m => (congrArg indB (this r m)).ge)
theorem finite (h : (c : Hide.Call (Many.Call N places pos) (X × List N)) → (H → N) × List (H × N) →
      Code N H Y (Up places pos N Y c × (H → N) × List (H × N)))
    (p : Prog _ (Up places pos N Y) Bool) (out : Bool → (H → N) × List (H × N) → Bool) :
    avg (unif (H → N)) (fun f => lv (Many.Cell.law ν) h (fun a s => indB (out a s)) p (f, []) fun _ => none) ≠ ⊤ :=
  (((avg_mono _ fun _ => lv_le_one _ fun _ _ => ind_le _).trans_eq (Key.avg_const _ _)).trans_lt ENNReal.one_lt_top).ne
end Rime.Estimates.Repair.ManyPf
