import Common.Tools.RingRot
import Cost.Proof.BytesFn
import Cost.Proof.Int
import Cost.Proof.LogicOption
import Cost.Proof.ShapePick
import Moulin.Counted.BytesPack
open Common Common.Negacyclic
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 100000
namespace Cost
open Classical Cost.Val Function
open Cost.Data (code)
variable {E : Library} {v : Val} {c c' : Code} {a b k m m' n : ℕ}

instance {x : ℕ} [h : Ev E v (x / 2 ^ k % 2 = 1) (sized a) c m] : Ev E v (x.testBit k) (sized 2) c m :=
  h.bool (by simp [Nat.testBit_eq_decide_div_mod_eq])

def trit' : Rep ℤ := fun z w => w = num 0 ∧ z = 0 ∨ sized 5 z w
def mark' (p : Prop) : ℤ := if p then -1 else 1
instance {p : Prop} [h : Ev E v (if p then (-1 : ℤ) else 1) (sized a) c m] : Ev E v (mark' p) trit' c m :=
  h.as fun _ t => .inr ⟨t.1, by rw [t.1]; split_ifs <;> decide⟩
def filled' (z : ℤ) : ℤ := z
instance {z : ℤ} [h : Ev E v z trit' c m] :
    Ev E v (filled' z) (sized 5) (.comp (.ite .id .id (.pair (.num 0) (.num 0))) c) (m + 5 + 1) := h.comp fun u p =>
  Ev.branch (p := u ≠ num 0) (t := ()) (rt := fun _ w => w = u) (m := 1) (m' := 1) (m'' := 3) ⟨_, _, rfl, rfl, le_rfl⟩
    (fun _ e => by simp [e]) (fun e => ⟨_, _, rfl, p.resolve_left fun g => e g.1, le_rfl⟩) fun e => ⟨_, _, rfl, by
      rcases p with ⟨-, rfl⟩ | p
      · exact ⟨rfl, by decide⟩
      · exact absurd (p.1.symm.trans (not_not.1 e)) (by simp [code]), le_rfl⟩
def ballStep' (o : Out) (s : (ℕ → ℤ) × ℕ) (j : Fin 256) : (ℕ → ℤ) × ℕ :=
  if s.2 < 256 ∧ j.val ≤ s.2 then (update (update s.1 s.2 (s.1 j)) j
    (mark' ((o (.ofNat _ ((s.2 - 207) / 8))).val.testBit ((s.2 - 207) % 8))), s.2 + 1) else s
theorem ball_eq' (o : Out) : sampleInBall o =
    fun k : Fin 256 => filled' ((((List.ofFn o).drop 8).foldl (ballStep' o) (fun _ => 0, 207)).1 k) := by
  funext k
  refine congrArg (fun f => (((List.ofFn o).drop 8).foldl f ((fun _ : ℕ => (0 : ℤ)), 207)).1 k.val) ?_
  funext s j; simp only [ballStep', mark']; congr
theorem ball_tight' : Made 700 fun c => ∀ E (o : Out) w, sized 2050 o w → Ev E w (sampleInBall o) (table (sized 5)) c 2500000 :=
  ⟨_, fun E o w p => by
    have : Has _ o w := ⟨p⟩
    have bytes : Ev E w o (table (sized (wd 256))) _ _ := evTable (f := o)
    have start : Ev E w ((fun _ => 0, 207) : (ℕ → ℤ) × ℕ) (both (table trit') (upto 256)) (.pair (.num 0) (.num 207)) 11 :=
      ⟨_, _, rfl, ⟨fun _ => .inl ⟨get_zero _, rfl⟩, rfl, by decide⟩, by decide +kernel⟩
    have fold := Ev.foldl (f := ballStep' o) (l := (List.ofFn o).drop 8) _
      (Want.out (r := many (sized (wd 256)) 256)) start fun z =>
      Ev.branch (p := z.a.1.2 < 256 ∧ z.a.2.val ≤ z.a.1.2) inferInstance (fun _ => test_zero)
        (fun hp => (inferInstance : Want E (pair w z.w) (update (update z.a.1.1 z.a.1.2 (z.a.1.1 z.a.2)) z.a.2 (mark' ((o (.ofNat _
          ((z.a.1.2 - 207) / 8))).val.testBit ((z.a.1.2 - 207) % 8))), z.a.1.2 + 1) (both (table trit') (upto (256 + 1))) _ _).out.as
          fun _ t => by rw [ballStep', if_pos hp]; exact ⟨t.1, t.2.1, hp.1⟩)
        fun hp => (inferInstance : Ev E (pair w z.w) z.a.1 _ _ _).as fun _ t => by rw [ballStep', if_neg hp]; exact t
    rw [ball_eq']
    have h := fold.once (f := fun s (k : Fin 256) => filled' (s.1 k)) (r' := table (sized 5)) fun _ => inferInstance
    refine h.le ?_
    decide +kernel,
    Sized.out.trans (by decide +kernel)⟩

def turned {S : Type} [Neg S] (z : Prop × Fin 256 × Vec n S) (i : Fin (n * 256)) : S :=
  if (z.1 ↔ i.modNat - z.2.1 ≤ i.modNat) then -z.2.2 (finProdFinEquiv (i.divNat, i.modNat - z.2.1))
  else z.2.2 (finProdFinEquiv (i.divNat, i.modNat - z.2.1))
theorem rot_turned {S : Type} [CommRing S] (g : ZMod 512) (y : Vec n S) :
    rot g y = turned (256 ≤ g.val, Fin.ofNat 256 g.val, y) := funext fun i => by
  have key : Negacyclic.flip g n i = true ↔ (256 ≤ g.val ↔ i.modNat - Fin.ofNat 256 g.val ≤ i.modNat) := by
    unfold Negacyclic.flip
    change _ ↔ (256 ≤ g.val ↔ i.modNat - ⟨g.val % 256, _⟩ ≤ i.modNat)
    by_cases e : 256 ≤ g.val <;> simp [e]
  rw [rot_apply, shiftE_apply, turned]
  by_cases e : Negacyclic.flip g n i = true
  · rw [if_pos e, if_pos (key.1 e)]; rfl
  · rw [if_neg e, if_neg fun g => e (key.2 g)]; rfl
instance {S : Type} [CommRing S] {g : ZMod 512} {y : Vec n S} {r₁ r₂ r₃ r'}
    [h : Ev E v (256 ≤ g.val, Fin.ofNat 256 g.val, y) (both r₁ (both r₂ (table r₃))) c m]
    [h' : ∀ z : Held (both r₁ (both r₂ (table r₃ : Rep (Vec n S)))), Ev E (under v z.w) (fun i : Fin (n * 256) => if (z.a.1 ↔ i.modNat - z.a.2.1 ≤ i.modNat) then
      -z.a.2.2 (finProdFinEquiv (i.divNat, i.modNat - z.a.2.1)) else z.a.2.2 (finProdFinEquiv (i.divNat, i.modNat - z.a.2.1)))
      (table r') c' m'] : Ev E v (rot g y) (table r') (.comp c' c) (m + m' + 1) :=
  rot_turned g y ▸ h.once (f := turned) h'
end Cost
