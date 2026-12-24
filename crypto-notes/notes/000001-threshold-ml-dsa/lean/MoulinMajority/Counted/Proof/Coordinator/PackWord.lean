import MoulinMajority.Counted.Proof.Coordinator.FormTests
import MoulinMajority.Counted.Proof.Programs.SeatAsk
open Common Cost Moulin MoulinMajority.ByteBlame MoulinMajority.Counted.Cheaters.Form MoulinMajority.Packed
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Cheaters.Pack
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup} {k : Kit G} {E : Library} {v w : Val} {c c' c'' : Code} {a b m m' m'' n s β π : ℕ} {t : Task G} {i j : Party G}
open MoulinMajority.ByteBlame (Parts)
open MoulinMajority.Counted.Cheaters.Form MoulinMajority.Counted.Programs.Pk
open MoulinMajority.Counted.Programs.Wire (wl)
variable {l : Link G}

theorem load_made : Made (2 ^ 10) fun c => ∀ E (z : Cost.Held (Cost.sized (2 ^ 18) : Cost.Rep Mat)), Ev E z.w z.a mat c (2 ^ 20) :=
  ⟨_, fun E z => Ev.le (by
    have one (y : Fq) : Cost.sized (wd q) y (code y) := ⟨rfl, Small.out y⟩
    have hA : Ev E z.w z.a _ .id 1 := ⟨_, _, rfl, z.ok.1 ▸ listed_code (listed_code (listed_code one)) z.a, le_rfl⟩
    exact hA.load fun _ => Ev.load inferInstance fun _ => Ev.load inferInstance fun _ => inferInstance) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
def imageAt (A : Mat) (y : Vals) (s : ℕ) : Vec 6 Fq := imageOf A fun n => (y (s + n)).2
theorem imageAt_made : Made (2 ^ 12) fun c => ∀ E (z : Cost.Held (Cost.both mat (Cost.both Programs.vals (Cost.sized (α := ℕ) 32)))),
    Ev E z.w (imageAt z.a.1 z.a.2.1 z.a.2.2) (table fq) c (2 ^ 33) :=
  ⟨_, fun E z => Ev.le (by unfold imageAt imageOf both; exact ev_into) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
def spelled (K : ℕ) (y : ℕ → Vec 6 Fq) : Bytes :=
  pack [(true, 1536 * K)] (cut (0, 1536 * K) (ofQ fun n => nth (y (n / 1536)) (n % 1536)))
theorem spelled_made : Made (2 ^ 12) fun c => ∀ E (z : Cost.Held (Cost.both (upto 32) (lower 33 (table fq)))),
    Ev E z.w (spelled z.a.1 z.a.2) (Cost.sized (2 ^ 21)) c (2 ^ 42) := by
  apply Exists.intro; refine ⟨fun E z => ?_, ?_⟩
  · have := z.ok.1.2
    have N : Ev E z.w (1536 * z.a.1) (upto (1536 * 32)) _ _ := Ev.want
    have F := Byte.Writes.form (f := [(true, 1536 * z.a.1)]) (inferInstance : Byte.Writes E z.w _ _ _ _ _) (by decide) (by decide)
    have C (i : Cost.Held (upto (1536 * 32))) (e : i.a < 1536 * z.a.1) : Ev E (pair z.w i.w) (z.a.2 (i.a / 1536)) _ _ _ :=
      ev_at inferInstance Ev.wantCode (by omega)
    have D (i : Cost.Held (upto (1536 * 32))) (e : i.a < 1536 * z.a.1) : Ev E (pair z.w i.w) (nth (z.a.2 (i.a / 1536)) (i.a % 1536)) fq _ _ :=
      have := C i e; Ev.want
    have V := ev_vals N (by decide) (x := cut (0, 1536 * z.a.1) (ofQ fun n => nth (z.a.2 (n / 1536)) (n % 1536)))
      (fun i e => evAs (y := (0, nth (z.a.2 (i.a / 1536)) (i.a % 1536))) (by simp [cut, e, ofQ]) (ev_pair Ev.blank (D i e)))
      fun i e => cut_zero (Nat.zero_le _) e
    exact (Wire.evShort ((F.two V).comp fun _ ⟨u, w, e, p, q⟩ => e ▸ Programs.pack_made.spec E _ _ u w p q.1.1)
      (by rw [spelled, Byte.pack_len]; simp [Form.size, MoulinMajority.width]; omega)).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem images_made : Made (2 ^ 13) fun c => ∀ E (z : Cost.Held (Cost.both mat (Cost.both Programs.vals (table (α := ℕ) (upto 63))))),
    Ev E z.w (fun τ => imageAt z.a.1 z.a.2.1 (2816 * z.a.2.2 τ)) (lower 33 (table fq)) c (2 ^ 39) := by
  apply Exists.intro; refine ⟨fun E z => ?_, ?_⟩
  · apply Ev.le
    · apply ev_lower (ev_upto (N := 33) (by decide)); intro τ e
      have A : Ev E (pair z.w τ.w) (2816 * z.a.2.2 τ.a) (Cost.sized 32) _ _ := Ev.within Ev.wantCode (by decide +kernel)
      exact (ev_pair (Ev.want (e := z.a.1) (r := mat)) (ev_pair (Ev.want (e := z.a.2.1) (r := Programs.vals)) A)).comp
        (e' := imageAt z.a.1 z.a.2.1 (2816 * z.a.2.2 τ.a)) fun u p => imageAt_made.spec E ⟨_, u, p⟩
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem spelled_congr {K : ℕ} {y y' : ℕ → Vec 6 Fq} (h : ∀ τ < K, y τ = y' τ) : spelled K y = spelled K y' :=
  pack_below _ fun i e => by simp only [cut, ofQ, h _ (Nat.div_lt_of_lt_mul e)]

def maskAt (k c : ℕ) (V : ℕ → Fp) (τ g : ℕ) : Fp := V (k * (c * (11 * τ + g / 256) + g % 256 % c) + g % 256 / c)
def lifted (r : Row) (y : ℕ → Fp) : Pair := (fun o => (-(q * r.lift1) * y o : Fp).valMinAbs, fun o => (-(q * r.lift2) * y (1280 + o) : Fp).valMinAbs)
theorem rounded_eq {y y' : ℕ → Fp} (h : ∀ g < 2816, y g = y' g) : rounded t y 0 = lifted t.row y' := by
  rw [rounded, zero_add]
  refine Prod.ext (funext fun o => ?_) (funext fun o => ?_) <;> simp only [residue, both, lifted]
  · rw [h _ (by omega)]; simp
  · rw [h _ (by omega)]; simp
theorem masked_made : Made (2 ^ 13) fun c => ∀ E (z : Cost.Held (Cost.both (Cost.both mat row) (Cost.both (Cost.both (upto 63) (upto 128)) (Cost.both (table fp) (upto 33))))),
    Ev E z.w (Common.image z.a.1.1 (lifted z.a.1.2 (maskAt z.a.2.1.1 z.a.2.1.2 z.a.2.2.1 z.a.2.2.2))) (table fq) c (2 ^ 33) := by
  apply Exists.intro; refine ⟨fun E z => ?_, ?_⟩
  · have A := ev_fin_fits (N := 1280) (n := 5 * 256) (E := E) (v := z.w) (r := Cost.sized 48)
      (f := (lifted z.a.1.2 (maskAt z.a.2.1.1 z.a.2.1.2 z.a.2.2.1 z.a.2.2.2)).1) (ev_upto (by decide)) fun i => Ev.want (e := (-(q * z.a.1.2.lift1) *
        z.a.2.2.1 (z.a.2.1.1 * (z.a.2.1.2 * (11 * z.a.2.2.2 + i.a.val / 256) + i.a.val % 256 % z.a.2.1.2) + i.a.val % 256 / z.a.2.1.2) : Fp).valMinAbs)
    have B := ev_fin_fits (N := 1536) (n := 6 * 256) (E := E) (v := z.w) (r := Cost.sized 48)
      (f := (lifted z.a.1.2 (maskAt z.a.2.1.1 z.a.2.1.2 z.a.2.2.1 z.a.2.2.2)).2) (ev_upto (by decide)) fun i => Ev.want (e := (-(q * z.a.1.2.lift2) *
        z.a.2.2.1 (z.a.2.1.1 * (z.a.2.1.2 * (11 * z.a.2.2.2 + (1280 + i.a.val) / 256) + (1280 + i.a.val) % 256 % z.a.2.1.2) +
          (1280 + i.a.val) % 256 / z.a.2.1.2) : Fp).valMinAbs)
    exact (((inferInstance : Ev E z.w z.a.1.1 mat _ _).via (ev_pair (A.as fun _ u => u.1) (B.as fun _ u => u.1)) fun u w =>
      image_made.spec 48 48 E _ _ u w).as (Sub.out _)).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem summed_made : Made (2 ^ 14) fun c => ∀ E (z : Cost.Held (Cost.both (lower 33 (table fq : Cost.Rep (Vec 6 Fq))) (Cost.both (Cost.both mat row) (Cost.both (Cost.both (upto 63) (upto 128)) (table fp))))),
    Ev E z.w (fun τ => z.a.1 τ + Common.image z.a.2.1.1 (lifted z.a.2.1.2 (maskAt z.a.2.2.1.1 z.a.2.2.1.2 z.a.2.2.2 τ))) (lower 33 (table fq)) c (2 ^ 38 + 2 ^ 34) := by
  apply Exists.intro; refine ⟨fun E z => ?_, ?_⟩
  · apply Ev.le
    · apply ev_lower (ev_upto (N := 33) (by decide)); intro τ e
      have A : Ev E (pair z.w τ.w) (z.a.1 τ.a) _ _ _ := ev_at inferInstance Ev.wantCode e
      have B := call1 (f := fun y : (Mat × Row) × (ℕ × ℕ) × (ℕ → Fp) × ℕ => Common.image y.1.1 (lifted y.1.2 (maskAt y.2.1.1 y.2.1.2 y.2.2.1 y.2.2.2))) (masked_made.spec E)
        (Ev.want (E := E) (v := pair z.w τ.w) (e := (z.a.2.1, z.a.2.2.1, z.a.2.2.2, τ.a)) (r := Cost.both (Cost.both mat row) (Cost.both (Cost.both (upto 63) (upto 128)) (Cost.both (table fp) (upto 33)))))
      generalize Common.image _ _ = b at B ⊢; generalize z.a.1 _ = a at A ⊢
      exact ev_into
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
def sixth (t : Task G) (h : ByteBlame.RoundLog G) (i : Party G) : Vals := h[5]?.elim 0 fun y => shownOf t (y.2.1 i)
theorem image_plain (e : l.task.slots = 0) (h : ByteBlame.RoundLog G) (r : Broadcast G) (A : Mat) :
    imageWord l h r A = spelled l.task.attempts fun τ => imageAt A (dyOf l.task h) (2816 * liveBy l.task.candidates r.audited τ) := by
  rw [imageWord, if_neg (not_not.2 e), dy_eq, ← Byte.pack_cut]; rfl
theorem image_packed [Fair G] (ok : l.task.Ok) (e : l.task.slots ≠ 0) (h : ByteBlame.RoundLog G) (r : Broadcast G) (A : Mat) :
    imageWord l h r A = spelled l.task.attempts fun τ => imageAt A (dyOf l.task h) (2816 * lives l.task (typed l.task h) τ) +
      Common.image A (lifted l.task.row (maskAt l.task.slots (polysPerUnit l.task) (slotsBy l.task h (sixth l.task h) 6) τ)) := by
  have F := (Ok.facts ⟨‹Fair G›.ok, ok, e⟩)
  have s : slotsBy l.task h (sixth l.task h) 6 = slots l.task (typed l.task h) 6 ((typed l.task h).rounds[5]?.elim (fun _ => {}) (·.1)) := by
    rw [slots_eq]; congr 1; funext i; unfold sixth typed; rw [List.getElem?_map]; cases h[5]?; exacts [rfl, (body_eq _).2.1.symm]
  rw [imageWord, if_pos e, s, ← spelled_congr (y := fun τ => imageAt A (dyOf l.task h) (2816 * lives l.task (typed l.task h) τ) + Common.image A (rounded l.task (fun g =>
    (typed l.task h).read l.task 6 ((typed l.task h).rounds[5]?.elim (fun _ => {}) (·.1)) (polysPerUnit l.task * (11 * τ + g / 256) + g % 256 % polysPerUnit l.task) (g % 256 / polysPerUnit l.task)) 0))
    fun τ u => ?_, RoundLog.word, dy_eq, ← Byte.pack_cut]
  · rfl
  · have C := F.c_pos; have K := F.c_k.1
    rw [rounded_eq fun g u' => (slots_at ?_ (Nat.div_lt_of_lt_mul (by omega))).symm]; · rfl
    have := Nat.mod_lt (g % 256) (by omega : 0 < polysPerUnit l.task)
    have : polysPerUnit l.task * (11 * τ + g / 256 + 1) ≤ polysPerUnit l.task * (11 * l.task.attempts) := Nat.mul_le_mul_left _ (by omega)
    simp only [openedIn, ahead, polysPerVector, or_true, if_true]; linarith [Nat.zero_le (zeroed l.task 6), Nat.zero_le (if 6 = 11 then 242 * attemptGroups l.task else 0)]
variable (G) in
theorem image_forms : Forms G (2 ^ 19) (onLink (G := G) fun β t => Cost.both (past β t) (Cost.both (common β) (Cost.sized (α := Mat) (2 ^ 18))))
    (fun x => imageWord x.1 x.2.1 x.2.2.1 x.2.2.2) (fun _ _ => Cost.sized (2 ^ 21)) ⟨2 ^ 47, 0, 0, 2 ^ 12, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun k E β π _ x w h => ?_, ?_⟩
  · beta_reduce
    have := has_link h
    have F := fit_of h.1
    have T : Ev E w x.1.task.attempts (upto 32) _ _ := inferInstance
    have A := (inferInstance : Ev E w x.2.2.2 _ _ _).comp fun u p => load_made.spec E ⟨_, u, p⟩
    have B := (dy_forms G).call (E := E) (v := w) (Form.evOn (x := x.2.1) h.1.2 inferInstance inferInstance)
    have D {y c m} (C : Ev E w y (table (upto 63)) c m) := (ev_pair A (ev_pair B C)).comp
      (e' := fun τ => imageAt x.2.2.2 (dyOf x.1.task x.2.1) (2816 * y τ)) fun u p => images_made.spec E ⟨_, u, p⟩
    apply Ev.le
    · apply (Ev.wantCode (E := E) (v := w) (e := x.1.task.slots = 0)).branch (fun _ => test_zero)
      · intro e
        exact evAs (image_plain e ..) ((ev_pair T (D (call2 (f := liveBy) (liveBy_made.spec E) (inferInstance : Ev E w x.1.task.candidates _ _ _)
          (inferInstance : Ev E w x.2.2.1.audited audits _ _)))).comp fun u p => spelled_made.spec E ⟨_, u, p⟩)
      · intro e
        have S := (evOlds (g := sixth x.1.task x.2.1) (r := Programs.vals) F.batch (Ev.want (E := E) (v := w) (r := wl β))
          fun z => ev_into (e := x.2.1[5]?.elim 0 fun y => shownOf x.1.task (y.2.1 z.a))).as fun _ => only_at F.batch
        have V := (slots_forms G).call (Form.evOn (x := (x.2.1, sixth x.1.task x.2.1, 6)) h.1.2 inferInstance
          (ev_pair inferInstance (ev_pair S ((ev_num 6 4).upto (by decide)))))
        have M := call1 (f := fun z : (ℕ → Vec 6 Fq) × (Mat × Row) × (ℕ × ℕ) × (ℕ → Fp) => fun τ =>
          z.1 τ + Common.image z.2.1.1 (lifted z.2.1.2 (maskAt z.2.2.1.1 z.2.2.1.2 z.2.2.2 τ))) (summed_made.spec E) (ev_pair (D ((lives_forms G).call (Form.evOn (x := x.2.1) h.1.2 inferInstance inferInstance))) (ev_pair (ev_pair A (inferInstance : Ev E w x.1.task.row _ _ _))
          (ev_pair (Ev.want (e := (x.1.task.slots, polysPerUnit x.1.task)) (r := Cost.both (upto 63) (upto 128))) V)))
        exact evAs (image_packed F.ok e ..) ((ev_pair T M).comp fun u p => spelled_made.spec E ⟨_, u, p⟩)
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Counted.Cheaters.Pack
