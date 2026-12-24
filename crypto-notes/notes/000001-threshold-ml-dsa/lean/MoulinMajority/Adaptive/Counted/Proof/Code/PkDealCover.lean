-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.PkDealCover`.
import MoulinMajority.Adaptive.Counted.Proof.Code.PkDealPoints
import MoulinMajority.Adaptive.Counted.Proof.Code.PkDealTie
open Common Cost MoulinMajority.Adaptive.Packed
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
namespace MoulinMajority.Adaptive.Code.PkDeal
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val MoulinMajority.Adaptive.Code.Early
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup} {E : Library} {v w : Val} {c c' c'' d g : Code} {a b j k m m' m'' n s N : ℕ}
variable {x : Ctx G} {y : Bool} {i : Party G}

def sentOn (x : Ctx G) (z : Vals) : Party G → Vals := fun j => if j = x.i then z else nth ((x.o.streams j).1 (.deal false))
def sentRow (x : Ctx G) (z : Vals) (e : ℕ) : List (Twin × Vals) :=
  weighted ((x.t.parties.sort (· ≤ ·)).map fun j => ((j, G.point j), sentOn x z j)) e
theorem sentRow_made : Made 7000 fun g => ∀ (G : Setup) E (x : Ctx G) z (e : ℕ) u₁ u₂ u₃, Has ctx0 x u₁ → Has deals z u₂ → Has (upto 191) e u₃ →
    Ev E (pair (pair u₁ u₂) u₃) (sentRow x z e) (many (_root_.Cost.both twin deals) 128) g 891000000 :=
  ⟨_, fun G E x z e u₁ u₂ u₃ _ _ _ => by
    unfold sentRow sentOn
    exact (call2 (f := weighted) (weighted128_made.spec G E) (seekAs _ _ _ (many (_root_.Cost.both spot deals) 128)) (seek _ _ e)).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem sent_dot (z : Vals) (e g : ℕ) : through G.point x.t.parties (sentOn x z) e g = dot (sentRow x z e) g := by
  rw [sentRow, ← through_dot (.sort _), through, through, Finset.sum_apply]; rfl
theorem cover_eq : Packed.cover x.t x.i x.o = sentOn x (Packed.cover x.t x.i x.o x.i) := by
  funext j; unfold sentOn; split_ifs with e
  · rw [e]
  · exact if_neg e
theorem cover_cell (g : ℕ) : Packed.cover x.t x.i x.o x.i g =
    (weightIn x.t.parties x.i)⁻¹ * ((tie x.t x.i x.o g 0, 0) - dot (sentRow x 0 0) g) := by
  rw [← sent_dot, Packed.cover, if_pos rfl, Pi.smul_apply, Pi.sub_apply, sum_erase_ite, through]
  rw [sum_congr rfl fun j e => show (if j = x.i then 0 else weightIn x.t.parties j • nth ((x.o.streams j).1 (.deal false))) =
    weight G.point x.t.parties j 0 • sentOn x 0 j by unfold sentOn weightIn; rw [if_pos e]; split_ifs <;> simp]
  rfl
scoped instance {l : List (Twin × Vals)} [h : Ev E v l (many (_root_.Cost.both twin deals) 128) c m] [h' : Ev E v n dealing c' m'] :
    Ev E v (dot l n) twin (.comp dot_made.code (.pair c c')) (m + m' + (128 * 12400 + 20) + 2) :=
  use2 h h' fun _ _ p q => dot_made.spec E 128 l n _ _ le_rfl ⟨p⟩ ⟨q⟩
theorem cover_made : Made 18000 fun g => ∀ (G : Setup) E (x : Ctx G) u w, Has pk0 x u → Has tieRep (tieParts x) w →
    Ev E (pair u w) (Packed.cover x.t x.i x.o x.i) deals g 915000000000 := by
  apply Exists.intro; refine ⟨fun G E x u w h h' => ?_, ?_⟩
  · have h0 := seekAs E (pair u w) (weightIn x.t.parties x.i)⁻¹ twin
    have h1 := ties_made.spec G E x u w h h'
    have h2 := use3 (Ev.want (E := E) (v := pair u w) (e := x) (r := ctx0)) (Ev.blank (r := deals) (x := 0) (h := ⟨fun _ _ => (get_zero _).symm ▸ Blank.out (r := twin) (x := 0)⟩))
      ev_naught fun _ _ _ p₁ p₂ p₃ => sentRow_made.spec G E x 0 0 _ _ _ ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩
    have h3 := fun (z : Held (_root_.Cost.both twin (_root_.Cost.both (table fp) (many (_root_.Cost.both twin deals) 128)))) (i : Held dealing) =>
      seekAs E (pair z.w i.w) (z.a.1 * ((z.a.2.1 i.a, 0) - dot z.a.2.2 i.a)) twin
    exact ((ev_pair h0 (ev_pair h1 h2)).comp fun a p => ev_lower (n := 2 ^ 19) (N := 2 ^ 19) (ev_upto (by decide)) fun i l =>
      (h3 ⟨_, a, p⟩ ⟨i.a, i.w, i.ok.1, by omega⟩).as fun _ q => by rw [cover_cell]; exact q).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)

def toldBy (x : Ctx G) (R : ℕ → List (Twin × Vals)) : Vals := cut ((x.t.slots - 1) * coverDealings x.t, 0) (ofP fun n =>
  (dot (R (n % (x.t.slots - 1) + 1)) (n / (x.t.slots - 1))).1 - tieOn x.t (tieParts x) (n / (x.t.slots - 1)) (n % (x.t.slots - 1) + 1))
theorem toldCovers_eq (h : Ok x.t) : toldCovers x.t x.i x.o = toldBy x fun s => sentRow x (Packed.cover x.t x.i x.o x.i) (slotAt s) := by
  unfold toldCovers toldBy; congr 2; funext n
  have := h.facts.k2; have := Nat.mod_lt n (show 0 < x.t.slots - 1 by omega)
  dsimp only; rw [tie_eq h _ (by omega), ← sent_dot, ← cover_eq]
theorem toldOn_made : Made 15000 fun g => ∀ (G : Setup) E (x : Ctx G) u₁ u₂ u₃, Has pk0 x u₁ → Has tieRep (tieParts x) u₂ →
    Has deals (Packed.cover x.t x.i x.o x.i) u₃ → Ev E (pair (pair u₁ u₂) u₃) (toldCovers x.t x.i x.o) vals g 2770000000000 := by
  apply Exists.intro; refine ⟨fun G E x u₁ u₂ u₃ h h₂ h₃ => ?_, ?_⟩
  · have F := h.out.ok.facts
    have k2 := F.k2; have k63 := F.k63; have := coverings_le F
    have h0 := ev_lower (E := E) (v := pair (pair u₁ u₂) u₃) (f := fun s => sentRow x (Packed.cover x.t x.i x.o x.i) (slotAt s)) (n := 63) (N := 63)
      (ev_upto (by decide)) fun i _ => use3 (Ev.want (e := x) (r := ctx0)) (ev_part (.comp .snd .fst) 3 h₃.out) Ev.want fun _ _ _ p₁ p₂ p₃ =>
        sentRow_made.spec G E x _ _ _ _ _ ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩
    have h1 := fun (z : Held (lower 63 (many (_root_.Cost.both twin deals) 128))) (g : Held dealing) (s : Held (upto 62)) (l : s.a < x.t.slots) =>
      have := use4 (seek E (pair (pair (pair (pair u₁ u₂) z.w) g.w) s.w) x) (ev_part (.comp .snd (.comp .fst (.comp .fst .fst))) 7 h₂.out)
        (seek _ _ g.a) (seekAs _ _ s.a (upto 63)) fun _ _ _ _ p₁ p₂ p₃ p₄ => tieOn_made.spec G E x _ g.a s.a _ _ _ _ l ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩ ⟨p₄⟩
      seekAs E (pair (pair (pair (pair u₁ u₂) z.w) g.w) s.w) ((dot (z.a s.a) g.a).1 - tieOn x.t (tieParts x) g.a s.a, (0 : Fq)) twin
    have h2 := fun (z : Held (lower 63 (many (_root_.Cost.both twin deals) 128))) => ev_vals (E := E) (v := pair (pair (pair u₁ u₂) u₃) z.w)
      (x := toldBy x z.a)
      ((Ev.wantCode (e := (x.t.slots - 1) * coverDealings x.t)).upto (told_le F)) (by decide) (fun i l =>
        have l' := Nat.mod_lt i.a (show 0 < x.t.slots - 1 by omega)
        (use3 (ev_part (y := ()) (p := fun _ w => w = pair (pair u₁ u₂) z.w) (.pair (.comp .fst (.comp .fst .fst)) (.comp .snd .fst)) 9 rfl)
          ((Ev.wantCode (e := i.a / (x.t.slots - 1))).upto (N := 524287) (by have := Nat.div_lt_of_lt_mul l; omega))
          ((Ev.wantCode (e := i.a % (x.t.slots - 1) + 1)).upto (N := 62) (by omega)) fun _ _ _ p₁ p₂ p₃ =>
          p₁ ▸ h1 z ⟨_, _, p₂⟩ ⟨_, _, p₃⟩ (by dsimp only; omega)).as fun _ q => by simpa [toldBy, cut, l, ofP] using q)
      fun i l => cut_zero l (Nat.zero_le _)
    rw [toldCovers_eq h.out.ok]
    exact (hold (toldBy x) h0 h2).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem coversOn_made : Made 5000 fun g => ∀ (G : Setup) E (x : Ctx G) u w, Has pk0 x u → Has deals (Packed.cover x.t x.i x.o x.i) w →
    Ev E (pair u w) (covers x.t x.i x.o) (lower (2 ^ 21) fp) g 3345000000000 := by
  apply Exists.intro; refine ⟨fun G E x u w h h' => ?_, ?_⟩
  · have h0 := use3 (Ev.want (E := E) (v := pair u w) (e := x) (r := ctx0)) (ev_use (seek _ _ (Use.deal false))) (ev_snd h'.out)
      fun _ _ _ p₁ p₂ p₃ => gotOn_made.spec G E x _ _ _ _ _ ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩
    exact ((h0.two (seek E _ (Packed.width x.t))).comp fun a ⟨_, _, e, p, q⟩ => e ▸ ev_lower (n := 2 ^ 21) (N := 2 ^ 21) (ev_upto (by decide)) fun i l =>
      (output_made.spec E _ _ i.a _ _ _ (width_four h.out.ok.facts) l ⟨p⟩ ⟨q⟩ ⟨i.ok⟩).comp (m' := 1) (c' := .fst) fun _ g =>
        ⟨_, _, rfl, by rw [covers, outputs_eq]; exact g.1, le_rfl⟩).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)

theorem cx_far (F : Facts x.t) (n : ℕ) (l : 2 ^ 19 ≤ n) : nonceMask x.t x.i x.o n = 0 := by
  have h1 := (place_le F).2; have h2 := (count_le F).2.2.1
  have key (e : ℕ) : (Packed.place x.t true 11 ≤ e → (Packed.points x.t x.i x.o true e).1 = 0) ∧
      ((count x.t true).2 ≤ e → (Packed.points x.t x.i x.o true e).2 = 0) := by
    unfold Packed.points; split_ifs
    · exact ⟨fun g => if_neg (not_lt.2 g), fun g => if_neg (not_lt.2 g)⟩
    · exact ⟨fun _ => rfl, fun _ => rfl⟩
  refine Prod.ext ((key _).1 ?_) ((key n).2 (by omega))
  generalize hq : polysPerUnit x.t * (n / 256) + n % 256 % polysPerUnit x.t = q
  have h3 := Nat.div_add_mod q (Packed.width x.t)
  have h4 := Nat.mod_lt q F.width_le.1
  have h5 := Nat.mul_le_mul_left x.t.slots (show polysPerUnit x.t * (n / 256) ≤ Packed.width x.t * (q / Packed.width x.t) + 127 by have := F.width_le; omega)
  have h6 := Nat.mul_le_mul_right (n / 256) F.c_k.1
  have h7 := F.k63
  unfold tieAt
  rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_left_comm x.t.slots, ← Nat.mul_assoc] at h5
  rw [Nat.mul_add]; omega
theorem cxOn_made : Made 2000 fun g => ∀ (G : Setup) E (x : Ctx G) u w, Has pk0 x u → Has vals (Packed.points x.t x.i x.o true) w →
    Ev E (pair u w) (nonceMask x.t x.i x.o) (short (2 ^ 19)) g 1660000000 := by
  apply Exists.intro; refine ⟨fun G E x u w h h' => ?_, ?_⟩
  · have h0 := fun (z : Held vals) (a : Held (upto (2 ^ 26))) (i : Held (upto (2 ^ 19))) => seekAs E (pair (pair (pair u z.w) i.w) a.w)
      ((z.a (Packed.width x.t * (x.t.slots * (a.a / Packed.width x.t) + i.a % 256 / polysPerUnit x.t) + a.a % Packed.width x.t)).1, (z.a i.a).2) twin
    exact (ev_short (n := 2 ^ 19) (N := 2 ^ 19) (ev_upto (by decide)) (by decide) (fun i _ =>
      ((Ev.wantCode (e := polysPerUnit x.t * (i.a / 256) + i.a % 256 % polysPerUnit x.t)).upto (N := 2 ^ 26) (by
        have := Nat.mul_le_mul h.out.ok.facts.c_le (show i.a / 256 ≤ 2 ^ 11 by have := i.ok.2; omega)
        have := Nat.mod_le (i.a % 256) (polysPerUnit x.t); omega)).keep fun a p => h0 ⟨_, w, h'.out⟩ ⟨_, a, p⟩ i) (cx_far h.out.ok.facts)).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.Code.PkDeal
