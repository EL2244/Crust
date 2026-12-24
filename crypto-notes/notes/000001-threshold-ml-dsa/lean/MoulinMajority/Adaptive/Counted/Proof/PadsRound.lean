import MoulinMajority.Adaptive.Counted.Proof.Pads
import MoulinMajority.Adaptive.Counted.Proof.TablesPass
/-! # The pads of the rounding -/
open Common Cost Moulin
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
namespace MoulinMajority.Adaptive.Code.Pads
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)
variable {G : Setup} {k : Kit G} {γ : Type}

theorem toldAt_made (k : Kit G) : Made (2 ^ 20) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] (t : Task G) (i : Party G) (o : PartyState G)
    (wt wo : Val), task t wt → i ∈ seats t → own t o wo →
    Ev E (tuple [wt, code i, wo]) (t.plan.roundingMessage t i o) vals c (99 * 2 ^ 34 + 2 ^ 9 * π) :=
  ⟨_, fun E β π _ t i o wt wo h e g => (((((Early.start_made k).spec E β π t i o wt wo h e g).comp fun u p => Early.ctxr_made.spec G E _ u p).comp
    fun u p => Early.told_made.spec G E ⟨t, i, o⟩ u ⟨p⟩).le (by omega)), Sized.out.trans (by decide +kernel)⟩
/-- A function of what a party holds, at each party of the session. -/
theorem each_made {r : Cost.Rep γ} [Narrow' r (2 ^ 30)] {f : Task G → Party G → PartyState G → γ} {a : ℕ} (H : Holds k)
    (F : Made (2 ^ 20) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] (t : Task G) (i : Party G) (o : PartyState G) (wt wo : Val),
      task t wt → i ∈ seats t → own t o wo → Ev E (tuple [wt, code i, wo]) (f t i o) r c (a + 2 ^ 9 * π)) (ha : a ≤ 99 * 2 ^ 34 := by omega) :
    Part k (2 ^ 21) (2 ^ 48) (2 ^ 17) (fun t => Cost.both (streams t) (dithsAt t)) (fun t => atSeats t r) (fun _ _ _ _ => True)
      fun D _ S d x i => f d.task i (Patch.holds D S d x.1 x.2 i) := by
  unfold Holds at H
  apply Exists.intro; refine ⟨fun E β π _ D j S d w ⟨T, e⟩ u g x _ => ?_, ?_⟩
  · have := g.readSaid
    have t₀ : Ev E (pair w u) d.task task _ _ := inferInstance
    exact (evCells (f := fun i => f d.task i (Patch.holds D S d T e i)) (((inferInstance : Ev E _ (seats d.task) _ _ _).fewer g.few).among fun _ => id)
      fun i _ => use3 t₀.inRound (ev_snd i.ok.1)
      (Part.ev (x := (T, e, i.a)) H g (Early.ev_at' (.comp .fst .fst) 3 rfl) (ev_pair (Early.ev_at' (.comp .fst (.comp .snd .fst)) 5 x.1)
        (ev_pair (Early.ev_at' (.comp .snd (.comp .snd .fst)) 5 x.2) (ev_snd i.ok.1))) i.ok.2)
      fun a _ b p q o => q.1 ▸ (F.spec E β π _ _ _ a b p i.ok.2 o).le (Nat.add_le_add_right ha _)).mono (fun _ p => p.atSeats)
      (Lin.le π (by decide +kernel))
  · exact Sized.out.trans (by decide +kernel)
/-- The streams after a move of the pads of the rounding. -/
theorem round_made (A : Tables (G := G)) : Part k (2 ^ 16) (2 ^ 52) 8 (fun t => Cost.both seat (Cost.both (streams t) (atSeats t vals))) streams
    (fun _ _ _ _ => True) fun D _ _ d x => letI := Bad.of D; x.2.1 + movePads d.task.rounders .rounding x.1 x.2.2 := by
  apply Exists.intro; refine ⟨fun E β π _ D j S d w ⟨h, T, y⟩ u g x _ => ?_, ?_⟩
  · have := g.readSaid
    have t₀ : Ev E (pair w u) d.task task _ _ := inferInstance
    have M := use5 (g.readFallen.out E).inRound (inferInstance : Ev E _ d.task.rounders seatSet _ _) (ev_num 3 3)
      (Early.ev_at' (.comp .fst .snd) 3 x.1) (Early.ev_at' (.comp .snd (.comp .snd .snd)) 5 x.2.2) fun _ _ _ _ _ p₁ p₂ p₃ p₄ p₅ => p₃.1 ▸ p₄.1 ▸
        letI := Bad.of D; A.2.1.spec E d.task _ .rounding h y _ _ _ ((mem_fallen (F := D)).symm ▸ p₁) p₂ (fun i m => g.mem_seats.2 (rounders_sub _ m)) p₅
    exact (use3 ((inferInstance : Ev E _ (seats d.task) _ _ _).fewer g.few) (Early.ev_at' (.comp .fst (.comp .snd .snd)) 5 x.2.1) M
      (A.1.spec E d.task _ _)).le (Lin.le π (by decide +kernel))
  · exact Sized.out.trans (by decide +kernel)
/-- The share a at the live candidates and b at the others, less c. -/
def turn (n : ℕ) (live : ℕ → Prop) (a b c : ℕ → Fp) : Vals := cut (2816 * n, 0) (ofP fun i => (if live (i / 2816) then a i else b i) - c i)
theorem turn_made : Made 2000 fun g => ∀ E (z : Held (Cost.both (Cost.both (upto 64) (table (α := ℕ) (sized (α := Prop) 2)))
    (Cost.both (table (α := ℕ) fp) (Cost.both (table (α := ℕ) fp) (table (α := ℕ) fp))))),
    Ev E z.w (turn z.a.1.1 z.a.1.2 z.a.2.1 z.a.2.2.1 z.a.2.2.2) vals g (2 ^ 31) :=
  ⟨_, fun E z => (ev_vals (N := 2 ^ 18) ((Ev.wantCode (e := 2816 * z.a.1.1)).upto (by have := z.ok.1.1.2; omega)) (by decide)
    (fun i l =>
      have : Ev E (pair z.w i.w) (z.a.1.2 (i.a / 2816)) (sized 2) _ _ := table.get inferInstance Ev.wantCode
      have : Ev E (pair z.w i.w) (if z.a.1.2 (i.a / 2816) then z.a.2.1 i.a else z.a.2.2.1 i.a) fp _ _ := inferInstance
      (ev_pair (ev_fp (Ev.wantCode (e := (if z.a.1.2 (i.a / 2816) then z.a.2.1 i.a else z.a.2.2.1 i.a) - z.a.2.2.2 i.a)))
        (Ev.blank (x := (0 : Fq)) (r := fq))).as fun _ p => by simpa [turn, cut, l, ofP] using p)
    fun i l => cut_zero l (Nat.zero_le _)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
/-- The move of the additive shares, from their tables before and after. -/
theorem turns_made (k : Kit G) : Part k (2 ^ 17) (2 ^ 39) (2 ^ 11) (fun t => Cost.both (atSeats t vecP) (atSeats t vecP)) (fun t => atSeats t vals)
    (fun _ _ _ _ => True) fun D j _ d x i => cut (2816 * d.task.candidates, 0)
      (ofP fun n => x.1 (if Patch.Live d (n / 2816) then Patch.source D j d i else i) n - x.2 i n) := by
  apply Exists.intro; refine ⟨fun E β π _ D j S d w ⟨X, Y⟩ u g x _ => ?_, ?_⟩
  · have := g.readSaid
    have W : Ev E (pair w u) () (same w) _ _ := Early.ev_at' .fst 1 rfl
    have t₀ : Ev E (pair w u) d.task task _ _ := inferInstance
    have X₀ : Ev E (pair w u) X _ _ _ := Early.ev_at' (.comp .fst .snd) 3 x.1
    have Y₀ : Ev E (pair w u) Y _ _ _ := Early.ev_at' (.comp .snd .snd) 3 x.2
    have L : Ev E (pair w u) (seats d.task) _ _ _ := inferInstance
    exact ((ev_pair (inferInstance : Ev E _ d.task.candidates (upto 64) _ _) (Part.ev (x := ()) (lives_made k) g W (ev_id trivial) trivial)).keep
      fun y p => (evCells (f := fun i => turn d.task.candidates (Patch.Live d) (X (Patch.source D j d i)) (X i) (Y i))
        ((L.inRound.fewer g.few).among fun _ => id) fun i _ =>
        have s := Part.ev (source_made k) g W.inRound.inRound (ev_snd (v := pair (pair w u) y) i.ok.1) i.ok.2
        call2 (f := fun (a : ℕ × (ℕ → Prop)) (b : (ℕ → Fp) × (ℕ → Fp) × (ℕ → Fp)) => turn a.1 a.2 b.1 b.2.1 b.2.2) (turn_made.spec E) (ev_snd p).inRound
          (ev_pair (X₀.inRound.inRound.atParty (s.as fun _ q => q.1) (s.fact fun _ q => q.2))
            (ev_pair (X₀.inRound.inRound.atParty (ev_snd i.ok.1) i.ok.2) (Y₀.inRound.inRound.atParty (ev_snd i.ok.1) i.ok.2)))).as
        fun _ q => by simpa only [turn, apply_ite X, ite_apply] using q.atSeats).le (Lin.le π (by decide +kernel))
  · exact Sized.out.trans (by decide +kernel)
end Pads
open MoulinMajority.Adaptive.Code.Pads
theorem rerounded {G : Setup} {k : Kit G} (A : Tables (G := G)) (H : Holds k) (P : Passed k) : Rerounded k := by
  unfold Passed at P
  have X := each_made H (shareAt_made k); have M := each_made H (toldAt_made k); have R := round_made (k := k) A
  apply Exists.intro; refine ⟨fun E β π _ D j S d w ⟨h, e, T, T₃⟩ u g x _ => ?_, ?_⟩
  · have := g.readSaid
    have W : Ev E (pair w u) () (same w) _ _ := Early.ev_at' .fst 1 rfl
    have h₀ : Ev E (pair w u) h _ _ _ := Early.ev_at' (.comp .fst .snd) 3 x.1
    have e₀ : Ev E (pair w u) e _ _ _ := Early.ev_at' (.comp .fst (.comp .snd .snd)) 5 x.2.1
    have T₀ : Ev E (pair w u) T _ _ _ := Early.ev_at' (.comp .fst (.comp .snd (.comp .snd .snd))) 7 x.2.2.1
    have T₁ : Ev E (pair w u) T₃ _ _ _ := Early.ev_at' (.comp .snd (.comp .snd (.comp .snd .snd))) 7 x.2.2.2
    have L : Ev E (pair w u) (seats d.task) _ _ _ := inferInstance
    have V := Part.ev (turns_made k) g W (ev_pair (Part.ev X g W (ev_pair T₀ e₀) trivial) (Part.ev X g W (ev_pair T₁ e₀) trivial)) trivial
    refine (((Part.ev R g W (ev_pair h₀ (ev_pair T₁ V)) trivial).keep fun y p => Part.ev R g W.inRound (ev_pair h₀.inRound (ev_pair (ev_snd p)
      (use3 (L.inRound.fewer g.few) (Part.ev M g W (ev_pair T₀ e₀) trivial).inRound
        (Part.ev M g W.inRound (ev_pair (ev_snd p) (Part.ev P g W e₀ trivial).inRound) trivial) (gaps_made.spec G E d.task _ _)))) trivial).as
      fun _ q => ?_).le (Lin.le π (by decide +kernel))
    dsimp only [Stored.rerounded] at q ⊢
    exact q
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.Code
