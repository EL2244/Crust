import MoulinMajority.Adaptive.Counted.Proof.PadsSpeech
/-! # The pads of the openings -/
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

theorem use5 {α₁ α₂ α₃ α₄ α₅ γ : Type} {x₁ : α₁} {x₂ : α₂} {x₃ : α₃} {x₄ : α₄} {x₅ : α₅} {y : γ} {r₁ r₂ r₃ r₄ r₅ s E v c₁ c₂ c₃ c₄ c₅ m₁ m₂ m₃ m₄ m₅ g n}
    (h₁ : Ev E v x₁ r₁ c₁ m₁) (h₂ : Ev E v x₂ r₂ c₂ m₂) (h₃ : Ev E v x₃ r₃ c₃ m₃) (h₄ : Ev E v x₄ r₄ c₄ m₄) (h₅ : Ev E v x₅ r₅ c₅ m₅)
    (H : ∀ a b c d e, r₁ x₁ a → r₂ x₂ b → r₃ x₃ c → r₄ x₄ d → r₅ x₅ e → Ev E (tuple [a, b, c, d, e]) y s g n) :
    Ev E v y s (.comp g (five c₁ c₂ c₃ c₄ c₅)) (m₁ + m₂ + m₃ + m₄ + m₅ + 6 + n + 1) :=
  (ev_five (x := ()) (s := fun _ t => Ev E t y s g n) h₁ h₂ h₃ h₄ h₅ H).comp fun _ => id
theorem less_made : Made 1000 fun c => ∀ E (x y : Vals) u w, vals x u → vals y w → Ev E (pair u w) (x - y) vals c (2 ^ 32) :=
  ⟨_, fun E x y u w h h' => have : Has vals x u := ⟨h⟩; have : Has vals y w := ⟨h'⟩
    (inferInstance : Ev E _ (x - y) (short (max long long)) _ _).mono (fun _ p => p.le (by simp)) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem gaps_made : Made 2000 fun c => ∀ (G : Setup) [Fair G] E (t : Task G) (x y : Party G → Vals) ws u w, many seat 128 (seats t) ws →
    atSeats t vals x u → atSeats t vals y w → Ev E (tuple [ws, u, w]) (fun i => x i - y i) (atSeats t vals) c (2 ^ 40) :=
  ⟨_, fun G _ E t x y ws u w l h h' => (evCells ((Early.ev_at' .fst 1 l).among fun _ => id) fun i _ => use2
    ((Early.ev_at' (placeCode 1) 3 h).inRound.atParty (ev_snd i.ok.1) i.ok.2) ((Early.ev_at' (placeCode 2) 5 h').inRound.atParty (ev_snd i.ok.1) i.ok.2)
    (less_made.spec E _ _)).mono (fun _ p => p.atSeats) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
end Pads
open MoulinMajority.Adaptive.Code.Pads
theorem repadded {G : Setup} {k : Kit G} (A : Tables (G := G)) (H : Holds k) : Repadded k := by
  apply Exists.intro; refine ⟨fun E β π _ D j S d w ⟨h, e, T, T'⟩ u g x _ => ?_, ?_⟩
  · have := g.readSaid
    have W : Ev E (pair w u) () (same w) _ _ := Early.ev_at' .fst 1 rfl
    have t₀ : Ev E (pair w u) d.task task _ _ := inferInstance
    have L : Ev E (pair w u) (seats d.task) _ _ _ := inferInstance
    have e₀ : Ev E (pair w u) e _ _ _ := Early.ev_at' (.comp .fst (.comp .snd .snd)) 5 x.2.1
    have T₁ : Ev E (pair w u) T' _ _ _ := Early.ev_at' (.comp .snd (.comp .snd (.comp .snd .snd))) 7 x.2.2.2
    have two := (T₁.two ((Early.ev_at' (.comp .fst (.comp .snd (.comp .snd .snd))) 7 x.2.2.1).two evEnd)).as (e' := [T', T])
      (r' := many (streams d.task) 2) (by rintro _ ⟨_, _, rfl, p, _, _, rfl, q, rfl⟩; exact .cons p (.cons q (many_nil.2 rfl)))
    have row (n : Held (sized (α := Fin 32) (wd 32))) (z : Held (streams d.task)) :=
      (evCells (f := fun i => (Patch.speech D S d z.a e i n.a).sum) ((L.inRound.inRound.fewer g.few).among fun _ => id) fun i _ =>
        Part.ev (x := ((z.a, e, i.a), n.a)) (speech_made H) g
        W.inRound.inRound.inRound (ev_pair (ev_pair (ev_snd z.ok).inRound (ev_pair e₀.inRound.inRound.inRound (ev_snd i.ok.1)))
          (ev_snd n.ok).inRound.inRound) i.ok.2).as (r' := atSeats d.task vals) fun _ p => p.atSeats
    have gap (n : Held (sized (α := Fin 32) (wd 32))) := (two.inRound.revMap (f := fun T i => (Patch.speech D S d T e i n.a).sum) (row n)).keep
      fun y p => use3 (L.inRound.inRound.fewer g.few) (Early.ev_at' (.comp .fst .snd) 3 p.2.2.1)
        (Early.ev_at' (.comp .fst (.comp .snd .snd)) 5 p.2.2.2.1.1) (gaps_made.spec G E d.task _ _)
    have V := evTable (f := fun n i => (Patch.speech D S d T e i n).sum - (Patch.speech D S d T' e i n).sum)
      (hn := ⟨ev_upto (N := 32) (by decide)⟩) (h := gap)
    have P := evTable (E := E) (v := pair w u) (f := fun n : Fin 32 => if d.task.slots = 0 ∨ n.val = 7 then d.task.dealers.toFinset else d.task.parties)
      (hn := ⟨ev_upto (N := 32) (by decide)⟩) (h := fun n => have := t₀.inRound (s := n.w); Ev.want (r := seatSet))
    have M := use5 (g.readFallen.out E).inRound L P (Early.ev_at' (.comp .fst .snd) 3 x.1) V fun _ _ _ _ _ p₁ p₂ p₃ p₄ p₅ =>
      p₄.1 ▸ letI := Bad.of D; A.2.2.spec E d.task _ h _ _ _ _ _ ((mem_fallen (F := D)).symm ▸ p₁) p₂ p₃ (fun n i m => g.mem_seats.2 (by
        split_ifs at m; exacts [dealers_sub (List.mem_toFinset.1 m), m])) p₅
    exact (use3 (L.fewer g.few) T₁ M (A.1.spec E d.task _ _)).le (Lin.le π (by decide +kernel))
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.Code
