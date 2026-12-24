import Rime.Counted.Proof.Lattice.Move
open Cost Rime.Core Rime.Counted.Library.Programs Rime.Counted.Steering Shared.Games
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option exponentiation.threshold 2100
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
namespace Rime.Counted.Lattice
open Classical Finset Function Common Cost.Val
open Rime
open Rime.Core (Cover Write Kept Try Att State)
open Common (Bytes Mat Vec Fq Out Pair Prog P unif call sample each take w1Encode sampleInBall scale)
open Cost.Data (code)
open Rime.Counted.Library.Tables (Tab Since)
open Rime.Counted.Steering (len hashAt light len_sized)
open Common (PK Sig high recompute)
open Rime.Counted.Steering (pubKey signature)
variable {Q α : Type} {R : Q → Type} {J : Port Q R} {E : Library} {δ : ENNReal} {v a : Val} {c c' d : Code} {b b' m m' n B f g k : ℕ} {x : Caps}
  {φ : Fees} {how : Write} {s : Core.State}

def start (how : Write) (rho : Key) (i : Mat × Vec 6 Fq) : (Key × Mat) × Core.State :=
  ((rho, i.1), ⟨rho, i.1, none, starOf how i.2, none, false, [], fun _ => none⟩)
theorem star_zero (T) : starOf how T 0 = T := by cases how <;> simp [starOf]
theorem first_made : Made 7500 fun c => ∀ (E : Library) [Flips E] δ (Q : Type) (R : Q → Type) (J : Port Q R) x how (i : Mat × Vec 6 Fq),
    _root_.Cost.Ex E δ J (code i) (sample (unif Key) >>= fun rho => pure (start how rho i))
                  (both exact fun s t => outer (inner x how (num 0)) s t ∧ s.lost = false ∧ s.atts = []) c 85171300 := by
  apply Exists.intro; refine ⟨fun E _ δ Q R J x how i => ?_, ?_⟩
  · refine upTo' (nxt (r := sized _) inferInstance fun z => Ex.pure (h := (toHat
      (show Ev E (pair (code i) z.w) i.1 exact (.comp .fst .fst) 3 from ⟨_, _, rfl, rfl, le_rfl⟩)).keep (m' := 50)
      (c' := .pair (.pair (.comp .snd .fst) (.comp .fst (.comp .fst .fst))) (.pair (.num 0) (.pair (.num 0) (.pair (.comp .snd .fst)
        (.pair (.pair (.comp .fst (.comp .fst .fst)) .snd) (.pair (.comp .snd (.comp .fst .fst)) (.num 0))))))) fun u q =>
      ⟨_, _, rfl, ⟨?_, ⟨⟨⟨rfl, ?_, Nat.zero_le _⟩, cover_zero, z.ok.1, ⟨rfl, q⟩, ?_, rfl, ⟨rfl, (by decide : (num 0).size ≤ 2)⟩, log_zero⟩, rfl⟩,
        rfl, rfl⟩, by decide +revert +kernel⟩)) (by decide +kernel)
    · exact congrArg (pair · _) z.ok.1
    · exact congrArg (starOf how) (star_zero _).symm
    · exact congrArg code (star_zero _).symm
  · exact Sized.out.trans (by decide +kernel)
abbrev coverOf : Code := .comp .fst (.comp .snd .snd)
theorem ans_made {F m y p t} (hp : sized B y p.snd) (ht : outer (inner x how a) s t) : _root_.Cost.Ex E δ (hashAt B f g) (pair p t) (Core.answer F m (.f y) s)
    (fun r w => exact r.1 w ∧ r.2 = s) (.comp readCode (.pair coverOf (.comp .snd .fst))) (3 * (code y).size + (f + g * (code y).size) + 28) := by
  have h := (read_cell (E := E) (δ := δ) (f := f) (g := g) ht.1.2.1.1 (hp.1 ▸ hp.2)).after (v := pair p t)
    (c' := .pair coverOf (.comp .snd .fst)) (k := 9) (hp.1 ▸ rfl)
  rw [← ht.1.1.1] at h
  exact ⟨h.out.left _ fun a y g ⟨h1, h2⟩ => ⟨⟨h1, rfl⟩, by omega⟩⟩
theorem viaRead {r : _root_.Cost.Rep Cover} {T : Cover} (h : Ev E v T r c m) (e : ∀ t, r T t → table (maybe out256) T t.snd) :
    Via E δ (hashAt B f g) v (Core.read none T) (hashAt B (f + 25) (g + 3)) c readCode m :=
  via_hash h fun t p y l => ⟨_, read_cell (e t p) l, by rw [Nat.add_mul]; omega⟩
theorem key_made : Made 250 fun c => ∀ E r (s : Core.State) (d : Vec 6 Fq × Vec 6 Fq) p t u, held r s t.snd → both exact exact d u →
    Ev E (pair (pair p t) u) (⟨s.rho, s.A, high d.2⟩ : PK) pubKey c 322640 :=
  ⟨_, fun E r s d p t u h h' => Ev.le (Ev.as (pairUp (show Ev E (pair (pair p t) u) s.rho exact (.comp .fst (.comp .snd (.comp .snd (.comp .snd .fst)))) 9 from
      ⟨_, _, rfl, h.2.1, le_rfl⟩) (pairUp (show Ev E (pair (pair p t) u) s.A exact (.comp .fst (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst)))))) 13 from
      ⟨_, _, rfl, h.2.2.1.1, le_rfl⟩) ((Ev.on (show Ev E (pair (pair p t) u) d.2 exact (.comp .snd .snd) 3 from ⟨_, _, rfl, h'.2, le_rfl⟩)
        (Steering.high_made.spec E _)).as fun _ q => q.1))) fun _ => id) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem wins_iff (weak : Bool) (y : Bytes) : Core.Wins (.claim weak) s y ↔ if weak then ¬ Mus s.atts (y.take 64) else ¬ Gave s.atts y := by
  cases weak
  · simp only [Core.Wins, Gave, Gives, Bool.false_eq_true, if_false, not_exists, not_and, not_not]
  · simp only [Core.Wins, Mus, if_true, not_exists, not_and]
theorem wins_made (weak : Bool) : Made 200 fun c => ∀ E r (s : Core.State) (o : Option Bytes) t w, held r s t → maybe (len 832) o w →
    Ev E (pair t w) (decide (¬ s.lost ∧ ∃ y ∈ o, Core.Wins (.claim weak) s y)) (sized 2) c 55000 := by
  have get {E r s t u} (h : held r s t) : Ev E (pair t u) (logParts s.atts).2.2 (both (table (sized 2)) (table (sized 2)))
      (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst)))))))) 17 :=
    ⟨_, _, rfl, h.2.2.2.2.2.2.2.2, le_rfl⟩
  cases weak <;> (apply Exists.intro; refine ⟨fun E r s o t w h h' => ?_, ?_⟩)
  · have : Has _ s t := ⟨h⟩; have : Has _ o w := ⟨h'⟩
    have (z : _root_.Cost.Held (len 832)) : Ev E (pair (pair t w) z.w) (Core.Wins (.claim false) s z.a) (sized 2) _ _ :=
      have : Ev E (pair (pair t w) z.w) (Gave s.atts z.a) (sized 2) _ _ := ev_get ((get h).inRound.comp fun _ q => ev_snd' q.2) (ev_snd (len_sized z.ok))
      (inferInstance : Ev E (pair (pair t w) z.w) (¬ Gave s.atts z.a) _ _ _).test (wins_iff false _).symm
    exact Ev.le Ev.want (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
  · have : Has _ s t := ⟨h⟩; have : Has _ o w := ⟨h'⟩
    have (z : _root_.Cost.Held (len 832)) : Ev E (pair (pair t w) z.w) (Core.Wins (.claim true) s z.a) (sized 2) _ _ :=
      have : Ev E (pair (pair t w) z.w) (Mus s.atts (z.a.take 64)) (sized 2) _ _ := ev_get ((get h).inRound.comp fun _ q => ev_fst q.1)
        (Ev.want : Ev E _ (z.a.take 64) (sized (8 * 64 + 2)) _ _)
      (inferInstance : Ev E (pair (pair t w) z.w) (¬ Mus s.atts (z.a.take 64)) _ _ _).test (wins_iff true _).symm
    exact Ev.le Ev.want (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem ev_dealt {r p t} (h : held r s t.snd) : Ev E (pair p t) s.dealt (maybe (both exact exact))
    (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd .snd)))))) 13 := ⟨_, _, rfl, h.2.2.2.2.1, le_rfl⟩
abbrev output (b b' : ℕ) : _root_.Cost.Rep (Bytes × Bytes) := both (sized b) (sized b')
theorem ending_made (weak : Bool) : Made 58600 fun c => ∀ E δ B f g b b' x how a (o : Bytes × Bytes) (s : Core.State) p t, 15618 ≤ B → b + 514 ≤ B →
    output b b' o p → outer (inner x how a) s t → _root_.Cost.Ex E δ (hashAt B f g) (pair p t) (Core.ending (.claim weak) o s) (sized 2) c
      (971267900 + 31 * b' + 51 * wd b' + 6 * b + 7 * f + (39694 + 2 * b) * (g + 3)) := by
  apply Exists.intro; refine ⟨fun E δ B f g b b' x how a o s p t l l' hp h => ?_, ?_⟩
  · have : Has _ o p := ⟨hp⟩
    unfold Core.ending
    rw [h.1.1.1]
    refine upTo' (Ex.caseOption (fun d : Option (Vec 6 Fq × Vec 6 Fq) => d.elim (pure false) _) (ev_dealt h.1.2) (Ex.pure (h := Ev.want)) fun d =>
      Ex.map (s := fun _ => sized 2) (e := ⟨rfl⟩) (h := exEq (via_pointOf ..).symm (Ex.via
        (H := viaRead (show Ev E _ s.set _ (.comp coverOf .fst) 7 from ⟨_, _, rfl, h.1.2.1, le_rfl⟩) fun _ q => q.1)
        (h := from2 (key_made.spec E _ s d.a p t d.w h.1.2 d.ok) (Ev.want : Ev E _ o (output b b') _ _) fun u w q q' =>
          pointOf_made.spec E δ B _ _ b' b (_, o) _ l l' ⟨q, q'⟩)))
        (h' := fun z => Ev.via (show Ev E _ s _ (.comp .snd (.comp .snd (.comp .fst .fst))) 7 from ⟨_, _, rfl, h.1.2, le_rfl⟩) (ev_snd z.ok)
          ((wins_made weak).spec E _ s z.a))) ?_
    unfold Steering.pointSteps; omega
  · exact Sized.out.trans (by decide +kernel)
def solution (o : Bytes × Bytes) (s : Core.State) : P Solution := s.dealt.elim (pure ([], 0, 0)) fun d =>
  (Strong.sigDecode o.2).elim (pure ([], 0, 0)) fun y =>
    (fun r => (r.1, r.2.1, y.z)) <$> recompute (Core.read none s.set) ⟨s.rho, s.A, high d.2⟩ o.1 y
theorem last_sis (F o s) : (Core.toSis F).last o s = Core.upper (solution o s) := by
  simp only [Core.toSis, solution]
  cases s.dealt <;> cases Strong.sigDecode o.2 <;> rfl
theorem size_both {β : Type} [Data α] [Data β] (y : α) (z : β) : (code (y, z)).size = (code y).size + (code z).size + 1 := rfl
theorem blank_made : Made 5640 fun c => ∀ E w, Ev E w (([], 0, 0) : Solution) (sized (2 ^ 17)) c 5640 := by
  have l₁ : (code (0 : Vec 6 (ZMod 16))).size ≤ 6 * 256 * (1 + 1) + 1 := size_list fun _ => le_rfl
  have l₂ : (code (0 : Vec 5 Fq)).size ≤ 5 * 256 * (1 + 1) + 1 := size_list fun _ => by
    change (0 : Fq).val.size + 1 ≤ 1; rw [ZMod.val_zero]; rfl
  have l : (code (([], 0, 0) : Solution)).size ≤ 5640 := by
    have e₁ := size_both (0 : Vec 6 (ZMod 16)) (0 : Vec 5 Fq)
    have e₂ := size_both ([] : Bytes) ((0 : Vec 6 (ZMod 16)), (0 : Vec 5 Fq))
    have : (code ([] : Bytes)).size = 2 := by decide +kernel
    omega
  exact ⟨_, fun E w => ⟨_, _, run_quote E w _, ⟨rfl, l.trans (by decide +kernel)⟩, l⟩, (size_quote _).trans_le l⟩
theorem found_ev {r : Bytes × Vec 6 (ZMod 16) × Challenge} {y : Sig} {u w} (h : both (len 64) (both (sized 10753) light) r w) (h' : signature y u) :
    Ev E (pair (pair v u) w) (r.1, r.2.1, y.z) (sized (2 ^ 17))
      (.pair (.comp .fst .snd) (.pair (.comp .fst (.comp .snd .snd)) (.comp .fst (.comp .snd (.comp .snd .fst))))) 17 := by
  refine ⟨_, _, rfl, ⟨?_, ?_⟩, le_rfl⟩
  · change pair w.fst (pair w.snd.fst u.snd.fst) = _
    rw [h.1.1, h.2.1.1, h'.2.1.1]; rfl
  · have := (len_sized h.1).2; have := h.2.1.2; have := h'.2.1.2
    change w.fst.size + (w.snd.fst.size + u.snd.fst.size + 1) + 1 ≤ _; omega
theorem solution_made : Made 40900 fun c => ∀ E δ B f g b b' x how a (o : Bytes × Bytes) (s : Core.State) p t, 15618 ≤ B → b + 514 ≤ B →
    output b b' o p → outer (inner x how a) s t → _root_.Cost.Ex E δ (hashAt B f g) (pair p t) (solution o s) (sized (2 ^ 17)) c
      (810672900 + 31 * b' + 51 * wd b' + 3 * b + 3 * f + (16518 + b) * (g + 3)) := by
  apply Exists.intro; refine ⟨fun E δ B f g b b' x how a o s p t l l' hp h => ?_, ?_⟩
  · have : Has _ o p := ⟨hp⟩
    refine upTo' (Ex.caseOption (fun d : Option (Vec 6 Fq × Vec 6 Fq) => d.elim (pure ([], 0, 0)) _) (ev_dealt h.1.2)
      (Ex.pure (h := blank_made.spec E _)) fun d => Ex.caseOption (fun y : Option Sig => y.elim (pure ([], 0, 0)) fun y =>
        (fun r => (r.1, r.2.1, y.z)) <$> recompute (Core.read none s.set) ⟨s.rho, s.A, high d.a.2⟩ o.1 y)
      ((Ev.want : Ev E _ o.2 (sized b') _ _).comp (decode_made.spec E b' _)) (Ex.pure (h := blank_made.spec E _)) fun y =>
      Ex.map (f := fun r => (r.1, r.2.1, y.a.z)) (s := fun _ => sized (2 ^ 17)) (e := ⟨rfl⟩) (h := exEq (via_recompute ..).symm (Ex.via
        (H := viaRead (show Ev E _ s.set _ (.comp coverOf (.comp .fst .fst)) 9 from ⟨_, _, rfl, h.1.2.1, le_rfl⟩) fun _ q => q.1)
        (h := from2 (key_made.spec E _ s d.a p t d.w h.1.2 d.ok).inRound (Ev.want : Ev E _ (o.1, y.a) (both (sized b) signature) _ _)
          fun u w q q' => recompute_made.spec E δ B _ _ b (_, o.1, y.a) _ l l' ⟨q, q'⟩)))
        (h' := fun z => found_ev z.ok y.ok)) ?_
    omega
  · exact Sized.out.trans (by decide +kernel)

abbrev Hands (E : Library) (δ : ENNReal) (J : Port Q R) (e : Bytes → Prog Q R Out) (d : Code) (B f g : ℕ) : Prop :=
  ∀ t (y : Bytes), (code y).size ≤ B → _root_.Cost.Ex E δ J (pair t (code y)) (e y) exact d (f + g * (code y).size)
theorem through {e : Bytes → Prog Q R Out} {p : P α} {r : _root_.Cost.Rep α} (H : Hands E δ J e d B f g) (h : _root_.Cost.Ex E δ (hashAt B (f + 7) g) v p r c m) :
    _root_.Cost.Ex E δ J v (p.via e) r (viaCode c (.num 0) d) (m + 1 + 6) :=
  Ex.via (H := via_hash (x := ()) (r := any) ⟨_, _, rfl, trivial, le_rfl⟩ fun t _ y l => ⟨_, H t y l, by omega⟩) (h := h)
theorem hands_key (l : B ≤ φ.β + 2 ^ 23 + 8) : Hands E δ (Library.Programs.asking nothing (fipsPort φ)) (fun y => call (Sum.inr y))
    (.comp .ask (.pair (.num 1) .snd)) B (φ.call + 8) (φ.bit + 1) := fun t y h =>
  ⟨.ask ⟨_, rfl, rfl, h.trans l⟩ fun o w q => .ret ⟨q, by
    simp only [Library.Programs.asking, fipsPort, Val.snd, Val.size, Nat.size_one, Nat.add_mul]; omega⟩⟩
theorem hands_sis (l : B ≤ φ.β + 2 ^ 23 + 8) : Hands E δ (atop E (fipsPort φ)) (fun y => call (Sum.inl y)) (.comp .ask .snd) B
    (φ.call + 72) (φ.bit + 1) := fun t y h =>
  ⟨.ask ⟨rfl, h.trans l⟩ fun o w q => .ret ⟨q, by simp only [atop, Chain.onto, fipsPort, Val.snd, Nat.add_mul]; omega⟩⟩
end Rime.Counted.Lattice
