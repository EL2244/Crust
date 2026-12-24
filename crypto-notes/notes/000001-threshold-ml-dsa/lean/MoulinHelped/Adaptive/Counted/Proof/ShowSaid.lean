import MoulinHelped.Adaptive.Counted.Proof.ShowParts
import MoulinHelped.Adaptive.Counted.Proof.Code.SeatTab
/-! # What a party says, and the last step of a run, as the adversary reads them -/
open Common Cost Moulin Moulin.Proof
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinHelped.Adaptive.Code.Words
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Moulin.Proof MoulinMajority MoulinHelped Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open scoped MoulinHelped.Adaptive.Counted
variable {G : Setup} {α : Type} {E : Library} {v u : Val} {c tag : Code} {k m n : ℕ}
attribute [local irreducible] Counted.tabulated Counted.vec Counted.strands Counted.first

/-- A match on a tag up to 30. -/
theorem ev_pick {e : α} {r : Cost.Rep α} {cs : List Code} (h : run E tag v = pure (u, m)) (g : u = num k) (hc : cs[k]? = some c)
    (H : Ev E v e r c n) (hk : k ≤ 30 := by decide) (hm : m ≤ 3 := by decide) : Ev E v e r (Cost.pick tag cs 0) (n + 800) :=
  (H.pick (g ▸ h) hc).le (by
    have : k.size ≤ 5 := Nat.size_le.2 (by omega)
    have := Nat.mul_le_mul (show k + 1 ≤ 31 by omega) (show m + 3 * k.size + 6 ≤ 24 by omega); omega)

theorem image_made : Made 2048 fun c => ∀ E (z : Held (Cost.both matrix (table (vecQ (n := 6)) : Cost.Rep (ℕ → Vec 6 Fq)))),
    Ev E z.w (z.a.1, Counted.first 32 z.a.2) (sized (2 ^ 31)) c (2 ^ 31) :=
  ⟨_, fun E z => (codePair (h := Ev.encoded (r := matrix) (c := .fst) (m := 1) ⟨_, _, rfl, z.ok.1, le_rfl⟩)
    (h' := ev_firsts (r := vecQ) (c := .snd) (m := 1) ⟨_, _, rfl, fun i _ => z.ok.2 i, le_rfl⟩)).mono
      (fun _ => sized_le (by decide +kernel)) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem tests_made : Made 1024 fun c => ∀ E (z : Held (table (maybe chal) : Cost.Rep (ℕ → Option Shared.Gauss.Chal))),
    Ev E z.w (Counted.first 32 z.a) (sized (2 ^ 31)) c (2 ^ 31) :=
  ⟨_, fun E z => (ev_firsts (r := maybe chal) (ev_id fun i _ => z.ok i)).mono (fun _ => sized_le (by decide +kernel)) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem accepts_made : Made 1024 fun c => ∀ E (z : Held (table (maybe fp) : Cost.Rep (ℕ → Option Fp))),
    Ev E z.w (Counted.first 32 z.a) (sized (2 ^ 31)) c (2 ^ 31) :=
  ⟨_, fun E z => (ev_firsts (r := maybe fp) (ev_id fun i _ => z.ok i)).mono (fun _ => sized_le (by decide +kernel)) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem sums_made : Made 512 fun c => ∀ E (k of : ℕ) (x : Vals) a b d e, k ≤ 5 → cnt of a → vals x e →
    Ev E (tuple [num k, a, b, d, e]) (k, of, Counted.vec x) (sized (2 ^ 31)) c (2 ^ 31) :=
  ⟨_, fun E k of x a b d e h h' p => (codePair (a := 4) (c := .fst) (m := 1) (h := ⟨_, _, rfl, ⟨rfl, size_le_of_lt (d := 3) (by omega)⟩, le_rfl⟩)
    (h' := codePair (c := placeCode 1) (m := 3) (h := ⟨_, _, rfl, h', le_rfl⟩) (h' := evVec (c := placeCode 4) (m := 9) (h := ⟨_, _, rfl, p, le_rfl⟩)))).mono
      (fun _ => sized_le (by decide +kernel)) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
/-- The tag stays, and c writes the part under it. -/
theorem ev_tagged [Data α] {x : α} {b : ℕ} (g : v.fst = num k) (h : Ev E v.snd x (sized b) c m) (hk : k ≤ 8 := by decide) :
    Ev E v (code (k, x)) (sized (b + 6)) (.pair .fst (.comp c .snd)) (m + 4) :=
  ev_val (codePair (a := 5) (c := .fst) (m := 1) (h := ⟨_, _, rfl, ⟨g, g ▸ size_le_of_lt (d := 4) (by omega)⟩, le_rfl⟩)
    (h' := Ev.comp (e := ()) (r := fun _ t => t = v.snd) (m := 1) ⟨_, _, rfl, rfl, le_rfl⟩ fun _ e => e ▸ h)) (by omega) (by omega)
theorem stepped_made : Made 6000 fun c => ∀ E (z : Held step), Ev E z.w (Counted.stepped z.a) (sized (2 ^ 31 + 6)) c (2 ^ 31 + 804) :=
  ⟨Cost.pick .fst (List.map (fun c => .pair .fst (.comp c .snd)) [.num 0, .num 0, image_made.code, tests_made.code, accepts_made.code,
      accepts_made.code, sums_made.code]) 0,
    fun E ⟨x, w, _, h⟩ => by
    have Z : Ev E w.snd () (sized (2 ^ 31)) (.num 0) (2 ^ 31) := ⟨_, _, rfl, ⟨rfl, by decide⟩, by decide⟩
    cases x with
    | other => exact ev_pick rfl h rfl (ev_tagged h Z)
    | commit => exact ev_pick rfl h rfl (ev_tagged h Z)
    | w A f => exact ev_pick rfl h.1 rfl (ev_tagged h.1 (image_made.spec E ⟨_, _, h.2⟩))
    | testValue f => exact ev_pick rfl h.1 rfl (ev_tagged h.1 (tests_made.spec E ⟨_, _, h.2⟩))
    | accept f | release f => exact ev_pick rfl h.1 rfl (ev_tagged h.1 (accepts_made.spec E ⟨_, _, h.2⟩))
    | tag k of x s =>
      obtain ⟨_, _, a, c, d, rfl, g, p, -, -, q⟩ := h
      exact ev_pick (k := 6) rfl rfl rfl (ev_tagged rfl (sums_made.spec E k of _ a _ c d g.2 p q)),
    by simp only [List.map]; exact Sized.out.trans (by decide +kernel)⟩

theorem entry_made : Made 1024 fun c => ∀ (G : Setup) E (b : Message G) j u w, body b u → seat j w → Ev E (pair u w)
    (Counted.vec (b.entry j), Counted.vec (b.deal false j), Counted.vec (b.deal true j)) (sized (3 * 2 ^ 30 + 2)) c (3 * 2 ^ 30 + 2 ^ 12) :=
  ⟨_, fun G E b j u w h h' => by
    have H : Ev E (pair u w) b body .fst 1 := ⟨_, _, rfl, h, le_rfl⟩
    have J : Ev E (pair u w) j seat .snd 1 := ev_snd h'
    have A := H.place 2 (y := b.entry) (r' := mostly vals) fun _ ⟨_, _, _, _, _, _, e, p⟩ => by subst e; exact p.2.2.1
    have D := H.place 3 (y := b.deal) (r' := sides entries) fun _ ⟨_, _, _, _, _, _, e, p⟩ => by subst e; exact p.2.2.2.1
    exact (codePair (h := evVec (h := inferInstance))
      (h' := codePair (h := evVec (h := table.get (D.comp (c' := .fst) (m' := 1) fun _ p => ⟨_, _, rfl, p.1.1, le_rfl⟩) J))
        (h' := evVec (h := table.get (D.comp (c' := .snd) (m' := 1) fun _ p => ⟨_, _, rfl, p.2.1.1, le_rfl⟩) J)))).mono
      (fun _ => sized_le (by omega)) (by omega), Sized.out.trans (by decide +kernel)⟩
theorem sent_made : Made 3600 fun c => ∀ (G : Setup) E (b : Message G) (l s : List (Party G)) u w, body b u.snd → many seat 256 l w.fst →
    Ev E (pair u w) (Counted.said l s (.sent b)) (sized (2 ^ 43 + 2 ^ 26)) c (2 ^ 43 + 2 ^ 28) :=
  ⟨_, fun G E b l s u w h h' => by
    have H : Ev E (pair u w) b body (.comp .snd .fst) 3 := ⟨_, _, rfl, h, le_rfl⟩
    have L := ev_map (f := fun j => (Counted.vec (b.entry j), Counted.vec (b.deal false j), Counted.vec (b.deal true j)))
      (⟨_, _, rfl, h', le_rfl⟩ : Ev E (pair u w) l _ (.comp .fst .snd) 3) fun y =>
      use2 H.inRound (ev_snd y.ok) (entry_made.spec G E b y.a)
    have S := ev_firsts (n := 64) (r := maybe (pairs 70)) (H.place 4 (y := b.seeds) fun _ ⟨_, _, _, _, _, _, e, p⟩ => by
      subst e; exact fun i _ => p.2.2.2.2.1.1 i)
    exact ev_val (codePair (h := inferInstance) (h' := codePair (h := evVec) (h' := codePair (h := evVec) (h' := codePair (h := L)
      (h' := codePair (h := S) (h' := evVec)))))) (by decide +kernel) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem disclosed_made : Made 3000 fun c => ∀ (G : Setup) E f d (l s : List (Party G)) u w,
    Cost.both (fits (2 ^ 45) (table arcs)) diths (f, d) u.snd → many seat 256 s w.snd →
    Ev E (pair u w) (Counted.said l s (.disclosed f d)) (sized (2 ^ 43 + 2 ^ 26)) c (2 ^ 43 + 2 ^ 28) :=
  ⟨_, fun G E f d l s u w h h' => by
    have H : Ev E (pair u w) f (table arcs) (.comp .fst (.comp .snd .fst)) 5 := ⟨_, _, rfl, h.1.1, le_rfl⟩
    have L := ev_map (f := fun j => Counted.strands (f j)) (⟨_, _, rfl, h', le_rfl⟩ : Ev E (pair u w) s _ (.comp .snd .snd) 3) fun y =>
      evStrands (h := table.get H.inRound (ev_snd y.ok))
    exact ev_val (codePair (h := inferInstance) (h' := codePair (h := L)
      (h' := evDith (c := .comp .snd (.comp .snd .fst)) (m := 5) (h := ⟨_, _, rfl, h.2, le_rfl⟩)))) (by decide +kernel) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem said_made : Made 6700 fun c => ∀ (G : Setup) [Fair G] E y (l s : List (Party G)) u w w', said y u → many seat 256 l w → many seat 256 s w' →
    Ev E (pair u (pair w w')) (Counted.said l s y) (sized (2 ^ 43 + 2 ^ 26)) c (2 ^ 43 + 2 ^ 28 + 800) :=
  ⟨Cost.pick (.comp .fst .fst) [.fst, sent_made.code, .pair (.num 2) (.comp .snd .fst), disclosed_made.code] 0, fun G _ E y l s u w w' h p p' => by
    cases y with
    | quiet => obtain rfl : u = _ := h; exact ev_pick rfl rfl rfl ⟨tuple [num 0], 1, rfl, sized_val rfl (by decide), by decide⟩
    | sent b => exact ev_pick rfl h.1 rfl (sent_made.spec G E b l s u _ h.2 p)
    | complaint j =>
      exact ev_pick rfl h.1 rfl (ev_val (codePair (h := inferInstance) (h' := (⟨_, _, rfl, ⟨h.2, h.2 ▸ seat_size j⟩, le_rfl⟩ :
        Ev E (pair u _) j seat (.comp .snd .fst) 3))) (by decide +kernel) (by decide +kernel))
    | disclosed f d => exact ev_pick rfl h.1 rfl (disclosed_made.spec G E f d l s u _ h.2 p'),
    Sized.out.trans (by decide +kernel)⟩
end MoulinHelped.Adaptive.Code.Words
