-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.PkEngineShow`.
import MoulinMajority.Adaptive.Static.Proof.Packed.ShapeOnce
import MoulinMajority.Adaptive.Counted.Proof.Code.PkDealStub
import MoulinMajority.Adaptive.Counted.Proof.Code.PkEngineCoins
import MoulinMajority.Adaptive.Counted.Proof.Code.RunNatBatch
open Common Cost Moulin MoulinMajority.Adaptive.Packed
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
namespace MoulinMajority.Adaptive.Code.Engine
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
open MoulinMajority.Check (Sums)
open MoulinMajority.Adaptive.Code.Early MoulinMajority.Adaptive.Code.PkDeal MoulinMajority.Run MoulinMajority.Adaptive.Run
variable {G : Setup} {α γ : Type} {E : Library} {v w : Val} {c c' c'' d g c₁ c₂ c₃ c₄ : Code} {a b j k m m' m'' n s N m₁ m₂ m₃ m₄ β : ℕ}
variable {x : Ctx G} {l : ℕ → ℕ} {r : Broadcast G}

theorem ev_places {L : List α} {p : _root_.Cost.Rep α} {f : α → ℕ → γ} {q : _root_.Cost.Rep γ} (h : Ev E v L (many p k) c m)
    (h' : ∀ z : Held (_root_.Cost.both p (upto k)), Ev E (pair v z.w) (f z.a.1 z.a.2) q c' m') :
    Ev E v (L.zipIdx.map fun z => f z.1 z.2).reverse (many q k) (.comp .snd (_root_.Cost.walk c (.pair (.num 0) (.num 0))
      (.pair (ap .add (.comp .fst (.comp .snd .fst)) (.num 1)) (.pair (.comp c' (.pair (.comp .fst .fst) (.pair .snd (.comp .fst (.comp .snd .fst)))))
        (.comp .snd (.comp .snd .fst)))))) (m + k * (m' + 2 * k.size + 60) + 21) :=
  ((h.walk (x := ()) (s₀ := fun _ s => s = pair (num 0) (num 0)) (m' := 3) (m'' := m' + k.size + 37) (e := ())
    (s₁ := fun _ s => many q k (L.zipIdx.map fun z => f z.1 z.2).reverse s.snd)
    (fun d s => s.fst = num d.length ∧ many q d.length (d.zipIdx.map fun z => f z.1 z.2).reverse s.snd) ⟨_, _, rfl, rfl, le_rfl⟩
    (fun _ e => e ▸ ⟨rfl, many_nil.2 rfl⟩) (fun d y t e u s g g' => by
      have hd := done_lt e h.long
      have := Nat.size_le_size hd.le
      have h1 : Ev E (pair (pair v s) u) () (fun _ z => z = num (d.length + 1)) (ap .add (.comp .fst (.comp .snd .fst)) (.num 1)) (k.size + 12) :=
        ((ev_at' (p := upto k) (.comp .fst (.comp .snd .fst)) 5 ⟨g'.1, hd.le⟩).op .add (ev_num 1 2) (k := k.size + 2) fun u u' p p' => by
          rw [p.1, p'.1]; exact ⟨rfl, by simp [Op.run, Val.nat, code]; omega⟩).le (by omega)
      have h2 := Replay.Ev.shift (E := E) (u := pair (pair v s) u) (c := .pair (.comp .fst .fst) (.pair .snd (.comp .fst (.comp .snd .fst)))) (m := 11) rfl
        (h' ⟨(y, d.length), pair u s.fst, g, g'.1, hd.le⟩)
      refine ((h1.two (h2.two (ev_at' (y := ()) (p := fun _ z => z = s.snd) (.comp .snd (.comp .snd .fst)) 5 rfl))).as ?_).le (by omega)
      rintro _ ⟨_, _, rfl, rfl, _, _, rfl, p, rfl⟩
      exact ⟨by simp [Val.fst], by simpa [List.zipIdx_append, Val.snd] using many.cons p g'.2⟩)
    fun _ g => g.2.le (by simpa using h.long)).comp (m' := 1) fun _ g => ⟨_, _, rfl, g, le_rfl⟩).le (by
      rw [show m' + k.size + 37 + k.size + 23 = m' + 2 * k.size + 60 by omega]; omega)

def lessV (x : Ctx G) (n : ℕ) (y : Bool) : List Line := (List.range (Packed.ahead x.t n)).map (leadAt x n) ++
  (claimsV x n).zipIdx.map fun z => (z.1.1, z.1.2 - if y then vOut x n z.2 else vA x (start x.t n + z.2))
def linesOf (x : Ctx G) (l : List SlotRelation) : List Line := l.map fun z => lineOf (hv x) (z.pairs, z.l)
theorem less_eq (y : Bool) : linesOf x (less x.t r n fun j => if y then out x.t n j else plainValue x.t (start x.t n + j)) = lessV x n y := by
  rw [linesOf, less, List.map_append, lead_eq, lessV, claimsV, List.zipIdx_map, List.map_map, List.map_map]
  cases y <;> rfl
theorem less_made : Made (2 ^ 18 + 40000) fun g => ∀ (G : Setup) E (x : Ctx G) (n : ℕ) (y : Bool) u₁ u₂ u₃ u₄, pk x u₁ → ready x u₂ → upto 11 n u₃ →
    _root_.Cost.sized 2 y u₄ → 4 ≤ n → Ev E (pair (pair (pair u₁ u₂) u₃) u₄) (lessV x n y) (many line (2 ^ 18 + 45056)) g (2 ^ 38) := by
  apply Exists.intro; refine ⟨fun G E x n y u₁ u₂ u₃ u₄ h₁ h₂ h₃ h₄ e => ?_, ?_⟩
  · have : Has pk x u₁ := ⟨h₁⟩
    have : Has (upto 11) n u₃ := ⟨h₃⟩
    have : Has (_root_.Cost.sized 2) y u₄ := ⟨h₄⟩
    have h1 := ev_turn (ev_places (f := fun z j => (z.1, z.2 - if y then vOut x n j else vA x (start x.t n + j))) (q := line)
      (claims_made.spec G E x n u₁ u₂ u₃ h₁ h₂ h₃ e).inRound (v := pair (pair (pair u₁ u₂) u₃) u₄) fun z => seekAs E _ _ _)
    have h2 := (use2 (seek E (pair (pair (pair u₁ u₂) u₃) u₄) x) (seek E _ n) fun _ _ p p' => lead_made.spec G E x n _ _ ⟨p⟩ ⟨p'⟩).revAppend h1
    rw [List.reverse_reverse] at h2
    exact (h2.as fun _ p => p.le (p.1.trans (by norm_num))).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem cover_lt (F : Facts x.t) (hn : n ∈ Icc 3 11) (hj : j < openedIn x.t n) : coverOf x.t r n j < 2 ^ 21 := by
  have := F.B_le; have := F.T_le; have := F.width_le; have := F.c_le; have := F.cands_le
  have h1 : Packed.rest x.t false = Packed.width x.t * mixing x.t := by simp [Packed.rest]
  have h2 := Nat.mul_le_mul (Nat.mul_le_mul_left 11 F.c_le) F.cands_le.1
  have h3 : Packed.width x.t * tied x.t ≤ _ := mul_per_le _ _
  have h4 : Packed.width x.t * mixing x.t ≤ 128 * 480 := by
    have := mul_per_le (11 * x.t.attempts) (Packed.width x.t); have := F.K32
    rw [mixing, Nat.mul_left_comm]; exact Nat.mul_le_mul F.c_le (by omega)
  have h5 := F.tiedOf6 r j
  have h6 : start x.t n + zeroed x.t n ≤ start x.t 12 := by
    rw [mem_Icc] at hn; rw [← start_succ _ hn.1]; exact start_mono (by omega)
  rw [start_12] at h6
  obtain ⟨-, g, e⟩ | ⟨⟨rfl, -⟩ | ⟨rfl, -, g⟩, e⟩ | ⟨-, g, e⟩ := cover_cases r hn hj <;> rw [e]
  · have := F.mixAt_lt g; omega
  · omega
  · rw [tiedOf11]; omega
  · rw [Nat.mul_add]; omega
def shownV (x : Ctx G) (l : ℕ → ℕ) (n : ℕ) (L : List Line) : Vals := ofP fun j =>
  if j < L.length then (L.map valueOf).getD j 0 - covers x.t x.i x.o (coverBy x.t l n j) else 0
theorem showing_eq (L : List SlotRelation) : covered x.t x.i r n L x.o = shownV x (candidateOf x.t r) n (linesOf x L) := by
  refine congrArg ofP (funext fun j => ?_)
  simp only [linesOf, List.length_map, List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map]
  split_ifs with e
  · rw [List.getElem?_eq_getElem e]; exact congrArg (· - _) (value_line ..).symm
  · rw [List.getElem?_eq_none (not_lt.1 e)]; rfl
theorem values_made : Made 1000 fun g => ∀ E N (z : Held (many line N)), N ≤ 2 ^ 20 →
    Ev E z.w (fun i => (z.a.map valueOf).getD i 0) (table fp) g (N * (2 ^ 20 + 2 ^ 19 + 2 ^ 16) + 100) := by
  apply Exists.intro; refine ⟨fun E N z e => ?_, ?_⟩
  · have h1 := fun y : Held line => Ev.le (n := 2 ^ 20 + 2 ^ 19 + 2 ^ 15) (seekAs E (pair z.w y.w) ((y.a.1.map fun p => p.1 * p.2).sum + y.a.2) fp) (by decide +kernel)
    have : N.size ≤ 21 := Nat.size_le.2 (by omega)
    refine (ev_load (ev_turn ((ev_id z.ok).revMap h1))).le ?_
    have := Nat.mul_le_mul_left N (show 5 + (2 ^ 20 + 2 ^ 19 + 2 ^ 15) + 1 + 3 + 1 + N.size + 23 + (5 + N.size + 23) + (4 * N.size + 60) ≤
      2 ^ 20 + 2 ^ 19 + 2 ^ 16 by omega)
    simp only [Nat.mul_add] at this ⊢; omega
  · exact Sized.out.trans (by decide +kernel)
theorem ev_values {L : List Line} (h : Ev E v L (many line N) c m) (e : N ≤ 2 ^ 20) : Ev E v (fun i => (L.map valueOf).getD i 0) (table fp)
    (.comp values_made.code c) (m + (N * (2 ^ 20 + 2 ^ 19 + 2 ^ 16) + 100) + 1) := h.comp fun u p => values_made.spec E N ⟨L, u, p⟩ e
theorem shown_made : Made 63000 fun g => ∀ (G : Setup) E N (x : Ctx G) l (n : ℕ) L u₁ u₂ u₃ u₄, Has pk x u₁ → Has lives l u₂ → Has (upto 11) n u₃ →
    many line N L u₄ → N ≤ 2 ^ 20 → (∀ j < L.length, coverBy x.t l n j < 2 ^ 21) →
    Ev E (pair (pair (pair u₁ u₂) u₃) u₄) (shownV x l n L) vals g (N * (2 ^ 20 + 2 ^ 19 + 2 ^ 17) + 7622 * 10 ^ 9) := by
  apply Exists.intro; refine ⟨fun G E N x l n L u₁ u₂ u₃ u₄ hx _ _ h e e' => ?_, ?_⟩
  · have h0 : Ev E (pair (pair (pair u₁ u₂) u₃) u₄) L.length (upto N) _ _ := have := ev_snd (E := E) (v := pair (pair u₁ u₂) u₃) h; Ev.want
    have h1 := fun (z : Held (_root_.Cost.both (table fp) (lower (2 ^ 21) fp) : _root_.Cost.Rep ((ℕ → Fp) × (ℕ → Fp)))) (i : Held (upto (2 ^ 20))) (q : i.a < L.length) =>
      have := ev_at (seek E (pair (pair (pair (pair (pair u₁ u₂) u₃) u₄) z.w) i.w) z.a.2)
        (use4 (seek E _ x) (seek E _ l) (seek E _ n) (seekAs E _ i.a (_root_.Cost.sized 40))
          fun _ _ _ _ p₁ p₂ p₃ p₄ => cover_made.spec G E x l n i.a _ _ _ _ ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩ ⟨p₄⟩) (e' _ q)
      Ev.le (n := 2 ^ 15) (seekAs E (pair (pair (pair (pair (pair u₁ u₂) u₃) u₄) z.w) i.w) (z.a.1 i.a - z.a.2 (coverBy x.t l n i.a), (0 : Fq)) twin) (by decide +kernel)
    have : N.size ≤ 21 := Nat.size_le.2 (by omega)
    refine ((ev_pair (ev_values (ev_snd h) e) (covers_made.spec G E x u₁ ⟨hx.out.1⟩).inRound.inRound.inRound).keep fun u p => ev_vals (x := shownV x l n L) h0.inRound (e.trans (by norm_num))
      (fun i q => (h1 ⟨_, u, p⟩ ⟨i.a, i.w, i.ok.1, i.ok.2.trans e⟩ q).as fun _ g => by rw [shownV, ofP, if_pos q]; exact g)
      fun i q => by rw [shownV, ofP, if_neg (not_lt.2 q)]; rfl).le ?_
    have := Nat.mul_le_mul_left N (show 2 ^ 20 + 2 ^ 19 + 2 ^ 16 + (N.size + 9 + N.size + 23) + (2 ^ 15 + 128) ≤ 2 ^ 20 + 2 ^ 19 + 2 ^ 17 by omega)
    simp only [Nat.mul_add] at this ⊢; omega
  · exact Sized.out.trans (by decide +kernel)

attribute [local irreducible] slot
def nxV (x : Ctx G) (l : ℕ → ℕ) (τ : ℕ) : ℕ → Fp :=
  below 2816 fun g => vNx x l (polysPerUnit x.t * (11 * τ + g / 256) + g % 256 % polysPerUnit x.t) (g % 256 / polysPerUnit x.t)
theorem hv_nxOf (τ : ℕ) : hv x (nonceCoeffs x.t r τ n) = nxV x (candidateOf x.t r) τ n := by
  simp only [nonceCoeffs, nxV, below]; split_ifs <;> rfl
def usAt (x : Ctx G) (y : ℕ → ℕ → Fp) (z : ℕ → Fp) (n : ℕ) : Line := ((List.range 11).map fun b =>
  (scaleOf x.t.row b • slot (y (n / 256)) b (n % 256), slot z b (255 - n % 256)), -vKept x (2816 + n))
def usV (x : Ctx G) (l : ℕ → ℕ) : List Line := (List.range (256 * x.t.attempts)).map (usAt x (nxV x l) (vKept x))
theorem hv_slot (y : ℕ → Affine) : hv x (slot y b k) = slot (fun i => hv x (y i)) b k := map_slot (hvL x) y b k
theorem hv_smul (e : Fp) (y : Affine) : hv x (e • y) = e • hv x y := (rfl)
theorem hv_neg (y : Affine) : hv x (-y) = -hv x y := (rfl)
theorem us_eq : (crossRelations x.t r).map (lineOf (hv x)) = usV x (candidateOf x.t r) := by
  rw [crossRelations, usV, List.map_map]
  refine List.map_congr_left fun j _ => ?_
  rw [Function.comp_apply, lineOf, usAt, List.map_map]
  refine congrArg₂ Prod.mk (List.map_congr_left fun b _ => ?_) ((hv_neg _).trans (congrArg Neg.neg hv_kept))
  refine congrArg₂ Prod.mk ((hv_smul _ _).trans (congrArg (scaleOf x.t.row b • ·) ?_)) ((hv_slot _).trans (congrArg (slot · b _) (funext fun _ => hv_kept)))
  exact (hv_slot _).trans (congrArg (slot · b _) (funext fun _ => hv_nxOf _))
theorem vNx_made : Made 6000 fun g => ∀ (G : Setup) E (x : Ctx G) l (p s : ℕ) u₁ u₂ u₃ u₄, Has pk x u₁ → Has lives l u₂ → Has (_root_.Cost.sized 24) p u₃ →
    Has (_root_.Cost.sized 24) s u₄ → Ev E (pair (pair (pair u₁ u₂) u₃) u₄) (vNx x l p s) fp g 9000 :=
  ⟨_, fun G E x l p s _ _ _ _ _ _ _ _ => (seekAs E _ _ fp).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
scoped instance (priority := 1100) {p} [h₁ : Ev E v x pk c₁ m₁] [h₂ : Ev E v l lives c₂ m₂] [h₃ : Ev E v p (_root_.Cost.sized a) c₃ m₃] [e₃ : Le a 24]
    [h₄ : Ev E v s (_root_.Cost.sized b) c₄ m₄] [e₄ : Le b 24] : Ev E v (vNx x l p s) fp
      (.comp vNx_made.code (.pair (.pair (.pair c₁ c₂) c₃) c₄)) (m₁ + m₂ + m₃ + m₄ + 9000 + 4) :=
  use4 h₁ h₂ h₃ h₄ fun _ _ _ _ p₁ p₂ p₃ p₄ => vNx_made.spec G E x l p s _ _ _ _ ⟨p₁⟩ ⟨p₂⟩ ⟨sized_le e₃.out p₃⟩ ⟨sized_le e₄.out p₄⟩
theorem nxV_made : Made 8000 fun g => ∀ (G : Setup) E (x : Ctx G) l u₁ u₂, Has pk x u₁ → Has lives l u₂ →
    Ev E (pair u₁ u₂) (nxV x l) (lower 33 (table fp)) g (2 ^ 31) := by
  apply Exists.intro; refine ⟨fun G E x l u₁ u₂ h _ => ?_, ?_⟩
  · have hc := h.out.ok.facts.c_le
    have h1 := fun (i : Held (upto 33)) (g : Held (upto 2816)) => use4 (seek E (pair (pair (pair u₁ u₂) i.w) g.w) x) (seek E _ l)
      ((Ev.wantCode (e := polysPerUnit x.t * (11 * i.a + g.a / 256) + g.a % 256 % polysPerUnit x.t)).tight (b := 24) (size_le_of_lt (d := 23) (by
        have := i.ok.2; have := g.ok.2; have := Nat.mod_le (g.a % 256) (polysPerUnit x.t)
        have := Nat.mul_le_mul hc (show 11 * i.a + g.a / 256 ≤ 374 by omega); omega)))
      (seekAs E _ (g.a % 256 / polysPerUnit x.t) (_root_.Cost.sized 24)) fun _ _ _ _ p₁ p₂ p₃ p₄ => vNx_made.spec G E x l _ _ _ _ _ _ ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩ ⟨p₄⟩
    exact (ev_lower (N := 33) (ev_upto (by decide)) fun i _ => ev_table (N := 2816) (ev_upto (by decide))
      (fun g e => (h1 i g).as fun _ p => by rwa [nxV, below, if_pos e]) fun g e => by
        rw [nxV, below, if_neg (not_lt.2 e)]; exact Blank.out).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem us_made : Made 116000 fun g => ∀ (G : Setup) E (x : Ctx G) l u₁ u₂, Has pk x u₁ → Has lives l u₂ →
    Ev E (pair u₁ u₂) (usV x l) (many line 8192) g (11 * 2 ^ 34) := by
  apply Exists.intro; refine ⟨fun G E x l u₁ u₂ h₁ h₂ => ?_, ?_⟩
  · have ht : x.t.attempts ≤ 32 := h₁.out.1.1.1.tries.2
    have h0 := ev_pair (nxV_made.spec G E x l u₁ u₂ h₁ h₂) (ev_lower (N := 3100) (f := vKept x) (ev_upto (by decide)) fun i _ => seek E _ _)
    have h1 := fun (z : Held (_root_.Cost.both (lower 33 (table fp)) (lower 3100 fp) : _root_.Cost.Rep ((ℕ → ℕ → Fp) × (ℕ → Fp)))) (i : Held (upto 8192)) =>
      have : Ev E (pair (pair (pair u₁ u₂) z.w) i.w) ((List.range 11).map fun b => (scaleOf x.t.row b • slot (z.a.1 (i.a / 256)) b (i.a % 256),
          slot z.a.2 b (255 - i.a % 256))) (many (_root_.Cost.both fp fp) 11) _ _ := Replay.ev_range 11 fun b _ =>
        have g0 := ev_at (E := E) (v := pair (pair (pair (pair u₁ u₂) z.w) i.w) b.w) (f := z.a.1) (n := 33) (r := table fp) (x := i.a / 256) Ev.want Ev.wantCode
          (by have := i.ok.2; omega)
        have g1 := Replay.ev_scale (ev_pair (seek E (pair (pair (pair (pair u₁ u₂) z.w) i.w) b.w) x.t.row) (seekTo E _ (11 - 1 - b.a) 11))
        have g2 := Replay.ev_slot (ev_pair g0.into' (ev_pair (seekTo E _ (11 - 1 - b.a) 11) (seekAs E _ (i.a % 256) (_root_.Cost.sized 16))))
        have g3 := Replay.ev_slot (ev_pair (seek E (pair (pair (pair (pair u₁ u₂) z.w) i.w) b.w) z.a.2)
          (ev_pair (seekTo E _ (11 - 1 - b.a) 11) (seekAs E _ (255 - i.a % 256) (_root_.Cost.sized 16))))
        ev_pair (call2 (f := (· * ·)) (mulP_made.spec E) g1 g2) g3
      (by unfold usAt; exact seekAs E _ _ line : Ev E (pair (pair (pair u₁ u₂) z.w) i.w) (usAt x z.a.1 z.a.2 i.a) line _ _)
    exact (h0.keep fun u p => ev_turn (ev_down ((seek E _ (256 * x.t.attempts)).upto (N := 8192) (by omega)) fun i _ => h1 ⟨_, u, p⟩ i)).le
      (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.Code.Engine
