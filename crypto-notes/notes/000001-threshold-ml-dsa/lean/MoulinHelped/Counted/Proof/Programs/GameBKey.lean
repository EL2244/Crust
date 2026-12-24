import MoulinHelped.Counted.Proof.Programs.AlgQuick
import MoulinHelped.Counted.Proof.Programs.AlgTag
import MoulinHelped.Counted.Proof.Programs.BoxGate
import MoulinHelped.Counted.Proof.Programs.GameBDef
import MoulinHelped.Counted.Proof.Programs.GameServCase
import MoulinHelped.Counted.Proof.Programs.SafeBase
import MoulinHelped.Counted.Proof.Programs.SeatAsk
open Common Cost Moulin Moulin.Proof MoulinMajority
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinHelped.Counted.Programs
open Classical Finset Function Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {β π f : ℕ} {E : Library} {v w : Val} {c c' c'' : Code} {a b m m' m'' n : ℕ}

def lifted (y : Vals) : Pair := both fun i => (y i).1.valMinAbs
def Fits' (r : Row) (A : Mat) (T : Vec 6 Fq) (y : Vals) (x : Pair) : Prop := InRange x ∧ Passes r x ∧ Common.image A x = T ∧ y = keyAndGram r x
def tested (r : Row) (A : Mat) (T : Vec 6 Fq) (y : Vals) : Option Pair := if Fits' r A T y (lifted y) then some (lifted y) else none
theorem small_of {n : ℕ} {x : Fin n → ℤ} {b : ℕ} (h : Common.size x ≤ b) (i : Fin n) : (x i).natAbs ≤ b :=
  (Finset.le_sup (f := fun i => (x i).natAbs) (mem_univ i)).trans h
theorem centre_small {z : ℤ} (h : z.natAbs ≤ 15) : (z : Fp).valMinAbs = z :=
  (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by simp only [Moulin.P]; omega, by simp only [Moulin.P]; omega⟩
theorem lifted_plain (r : Row) {x : Pair} (h : InRange x) : lifted (keyAndGram r x) = x := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · have := i.isLt
    simp only [lifted, both, keyAndGram, cut, flat, nth, if_pos (show i.val < 2944 by omega), if_pos (show i.val < 2816 by omega),
      if_pos (show i.val < 1280 by omega), dif_pos i.isLt, Prod.fst_intCast]
    exact centre_small ((small_of h.1 i).trans (by omega))
  · have := i.isLt
    simp only [lifted, both, keyAndGram, cut, flat, nth, if_pos (show 1280 + i.val < 2944 by omega),
      if_pos (show 1280 + i.val < 2816 by omega), if_neg (show ¬ 1280 + i.val < 1280 by omega), Nat.add_sub_cancel_left, dif_pos i.isLt,
      Prod.fst_intCast]
    exact centre_small ((small_of h.2 i).trans (by omega))
theorem tested_eq {r A T y x} : tested r A T y = some x ↔ Fits' r A T y x := by
  unfold tested
  refine ⟨fun h => ?_, fun h => ?_⟩
  · split_ifs at h with e; exact Option.some.inj h ▸ e
  · have : lifted y = x := by rw [h.2.2.2, lifted_plain r h.1]
    rw [this, if_pos h]

theorem lifted_made : Made (2 ^ 10) fun g => ∀ E (z : Held cellsT), Ev E z.w (lifted z.a) (pairOf' 48) g (2 ^ 22) :=
  ⟨_, fun E z => by
    have e₁ : Ev E z.w (fun i : Fin (5 * 256) => asIs (z.a i.val).1.valMinAbs) (table (sized _)) _ _ := evTable
    have e₂ : Ev E z.w (fun i : Fin (6 * 256) => asIs (z.a (1280 + i.val)).1.valMinAbs) (table (sized _)) _ _ := evTable
    have e := ev_pair e₁ e₂
    exact e.mono (fun _ p => p) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem inRange_made : Made (2 ^ 10) fun g => ∀ E (z : Held (pairOf' 48)), Ev E z.w (InRange z.a) (sized 2) g (2 ^ 22) :=
  ⟨_, fun E z => Ev.le (by unfold InRange; infer_instance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem passes_made : Made (2 ^ 13) fun g => ∀ E (z : Held (_root_.Cost.both row Box.secret)), Ev E z.w (Passes z.a.1 z.a.2) (sized 2) g (2 ^ 34) :=
  ⟨_, fun E z => by
    have h := Ev.once (E := E) (v := z.w) (x := (z.a.1, Proof.gram z.a.1 z.a.2)) (f := fun z => (z.1, fun k => z.2 k / z.1.sc1 ^ 2))
      (r := _root_.Cost.both row (table (sized 170))) (r' := _root_.Cost.both row (table (sized _))) inferInstance fun _ => inferInstance
    have h' := h.once (f := fun z => z.2 0 ≤ z.1.cap0 ∧ Proof.sides (z.2 · ^ 2) ≤ z.1.cap1) (r' := sized 2) fun _ => inferInstance
    exact h'.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem plain_made : Made (2 ^ 13) fun g => ∀ E (z : Held (_root_.Cost.both row Box.secret)), Ev E z.w (keyAndGram z.a.1 z.a.2) (short 2944) g (2 ^ 34) :=
  ⟨_, fun E z => by
    have g (y : Held (_root_.Cost.both Box.secret (table (sized 170)) : _root_.Cost.Rep (Pair × (Fin 256 → ℤ)))) (i : Held (upto (max 2944 1280))) :
        Ev E (pair y.w i.w) (if i.a < 2816 then (if i.a < 1280 then (if e : i.a < 5 * 256 then y.a.1.1 ⟨i.a, e⟩ else 0)
          else (if e : i.a - 1280 < 6 * 256 then y.a.1.2 ⟨i.a - 1280, e⟩ else 0))
          else (if e : i.a - 2816 < 256 then y.a.2 ⟨i.a - 2816, e⟩ else 0)) (sized _) _ _ := inferInstance
    have h := Ev.once (E := E) (v := z.w) (x := (z.a.2, Proof.gram z.a.1 z.a.2)) (f := fun z => cut (2944, 1280) fun i =>
      ((if i < 2816 then (if i < 1280 then nth z.1.1 i else nth z.1.2 (i - 1280)) else nth z.2 (i - 2816) : ℤ) : Twin))
      (r := _root_.Cost.both Box.secret (table (sized 170))) (r' := short (max 2944 1280)) inferInstance fun y =>
        ev_cutBy (a := 2944) (b := 1280) (ev_pair evFixedUpto evFixedUpto) (by decide) fun i => (g y i).once (f := Int.cast) (intT_made.spec E _)
    exact h.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem keyCode_made : Made (2 ^ 10) fun g => ∀ E (z : Held (pairOf' 48)), Ev E z.w z.a (sized (2 ^ 18)) g (2 ^ 22) :=
  ⟨_, fun E z => by
    have e := codePair (h := (ev z.a.1 (E := E) (v := z.w)).written) (h' := (ev z.a.2).written)
    exact e.mono (fun _ => sized_le (by decide +kernel)) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem secret_of {x : Pair} (h : pairOf' 48 x w) (e : InRange x) : Box.secret x w := by
  have g {z : ℤ} (e : z.natAbs ≤ 15) : (code z).size ≤ 24 := by
    have := size_int z; have := Nat.size_le_size e; have : Nat.size 15 = 4 := rfl; omega
  exact ⟨fun i => ⟨(h.1 i).1, (h.1 i).1 ▸ g ((small_of e.1 i).trans (by omega))⟩, fun i => ⟨(h.2 i).1, (h.2 i).1 ▸ g ((small_of e.2 i).trans (by omega))⟩⟩
theorem sameQ_made : Made (2 ^ 8) fun g => ∀ E (z : Held (_root_.Cost.both (vec 6) (vec 6))), Ev E z.w (z.a.1 = z.a.2) (sized 2) g (2 ^ 20) :=
  ⟨_, fun E z => by
    have e : Ev E z.w (∀ i, z.a.1 i = z.a.2 i) (sized 2) _ _ := evAll
    exact (e.test funext_iff.symm).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem tested_made : Made (2 ^ 15) fun g => ∀ E (z : Held (_root_.Cost.both (_root_.Cost.both row (_root_.Cost.both mat (vec 6))) vals)),
    Ev E z.w (tested z.a.1.1 z.a.1.2.1 z.a.1.2.2 z.a.2) (maybe (sized (2 ^ 18))) g (2 ^ 36) :=
  ⟨_, fun E z => by
    have f₀ : Ev E z.w z.a.2 vals _ _ := inferInstance
    have f₁ := call1 (f := lifted) (lifted_made.spec E) f₀
    have f₂ := f₁.keep fun u p => (show Ev E (pair z.w u) (tested z.a.1.1 z.a.1.2.1 z.a.1.2.2 z.a.2) (maybe (sized (2 ^ 18))) _ _ from by
      have g₀ : Ev E (pair z.w u) z.a.1 _ _ _ := inferInstance
      have g₀' : Ev E (pair z.w u) z.a.1.2 _ _ _ := inferInstance
      have g₁ := call1 (f := InRange) (inRange_made.spec E) (ev_snd (E := E) (v := z.w) p)
      have g₂ := g₁.andThen fun e =>
        have g₃ := ev_pair (ev z.a.1.1) (ev_snd (E := E) (v := z.w) (secret_of p e))
        have g₄ := use2 (ev z.a.1.2.1) (ev_snd (E := E) (v := z.w) (secret_of p e)) (image_made.spec 24 24 E _ _)
        have g₅ : Ev E (pair z.w u) (keyAndGram z.a.1.1 (lifted z.a.2)) (short 2944) _ _ := g₃.comp fun w q => plain_made.spec E ⟨(_, _), w, q⟩
        have g₆ : Ev E (pair z.w u) (Common.image z.a.1.2.1 (lifted z.a.2) = z.a.1.2.2) (sized 2) _ _ :=
          (ev_pair g₄ (ev z.a.1.2.2)).once (f := fun y => y.1 = y.2) (sameQ_made.spec E)
        have g₇ : Ev E (pair z.w u) (z.a.2 = keyAndGram z.a.1.1 (lifted z.a.2)) (sized 2) _ _ :=
          ev_eq (N := long) ((ev_pair f₀.inRound g₅).as fun _ q => ⟨q.1.1.1, q.2.1.1⟩) long_le fun i l => by
            rw [z.ok.2.2 i l, g₅.fact fun _ q => q.2 i (le_trans (by decide) l)]
        (g₃.once (f := fun y => Passes y.1 y.2) (passes_made.spec E)).andThen fun _ => g₆.andThen fun _ => g₇
      exact g₂.branch (p := Fits' z.a.1.1 z.a.1.2.1 z.a.1.2.2 z.a.2 (lifted z.a.2)) (fun _ => test_zero) (fun e => ((ev_snd p).once (f := id) (keyCode_made.spec E)).some.as fun _ q => by
        rw [tested, if_pos e]; exact q) fun e => evNone.as fun _ q => by rw [tested, if_neg e]; exact q)
    exact f₂.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩

def testedTags (r : Row) (A : Mat) (T : Vec 6 Fq) (y : Vals) : Option Pair := if TagsHold y then tested r A T (cut (2944, 1280) y) else none
theorem testedTags_eq {r A T y x} : testedTags r A T y = some x ↔ TagsHold y ∧ Fits' r A T (cut (2944, 1280) y) x := by
  unfold testedTags; split_ifs with e <;> simp [e, tested_eq]
theorem tagsHold_made : Made (2 ^ 13) fun g => ∀ E (z : Held vals), Ev E z.w (TagsHold z.a) (sized 2) g (2 ^ 31) :=
  ⟨_, fun E z => by
    have A := call1 (f := fun x => byCoef (369, 81) fun b => shareBlock x b * tagKey x - tagAt x b) (claimsOn_made.spec E) (ev_id (E := E) z.ok)
    unfold TagsHold; generalize byCoef _ _ = y at A ⊢
    exact (ev (y = 0)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem testedTags_made : Made (2 ^ 15 + 2 ^ 14) fun g => ∀ E (z : Held (_root_.Cost.both (_root_.Cost.both row (_root_.Cost.both mat (vec 6))) vals)),
    Ev E z.w (testedTags z.a.1.1 z.a.1.2.1 z.a.1.2.2 z.a.2) (maybe (sized (2 ^ 18))) g (2 ^ 36 + 2 ^ 32) :=
  ⟨_, fun E z => by
    have f₀ : Ev E z.w z.a.2 vals _ _ := inferInstance
    have f₁ : Ev E z.w (cut (2944, 1280) z.a.2) vals _ _ := Ev.want
    exact (Safe.evIte (call1 (f := TagsHold) (tagsHold_made.spec E) f₀) (fun _ => (ev_pair (ev z.a.1) f₁).comp fun w q =>
      tested_made.spec E ⟨(z.a.1, _), w, q⟩) fun _ => evNone).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩

def sharesOf (s : State G) (key : KeyInfo) (j : Party G) : Vals := (shareAt s.stored (j, key)).getD 0
def keyFound (s : State G) (A : Mat) (key : KeyInfo) : Option Pair :=
  if ∀ j ∈ G.members key.committee \ G.corrupt, ¬ shareAt s.stored (j, key) = none then
    (fit G.point (G.members key.committee \ G.corrupt) (G.f key.committee) (sharesOf s key)).bind fun c => testedTags (G.params key.committee).row A key.t (c 0)
  else none
theorem honest_many [i : Fair G] {ρ : ℕ} (e : (G.members ρ).Nonempty) : G.f ρ + 1 ≤ #(G.members ρ \ G.corrupt) := by
  have h := i.ok.2 ρ
  have := card_sdiff_add_card_inter (G.members ρ) G.corrupt
  rcases h.2.2 with u | u
  · exact absurd u e.ne_empty
  · have := h.2.1; have := u.2.1; unfold Setup.minBatch at *; omega
theorem keyFound_eq [i : Fair G] {s : State G} {A key x} (e : (G.members key.committee).Nonempty) : keyFound s A key = some x ↔ Newest s A key x := by
  unfold keyFound
  refine ⟨fun h => ?_, fun ⟨a, b, c, d, e₀, t, g⟩ => ?_⟩
  · split_ifs at h with u
    obtain ⟨d, e₀, g⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨t, a, b, c, g⟩ := testedTags_eq.1 g
    refine ⟨a, b, c, d, g, t, fun j m => ?_⟩
    rw [← fit_spec e₀ j m, sharesOf]
    cases e₁ : shareAt s.stored (j, key); exacts [absurd e₁ (u j m), rfl]
  · have g' : ∀ j ∈ G.members key.committee \ G.corrupt, sharesOf s key j = curve (G.f key.committee) d (G.point j) := fun j m => by rw [sharesOf, g j m]; rfl
    obtain ⟨d', e₁⟩ := fit_of_curve g'
    rw [if_pos fun j m => by rw [g j m]; simp, e₁, Option.bind_some, testedTags_eq,
      fit_unique ((i.ok.2 _).1.injOn.mono (coe_subset.2 sdiff_subset)) (fun a _ => point_le a) (honest_many e) e₁ g' 0 (Nat.zero_le _)]
    exact ⟨t, a, b, c, e₀⟩
theorem keyFound_made (k : Kit G) : Made (2 ^ 17) fun g => ∀ E β π [Lends E G k β π] (s : State G) A (key : KeyInfo) wr wk wA,
    recorded s.stored wr → record key wk → (G.members key.committee).Nonempty → mat A wA →
    Ev E (tuple [wr, wk, wA]) (keyFound s A key) (maybe (sized (2 ^ 18))) g (201 * 2 ^ 38 + 2 ^ 37 + 515 * π) :=
  ⟨_, fun E β π L s A key wr wk wA hr hk e hA => by
    have : Manned G key.committee := ⟨e⟩
    have f₁ := ev_recHome (at1 (E := E) (ws := wr) (wx := wA) hk)
    have f₂ : Ev E _ (G.members key.committee \ G.corrupt) seatSet _ _ := (evOn (h := f₁)).comp (honest_made.spec G k E β π _)
    have f₃ := f₂.keep fun u p => (show Ev E (pair (tuple [wr, wk, wA]) u) (keyFound s A key) (maybe (sized (2 ^ 18))) _ _ from by
      have : Has seatSet (G.members key.committee \ G.corrupt) u := ⟨p⟩
      have g₀ := f₁.inRound (s := u)
      have gS : Ev E (pair (tuple [wr, wk, wA]) u) (G.members key.committee \ G.corrupt) seatSet .snd 1 := ev_snd p
      have g₁ (z : Held seat) : Ev E (pair (pair (tuple [wr, wk, wA]) u) z.w) (shareAt s.stored (z.a, key)) (maybe vals) _ _ :=
        table.get (f := shareAt s.stored) ((at0 hr).place 2 fun _ u => u.2.2).inRound.inRound
          (codePair (h := ev_snd z.ok) (h' := (at1 hk.1).inRound.inRound))
      have g₂ (z : Held seat) : Ev E (pair (pair (tuple [wr, wk, wA]) u) z.w) (sharesOf s key z.a) vals _ _ :=
        Ev.caseOption (·.getD 0) (g₁ z) ev_vals0 fun y => ev_snd y.ok
      have g₃ (z : Held seat) : Ev E (pair (pair (tuple [wr, wk, wA]) u) z.w) ((z.a, G.point z.a), sharesOf s key z.a) (_root_.Cost.both node vals) _ _ :=
        ev_pair (ev_pair (ev_snd (sized_le (by omega) z.ok)) ((evPoint (h := ev_snd z.ok)).as fun _ q => ⟨q.1, q.1 ▸ size_le_of_lt (d := 31) (q.2.trans_lt (by decide))⟩)) (g₂ z)
      have g₄ : Ev E (pair (tuple [wr, wk, wA]) u) (∀ j ∈ (G.members key.committee \ G.corrupt).sort (· ≤ ·), ¬ shareAt s.stored (j, key) = none)
        (sized 2) _ _ := inferInstance
      have g₅ : Ev E (pair (tuple [wr, wk, wA]) u) (((G.members key.committee \ G.corrupt).sort (· ≤ ·)).map fun a => ((a, G.point a), sharesOf s key a))
        (many (_root_.Cost.both node vals) 256) _ _ := inferInstance
      have g₆ := ev_fitZero sdiff_subset (honest_many e) (ev_pair g₅ (ev (G.f key.committee) (r := upto 63)))
      have g₇ := ev_pair (ev (G.params key.committee).row (E := E) (v := pair (tuple [wr, wk, wA]) u) (r := row))
        (ev_pair (at2 hA).inRound ((at1 hk).comp (recT_made.spec E key)).inRound)
      have g₈ := Ev.caseOption (fun o : Option (ℕ → Vals) => o.bind fun c => testedTags (G.params key.committee).row A key.t (c 0)) g₆ evNone fun z =>
        (ev_pair g₇.inRound (ev_at (ev_snd z.ok) (ev_num 0 1) (Nat.succ_pos _))).comp fun w q => testedTags_made.spec E ⟨(_, z.a 0), w, q⟩
      exact g₄.branch (fun _ => test_zero) (fun c => g₈.as fun _ q => by rw [keyFound, if_pos (by simpa using c)]; exact q)
        fun c => evNone.as fun _ q => by rw [keyFound, if_neg (by simpa using c)]; exact q)
    exact f₃.le (Lin.le π (by decide +kernel)), Sized.out.trans (by decide +kernel)⟩
end MoulinHelped.Counted.Programs
