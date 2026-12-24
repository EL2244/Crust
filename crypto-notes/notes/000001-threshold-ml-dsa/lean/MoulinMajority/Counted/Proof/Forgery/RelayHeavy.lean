import MoulinMajority.Counted.Proof.Forgery.RelayCall
import MoulinMajority.Counted.Proof.Forgery.RelayDraw
import MoulinMajority.Counted.Proof.Programs.BackThin
import MoulinMajority.Counted.Proof.Programs.FillDraw
import MoulinMajority.Counted.Proof.Programs.RelayPlain
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option linter.unusedVariables false
set_option maxRecDepth 100000
namespace MoulinMajority.Counted.Programs.Relay.Whole
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open MoulinMajority.Counted.Programs.Safe MoulinMajority.Safe
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {E : Library} {δ : ℝ≥0∞} {v w : Val} {c c' c'' : Code} {a : Past} {b j n m m' m'' B : ℕ} {t : Shelf G} (k : Kit G)

theorem ev_more {i : ℕ} (h : Ev E v t (shelf a j n) c m) : Ev E v t (shelf a j (n + i)) c m :=
  h.as fun _ g => g.mono le_rfl le_rfl (by omega) g.2.2.2.1
theorem ex_drawn {J : Port _ Even} {h : Bool} {u : Sp Stream} {i : ℕ} (g : _root_.Cost.Ex E δ J v u stream c m) (T : Ev E v t (shelf a j n) c' m')
    (H : Ev E v h (sized b) c'' m'') : _root_.Cost.Ex E δ J v (t.drawn h u) (_root_.Cost.both drawn (shelf a j (n + i)))
      (.comp (.pair (.comp drawn_made.code (.pair .snd (.comp c'' .fst))) (.comp c' .fst)) (.pair .id c)) (m + m' + m'' + 9430000112) :=
  exLe (exMap g fun z => ev_both (ev_drawn (ev_snd z.ok) H.inRound) (ev_more T.inRound)) (by omega)
theorem late_made : Made 7000 fun g => ∀ (E : Library) [Dice E] δ f a j n (t : Shelf G) i y (b : Bool) w u₁ u₂ u₃, shelf a j n t w → sized 301 i u₁ →
    sized (2 ^ 12) y u₂ → sized 2 b u₃ → _root_.Cost.Ex E δ (near true (2 ^ 15) f) (pair (pair (pair w u₁) u₂) u₃) (t.answer k (.onlinePad i y b))
      (_root_.Cost.both (secReply (G := G) (.onlinePad i y b)) (shelf a j (n + 8))) g (2 ^ 35 + f) := by
  apply Exists.intro; refine ⟨fun E _ δ f a j n t i y b w u₁ u₂ u₃ h h₁ h₂ h₃ => ?_, ?_⟩
  · have : Has _ t w := ⟨h⟩; have : Has _ i u₁ := ⟨h₁⟩; have : Has _ y u₂ := ⟨h₂⟩; have : Has _ b u₃ := ⟨h₃⟩
    simp only [Shelf.answer]
    apply exLe
    · apply exKeep (ev_tail (y := y) (x := modulus b) 8 inferInstance inferInstance)
      generalize encode _ = y
      intro p hp
      have : Has _ y p := ⟨hp⟩
      apply exSum (r' := _root_.Cost.both drawn (shelf a j (n + 8)))  (ev_entry inferInstance inferInstance)
      · intro z
        apply exKeep (Ev.wantCode (e := ((1, z.a, label "pad", y) : Place)))
        generalize ((1, z.a, label "pad", y) : Place) = x
        intro s hs
        have : Has _ x s := ⟨hs⟩
        apply exOpt (r := drawn) inferInstance
        · apply exMap (ex_flat inferInstance)
          intro d
          have D : Ev E (pair (pair (pair (pair (pair (pair (pair w u₁) u₂) u₃) p) z.w) s) d.w) d.a drawn _ _ := ev_snd d.ok.1
          exact ev_both D (ev_more (ev_tell inferInstance inferInstance D))
        · exact fun d => exPure (ev_both (ev_snd d.ok) (ev_more inferInstance))
      · exact fun z => ex_drawn (ex_pub inferInstance (by norm_num [wd_eq, size_lit])) inferInstance inferInstance
    · simp only [Nat.reduceMod, Byte.wds, show wd q = 24 by decide +kernel, show wd Moulin.P = 45 by decide +kernel]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem drawsAt_made : Made 26000 fun g => ∀ (E : Library) [Dice E] [Flips E] δ f a j n (t : Shelf G) i x w u₁ u₂, shelf a j n t w → sized 301 i u₁ →
    sized 52 x u₂ → _root_.Cost.Ex E δ (near true (2 ^ 15) f) (pair (pair w u₁) u₂) (t.answer k (.draws i x))
      (_root_.Cost.both (secReply (G := G) (.draws i x)) (shelf a j (n + 8))) g (39170000000 + f) := by
  apply Exists.intro; refine ⟨fun E _ _ δ f a j n t i x w u₁ u₂ h h₁ h₂ => ?_, ?_⟩
  · have : Has _ t w := ⟨h⟩; have : Has _ i u₁ := ⟨h₁⟩; have : Has _ x u₂ := ⟨h₂⟩
    simp only [Shelf.answer]
    apply exLe
    · apply exOpt (r' := _root_.Cost.both drawn (shelf a j (n + 8))) inferInstance
      · exact exPure (ev_both (c := .num 0) (m := 1) ⟨_, _, rfl, ⟨fun _ => (get_zero _).symm ▸ ⟨rfl, by decide⟩, by decide⟩, le_rfl⟩
          (ev_more inferInstance))
      intro y
      apply exSum  (ev_entry inferInstance inferInstance)
      · intro z
        apply exKeep (ev_spot (d := z.a) (y := y.a) inferInstance inferInstance)
        generalize ((z.a, label y.a.1, encode y.a.2) : Key) = p
        intro s hs
        have : Has _ p s := ⟨hs.1⟩
        have P {v c m} [h : Ev E v p (sized (2 ^ 10)) c m] := ev_two h
        apply exOpt (r := drawn) inferInstance
        · apply exIte inferInstance
          · intro _
            apply exBind (ex_flat inferInstance)
            intro d
            apply exMap (Ex.from ((((inferInstance : Ev E _ t _ _ _).two (inferInstance : Ev E _ z.a _ _ _)).two
              (inferInstance : Ev E _ x _ _ _)).two (ev_snd d.ok)) fun _ ⟨_, _, e₃, ⟨_, _, e₂, ⟨_, _, e₁, g₀, g₁⟩, g₂⟩, g₃⟩ =>
              e₃ ▸ e₂ ▸ e₁ ▸ fixDraws_made.spec G E δ f a j n t z.a x d.a _ _ _ _ g₀ g₁ g₂ g₃)
            exact fun s => ev_both (Ev.soFar d.ok.1) (ev_more (i := 7) (ev_snd s.ok))
          · exact fun _ => ex_drawn (ex_own inferInstance inferInstance (by decide)) inferInstance Ev.wantCode
        · exact fun d => exPure (ev_both (ev_snd d.ok) (ev_more inferInstance))
      · exact fun z => ex_drawn (ex_gAt inferInstance (ev_open (ev_snd z.ok)) inferInstance inferInstance (by decide +kernel)
          (by decide +kernel)) inferInstance Ev.wantCode
    · generalize q0 : (38090000000 : ℕ) = y0; generalize q1 : (9430000112 : ℕ) = y1; generalize q2 : (39170000000 : ℕ) = y2; generalize q3 : (2 ^ 30 : ℕ) = y3; generalize q4 : (2 ^ 19 : ℕ) = y4; generalize q5 : (2 ^ 18 : ℕ) = y5
      revert y0 y1 y2 y3 y4 y5
      as_aux_lemma => (intros; norm_num [wd_eq, size_lit]; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem dithAt_made : Made 160000 fun g => ∀ (E : Library) [Flips E] δ f a j n (t : Shelf G) i y r w u₁ u₂ u₃, shelf a j n t w → sized 301 i u₁ →
    sized (2 ^ 12) y u₂ → thin r u₃ → _root_.Cost.Ex E δ (near true (2 ^ 15) f) (pair (pair (pair w u₁) u₂) u₃) (t.answer k (.dither i y r))
      (_root_.Cost.both (secReply (G := G) (.dither i y r)) (shelf a j (n + 8))) g (2 ^ 38 + 8 * f) := by
  apply Exists.intro; refine ⟨fun E _ δ f a j n t i y r w u₁ u₂ u₃ h h₁ h₂ h₃ => ?_, ?_⟩
  · have : Has _ t w := ⟨h⟩; have : Has _ i u₁ := ⟨h₁⟩; have : Has _ y u₂ := ⟨h₂⟩; have : Has _ r u₃ := ⟨h₃⟩
    have (v : Val) {c m} [h : Ev E v y (sized (2 ^ 12)) c m] : Ev E v (encode y) (sized 24576) _ _ := ev_encode h
    simp only [Shelf.answer, dither_key]
    apply exLe
    · apply exKeep (ev_entry (f := t.names) (i := i) inferInstance inferInstance)
      generalize (t.names i).getD (.inr []) = e
      intro s hs
      have : Has _ e s := ⟨hs⟩
      apply exIte inferInstance
      · intro _
        apply exMap ((streams_made 8 le_rfl).spec E δ _ _ _ _)
        exact fun z => ev_both inferInstance (ev_holdAll inferInstance evCode Ev.want (ev_snd z.ok))
      · intro _
        apply exMap (r := table stream) (Ex.each (s := fun _ => stream) (h := fun z =>
          ex_gAt inferInstance inferInstance inferInstance (ev_tail 2 inferInstance evCode) (by decide) (by decide +kernel)))
        exact fun z => ev_both inferInstance (ev_more inferInstance)
    · norm_num [wd_eq, size_lit]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem wide_made : Made 67000 fun g => ∀ (E : Library) [Flips E] δ (J : Port _ Even) a j n (t : Shelf G) w, shelf a j n t w →
    _root_.Cost.Ex E δ J w (t.answer k .wideMask) (_root_.Cost.both (secReply (G := G) .wideMask) (shelf a j n)) g (2 ^ 35) := by
  apply Exists.intro; refine ⟨fun E _ δ J a j n t w h => ?_, ?_⟩
  · have : Has _ t w := ⟨h⟩
    simp only [Shelf.answer]
    apply exLe
    · apply exMap ((streams_made 4 (Nat.le_of_ble_eq_true rfl)).spec E δ _ _ _ _)
      exact fun z => ev_both (r := vals) inferInstance inferInstance
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem refusedAt_made : Made 20000 fun g => ∀ (E : Library) δ f a j n (t : Shelf G) i x w u₁ u₂, shelf a j n t w → sized 301 i u₁ →
    sized (2 ^ 12) x u₂ → _root_.Cost.Ex E δ (near true (2 ^ 15) f) (pair (pair w u₁) u₂) (t.answer k (.refused i x))
      (_root_.Cost.both (secReply (G := G) (.refused i x)) (shelf a j n)) g (2 ^ 35 + f) := by
  apply Exists.intro; refine ⟨fun E δ f a j n t i x w u₁ u₂ h h₁ h₂ => ?_, ?_⟩
  · have : Has _ t w := ⟨h⟩; have : Has _ i u₁ := ⟨h₁⟩
    apply exLe
    · apply Ex.caseSum (r := sized (2 ^ 12)) (s := sized (2 ^ 12)) (r' := _root_.Cost.both (sized (2 ^ 26)) (shelf a j n))
        (fun x => (t.answer k (.refused i x) : Sp (Bytes × Shelf G))) ((ev_snd h₂).as (Sub.out _))
      · intro z
        have : Has (sized 52) z.a z.w := ⟨z.ok.1, z.ok.1 ▸ Small.out z.a⟩
        simp only [Shelf.answer]
        apply exOpt inferInstance
        · exact exPure (ev_both (c := .num 1) (m := 2) ⟨_, _, rfl, sized_pack.2 ⟨rfl, by decide⟩, le_rfl⟩ inferInstance)
        intro y
        apply exMap (r := stream)
        · apply exAs (((t.names i).getD (.inr [])).elim (fun c => Shelf.cell (2, c, label y.a.1, encode y.a.2))
            fun b => t.gAt (.inr b) (label y.a.1) y.a.2) (by cases (t.names i).getD (.inr []) <;> rfl)
          apply exSum (ev_entry inferInstance inferInstance)
          · exact fun c => ex_cell (ev_two (Relay.ev_spot inferInstance inferInstance)) (by decide)
          · exact fun b => ex_gAt inferInstance (ev_open (ev_snd b.ok)) inferInstance inferInstance (by decide +kernel) (by decide +kernel)
        · exact fun s => ev_both (ev_refused (ev_snd s.ok) Ev.wantCode) inferInstance
      · rintro ⟨⟨y, b⟩, p, q⟩
        obtain ⟨rfl, q⟩ := q
        have Y : Ev E (pair (pair (pair w u₁) u₂) (code (y, b))) y (sized (2 ^ 12)) (.comp .fst .snd) 3 := ⟨_, _, rfl, ⟨rfl, (le_pair q).1⟩, le_rfl⟩
        have B : Ev E (pair (pair (pair w u₁) u₂) (code (y, b))) b (sized 2) (.comp .snd .snd) 3 := ⟨_, _, rfl, ⟨rfl, Small.out b⟩, le_rfl⟩
        simp only [Shelf.answer]
        apply exMap (r := stream) (ex_prf (ev_entry inferInstance inferInstance) (ev_tail 8 Y inferInstance) (by decide))
        exact fun s => ev_both (ev_refused (ev_snd s.ok) B.inRound) inferInstance
    · generalize q0 : (20300000100 : ℕ) = y0; generalize q1 : (2 ^ 35 : ℕ) = y1; generalize q2 : (2 ^ 33 : ℕ) = y2; generalize q3 : (2 ^ 19 : ℕ) = y3; generalize q4 : (2 ^ 18 : ℕ) = y4
      norm_num [wd_eq, size_lit]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem named_below {i : ℕ} {u : Val} (h : shelf a j n t w) (g : secret ((t.names i).getD (.inr [])) u) :
    either (fun d u => hid d u ∧ d < j) (sized 520) ((t.names i).getD (.inr [])) u := by
  have := fun d => h.name (i := i) (d := d)
  generalize (t.names i).getD (.inr []) = e at *
  cases e; exacts [⟨g.1, g.2, this _ rfl⟩, g]
theorem showAt_made : Made 36000 fun g => ∀ (E : Library) [Dice E] [Flips E] δ f a j n (t : Shelf G) i l w u₁ u₂, shelf a j n t w →
    sized 301 i u₁ → many fix 152 l u₂ → l.countP dithered ≤ 1 → _root_.Cost.Ex E δ (near true (2 ^ 15) f) (pair (pair w u₁) u₂) (t.answer k (.disclose i l))
      (_root_.Cost.both (secReply (G := G) (.disclose i l)) (shelf a.next j (n + 160))) g (5915000000000 + 152 * f) := by
  apply Exists.intro; refine ⟨fun E _ _ δ f a j n t i l w u₁ u₂ h h₁ h₂ h₃ => ?_, ?_⟩
  · have : Has _ t w := ⟨h⟩; have : Has _ i u₁ := ⟨h₁⟩; have : Has _ l u₂ := ⟨h₂⟩
    simp only [Shelf.answer]
    apply exLe
    · apply exSum (r' := _root_.Cost.both (sized 520) (shelf a.next j (n + 160))) (r := fun d u => hid d u ∧ d < j) (s := sized 520)
        ((ev_entry inferInstance inferInstance).as fun _ => named_below h)
      · intro z
        have : Has hid z.a z.w := ⟨z.ok.1⟩
        apply exBind (r := sized 514)
        · exact Ex.caseOption (fun o : Option Bytes => o.elim (fresh 64) pure) inferInstance inferInstance fun x => exPure (ev_snd x.ok)
        intro x
        apply exMap (r := shelf a.next j (n + 160))
        · have := h₂.1
          apply ex_fold (m'' := 38090000120 + f) (e := 125200000000) dithered
            (fun o => shelf a.next j (n + 160 - (o.length + 7 * o.countP dithered))) inferInstance
          · exact ((((inferInstance : Ev E _ t _ _ _).two (inferInstance : Ev E _ z.a _ _ _)).two (ev_snd x.ok)).comp
              fun _ ⟨_, _, e₂, ⟨_, _, e₁, g₀, g₁⟩, g₂⟩ => e₂ ▸ e₁ ▸ show_made.spec G E a j n t z.a x.a _ _ _ g₀ g₁ g₂ z.ok.2).as
              fun _ g => g.mono le_rfl le_rfl (by omega) g.2.2.2.1
          · intro y o lt s
            have := lt.length_le; have := lt.sublist.countP_le (p := dithered)
            exact (Ex.from (n' := 38090000100 + f + if dithered y.a then 125200000000 else 0) (r' := shelf a.next j
              (n + 160 - ((y.a :: o).length + 7 * (y.a :: o).countP dithered) + if dithered y.a then 8 else 1)) (((Ev.soFar s.ok).two (inferInstance : Ev E _ z.a _ _ _)).two (ev_snd y.ok))
              fun _ ⟨_, _, e₂, ⟨_, _, e₁, g₀, g₁⟩, g₂⟩ => e₂ ▸ e₁ ▸ fix_made.spec G E δ f _ j _ s.a z.a y.a _ _ _ g₀ g₁ g₂).mono
              (fun _ _ g => g.mono le_rfl le_rfl (by
                simp only [List.length_cons, List.countP_cons] at *; split_ifs at * <;> omega) g.2.2.2.1) (by omega)
        · exact fun s => ev_both evCode (ev_snd s.ok)
      · exact fun z => exPure (ev_both (ev_snd z.ok) (evAs t fun _ g => g.mono a.le_next le_rfl (by omega) g.2.2.2.1))
    · generalize l.countP dithered = s at *
      generalize q0 : (38090000120 : ℕ) = y0; generalize q1 : (125200000000 : ℕ) = y1; generalize q2 : (5915000000000 : ℕ) = y2
      have := Nat.mul_le_mul_right y1 h₃
      norm_num [wd_eq, size_lit]; omega
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Counted.Programs.Relay.Whole
