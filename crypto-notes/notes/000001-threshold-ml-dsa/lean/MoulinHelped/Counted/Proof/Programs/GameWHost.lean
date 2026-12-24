import MoulinHelped.Counted.Proof.Programs.GameLate
import MoulinHelped.Counted.Proof.Programs.GameWMove
import MoulinHelped.Counted.Proof.Programs.GameWStart
open Cost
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
open MoulinHelped.Counted.Programs.Game MoulinHelped.Counted.Programs.Safe MoulinHelped.Safe
variable {G : Setup} {Q : Type} {R : Q → Type} {E : Library}

def isLook : Move G → Bool | .look | .online .look => true | _ => false
def isShort : Move G → Bool | .online y => shortCall y | _ => false
theorem host_ora_proved (η : Hooks G (Prog Q R)) (first) (y : Ora) (z : GameState G) :
    host (mode η first) (.online (.ora y)) z = (·, z) <$> η.lift (call y) :=
  (bind_bind _ _ _).trans (bind_bind _ _ _)
theorem host_after (η : Hooks G (Prog Q R)) (first) (y : OnlineMove G) (z : GameState G) :
    host (mode η first) (.online y) z = (fun r => (r.1, z.1, r.2)) <$> State.answer η y z.2 := bind_bind _ _ _
abbrev moveTag : Code := .ite (ap .sub (.comp .fst (.comp .fst .snd)) (.num 4)) (.num 5) (.comp .fst (.comp .fst .snd))
theorem exMove {γ : Type} {δ} {J : Port Q R} {p : Prog Q R γ} {r : Cost.Rep γ} {u wx wz : Val} {cs : List Code} {c : Code} {n : ℕ} (j : ℕ) (hj : j < 32)
    (h : wx.fst = num j) (hc : cs[min j 5]? = some c) (H : Cost.Ex E δ J (pair u (pair wx wz)) p r c n) :
    Cost.Ex E δ J (pair u (pair wx wz)) p r (Cost.pick moveTag cs 0) (n + 400) := by
  obtain ⟨m, e, hm⟩ : ∃ m, run E moveTag (pair u (pair wx wz)) = pure (num (min j 5), m) ∧ m ≤ 30 := by
    have g : Ev E (pair u (pair wx wz)) j (sized 6) (.comp .fst (.comp .fst .snd)) 5 :=
      ⟨_, _, rfl, by show sized 6 j wx.fst; rw [h]; exact ⟨rfl, size_le_of_lt (d := 5) hj⟩, le_rfl⟩
    have g' : Ev E (pair u (pair wx wz)) (j - 4) (sized 6) _ _ := g.nat (y := 4) (b := 4) (k := 10) (m' := 4) (c' := .num 4) .sub ⟨_, _, rfl, ⟨rfl, by decide⟩, by decide⟩
      fun p p' => ⟨rfl, (Nat.size_le_size (Nat.sub_le j 4)).trans_lt p, by simp [Op.run, Val.nat]; omega⟩
    obtain ⟨w, m, e, e', hm⟩ := (g'.branch (p := 4 < j) (e := min j 5) (r := fun x w => w = num x) (m' := 4) (c' := .num 5)
      (fun _ q => by rw [q.1]; simp [code]; omega) (fun q => ⟨_, _, rfl, by rw [min_eq_right q], by decide⟩)
      fun q => g.as fun _ p => by rw [min_eq_left (by omega)]; exact p.1).out
    exact ⟨m, e' ▸ e, by omega⟩
  have := Nat.size_le_size (min_le_right j 5)
  refine exLe (Ex.pick e hc H) (Nat.add_le_add_left ((Nat.mul_le_mul (Nat.succ_le_succ (min_le_right j 5)) (?_ : _ ≤ 45)).trans (by decide)) _)
  simp only [sizes'] at this; omega
theorem ev_tidy {α : Type} {r : Cost.Rep α} {r' : Cost.Rep (World G)} {r'' : Cost.Rep (State G)} {v : Val} (y : Held (Cost.both (Cost.both r r') r'')) :
    Ev E (pair v y.w) (y.a.1.1, y.a.1.2, y.a.2) (Cost.both r (Cost.both r' r''))
      (.comp (.pair (.comp .fst .fst) (.pair (.comp .snd .fst) .snd)) .snd) 11 := ⟨_, _, rfl, ⟨y.ok.1.1, y.ok.1.2, y.ok.2⟩, le_rfl⟩
def lateSteps : ℕ := 6964 * 2 ^ 38
def lateBoxes : ℕ := 12955
def replySteps : ℕ := earlySteps + 288 * 2 ^ 38
def replyBoxes : ℕ := earlyBoxes + 10323
theorem host_ge (π : ℕ) : lateSteps = 6964 * 2 ^ 38 ∧ lateBoxes * π = 12955 * π ∧ replySteps = earlySteps + 288 * 2 ^ 38 ∧
    replyBoxes * π = earlyBoxes * π + 10323 * π := ⟨rfl, rfl, rfl, Nat.add_mul ..⟩
variable (k : Kit G)
theorem host_proved (H W B F P : Code) : Made (2 ^ 30 + 2 ^ 28 + 18 * (H.size + W.size + B.size + F.size + P.size) + 2 * H.size) fun c =>
    ∀ E β π [Lends E G k β π] δ (Q : Type) (R : Q → Type) (J : Port Q R) ideal η first u f nW nB nF,
    Hooked β E δ J ideal η first u H W B F f nW nB nF → ∀ nP n (x : Move G) z wx wz, (isShort x → Padded β E δ J η.pad P nP) → n < 2 ^ 298 → moveCall β x wx → ¬ x.isOra →
    (ideal = false → ¬ x matches .reply ..) → wholly β ideal n z wz →
    Cost.Ex E δ J (pair u (pair wx wz)) (host (mode η first) x z)
           (Cost.both (fun y => moveReply x (masked x z y)) (wholly β ideal (if isLook x then n else n + 4))) c
           (if isLook x then 2 ^ 13 else if x matches .online _ then lateSteps + lateBoxes * π + 2 ^ 11 * f + (if isShort x then nP else nB) else
             replySteps + replyBoxes * π + drawFee (tableSteps + 2 ^ 32) x z.1 + passFee (fun t => nF t + nW + nB + (2856 * 2 ^ 38 + 6632 * π)) x z.1) := by
  refine' ⟨Cost.pick moveTag [.num 0, _, _, _, _, _] 0, fun E β π L δ Q R J ideal η first u f nW nB nF hk nP n x z wx wz hP hn hx ho hr hz => ?ga, ?gb⟩
  case ga =>
    have := host_ge π
    have g₀ : Ev E (pair u (pair wx wz)) () (same wz.fst) (.comp .fst (.comp .snd .snd)) 5 := ⟨_, _, rfl, rfl, le_rfl⟩
    have g₁ : Ev E (pair u (pair wx wz)) () (same wz.snd) (.comp .snd (.comp .snd .snd)) 5 := ⟨_, _, rfl, rfl, le_rfl⟩
    have g₂ : ∀ i, Ev E (pair u (pair wx wz)) () (same (place i wx)) (.comp (placeCode i) (.comp .fst .snd)) (3 + (2 * i + 1) + 1) := fun i =>
      Ev.place (x := ()) (r := same wx) i ⟨_, _, rfl, rfl, le_rfl⟩ fun _ e => by rw [e]; rfl
    have f₀ : Ev E (pair u (pair wx wz)) z.1 (world β ideal n) _ _ := g₀.as fun _ e => by rw [e]; exact hz.1
    have f₁ : Ev E (pair u (pair wx wz)) z.2 (state β n) _ _ := g₁.as fun _ e => by rw [e]; exact hz.2
    cases x with
    | start j t =>
      obtain ⟨wt, rfl, ht⟩ := hx
      refine' exLe (exMove 1 (by decide) rfl rfl (exMap (exUse2 (part_of u) ((g₀.two g₁).two ((g₂ 1).two (g₂ 2))) ?gc) fun y => ev_tidy y)) ?gd
      case gc =>
        rintro _ _ rfl ⟨_, _, rfl, ⟨_, _, rfl, rfl, rfl⟩, _, _, rfl, rfl, rfl⟩
        exact (onStart_made k H W B F).spec E β π δ Q R J ideal η first _ f nW nB nF hk n z.1 z.2 j t _ _ _ (by omega) hz.1 hz.2 ht
      case gd => simp only [isLook, Bool.false_eq_true, if_false]; omega
    | reply c r p =>
      obtain ⟨wc, wr, wp, rfl, hc, hr', hp⟩ := hx
      refine' exLe (exMove 2 (by decide) rfl rfl (exMap ((exUse2 (s := Cost.both (Cost.both said (world β ideal (n + 1))) (state β (n + 4))) ((part_of u).two (g₀.two g₁)) ((g₂ 1).two ((g₂ 2).two (g₂ 3))) ?gc).mono
        (r₁ := Cost.both (Cost.both said (world β ideal (n + 4))) (state β (n + 4))) (fun _ _ q => ⟨⟨q.1.1, q.1.2.mono (by omega)⟩, q.2⟩) le_rfl) fun y => ev_tidy y)) ?gd
      case gc =>
        rintro _ _ ⟨_, _, rfl, rfl, _, _, rfl, rfl, rfl⟩ ⟨_, _, rfl, rfl, _, _, rfl, rfl, rfl⟩
        exact (onReply_made k H W B F).spec E β π δ Q R J ideal η first _ f nW nB nF hk n z.1 z.2 c r p _ _ _ _ _ (by omega)
          (by cases ideal; exacts [absurd rfl (hr rfl), rfl]) hz.1 hz.2 hc hr' hp
      case gd => simp only [isLook, Bool.false_eq_true, if_false]; omega
    | abort c =>
      have f₂ : Ev E (pair u (pair wx wz)) c cnt (.comp .snd (.comp .fst .snd)) 5 := ⟨_, _, rfl, hx.2, le_rfl⟩
      have f₃ := f₀.as (r' := world β ideal (n + 4)) fun _ q => q.mono (by omega)
      have f₄ := f₁.as (r' := state β (n + 4)) fun _ q => q.mono (by omega)
      refine' exLe (exMove 3 (by decide) hx.1 rfl (exMap (r := Cost.both (Cost.both (fun y => said (masked (.abort c) z y)) (world β ideal (n + 4))) (state β (n + 4)))
        (exAs _ (stop_eq η first z.1 z.2 c) (exSome (ev_earlyAt (ev z.1.runs) f₂) (exPure (ev_pair (ev_pair (ev_quiet.as fun _ => id) f₃) f₄)) fun a wa e ha =>
          exPure (ev_pair (ev_pair (use3 f₀.inRound f₂.inRound (ev_snd ha) fun _ _ _ q q' q'' =>
            (stop_made k).spec E β π ideal n z.1 z.2 c a _ _ _ q q' q'' e) ((use3 f₀.inRound f₂.inRound (ev_snd ha) fun _ _ _ q q' q'' =>
            (halted_made G).spec E β ideal n z.1 c a _ _ _ q q' q'' e).as fun _ q => q.mono (by omega))) f₄.inRound))) fun y => ev_tidy y)) ?gd
      case gd => simp only [isLook, Bool.false_eq_true, if_false]; omega
    | look =>
      refine' exLe (exMove 4 (by decide) (by rw [hx]; rfl) rfl (exPure (((ev_count (ev z.1.runs) (fun _ q => q.1) hz.1.1.2.1).cnt (by omega)).two
        (ev_pair f₀ f₁) |>.as ?gc))) ?gd
      case gc => rintro _ ⟨_, _, rfl, p, p'⟩; exact ⟨p, p'⟩
      case gd => simp only [isLook, if_true]; omega
    | online y =>
      obtain ⟨j, hj, hj', e⟩ : ∃ j < 32, min j 5 = 5 ∧ wx.fst = num j := by
        cases y with
        | ora => exact absurd rfl ho
        | look => exact ⟨5, by decide, rfl, by rw [hx]; rfl⟩
        | next => obtain ⟨_, _, _, rfl, -⟩ := hx; exact ⟨6, by decide, rfl, rfl⟩
        | sign => obtain ⟨_, _, _, rfl, -⟩ := hx; exact ⟨7, by decide, rfl, rfl⟩
        | fastSign => obtain ⟨_, _, _, _, rfl, -⟩ := hx; exact ⟨28, by decide, rfl, rfl⟩
        | fastNext => obtain ⟨_, _, _, rfl, -⟩ := hx; exact ⟨29, by decide, rfl, rfl⟩
        | peek => obtain ⟨_, _, rfl, -⟩ := hx; exact ⟨30, by decide, rfl, rfl⟩
      refine' exLe (exMove j hj e (by rw [hj']; rfl) (exAs _ (host_after η first y z) (exMap (exUse2 (part_of wx) f₁ fun _ _ e q => (show _ = wx from e) ▸
        (after_made k H W B F P).spec E β π δ Q R J ideal η first u f nW nB nF hk nP n y z.2 wx _ hP (by omega) hx (by cases y <;> simp_all [Move.isOra]) q)
          fun x => (ev_pair (ev_first x.ok) (ev_pair f₀.inRound (ev_second x.ok))).as ?gc))) ?gd
      case gc => intro _ q; cases y <;> exact ⟨q.1, q.2.1.mono (by simp [isLook]), q.2.2⟩
      case gd => rw [isShort]; generalize ite (shortCall y = true) nP nB = X; cases y <;> simp only [isLook, Bool.false_eq_true, if_false, if_true] <;> omega
  case gb => exact Sized.out.trans (by simp only [Nat.zero_add, Nat.reduceAdd, sizes, sizes']; omega)
end MoulinHelped.Counted.Programs
