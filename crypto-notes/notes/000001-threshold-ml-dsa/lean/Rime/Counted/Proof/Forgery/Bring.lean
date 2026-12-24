import Rime.Counted.Proof.Forgery.Step
open Cost Rime.Counted.Outer Rime.Counted.Protocol
noncomputable section
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 1100
namespace Rime.Counted.Forgery
open Classical Finset Function Common Cost.Val Rime.Keygen Rime.Keygen.Shell
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog unif call sample each)
open Rime.Model (Keys)
open Rime.Shake (Mark)
open Cost.Data (code)
open Rime.Counted.Outer
open scoped ENNReal
variable {x : Caps} {E : Library} {φ : Fees} {δ : ℝ≥0∞} {θ : Ghost x} {v w : Val} {c c' : Code} {a b j m n m' : ℕ}

abbrev found' (b : ℕ) : _root_.Cost.Rep (Option (List (Shell.Forged x.G))) := maybe (many (offered b) 5)
abbrev rounds (V : Dig) (e : Party x.G → SecondEntry x.G × Mark Bytes) : Y x.T (List (Shell.Forged x.G)) := (goods x.G).mapM fun j : HonestParty x.G =>
  (H (.entry (.two (e j.1).1)) : Y x.T Dig) >>= fun a => (H (.round V 2 (number j.1) a) : Y x.T Dig) >>= fun d =>
    pure (j, Outer.whole (context "round", d.bytes), (e j.1).2)
def twoOf : Rime.Reply x.G → Option (Party x.G → SecondEntry x.G × Mark Bytes) | .two e => some e | _ => none
def viewOf : Option (Party x.G × Option (Run x.G)) → Option Dig | some (_, some (.two _ _ V ..)) => some V | _ => none
theorem brought_step (s : State x.T) (m r) : brought s (.step m r) =
    (twoOf r).elim (pure []) fun e => (viewOf s.runs[m]?).elim (pure []) (rounds · e) := by
  cases r <;> first | rfl | skip
  rw [brought]
  rcases s.runs[m]? with _ | ⟨_, _ | _ | _ | _ | _⟩ <;> rfl
abbrev twoCode : Code := pick .fst [.num 0, .num 0, .pair (.num 1) .snd, .num 0, .num 0] 0
instance {r : Rime.Reply x.G} [h : Ev E v r (sized b) c m] : Ev E v (twoOf r) (maybe (sized b)) (.comp twoCode c) (m + 90 + 1) := h.comp fun w g => by
  obtain ⟨rfl, g⟩ := g
  cases r with
  | one => exact pick_ev 1 1 1 rfl rfl rfl rfl
  | two => exact pick_ev 2 1 4 rfl rfl rfl ⟨rfl, rfl, (le_pair g).2⟩
  | three => exact pick_ev 3 1 1 rfl rfl rfl rfl
  | four => exact pick_ev 4 1 1 rfl rfl rfl rfl
abbrev hop₃ : Code := .comp .snd (.comp .snd .snd)
abbrev viewCode : Code := pick (.comp .fst hop₃) [.num 0, .num 0, .pair (.num 1) (.comp .fst (.comp hop₃ hop₃)), .num 0, .num 0] 0
instance {o : Option (Party x.G × Option (Run x.G))} [h : Ev E v o (maybe (both (sized 4) (maybe inst))) c m] :
    Ev E v (viewOf o) (maybe (sized 514)) (.comp viewCode c) (m + 120 + 1) := h.comp fun w g => by
  have k : ∀ {k u}, w.snd.snd.snd = u → u.fst = num k → run E (.comp .fst hop₃) w = pure (num k, 7) := fun e e' => by rw [← e', ← e]; rfl
  rcases o with _ | ⟨i, _ | y⟩
  · obtain rfl : w = num 0 := g
    exact pick_ev 0 7 1 rfl rfl rfl rfl
  · exact pick_ev 0 7 1 (k (congrArg Val.snd g.2.2) rfl) rfl rfl rfl
  have e : w.snd.snd.snd = code y := g.2.2.2.1
  cases y with
  | one => exact pick_ev 1 7 1 (k e rfl) rfl rfl rfl
  | two _ _ V => exact pick_ev (w := pair (num 1) w.snd.snd.snd.snd.snd.snd.fst) 2 7 16 (k e rfl) rfl rfl (by
      rw [e]; exact ⟨rfl, rfl, (dig_size V).le⟩)
  | three => exact pick_ev 3 7 1 (k e rfl) rfl rfl rfl
  | four => exact pick_ev 4 7 1 (k e rfl) rfl rfl rfl
def roundPrice : Price := { a := 80000, β := 2, call := 10, bit := 70000 }
theorem rounds_made (x : Caps) : Made 1000 fun c => ∀ E φ [Lends E x φ], ∀ ψ δ (θ : Ghost x) j (s : Kept x) m (r : Rime.Reply x.G) t, φ = textFees ψ →
    st θ φ j s t → (code (3, m, r)).size ≤ φ.β → _root_.Cost.Ex E δ (widePort θ ψ) (pair (code (3, m, r)) t) ((brought s.2.1 (.step m r)).run.via base)
      (found' φ.β) c (roundPrice.at φ) := by
  apply Exists.intro; refine ⟨fun E φ L ψ δ θ j s m r t e h hb => ?_, ?_⟩
  · subst e
    simp only [size_pair] at hb
    have : Has _ (parts s) t := ⟨h.2⟩
    have := var_code (v := pair (code (3, m, r)) t) (y := m) (b := (textFees ψ).β) arg₁ (by omega) fun _ => rfl
    have := var_code (v := pair (code (3, m, r)) t) (y := r) (b := (textFees ψ).β) rest₂ (by omega) fun _ => rfl
    rw [brought_step]
    have k := (inferInstance : _root_.Cost.Ex E δ (textPort θ (textFees ψ)) (pair (code (3, m, r)) t) ((twoOf r).elim (pure (some [])) fun e =>
      (viewOf ((parts s).2.2.1.2.1 m)).elim (pure (some [])) fun V => (rounds V e).run) _ _ _)
    refine Ex.mono (Ex.via (h := by convert k using 1; cases twoOf r; rfl; cases e : viewOf s.2.1.runs[m]? <;> simp only [parts, e] <;> rfl))
      (fun _ _ g => Sub.out _ _ g) ?_
    simp only [roundPrice, Price.at, size_small, wd_small]
    generalize textFees ψ = φ; omega
  · exact Sized.out.trans (by decide +kernel)
abbrev certified (pid d : Dig) (r : RecoveryData x.G) : Y x.T (List (Shell.Forged x.G)) := (H (.group pid r.view d) : Y x.T Dig) >>= fun gid =>
  (goods x.G).mapM fun j : HonestParty x.G => (H (.certify gid (number j.1) (r.certifications j.1).1) : Y x.T Dig) >>= fun e =>
    pure (j, Outer.whole (context "certify", e.bytes), (r.certifications j.1).2)
def digest (P : Public x.G) : Mid x Dig := base (.h (.publicValues P))
abbrev digestCode (c c' : Code) : Code := .comp .ask (.pair (.ite c' (.num 0) (.num 2)) (.pair (.num 0) (.pair (.num 13) c)))
theorem ex_ask {Q : Type} {R : Q → Type} {J : Port Q R} {z : Q} (h : Ev E v () (fun _ w => J.call z (.inl w) ∧ w.size ≤ b) c n) :
    _root_.Cost.Ex E δ J v (call z) (J.reply z) (.comp .ask c) (n + b + J.fee z + 1) := by
  obtain ⟨w, m, h1, ⟨h2, h3⟩, h4⟩ := h.out
  refine ⟨?_⟩
  rw [run, h1]
  exact .ask h2 fun y u hy => .ret ⟨hy, by simp only; omega⟩
def cells (P : Public x.G) (j : Party x.G) : List Dig := (P.ids j).2.1
theorem listed_made (x : Caps) : Made 400 fun c => ∀ E φ [Lends E x φ], ∀ b (P : Public x.G) w, sized b P w →
    Ev E w (∀ j, (cells P j).drop 10 = []) (sized 2) c 3000 := by
  apply Exists.intro; refine ⟨fun E φ L b P w h => ?_, ?_⟩
  · have : Has _ P w := ⟨h⟩
    have (j : _root_.Cost.Held (sized (wd 5) : _root_.Cost.Rep (Party x.G))) : Ev E (pair w j.w) (cells P j.a) (many (sized 514) b) _ _ :=
      evCells (h := (Ev.want : Ev E (pair w j.w) (P.ids j.a).2.1 (sized b) _ _))
    exact Ev.le inferInstance (by simp only [size_small, wd_eq, show Nat.size 10 = 4 from rfl]; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem digest_ex [L : Lends E x (textFees φ)] {P : Public x.G} (h : Ev E v P (sized (textFees φ).β) c m) :
    _root_.Cost.Ex E δ (widePort θ φ) v (digest P) (sized 514) (digestCode c (.comp (listed_made x).code c))
                  (2 * m + 3031 + (textFees φ).big + (textFees φ).long + 8 * (textFees φ).bit) := by
  have h' := h.comp ((listed_made x).spec E _ _ P)
  have hP : (code P).size ≤ φ.β := let ⟨_, g⟩ := held_of h; g.1 ▸ g.2
  have e : (code (Ora.h (.publicValues P) : Ora x.T)).size = (code P).size + 8 := by
    change (pair (num 0) (pair (num 13) (code P))).size = _; simp only [Val.size, size_small, show Nat.size 13 = 4 from rfl]; omega
  have := toll (E := E) (show (code (Ora.h (.publicValues P) : Ora x.T)).size ≤ 1 * (textFees φ).β + 8 by rw [e]; change _ ≤ 1 * φ.β + 8; omega)
  have f : (widePort θ φ).fee (.inl (.h (.publicValues P))) + (code (Ora.h (.publicValues P) : Ora x.T)).size + 2 ^ 10 =
    (textFees φ).big + (textFees φ).bit * (code (Ora.h (.publicValues P) : Ora x.T)).size := (fee_text (θ := θ) (φ := φ) (.h (.publicValues P))).symm
  have k₁ : Ev E v () (fun _ w => w = num (if ∀ j, (cells P j).drop 10 = [] then 0 else 2)) (.ite _ (.num 0) (.num 2)) (_ + max 1 3 + 1) :=
    h'.branch (fun _ => test_zero) (fun g => ⟨_, _, rfl, by rw [if_pos g], le_rfl⟩) fun g => ⟨_, _, rfl, by rw [if_neg g], le_rfl⟩
  have k₂ : Ev E v () (fun _ w => w = code (Ora.h (.publicValues P) : Ora x.T)) _ _ :=
    (h.tag 13 (y := ()) (r' := fun _ w => w = pair (num 13) (code P)) fun _ g => by rw [g.1]).tag 0 fun _ g => by rw [g]; rfl
  refine (ex_ask (J := widePort θ φ) (z := .inl (.h (.publicValues P))) (b := (code (Ora.h (.publicValues P) : Ora x.T)).size + 4)
    ((k₁.two k₂).as fun _ ⟨_, _, a, b, d⟩ => ?_)).mono (fun r w g => ⟨g, g ▸ (dig_size r).le⟩) ?_
  · subst a b d
    split_ifs with g
    · exact ⟨.inl ⟨⟨_, rfl, ⟨rfl, show (code (Ora.h (.publicValues P) : Ora x.T)).size ≤ _ by omega⟩, nofun,
        fun j => List.drop_eq_nil_iff.1 (g j)⟩, fun _ e => by cases e; nofun⟩, by simp only [Val.size, size_small]; omega⟩
    · exact ⟨.inr ⟨P, rfl, fun o => g fun j => List.drop_eq_nil_iff.2 ((listed_ok L.row (o.1 j)).1.trans (by decide)), rfl⟩, by simp only [Val.size, size_small]; omega⟩
  · simp only [size_small, show Nat.size 13 = 4 from rfl]; omega
def certPrice : Price := { a := 16000, β := 6, call := 7, big := 1, bit := 4600, long := 7 }
theorem certified_made (x : Caps) : Made 700 fun c => ∀ E φ [Lends E x φ], ∀ δ (θ : Ghost x) (z : Dig × Dig × RecoveryData x.G) w,
    both (sized 514) (both (sized 514) (sized φ.β)) z w → _root_.Cost.Ex E δ (textPort θ φ) w (certified z.1 z.2.1 z.2.2).run (found' φ.β) c
      (12000 + 5 * φ.β + 6 * φ.call + 4500 * φ.bit + 5 * φ.long) := by
  apply Exists.intro; refine ⟨fun E φ L δ θ z w h => ?_, ?_⟩
  · have : Has _ z w := ⟨h⟩
    refine Ex.mono inferInstance (fun _ _ g => Sub.out _ _ g) ?_
    simp only [size_small]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem certs_made (x : Caps) : Made 1500 fun c => ∀ E φ [Lends E x φ], ∀ ψ δ (θ : Ghost x) (o : Option (Description x.G)) (r : RecoveryData x.G) u w,
    φ = textFees ψ → maybe (named θ φ) o u → sized φ.β r w → _root_.Cost.Ex E δ (widePort θ ψ) (pair u w) ((o.elim (pure []) (seals · r)).run.via base)
      (found' φ.β) c (certPrice.at φ) := by
  apply Exists.intro; refine ⟨fun E φ L ψ δ θ o r u w e h hr => ?_, ?_⟩
  · subst e
    have : Has _ r w := ⟨hr⟩
    have : Has _ o u := ⟨h⟩
    rw [show (o.elim (pure []) (seals · r)).run.via base = o.elim (pure (some [])) fun p => (H (T := x.T) (.description p)).run.via base >>=
      fun o : Option Dig => o.elim (pure none) fun pid => digest r.publicValues >>= fun d => (certified pid d r).run.via base by cases o <;> rfl]
    refine' Ex.mono (ex_elim (E := E) (v := pair u w) (o := o) (r' := found' (textFees ψ).β) inferInstance (Ex.pure (h := Ev.want)) fun p pw hp _ => ?a)
      (fun _ _ => id) ?b
    case a =>
      have : Has _ p pw := ⟨hp⟩
      refine' Outer.ex_bind (r := maybe (sized 514)) inferInstance fun o ow ho => ex_elim (ev_snd ho) (Ex.pure (h := Ev.want)) fun pid iw hi _ => ?c
      case c =>
        have : Has _ pid iw := ⟨hi⟩
        refine' Outer.ex_bind (digest_ex Ev.want) fun d dw hd => ?d
        case d =>
          have : Has _ d dw := ⟨hd⟩
          exact Ex.via (h := Ex.from Ev.want fun w g => (certified_made x).spec E _ δ θ (pid, d, r) w g)
    case b => simp only [certPrice, Price.at]; generalize textFees ψ = φ; omega
  · exact Sized.out.trans (by decide +kernel)
end Rime.Counted.Forgery
