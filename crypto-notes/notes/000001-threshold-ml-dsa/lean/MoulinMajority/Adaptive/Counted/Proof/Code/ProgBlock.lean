-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.ProgBlock`.
import Moulin.Counted.PhiKept
import MoulinMajority.Adaptive.Counted.Proof.Code.ProgCoins
import MoulinMajority.Adaptive.Static.Proof.Packed.AlgKron
import MoulinMajority.Adaptive.Static.Proof.Packed.StopAlgShift
import MoulinMajority.Adaptive.Static.Proof.Simulation.ShapeLin
import MoulinMajority.Counted.Proof.Programs.ProgDot
open Cost Moulin Moulin.Engine Moulin.Proof.Nonce MoulinMajority.Adaptive.Packed
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
namespace MoulinMajority.Adaptive.Code.Replay
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Function
open Cost.Data (code)
variable {α β γ : Type} {E : Library} {v u u' : Val} {c c' c'' : Code} {m m' m'' n d d' N M : ℕ}

def paley (a b : ℕ) : Fp := if a = b ∨ a = 0 then 1 else if b = 0 then -1 else if ∃ k, k < 43 ∧ k * k % 43 = (b + 43 - a) % 43 then 1 else -1
def sylvester (a b : ℕ) : Fp := if (∑ i ∈ range 8, a / 2 ^ i % 2 * (b / 2 ^ i % 2)) % 2 = 0 then 1 else -1
theorem paley_eq (a b : ℕ) : (Pal a b : Fp) = paley a b := by
  simp only [Pal, sq43, paley, List.any_eq_true, List.mem_range, beq_iff_eq]
  split_ifs <;> simp
theorem mix_eq (x : ℕ → Fp) {p : ℕ} (h : p < 256) : mix x p = ∑ v ∈ range 256, sylvester p v * x v := by
  rw [mix, if_pos h]
  exact sum_congr rfl fun v _ => by simp only [sign_smul, pop_eq, bit_and, sylvester]; split_ifs <;> simp
theorem paley_made : Made 2000 fun c => ∀ E v, Ev E v paley (lower 44 (lower 44 fp)) c (2 ^ 25) :=
  ⟨_, fun E v => Ev.le (ev_lower (ev_fixed 44) fun a _ => ev_lower (ev_fixed 44) fun b _ => by unfold paley; exact gets) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem sylvester_made : Made 2000 fun c => ∀ E v, Ev E v sylvester (lower 256 (lower 256 fp)) c (11 * 2 ^ 25) :=
  ⟨_, fun E v => Ev.le (ev_lower (ev_fixed 256) fun a _ => ev_lower (ev_fixed 256) fun b _ => by unfold sylvester; exact gets) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
def within (S : ℕ → ℕ → Fp) (y : ℕ → Fp) (h : ℕ) : Fp := ∑ v ∈ range 256, S (h % 256) v * y (256 * (h / 256) + v)
def across (A : ℕ → ℕ → Fp) (y : ℕ → Fp) (g : ℕ) : Fp := ∑ e ∈ range 44, A (g / 256) e * y (256 * e + g % 256)
theorem mix_sum (y : ℕ → Fp) {g : ℕ} (l : g < 11264) :
    ∑ h : Fin 11264, (Hd (.ofNat _ g) h : Fp) • y h = across paley (within sylvester y) g := by
  refine (kron.2 y (.ofNat _ g)).trans (sum_congr rfl fun e _ => ?_)
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt l, paley_eq, mix_eq _ (Nat.mod_lt _ (by omega)), within, show (256 * e + g % 256) % 256 = g % 256 by omega,
    show (256 * e + g % 256) / 256 = e by omega]
theorem mixing_made : Made 6000 fun c => ∀ E (z : Held (lower 11264 fp)), Ev E z.w (across paley (within sylvester z.a)) (lower 11264 fp) c (11 * 2 ^ 30) := by
  apply Exists.intro; refine ⟨fun E z => ?_, ?_⟩
  · have h1 := fun S : Held (lower 256 (lower 256 fp)) => ev_lower (E := E) (v := pair z.w S.w) (f := within S.a z.a) (ev_fixed 11264) fun h l =>
      Early.ev_dot (f := fun v => S.a (h.a % 256) v) (f' := fun v => z.a (256 * (h.a / 256) + v)) (ev_fixed 256) (by omega) fun v l' =>
        ev_pair (ev_at (n := 256) (ev_at (n := 256) Ev.want Ev.wantCode (Nat.mod_lt _ (by omega))) Ev.wantCode l')
          (ev_at (n := 11264) Ev.want Ev.wantCode (by omega))
    have h2 := fun (y : Held (lower 11264 fp)) (A : Held (lower 44 (lower 44 fp))) =>
      ev_lower (E := E) (v := pair y.w A.w) (f := across A.a y.a) (ev_fixed 11264) fun g l =>
      Early.ev_dot (f := fun e => A.a (g.a / 256) e) (f' := fun e => y.a (256 * e + g.a % 256)) (ev_fixed 44) (by omega) fun e l' =>
        ev_pair (ev_at (n := 44) (ev_at (n := 44) Ev.want Ev.wantCode (by omega)) Ev.wantCode l')
          (ev_at (n := 11264) Ev.want Ev.wantCode (by omega))
    exact (((sylvester_made.spec E z.w).keep fun u p => h1 ⟨_, u, p⟩).comp fun u p =>
      (paley_made.spec E u).keep fun u' p' => h2 ⟨_, u, p⟩ ⟨_, u', p'⟩).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
abbrev cutAt : _root_.Cost.Rep ((ℕ → Fp) × ℕ) := _root_.Cost.both (_root_.Cost.table fp) (sized 32)
def halfOf (w : ℕ → Fp) (x : (ℕ → Fp) × ℕ) (g : ℕ) : Fp := halfP * ∑ i ∈ range 14, w i * x.1 (x.2 + (11264 * i + g))
theorem half_made : Made 3000 fun c => ∀ E (z : Held (_root_.Cost.both (lower 14 fp) (_root_.Cost.both cutAt (sized 16)))),
    Ev E z.w (halfOf z.a.1 z.a.2.1 z.a.2.2) fp c (3 * 2 ^ 14) :=
  ⟨_, fun E z => by
    have := Early.ev_dot (E := E) (v := z.w) (f := z.a.1) (f' := fun i => z.a.2.1.1 (z.a.2.1.2 + (11264 * i + z.a.2.2))) (ev_fixed 14) (by omega)
      fun i l => ev_pair (ev_at (n := 14) Ev.want Ev.wantCode l) Ev.want
    unfold halfOf halfP; exact Ev.le gets (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem fixed_made (n : ℕ) (f : ℕ → Fp) (h : n ≤ 512) : Made (n * 89 + 1) fun c => ∀ E v, Ev E v f (lower n fp) c (n * 89 + 1) :=
  have e : (canon n f).size ≤ n * (4 * 11 + 45) + 1 := size_laid (N := 512) (by decide +kernel) h fun _ _ => size_fp _
  ⟨quote (canon n f), fun E v => ⟨_, _, run_quote E v _, fun i l => by
    show fp _ ((laid n _).get (num i).path); rw [get_laid, if_pos l]; exact ⟨rfl, size_fp _⟩, e⟩, (size_quote _).trans_le e⟩
def weights (w : Fin 14 → ℤ) : ℕ → Fp := nth fun i => (w i : Fp)
theorem halfOf_eq (w : Fin 14 → ℤ) (x : (ℕ → Fp) × ℕ) (g : ℕ) :
    (2 : Fp)⁻¹ • ∑ i, (w i : Fp) • after x.2 x.1 (11264 * i + g) = halfOf (weights w) x g := by
  rw [halfOf, half_eq, smul_eq_mul, sum_range]
  refine congrArg _ (sum_congr rfl fun i _ => ?_)
  rw [weights, nth, dif_pos i.isLt]; rfl
theorem ev_half (w : Fin 14 → ℤ) {x g} (h : Ev E v (x, g) (_root_.Cost.both cutAt (sized 16)) c m) : Ev E v (halfOf (weights w) x g) fp
    (.comp half_made.code (.pair (fixed_made 14 (weights w) (by omega)).code c)) (14 * 89 + 1 + m + 1 + (3 * 2 ^ 14) + 1) :=
  (ev_pair ((fixed_made 14 (weights w) (by omega)).spec E v) h).comp fun u p => half_made.spec E ⟨_, u, p⟩
def mixed (x : (ℕ → Fp) × ℕ) (cx y : ℕ → Fp) : Program Fp (ℕ → Fp) :=
  reveal 11264 [(fun g => x.1 (x.2 + (11264 * 21 + g)), y)] fun g => -cx g
theorem tell_congr {x y y' u : ℕ → Fp} (h : ∀ g < n, y g = y' g) : reveal n [(x, y)] u = reveal n [(x, y')] u := by
  unfold reveal openRelations
  rw [List.map_congr_left fun i e => by simp only [List.map_cons, List.map_nil]; rw [h i (List.mem_range.1 e)]]
  rfl
theorem block_eq' (x : (ℕ → Fp) × ℕ) (cx : ℕ → Fp) : nonceBlock (after x.2 x.1) cx =
    mulShared 11264 (halfOf (weights V) x) (fun g => ∑ i ∈ Ico 14 21, bit (x.1 (x.2 + (11264 * i + g)))) >>= fun made =>
    mixed x cx (across paley (within sylvester fun h => halfOf (weights Nonce.M) x h + made h)) := by
  simp only [nonceBlock, halfOf_eq]
  exact congrArg₂ bind rfl (funext fun made => tell_congr fun g l => mix_sum (fun h => halfOf (weights Nonce.M) x h + made h) l)
theorem block_made : Made (2 ^ 15) fun c => ∀ E (z : Held (_root_.Cost.both cutAt (lower 11265 fp))),
    Lifted E z.w (nonceBlock (after z.a.1.2 z.a.1.1) z.a.2) (capped 11264 fp) c (2 ^ 34) 22528 :=
  ⟨_, fun E z => by
    rw [block_eq']
    exact Lifted.le (Lifted.bind (Lifted.times (M := 11264) (by omega) (ev_fixed _) fun g _ => by
        have h1 : Ev E (pair z.w g.w) (halfOf (weights V) z.a.1 g.a) fp _ _ := ev_half _ gets
        exact gets)
      fun made => Lifted.keep (s := lower 11264 fp) (f := mixed z.a.1 z.a.2) ((ev_lower (f := fun h => halfOf (weights Nonce.M) z.a.1 h + made.a h)
        (ev_fixed 11264) fun h _ => by
        have h1 : Ev E (pair (pair z.w made.w) h.w) (halfOf (weights Nonce.M) z.a.1 h.a) fp _ _ := ev_half _ gets
        exact gets).comp fun u p => mixing_made.spec E ⟨_, u, p⟩)
      fun y => Lifted.tell (M := 11264) (by omega) (ev_fixed _) fun g l => by
        have h1 : Ev E (pair (pair (pair z.w made.w) y.w) g.w) (y.a g.a) fp _ _ := ev_at (n := 11264) Ev.want Ev.wantCode l
        simp only [List.map_cons, List.map_nil]; exact gets) (by decide +kernel) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩

def powers : ℕ → Fp := fun i => psiP ^ i
theorem slot_made : Made 47000 fun c => ∀ E (z : Held (_root_.Cost.both (lower 3100 fp) (_root_.Cost.both (upto 11) (sized 16)))),
    Ev E z.w (slot z.a.1 z.a.2.1 z.a.2.2) fp c (15 * 2 ^ 16) :=
  ⟨_, fun E z => by
    have e0 : psiP ^ 512 = 1 := by rw [← Run.powF_eq 64 _ _ (by norm_num)]; decide +kernel
    have e : slot z.a.1 z.a.2.1 z.a.2.2 = ∑ i ∈ range 256, powers ((2 * (z.a.2.2 % 256) + 1) * i % 512) * z.a.1 (256 * z.a.2.1 + i) := by
      rw [slot, ntt, psi_eq, sum_range]
      exact sum_congr rfl fun i _ => by rw [powers, ← pow_eq_pow_mod _ e0, smul_eq_mul, Fin.val_ofNat]
    have : z.a.2.1 ≤ 11 := z.ok.2.1.2
    have h1 := fun A : Held (lower 512 fp) => Early.ev_dot (E := E) (v := pair z.w A.w) (f := fun i => A.a ((2 * (z.a.2.2 % 256) + 1) * i % 512))
      (f' := fun i => z.a.1 (256 * z.a.2.1 + i)) (ev_fixed 256) (by omega) fun i l =>
        ev_pair (ev_at (n := 512) Ev.want Ev.wantCode (Nat.mod_lt _ (by omega))) (ev_at (n := 3100) Ev.want Ev.wantCode (by omega))
    rw [e]
    exact Ev.le (((fixed_made 512 powers le_rfl).spec E z.w).keep fun u p => h1 ⟨_, u, p⟩) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem ev_slot {x : ℕ → Fp} {b k : ℕ} (h : Ev E v (x, b, k) (_root_.Cost.both (lower 3100 fp) (_root_.Cost.both (upto 11) (sized 16))) c m) :
    Ev E v (slot x b k) fp (.comp slot_made.code c) (m + 15 * 2 ^ 16 + 1) := h.comp fun w e => slot_made.spec E ⟨(x, b, k), w, e⟩
theorem ev_range {f : ℕ → α} {r : _root_.Cost.Rep α} (n : ℕ) (h : ∀ i : Held (upto n), i.a < n → Ev E (pair v i.w) (f (n - 1 - i.a)) r c m) :
    Ev E v ((List.range n).map f) (many r n) (upToBy (.num n) (.num 0) (.pair (.comp c .fst) .snd))
      (n * (m + 4 + 2 * n.size + 17) + 1 + (n.size + 1) + 9) :=
  (ev_loop (f := fun k => ((List.range n).map f).drop (n - k)) (many r n) (ev_fixed n)
    (by rw [List.drop_eq_nil_of_le (by simp)]; exact evNil) fun i l u p => (((h i l).inRound.two (ev_snd p)).as fun _ ⟨_, _, e, a, b⟩ => by
      rw [e, List.drop_eq_getElem_cons (by simp; omega), show n - (i.a + 1) + 1 = n - i.a by omega]
      simp only [List.getElem_map, List.getElem_range, show n - (i.a + 1) = n - 1 - i.a by omega]
      exact (many.cons a b).le (by simp; omega)).le (by omega)).as fun _ u => by simpa using u
def byName (a : ℕ → β) (b : ℕ → ℕ → β) : Output → β
  | .key => a 0 | .keyMask => a 1 | .tieMask => a 2 | .seedCoin => a 3 | .quotient => a 4 | .testBits => a 5 | .checkCoin => a 6 | .blind => a 7
  | .part => a 8 | .pad => a 9 | .wideMask => a 10 | .nonce i => b 0 i | .cross i => b 1 i | .noise i => b 2 i
theorem ev_byName {a : ℕ → β} {b : ℕ → ℕ → β} {r : _root_.Cost.Rep β} (h : Ev E v a (_root_.Cost.table r) c m) (h' : Ev E v b (_root_.Cost.table (_root_.Cost.table r)) c' m') :
    Ev E v (byName a b) (_root_.Cost.table r) (.pair (.comp .fst c) c') (m + 1 + 1 + m' + 1) :=
  ((h.comp (e' := a) (r' := fun f w => ∀ k, r (f k) ((pair w (num 0)).get (num k).path)) fun w e => ⟨w.fst, 1, rfl, e, le_rfl⟩).two h').as
    fun _ ⟨w, w', e, g, g'⟩ x => by
      subst e
      have get_append : ∀ (p q : List Bool) (t : Val), t.get (p ++ q) = (t.get p).get q := fun p q => by
        induction p with
        | nil => exact fun _ => rfl
        | cons b p ih => exact fun t => ih _
      have e (a b : Val) : (pair w w').get (pair a b).path = (w'.get a.path).get b.path := by
        rw [path, List.cons_append, Val.get, get_append]; rfl
      cases x
      case nonce i => show r _ ((pair w w').get (pair (num 0) (num i)).path); rw [e]; exact g' 0 i
      case cross i => show r _ ((pair w w').get (pair (num 1) (num i)).path); rw [e]; exact g' 1 i
      case noise i => show r _ ((pair w w').get (pair (num 2) (num i)).path); rw [e]; exact g' 2 i
      all_goals exact g _
end MoulinMajority.Adaptive.Code.Replay
