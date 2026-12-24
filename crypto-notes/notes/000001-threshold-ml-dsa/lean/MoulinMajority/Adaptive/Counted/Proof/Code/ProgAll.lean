-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.ProgAll`.
import MoulinMajority.Adaptive.Counted.Proof.Code.ProgJudge
import MoulinMajority.Counted.Proof.Programs.AlgTab
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
namespace MoulinMajority.Adaptive.Code.Replay
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Function
open Cost.Data (code)
variable {α β γ : Type} {E : Library} {v u u' : Val} {c c' c'' : Code} {m m' m'' n d d' N M : ℕ}

def capped [Zero α] (M : ℕ) (r : _root_.Cost.Rep α) : _root_.Cost.Rep (ℕ → α) := fun f w => table r f w ∧ ∀ i, M ≤ i → f i = 0
section
variable [Zero α] {r r' : _root_.Cost.Rep α} {f : ℕ → α}
scoped instance [h : _root_.Cost.Sub r r'] [e : Le M N] : _root_.Cost.Sub (capped M r) (capped N r') :=
  ⟨fun _ _ g => ⟨fun i => h.out _ _ (g.1 i), fun i l => g.2 i (e.out.trans l)⟩⟩
scoped instance (priority := 430) [h : Ev E v f (capped M r) c m] : Ev E v f (table r) c m := h.as fun _ g => g.1
scoped instance [h : Blank r 0] : Blank (capped M r) 0 := ⟨fun _ => (get_zero _).symm ▸ h.out, fun _ _ => rfl⟩
theorem capped.update {w x : Val} {y : α} (h : capped n r f w) (h' : r y x) :
    capped (n + 1) r (_root_.Function.update f n y) (w.put (num n).path x) := ⟨fun j => by
  show r _ ((w.put (num n).path x).get (num j).path)
  rw [get_put]
  by_cases e : j = n
  · subst e; rw [if_pos rfl, update_self]; exact h'
  · rw [if_neg fun g => e (Val.num.inj g), update_of_ne e]; exact h.1 j,
  fun j l => by rw [update_of_ne (by omega)]; exact h.2 j (by omega)⟩
theorem ev_capped [i : Blank r 0] (hn : Ev E v n (upto M) c' m')
    (h : ∀ i : Held (upto M), i.a < n → Ev E (pair v i.w) (f i.a) r c m) (h0 : ∀ i, n ≤ i → f i = 0) :
    Ev E v f (capped M r) (fill c' c) (M * (m + 4 * M.size + 28) + m' + 10) :=
  (ev_table hn h fun j l => (h0 j l).symm ▸ i.out).as fun _ u => ⟨u, fun j l => h0 j (hn.most.trans l)⟩
end

theorem Lifted.all [Zero α] {p : ℕ → Program Moulin.Fp α} {r : _root_.Cost.Rep α} [i : Blank r 0] (hM : M < 2 ^ 20) (hn : Ev E v n (upto M) c' m')
    (h : ∀ i : Held (upto M), Lifted E (pair v i.w) (p i.a) r c m d) :
    Lifted E v (MoulinMajority.Adaptive.all n p) (capped M r) (upToBy (.comp c' .fst)
          (.pair (.num 1) (.pair (.pair (.num 1) (.pair (.num 0) (.comp .fst ss))) (.comp .snd ss)))
          (.comp (besideCode c (ap .put fs (.pair sf ss)))
            (.pair (.pair (.pair (.comp .fst ff) sf) (.pair (.comp .fst (.comp .snd ff)) (.comp fs (.comp .snd ff)))) .snd)))
          (M * (m + 350) + m' + 40) (M * d) := ⟨fun N g z => by
  have hs : M.size ≤ 20 := Nat.size_le.2 hM
  refine (Ev.upToBy (x := ()) (r := fun _ w => w = pair (num 1) (pair (pair (num 1) (pair (num 0) z.w.snd.fst)) z.w.snd.snd))
    (m := m + 290) (m' := 19) (fun j => halt (capped j r) (N + j * d) (go z.a.1.1 z.a.1.2 (MoulinMajority.Adaptive.all j p) z.a.2.1 z.a.2.2))
    hn.inRound ⟨_, _, rfl, rfl, le_rfl⟩ (fun _ e => e ▸ ⟨rfl, ⟨rfl, (inferInstance : Blank (capped 0 r) 0).out, z.ok.2.1⟩,
      z.ok.2.2.le (by omega)⟩) (fun j e s u => ?_)
    fun _ => halt.mono (fun _ _ q => ⟨q.1, fun j l => q.2 j (hn.most.trans l)⟩)
      (Nat.add_le_add_left (Nat.mul_le_mul_right d hn.most) N)).le (n := M * (m + 350) + m' + 40) (by
      have := Nat.mul_le_mul_left M (show m + 290 + 2 * M.size + 17 ≤ m + 350 by omega); omega)
  have l := e.trans_le hn.most
  have := Nat.mul_le_mul_right d (show j + 1 ≤ M from l)
  have := Nat.size_le_size l.le
  rw [go_all_succ, Nat.add_mul, one_mul, ← Nat.add_assoc] at *
  refine Ev.le (Ev.as (Ev.shift (m := 29) rfl (ev_beside (g := fun a b => update a j b) (r'' := capped (j + 1) r) (m' := 56)
    (h ⟨j, num j, rfl, l.le⟩) (fun y => ⟨_, 3 + (3 + 3 + 1) + 1 + 2 * (j.size + 1) + 1, rfl, y.ok.1.update y.ok.2, by omega⟩)
    (by omega) ⟨(z.a.1, z.a.2.1), pair z.w.fst z.w.snd.fst, z.ok.1, z.ok.2.1⟩ ⟨_, s, u⟩)) fun _ => id) (by omega)⟩
end MoulinMajority.Adaptive.Code.Replay
