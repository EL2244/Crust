import Rime.Counted.Proof.Kem.Base
import Rime.Counted.Proof.Protocol.Call
import Rime.Counted.Proof.Samplers.Stub
import Rime.Counted.Proof.Signing.Rep
import Rime.Counted.Witness.Proof.Code
open Cost Rime.Counted.Kem Rime.Counted.Witness
noncomputable section
set_option synthInstance.maxSize 2000
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
namespace Rime.Counted.KeyBox
open Classical Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog)
open Cost.Data (code)
variable {x : Caps} {E : Library} {φ : Fees} {v w : Val} {α β : Type} {a b k m m' n : ℕ} {c c' : Code}

theorem rowed (E : Library) [h : Lends E x φ] : Kem.Fair x := Kem.Lends.fair h
theorem parts_le [h : Kem.Fair x] : (pieceSets x.G).length ≤ 10 :=
  (Costs.parts_length x.G).trans ((by decide : ∀ ρ ∈ Rime.rows, ρ.n.choose (ρ.t - 1) ≤ 10) _ h.row)
theorem width_le [Kem.Fair x] : x.G.width ≤ 15 := Nat.add_le_add parties_le parts_le
theorem led_le [Kem.Fair x] (j : Party x.G) : (dealtBy j).length ≤ 10 := (List.length_filter_le ..).trans parts_le
theorem held_le [Kem.Fair x] (j : Party x.G) : (held j).length ≤ 10 := (List.length_filter_le ..).trans parts_le
theorem sent_le [Kem.Fair x] (i j : Party x.G) : (sent i j).length ≤ 10 := (List.length_filter_le ..).trans (led_le i)

abbrev party : Cost.Rep (Party x.G) := sized 4
abbrev key : Cost.Rep Key := sized 258
abbrev dig : Cost.Rep Dig := sized 514
abbrev matrix : Cost.Rep Mat := sized 192073
theorem below_size {i : ℕ} (h : i < 2 ^ b) : (code i).size ≤ b + 1 := Nat.succ_le_succ (Nat.size_le.2 h)
instance : Cost.Small Key 258 := ⟨fun y => (b_size y).le⟩
instance : Cost.Small Dig 514 := ⟨fun y => (b_size y).le⟩
instance : Cost.Small Seed 386 := ⟨fun y => (b_size y).le⟩
instance : Cost.Small (B 1568) 12546 := ⟨fun y => (b_size y).le⟩
instance : Cost.Small (B 2592) 20738 := ⟨fun y => (b_size y).le⟩
instance : Cost.Small (Fin 64) 7 := ⟨fun y => below_size (b := 6) y.2⟩
instance : Cost.Small (Vec 6 Fq) 38401 := ⟨Cost.Met.vec_size⟩
instance : Cost.Small Mat 192073 := ⟨Cost.Met.mat_size⟩
instance : Cost.Small Rime.Wide 38401 := ⟨fun y => Cost.Met.fun_size (b := 24) y fun i => below_size (y i).2⟩
section
variable [Kem.Fair x]
instance : Cost.Small (Party x.G) 4 := ⟨fun i => below_size (b := 3) (i.2.trans_le (parties_le.trans (by decide)))⟩
instance [Cost.Data α] [h : Cost.Small α b] [e : Is (5 * (b + 1) + 1) k] : Cost.Small (Party x.G → α) k := ⟨fun f => e.out ▸
  (Cost.Met.fun_size f fun i => h.out _).trans (by have := parties_le (x := x); gcongr)⟩
instance [Cost.Data α] [h : Cost.Small α b] [e : Is (10 * (b + 1) + 1) k] : Cost.Small (PieceSet x.G → α) k := ⟨fun f => e.out ▸
  (Cost.Met.list_size (l := (pieceSets x.G).map f) fun y _ => h.out y).trans (by
    have := parts_le (x := x); rw [List.length_map]; gcongr)⟩
end
theorem tight [Cost.Data α] [s : Cost.Small α b] {y : α} (e : w = code y) : sized b y w := ⟨e, e ▸ s.out y⟩
theorem ev_tight [Cost.Data α] [s : Cost.Small α b] {y : α} (h : Ev E v y (sized a) c m) : Ev E v y (sized b) c m := h.as fun _ e => tight e.1

def fixed (b : ℕ) (w : Val) : Code := if w.size ≤ b then quote w else .num 0
instance : Sized (fixed b w) (b + 1) := ⟨by unfold fixed; split_ifs with h; exacts [size_quote w ▸ h.trans b.le_succ, b.succ_pos]⟩
theorem ev_fixed [Cost.Data α] (y : α) (h : (code y).size ≤ b) : Ev E v y (sized b) (fixed b (code y)) b :=
  ⟨_, _, by rw [fixed, if_pos h]; exact run_quote .., ⟨rfl, h⟩, h⟩
abbrev atParty [Cost.Data α] (b : ℕ) (f : Party x.G → α) (c : Code) : Code :=
  .comp .fst (.comp (.loop past) (.pair c (fixed (5 * (b + 1) + 1) (code f))))
theorem ev_cell [Kem.Fair x] [Cost.Data α] {f : Party x.G → α} (hb : ∀ i, (code (f i)).size ≤ b) {i : Party x.G} (h : Ev E v i (sized a) c m)
    (h' : Ev E v f (sized k) c' m') : Ev E v (f i) (sized b) (.comp .fst (.comp (.loop past) (.pair c c'))) (m + m' + 65) := by
  have := parties_le (x := x)
  have A : Ev E v (List.ofFn f) (many (sized b) 5) _ _ := h'.as fun _ e => e.1 ▸ (many_code fun y u => ⟨rfl, by
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' ..).1 u; exact hb i⟩).le (by simpa)
  have I : Ev E v i.val (sized 4) c m := (ev_tight h).as fun _ => id
  have l : i.val < (List.ofFn f).length := by simp
  have : Ev E v (List.ofFn f)[i.val] (sized b) _ _ := inferInstance
  rw [List.getElem_ofFn] at this
  exact this.le (by omega)
theorem ev_party [Kem.Fair x] [Cost.Data α] (f : Party x.G → α) (hb : ∀ i, (code (f i)).size ≤ b) {i : Party x.G} (h : Ev E v i (sized a) c m) :
    Ev E v (f i) (sized b) (atParty b f c) (m + 5 * b + 71) :=
  have := parties_le (x := x)
  (ev_cell hb h (ev_fixed f ((Cost.Met.fun_size f hb).trans (show _ ≤ 5 * (b + 1) + 1 by gcongr)))).le (by omega)
theorem ten {n : ℕ} (h : n ≤ 10) : (code n).size ≤ 5 := below_size (b := 4) (by omega)
section
variable [Lends E x φ]
instance : Ev E v x.dl party (fixed 4 (code x.dl)) 4 := have := rowed E; ev_fixed _ (Small.out _)
instance : Ev E v x.W.h party (fixed 4 (code x.W.h)) 4 := have := rowed E; ev_fixed _ (Small.out _)
instance : Ev E v x.U (sized 6 : Cost.Rep (PieceSet x.G)) (fixed 6 (code (α := PieceSet x.G) x.U)) 6 := have := rowed E; ev_fixed (α := PieceSet x.G) _ (Small.out _)
instance : Ev E v x.W.qRun (sized 257) (fixed 257 (num x.W.qRun)) 257 := ev_fixed _ (below_size (rowed E).few)
instance : Ev E v ((dealtBy (G := x.G) x.dl).idxOf x.U) (sized 5) (fixed 5 (num ((dealtBy (G := x.G) x.dl).idxOf x.U))) 5 :=
  have := rowed E; ev_fixed _ (ten (List.idxOf_le_length.trans (led_le _)))
instance : Ev E v (parties x.G) (many party 5) (fixed 26 (code (parties x.G))) 26 := have := rowed E
  have l : (parties x.G).length ≤ 5 := by simpa [parties] using parties_le
  (ev_fixed _ ((Cost.Met.list_size _ fun y _ => Small.out y).trans (by omega))).as fun _ e =>
    e.1 ▸ (many_code fun y _ => tight rfl).le l
variable {i j : Party x.G} [h : Ev E v j (sized a) c m]
instance : Ev E v (x.U ∈ sent (G := x.G) x.dl j) (sized 2) (atParty 2 (fun j => x.U ∈ sent (G := x.G) x.dl j) c) (m + 5 * 2 + 71) :=
  have := rowed E; ev_party (fun j => x.U ∈ sent (G := x.G) x.dl j) (fun _ => Small.out _) h
instance : Ev E v (dealtBy j = []) (sized 2) (atParty 2 (fun j : Party x.G => dealtBy j = []) c) (m + 5 * 2 + 71) :=
  have := rowed E; ev_party (fun j : Party x.G => dealtBy j = []) (fun _ => Small.out _) h
instance : Ev E v (sent (G := x.G) x.dl j).length (sized 5) (atParty 5 (fun j => (sent (G := x.G) x.dl j).length) c) (m + 5 * 5 + 71) :=
  have := rowed E; ev_party (fun j => (sent (G := x.G) x.dl j).length) (fun _ => ten (sent_le ..)) h
instance : Ev E v (slot (G := x.G) x.U x.dl j) (sized 5) (atParty 5 (slot (G := x.G) x.U x.dl) c) (m + 5 * 5 + 71) :=
  have := rowed E; ev_party (slot (G := x.G) x.U x.dl) (fun _ => ten (List.idxOf_le_length.trans (sent_le ..))) h
instance : Ev E v (32 * secretLength j) (sized 10) (atParty 10 (fun j : Party x.G => 32 * secretLength j) c) (m + 5 * 10 + 71) :=
  have := rowed E; ev_party (fun j : Party x.G => 32 * secretLength j) (fun j => below_size (b := 9) (by
    have := parties_le (x := x); have := held_le j; change 32 * (1 + (x.ρ.n - 1) + _) < _; omega)) h
instance : Ev E v (number j) (sized 4) (ap .add c (.num 1)) (m + 10) := have := rowed E
  have I : Ev E v j.val (sized 4) c m := (ev_tight h).as fun _ => id
  (show Ev E v (j.val + 1) _ _ _ from inferInstance).mono (fun _ e => ⟨e.1, e.1 ▸ below_size (b := 3) (by
    have := parties_le (x := x); have : j.val < x.ρ.n := j.2; omega)⟩) (by omega)
variable [h' : Ev E v i (sized b) c' m']
instance (priority := 900) : Ev E v (sent i j).length (sized 5)
    (.comp .fst (.comp (.loop past) (.pair c (atParty 31 (fun i j : Party x.G => (sent i j).length) c')))) (m + (m' + 5 * 31 + 71) + 65) :=
  have := rowed E; have := parties_le (x := x)
  ev_cell (f := fun j => (sent i j).length) (fun _ => ten (sent_le ..)) h (ev_party (b := 31) (fun i j : Party x.G => (sent i j).length)
    (fun i => (Cost.Met.fun_size _ fun _ => ten (sent_le ..)).trans (by change x.ρ.n * _ + 1 ≤ _; omega)) h')
end
end Rime.Counted.KeyBox
