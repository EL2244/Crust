import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Plan
import MoulinMajority.Counted.Proof.Forgery.RouteFun
/-! # Code that reads streams by chunks -/
open Cost
noncomputable section
set_option exponentiation.threshold 600
namespace MoulinMajority.Adaptive.OnBytes.Code.Chunk
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Circuits (UniformCell OnCells)
open MoulinMajority.Counted.Forgery (Tolls bytesOf far)
open MoulinMajority.Counted.Forgery.Route (askCode topCode ask_ex top_ex tolls_le slice size_slice byte_slice spreadCode spread_ev code_read pass pass_ev ev_cell cT cH feed)
open MoulinMajority.Counted.Programs (Routes ownPort)
open MoulinMajority.Counted.Programs.Code (each_fits code_bytes picked routed)
variable {Z : Type} {E : Library} {x s π g : ℕ} {t : Val}

/-- A chunk as one number. -/
def packed : Rep Counted.Chunk := fun a w => ∃ x, x.size ≤ 2 ^ 14 ∧ w = num x ∧ a = bytesOf (num x)
abbrev cellCode : Code := ap .add (ap .low (ap .shr (ap .get cT (ap .shr .snd (.num 5))) (ap .mul (ap .low .snd (.num 5)) cH)) cH) (ap .shl (.num 1) cH)
theorem cell_ev {w : Val} {j h : ℕ} (T : Ev E w () (fun _ u => u = t) cT 3) (J : Ev E w j (sized 30) .snd 1) (H : Ev E w h (sized 30) cH 5)
    (e : t.get (num (j / 2 ^ 5)).path = num x) (hx : x.size ≤ s) : Ev E w (slice x h (j % 2 ^ 5) + 1 * 2 ^ h) (sized (h + 3)) cellCode (2 * s + 3 * h + 600) := by
  have A := ev_cell (a := s + 1) T ((J.shr (ev_num 5 4)).as fun _ p => And.intro p.1 (p.2.trans (by decide))) e (Nat.lt_succ_of_le hx)
  have B := (J.low (ev_num 5 4)).tight (b := 6) (Nat.succ_le_succ (Nat.size_le.2 (Nat.mod_lt _ (by decide))))
  have C := (inferInstance : Ev E w (j % 2 ^ 5 * h) _ _ _)
  have D : Ev E w (slice x h (j % 2 ^ 5)) _ _ _ := ((A.shr C).low H).tight (b := h + 1) (Nat.succ_le_succ (size_slice ..))
  have F := (ev_num (E := E) (v := w) 1 2).shl H le_rfl
  exact ((inferInstance : Ev E w (slice x h (j % 2 ^ 5) + 1 * 2 ^ h) _ _ _).as fun _ p => And.intro p.1 (p.2.trans (by omega))).le (by omega)
abbrev cutCode : Code := .comp (pass cellCode) (.pair (.pair (.num (2 ^ 19)) (.num 512)) .id)
theorem block_eq (x : Fin (2 ^ 14) → ℕ) {j : ℕ} (l : j < 2 ^ 19) : num (slice (x (.ofNat _ (j / 2 ^ 5))) 512 (j % 2 ^ 5) + 1 * 2 ^ 512) =
    code (Stream.read (fun i => (bytesOf (num (x ⟨i / 2048, by omega⟩)) : Counted.Chunk) (.ofNat 2048 i)) (64 * j) 64) := by
  rw [MoulinMajority.Counted.Programs.Back.read_block _ l, ← code_bytes (k := 64) (Nat.size_le.1 (size_slice _ 512 _))]
  refine congrArg (fun f : Fin 64 → Fin 256 => code f) (funext fun i => Fin.ext ((byte_slice (h := 64) (by omega)).trans ?_))
  rw [show (⟨(64 * j + i) / 2048, by omega⟩ : Fin (2 ^ 14)) = .ofNat _ (j / 2 ^ 5) from Fin.ext (by simp only [Fin.val_ofNat]; omega)]
  exact congrArg (fun n => x (.ofNat _ (j / 2 ^ 5)) / 256 ^ n % 256) (by simp only [Fin.val_ofNat]; omega)
theorem cut_ev {v : Fin (2 ^ 14) → Counted.Chunk} (h : table packed v t) :
    Ev E t (fun i => v ⟨i / 2048, by omega⟩ (.ofNat 2048 i) : Stream) stream cutCode (2 ^ 34 + 2 ^ 31) := by
  choose x hx e e' using h
  obtain rfl := funext e'
  have A := pass_ev (E := E) (t := t) (n := 2 ^ 19) (h := 512) (P := fun j => slice (x (.ofNat _ (j / 2 ^ 5))) 512 (j % 2 ^ 5) + 1 * 2 ^ 512)
    (by decide +kernel) (by decide +kernel) fun j l w T J H =>
      cell_ev T J H (by have := e (.ofNat _ (j / 2 ^ 5)); rwa [show code (Fin.ofNat (2 ^ 14) (j / 2 ^ 5)) = num (j / 2 ^ 5) from
        congrArg num (Nat.mod_eq_of_lt (by omega))] at this) (hx _)
  have B := feed (T := fun (_ : Unit) w => w = t) (ev_num (E := E) (v := t) (2 ^ 19) 21 (by decide +kernel)) (ev_num 512 11) (c'' := .id) ⟨_, 1, rfl, rfl, le_rfl⟩ fun _ q => q ▸ A
  refine (B.as fun _ p => And.intro (p.1.trans (by decide +kernel)) fun j l => (p.2 j l).trans ?_).le (by decide +kernel)
  exact block_eq x l
theorem spread_head (hx : x.size ≤ 2 ^ 14) : Ev E (num x) (fun i => if i.val < 2048 then (bytesOf (num x) : Counted.Chunk) (.ofNat 2048 i) else 0 : Stream)
    heads (spreadCode 2 512) (2 ^ 16) :=
  ((spread_ev (a := 2 ^ 14 + 1) (by decide) (by decide) (by omega)).as fun _ p => And.intro (p.1.trans (by decide +kernel))
    fun j hj => (p.2 j (by omega)).trans (code_read (by omega) fun i e => by
      rw [if_pos (by omega)]; exact congrArg (fun n => x / 256 ^ n % 256) (Nat.mod_eq_of_lt (by omega))).symm).le (by decide +kernel)

abbrev shortCode (tag : ℕ) : Code := .comp (topCode 512) (.pair (.num tag) (.pair .id (.num 0)))
abbrev headCode (tag : ℕ) : Code := .comp (.comp (spreadCode 2 512) .snd) (.pair .id (.comp (askCode (2 ^ 14)) (.pair (.num tag) (.pair .id (.num 1)))))
abbrev wholeCode (tag : ℕ) : Code := .comp (.comp cutCode .snd) (.pair .id (times (.num (2 ^ 14)) (.num 0)
  (eachBody (.comp (askCode (2 ^ 14)) (.pair (.num tag) (.pair .fst (ap .add .snd (.num 1))))))))
variable [Flips E] [Tolls E g] {Y : Type} [Data Y] {tag : ℕ} {e : Z × Part → ℕ × Val} {z : Z} {y : Y} (he : ∀ p, e (z, p) = spot tag (y, p))
  (ht : tag < 256) (hs : (code y).size ≤ s)
include he ht hs
theorem short_ex (hπ : g * ((s + 60) / 1088 + 1) ≤ π) : Ex E 0 (ownPort (V := Parts Z) E e fun z => partOf z.2) (code y)
    (call (R := Parts Z) (z, .short)) (sized (α := Dig) 520) (shortCode tag) (2 * s + π + 2 ^ 12) := by
  have : tag.size ≤ 8 := Nat.size_le.2 ht
  have h := top_ex (E := E) (V := Parts Z) (d := fun z => partOf z.2) (r := sized (α := Dig) 520) (m := 512) (s := s + 30) (he .short)
    (show tag.size + 1 + ((code y).size + 1 + 1) + 1 ≤ _ by omega) (by decide) (tolls_le hπ)
    fun x hx => And.intro (code_bytes (k := 64) hx).symm (code_bytes (k := 64) hx ▸ (Small.out (α := Fin 64 → Fin 256) _).trans (by decide))
  exact (h.after (k := tag.size + 1 + 3 + 1) rfl).mono (fun _ _ => id) (by omega)
theorem chunk_ex (hπ : g * ((s + 60) / 1088 + 16) ≤ π) (j : Fin (2 ^ 14)) : Ex E 0 (ownPort (V := Parts Z) E e fun z => partOf z.2)
    (pair (num tag) (pair (code y) (num (j + 1)))) (call (R := Parts Z) (z, .chunk j)) packed (askCode (2 ^ 14)) (2 * s + π + 2 ^ 14 + 160) := by
  have : tag.size ≤ 8 := Nat.size_le.2 ht
  have : (j.val + 1).size ≤ 15 := Nat.size_le.2 (by omega)
  exact (ask_ex (E := E) (V := Parts Z) (d := fun z => partOf z.2) (m := 2 ^ 14) (s := s + 30) (he (.chunk j))
    (show tag.size + 1 + ((code y).size + ((j.val + 1).size + 1) + 1) + 1 ≤ _ by omega) (by decide) (tolls_le hπ)).mono (fun _ _ => id) (by omega)
theorem head_ex (hπ : g * ((s + 60) / 1088 + 16) ≤ π) : Ex E 0 (ownPort (V := Parts Z) E e fun z => partOf z.2) (code y)
    (Stored.head z) heads (headCode tag) (2 * s + π + 2 ^ 17) := by
  have : tag.size ≤ 8 := Nat.size_le.2 ht
  refine (((chunk_ex he ht hs hπ 0).after (k := tag.size + 1 + 4 + 1) rfl).mapThrough' (n' := 2 ^ 16 + 1 + 1) fun ⟨u, _, x, h, e₁, e₂⟩ => ?_).mono
    (fun _ _ => id) (by omega)
  subst e₁ e₂; exact evAfter (k := 1) (spread_head h) rfl
theorem whole_ex (hπ : g * ((s + 60) / 1088 + 16) ≤ π) : Ex E 0 (ownPort (V := Parts Z) E e fun z => partOf z.2) (code y)
    (Stored.whole z) stream (wholeCode tag) (2 ^ 14 * (2 * s + π) + 2 ^ 34 + 2 ^ 32) := by
  have : tag.size ≤ 8 := Nat.size_le.2 ht
  refine ((each_fits (b := 2 ^ 14 + 1) (r := packed) (n := 2 * s + π + 2 ^ 14 + 300) fun j => ?_).mapThrough' (n' := 2 ^ 34 + 2 ^ 31 + 1 + 1)
    fun w => evAfter (k := 1) (cut_ev w.ok.1) rfl).mono (fun _ _ => id) (by rw [show Nat.size (2 ^ 14) = 15 from rfl]; omega)
  have : j.val.size ≤ 14 := Nat.size_le.2 j.isLt
  exact ((chunk_ex he ht hs hπ j).after (k := tag.size + 1 + (1 + (1 + 2 + 1 + (j.val.size + Nat.size 1 + 1) + 1) + 1) + 1) rfl).mono
    (fun _ _ p => ⟨p, let ⟨_, h, e, _⟩ := p; e ▸ Nat.succ_le_succ h⟩) (by rw [Nat.size_one]; omega)
omit he hs

/-! ## The cells of the relay -/
abbrev byCell (tag : ℕ) (c : Code) : Code := Cost.pick .fst [Cost.pick (.comp .fst .snd) [shortCode tag, c, c] 0, c] 0
abbrev routeCode (tag : ℕ) : Code := Cost.pick .fst [.comp (byCell tag (headCode tag)) .snd, .comp (byCell tag (wholeCode tag)) .snd] 0
omit ht [Flips E] in
theorem pub_ex {Q α : Type} {R : Q → Type} {J : Port Q R} {p : Prog Q R α} {r : Rep α} {c c' : Code} {n : ℕ} {f : Fun} (k : ℕ) (h : (code f).fst = num k)
    (hc : [shortCode tag, c, c][k]? = some c') (H : Ex E 0 J (code (UniformCell.pub f)) p r c' n) (hk : k ≤ 2 := by decide) :
    Ex E 0 J (code (UniformCell.pub f)) p r (byCell tag c) (n + 128) := by
  have : k.size ≤ 2 := Nat.size_le.2 (by omega)
  have := Nat.mul_le_mul (show k + 1 ≤ 3 by omega) (show 3 + 3 * k.size + 6 ≤ 15 by omega)
  exact (picked 0 rfl rfl (Ex.pick (tag := .comp .fst .snd) (m := 3) (by exact congrArg (fun u => (pure (u, 3) : Cost.Run _)) h) hc H)).mono (fun _ _ => id) (by omega)
theorem cell_routes {β f f' : ℕ} (hf : 2 ^ 35 + 2 ^ 20 * g ≤ f) (hf' : 2 ^ 30 + 32 * β + far β g ≤ f') :
    Routes (V' := Parts UniformCell) E (cellPort β f f') Stored.way (spot tag) (fun z => partOf z.2) (routeCode tag) := by
  intro z v ⟨e, hs⟩
  cases e
  have b : 2 * (big β + 2 ^ 13) + far β g + 2 ^ 18 ≤ f' := by unfold big; linarith only [hf']
  have near (a : ℕ) (h : a ≤ 16 := by decide) : g * ((2 ^ 15 + 60) / 1088 + a) ≤ g * 64 := tolls_le le_rfl
  have away (a : ℕ) (h : a ≤ 16 := by decide) : g * ((big β + 2 ^ 13 + 60) / 1088 + a) ≤ far β g := tolls_le le_rfl
  rcases z with ⟨_ | _, (y | ⟨w, y⟩ | ⟨key, w, y⟩) | x⟩ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hs
  · exact routed (f := f') (picked 0 rfl rfl ((pub_ex 0 rfl rfl (short_ex (fun _ => rfl) ht hs (away 1))).after (k := 1) rfl)) (by linarith only [b, hf])
  · exact routed (f := f') (picked 0 rfl rfl ((pub_ex 1 rfl rfl (head_ex (fun _ => rfl) ht hs (away 16))).after (k := 1) rfl)) (by linarith only [b, hf])
  · exact routed (f := f') (picked 0 rfl rfl ((pub_ex 2 rfl rfl (head_ex (fun _ => rfl) ht hs (away 16))).after (k := 1) rfl)) (by linarith only [b, hf])
  · exact routed (f := f') (picked 0 rfl rfl ((picked 1 rfl rfl (head_ex (fun _ => rfl) ht hs (away 16))).after (k := 1) rfl)) (by linarith only [b, hf])
  · exact routed (f := f) (picked 1 rfl rfl ((pub_ex 0 rfl rfl (short_ex (fun _ => rfl) ht hs (near 1))).after (k := 1) rfl)) (by linarith only [b, hf])
  · exact routed (f := f) (picked 1 rfl rfl ((pub_ex 1 rfl rfl (whole_ex (fun _ => rfl) ht hs (near 16))).after (k := 1) rfl)) (by linarith only [b, hf])
  · exact routed (f := f) (picked 1 rfl rfl ((pub_ex 2 rfl rfl (whole_ex (fun _ => rfl) ht hs (near 16))).after (k := 1) rfl)) (by linarith only [b, hf])
  · exact routed (f := f) (picked 1 rfl rfl ((picked 1 rfl rfl (whole_ex (fun _ => rfl) ht hs (near 16))).after (k := 1) rfl)) (by linarith only [b, hf])
omit [Flips E] in
theorem size_route : (routeCode tag).size ≤ 2 ^ 14 := (by decide +kernel : ∀ tag < 256, (routeCode tag).size ≤ 2 ^ 14) tag ht
omit ht
theorem _root_.MoulinMajority.Adaptive.OnBytes.Code.cellRoutes : CellRoutes :=
  ⟨routeCode 20, fun _ _ _ _ _ _ _ _ _ h h' => cell_routes (by decide) h h', size_route (by decide)⟩
end MoulinMajority.Adaptive.OnBytes.Code.Chunk
