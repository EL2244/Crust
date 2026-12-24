import Cost.Proof.EachServe
import Cost.Proof.Switch
import Rime.Counted.Proof.Bytes.Defs
import Rime.Counted.Proof.Chain.Stub
import Rime.Counted.Proof.Library.Programs.LawCodeBase
import Rime.Counted.Witness.Proof.Code
open Cost
noncomputable section
set_option maxRecDepth 20000
namespace Rime.Counted.Strings
open Classical Common Cost.Val
open Rime
open Common (Bytes Prog call unif)
open Cost.Data (code)
open Rime.Counted.Library.Programs (keeping Routes)
variable {x : Caps} {E : Library} {φ : Fees}

theorem bytesOf_code {n : ℕ} (d : B n) : Library.Tables.bytesOf (code d) = d := funext fun i => Fin.ext (by
  have := pack_byte (y := List.ofFn d) (k := i) (by simp)
  change pack (List.ofFn d) / 256 ^ i.val % 256 = _
  rw [pow8]; exact this.trans (by simp [List.getD_eq_getElem?_getD]))
theorem via_self {Q α : Type} {R : Q → Type} (p : Prog Q R α) : (p.via fun z => call z) = p := by
  induction p with
  | ret => rfl
  | draw l k ih => exact congrArg _ (funext ih)
  | ask z k ih => exact congrArg _ (funext ih)
abbrev cellKeep : Code := ap .add (.comp (.keep 1) (.comp .snd .snd)) (ap .shl (.num 1) (.comp .snd (.comp .snd .snd)))
abbrev holder : Code := pick (.comp .fst .snd) [.id, cellKeep, .comp (.keep 2) (.comp .snd .snd), .comp (.keep 3) (.comp .snd .snd)] 0
variable (θ : Ghost x) (t : Val)
theorem holder_at {p : Piece} {k f : ℕ} {key : Val} {c : Code} (hk : k ≤ 3)
    (hc : [Code.id, cellKeep, .comp (.keep 2) (.comp .snd .snd), .comp (.keep 3) (.comp .snd .snd)][k]? = some c)
    (H : Sim 0 (keeping E (pieceAt θ) (pieceOf x.L)) (fun a (y : Val × ℕ) g => pieceReply x.L p a y.1 ∧ y.2 + g + 67 ≤ f) (call p)
      (run E c (pair t (pair (num k) key)))) :
    Sim 0 (keeping E (pieceAt θ) (pieceOf x.L)) (fun a (y : Val × ℕ) g => pieceReply x.L p a y.1 ∧ y.2 + g + 7 ≤ f) (call p)
      (run E holder (pair t (pair (num k) key))) :=
  Sim.pick (k := k) (m := 3) rfl hc (fun e he => H.right e he) fun _ _ _ d hd ⟨a, b⟩ => ⟨a, by
    have := Nat.mul_le_mul (show k + 1 ≤ 4 by omega) (show 3 + 3 * k.size + 6 ≤ 15 by have : k.size ≤ 2 := Nat.size_le.2 (by omega); omega)
    simp only; omega⟩
theorem stream_kept {n j f : ℕ} {p : Piece} {key : Val} {r : _root_.Cost.Rep (p.Ans x.L)} (e : pieceAt θ p = (j, key)) (hl : E.law j key = (unif (B n)).map code)
    (hr : ∀ d : B n, r (pieceOf x.L p (code d)) (code d)) (hf : E.fee j key + 2 * key.size + E.toll (.inr (j, key)) + 71 ≤ f) :
    Sim 0 (keeping E (pieceAt θ) (pieceOf x.L)) (fun a (y : Val × ℕ) g => r a y.1 ∧ y.2 + g + 67 ≤ f) (call p)
      (run E (.comp (.keep j) (.comp .snd .snd)) (pair t (pair (num j) key))) := by
  refine .ask (u := .inr (j, key)) (congrArg Sum.inr e.symm) fun a u ⟨ha, hu⟩ => ?_
  rw [e, hl] at hu
  obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
  exact .ret ⟨ha ▸ hr d, by simp only [keeping, e, Val.snd]; omega⟩
theorem holder_vias [L : Lends E x φ] (T : Tolls E φ) (a : ℕ) :
    Vias E 0 (piecePort θ a (kept φ)) (keeping E (pieceAt θ) (pieceOf x.L)) t (fun p => call p) holder := by
  have l := Witness.reach_le x L.row
  refine ⟨fun p u ⟨hu, _, fit⟩ => ?_, fun _ _ h => nomatch h.1⟩
  obtain rfl := Sum.inl.inj hu
  have three (key : Val) : E.fee 3 key + 2 * key.size + E.toll (.inr (3, key)) + 71 ≤
      pieceFee (kept φ) (3, key) := by
    have := (L.str key).2; have := T.1 key
    change _ ≤ φ.big + 2 ^ 23 + 2 ^ 6 + (φ.bit + 2) * key.size
    rw [add_mul]; omega
  cases p with
  | str y => exact holder_at θ t (k := 3) le_rfl rfl (stream_kept θ t rfl (L.str _).1 (fun d => congrArg code (bytesOf_code d).symm) (three _))
  | long k => exact holder_at θ t (k := 3) le_rfl rfl (stream_kept θ t rfl (L.str _).1 (fun d => congrArg code (bytesOf_code d).symm) (three _))
  | xof y =>
    refine holder_at θ t (k := 2) (by decide) rfl (stream_kept θ t rfl (L.xof _).1 (fun d => congrArg code (bytesOf_code d).symm) ?_)
    have := (L.xof (code y)).2; have := T.2.1 (code y)
    change E.fee 2 (code y) + 2 * (code y).size + E.toll (.inr (2, code y)) + 71 ≤ φ.call + 2 ^ 14 + (φ.bit + 2) * (code y).size
    rw [add_mul]; omega
  | bits k n =>
    refine holder_at θ t (k := 1) (by decide) rfl (.ask (u := .inr (1, pair k (num (8 * n)))) rfl fun a u ⟨ha, hu⟩ => ?_)
    change u ∈ (E.law 1 (pair k (num (8 * n)))).support at hu
    rw [(L.bits _).1] at hu
    obtain ⟨i, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
    have lt : i.val < 2 ^ (8 * n) := i.isLt
    have fit : n < 2 ^ 16 := fit
    have s₁ := Nat.size_le.2 lt
    have s₂ : (8 * n).size ≤ 19 := Nat.size_le.2 (by omega)
    have := T.2.2 k n (by omega)
    refine .ret ⟨ha ▸ (Library.Programs.Code.code_bytes lt).symm, ?_⟩
    change _ ≤ (8 * n / 1088 + 2) * (φ.cell + 2 ^ 13) + (φ.bit + 2) * k.size
    rw [show 8 * n / 1088 = n / 136 by omega, mul_add, add_mul φ.bit]
    simp only [keeping, pieceAt, Val.fst, Val.snd, Val.nat, Val.size, (L.bits _).2, one_mul, Nat.size_pow, Nat.size_one]; omega
theorem pays_kept (φ : Fees) : Pays (way wayRates wayCell φ) (kept φ) := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩ <;> dsimp only [way, Rates.at, Price.at, wayRates, wayCell, kept] <;> omega
theorem keep_way {Z : Type} {V : Z → Type} {s : ℕ} {W : Ghost x → Fees → Port Z V} {route : (z : Z) → Own x (V z)}
    (h : Made s fun c => ∀ E φ [Lends E x φ] θ t, Pays φ t → Ways E (W θ φ) (piecePort θ (most x φ) t) route c) :
    Way x W route (s + 2 ^ 8) wayRates wayCell := by
  refine ⟨.comp (.comp .fst (.serve h.code (viaHost holder))) (.pair .id (.num 0)), fun E φ L T θ z v hc => ?_, ?_⟩
  · have S : ∀ E φ [Lends E x φ] θ t, Pays φ t → Ways E (W θ φ) (piecePort θ (most x φ) t) route h.code := h.spec
    have k := Sim.via (holder_vias (L := L) θ (num 0) T _) (@S E (way wayRates wayCell φ) { L.rates wayRates with long := (L.rates wayRates).long } θ _
      (pays_kept φ) z v hc)
    rw [via_self] at k
    refine k.right _ ?_
    rintro a y e ⟨w, g, ⟨p, q⟩, e₁, e₂⟩
    exact ⟨e₁ ▸ p, by simp only [Nat.size_zero]; omega⟩
  · have : h.code.size ≤ s := Sized.out
    have : holder.size ≤ 100 := by decide +kernel
    simp only [Code.size, Nat.size_zero]; omega
end Rime.Counted.Strings
