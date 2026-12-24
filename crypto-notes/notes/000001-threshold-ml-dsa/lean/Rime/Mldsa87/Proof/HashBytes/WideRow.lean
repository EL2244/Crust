import Rime.Mldsa87.Proof.Bound.RowKey
import Rime.Mldsa87.Proof.HashBytes.WideShape
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Wide
open Classical Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.Keygen
open Common.Hop (Flat)
open Rime.Bound (steps_mark made_pair made_signer even flat_laws flat_none)
variable {G : Setting} {T : Signer G}
section
variable {I Q α I' Q' α' D : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {o o'} {data : L.σ → D}
theorem made_idle {fits c w j} (j' : ℕ) (h : Shaped L o o' data fits c w j False) : Shaped L o o' data fits c w j' False :=
  let ⟨a, Inv, r, s, f, _⟩ := h; ⟨a, Inv, r, s, f, False.elim⟩
end
theorem leads_mat (T : Signer G) (j : ℕ) : ShapedAbove (toMat T) mark Call.isOra (fun _ => ()) (fun _ => True) (· + 1) 1 1 j False :=
  ⟨_, _, narrow_reads fun _ => rfl, narrow_steps _ _ fun _ _ => Bool.toNat_le _, narrow_steps _ _ fun _ _ => Bool.toNat_le _,
    fun _ _ => trivial, False.elim⟩
theorem rec_reads (T : Signer G) : (Whole.toRec T).Reads Call.isOra Call.isOra (fun _ => ()) (fun _ x => .ask (.inl x) .ret) id :=
  ⟨fun s x o => (by cases x <;> first | rfl | cases o), fun _ x k o => ⟨o, le_rfl, fun _ => trivial⟩⟩
variable (C : Whole.Coding T) (whole : Bool)
theorem wide_own (c) (n : ℕ) (e : ∀ x h, ¬ Call.isOra x → Bool.toNat (c (.inl (.send x h))) ≤ n) :
    (toWide C whole).Steps (hashes C) c (fun _ => True) n := by
  refine ⟨fun _ => trivial, fun x s u _ => ?_, fun _ _ _ => trivial⟩
  rcases x with p | ⟨(y | rho) | ⟨x, f⟩, h⟩
  · exact (u rfl).elim
  · exact (u rfl).elim
  · exact (u rfl).elim
  · exact ⟨e x _ (by cases x <;> first | exact f.elim | exact Bool.false_ne_true), fun _ => trivial⟩
theorem leads_wide (j : ℕ) : ShapedAbove (toWide C whole) (hashes C) mark (fun _ => ()) (fun _ => True) (weight whole) 0 1 j False :=
  ⟨_, _, wide_reads C whole, wide_own C whole _ 0 fun x _ u => by change (Call.isOra x).toNat ≤ 0; simp [u],
    wide_own C whole _ 1 fun _ _ _ => Bool.toNat_le _, fun _ _ => trivial, False.elim⟩
variable (tl : Tools) (ls : Lasts)
include tl ls
section
variable {I Q α D : Type} {R : Q → Type}
  {L : Layer (Party G → Option G.W.identity.VK) (Ask.Reply (Call.Reply (T := T)) (ok := Plain)) (Forgery G) I R α} {o : Q → Bool}
  {data : L.σ → D} {fits : D → Prop} {c : ℕ → ℕ} {w j : ℕ}
theorem made_behind (h : Shaped L mark o data fits c w j False) : Shaped ((toWide C whole).comp L) (hashes C) o
    (fun s => ((), data s.2)) (fits ·.2) (fun k => weight whole (c k)) (2 * w) j False :=
  made_idle j ((Shaped.comp' tl ls le_rfl (leads_wide C whole 1) (made_idle 1 h)).mono (by omega) fun _ d => d.2)
theorem behind {F : Attacker T → I → Prog Q R α} {k : ℕ} (h : Shaped L mark o data fits c w j False) (hF : ∀ A, F A = L.run A)
    (hc : c 1 = k) : Behind C whole L o F data fits k w :=
  (made_behind C whole tl ls h).solver'' tl ls (fun A => by rw [hF, tl.composes]) (congrArg (weight whole) hc)
end
theorem rowsKey (kem : KemShape) (prf : PrfShape) {C' ld w} (h : Keygen.Fit T C' ld w) (r : ℕ) : RowsKey C whole w C' ld r := by
  obtain ⟨a, b, d⟩ := Shell.eufShape G T C' ld w h
  refine ⟨fun i => ?_, fun c j i => ?_, fun c i => ?_, fun i => ?_⟩
  · refine behind C whole tl ls ((Shaped.comp' tl ls (j := 2) one_le_two (leads_mat T 2) (Shaped.comp' tl ls one_le_two (fits := fun _ => True)
      ⟨_, _, a, b, d, fun _ _ => trivial, False.elim⟩ (made_signer G.W.identity i 2))).mono (by simp; omega) fun _ _ => trivial) (fun A => ?_) rfl
    rw [tl.composes, tl.composes]
  · have b := (kem G T c C' ld w r (fun _ => true) h).2
    refine behind C whole tl ls ((Shaped.comp' tl ls (j := 2) one_le_two (leads_mat T 2) (Shaped.comp' tl ls one_le_two (fits := fun _ => True)
      ⟨_, _, (kem G T c C' ld w r _ h).1, steps_mark _ b, steps_mark _ b, fun _ _ => trivial, False.elim⟩
      (made_pair G.W.kem _ j i 2))).mono (by simp; omega) fun _ _ => trivial) (fun A => ?_) rfl
    rw [tl.composes, tl.composes, tl.composes]
  · obtain ⟨Inv, f, b⟩ := (prf G T c C' ld w r (fun _ => true) h).2
    refine behind C whole tl ls ((Shaped.comp' tl ls (j := 2) one_le_two (leads_mat T 2) (Shaped.comp' tl ls one_le_two (fits := (·.Fits ld))
      ⟨_, _, (prf G T c C' ld w r _ h).1, steps_mark _ b, steps_mark _ b, f, False.elim⟩
      (Bound.made_prf G.W.prf i 2))).mono (w' := 4 * (work G w * (work G w + 2)) + 3) (by simp only [max_self]; omega)
      fun _ d => d.2.1) (fun A => ?_) rfl
    rw [tl.composes, tl.composes, tl.composes]
  · have s (c : Call T ⊕ Empty → Bool) (n) (e : ∀ x, ¬ x.isOra → (c (.inl x)).toNat ≤ n) :
        (Whole.toRec T).Steps Call.isOra c (fun _ => True) n :=
      ⟨fun _ => trivial, fun x s o _ => by cases x <;> exact ⟨e _ o, fun _ => trivial⟩, fun _ _ _ => trivial⟩
    refine behind C whole tl ls ((Shaped.comp' tl ls (j := 2) one_le_two (leads_mat T 2) ((Shaped.comp' tl ls one_le_two
      (fits := fun _ => True) ⟨_, _, rec_reads T, s _ 0 fun x o => by change x.isOra.toNat ≤ 0; simp [o],
        s _ 1 fun _ _ => Bool.toNat_le _, fun _ _ => trivial, False.elim⟩
      ((Shaped.comp' tl ls one_le_two (fits := fun _ => True) ⟨_, _, a, b, d, fun _ _ => trivial, False.elim⟩ (made_signer G.W.identity i 2)).mono
        (w' := work G w) (fits' := fun _ => True) (by simp) fun _ _ => trivial)).mono (w' := 2 * work G w) (fits' := fun _ => True)
        (by simp) fun _ _ => trivial)).mono (by simp; omega) fun _ _ => trivial) (fun A => ?_) rfl
    rw [tl.composes, tl.composes, tl.composes]
omit ls in
theorem sides (h : Flat T.law) (C' : PieceSet G) (ld : Party G) (r : ℕ) : Sides C whole C' ld r := by
  refine ⟨⟨fun _ => even fun _ => rfl, fun _ => even fun _ => rfl,
    flat_laws (fun _ => even fun _ => rfl) (Bound.flatKey h C' ld r).1, flat_none _⟩, fun A N n => ?_⟩
  have n₁ := (((passing tl G T).1 C whole A (Gains.counted 0) (.counted 0) N n)).1
  have n₂ := ((passing tl G T).2.1 _ (Gains.counted 0) N n₁).1
  refine ⟨n₂, ?_⟩
  have P := tl.passes _ _ _ _ _ _ _ _ (Whole.toRec T) Call.isOra Call.isOra _ (tl.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rec_reads T)).1
  refine P.2.1 _ N ((tl.owns _ _ _ _ _ _ _ _ _ _ _ _ N n₂).2.1 (fun _ m => m) N ⟨fun _ => le_rfl, fun x s m _ => ?_, fun _ _ _ => trivial⟩)
  have one : Law.Calls (onBelow (!Call.isOra ·)) ((Whole.toRec T).host x s) 1 := by
    cases x <;> exact ⟨Bool.toNat_le _, fun _ => trivial⟩
  exact Law.spends_of_calls one (by omega) fun _ _ u => by omega
end Rime.Mldsa87.Wide
