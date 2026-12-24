import Refine.MoulinMajority.Hashes.Proof.Calls
import Refine.MoulinHelped.Hashes.Statement
import MoulinHelped.Proof.ByteApart
/-! # Tables from calls, and what the model reads from them -/
noncomputable section
namespace Refine.Helped
open _root_.MoulinHelped Common Common.ExpandA Moulin.Proof Shared.Games Classical Refine.MoulinMajority.Calls
open Moulin.Engine (nth)

theorem spot_inj {p p' : Spot} (h : Tables.spotBytes p = Tables.spotBytes p') : p = p' := by
  obtain ⟨a, b, c⟩ := p; obtain ⟨a', b', c'⟩ := p'
  have := List.append_inj h (by simp)
  have h1 := List.ofFn_injective this.1
  have h2 := this.2
  simp only [List.cons.injEq, and_true] at h2
  have e1 : c = c' := Fin.ext (by have := congrArg Fin.val h2.1; simp only [Fin.val_ofNat] at this; omega)
  have e2 : b = b' := Fin.ext (by have := congrArg Fin.val h2.2; simp only [Fin.val_ofNat] at this; omega)
  simp_all
/-- Each choice of the five hash functions whose streams of ExpandA are full is a table. -/
theorem is_table (Y : moulin_core.Ext) (K : Kem)
    (full : FullStreams Y) : ∃ X : Tables, X.core = Y ∧ X.K = K := by
  have F := ExpandA.facts
  let s (p : Spot) : Full := ⟨_, full p⟩
  let tie (x : Dig × Omega × Fin 21) : Bytes := encode [List.ofFn x.1, MoulinHelped.pack [(false, 12)] (MoulinMajority.ofP (nth x.2.1)), le 2 x.2.2]
  let X : Tables := {
    fn := fun | .hash y => Y.hash y | .g a y => fun i => Y.g a y i | .prf k a y => fun i => Y.prf k a y i
    ora := fun | .h y => fun i => Y.shake256 y i | .a rho => fun r c => intt (rej (s (rho, r, c)).1) | .tie d ω => fun r n => Y.g (label "tie") (tie (d, ω, r)) n
    K := K, hx := Y.shake256, ux := fun p => ⟨fill 0 (s p).1, by rw [(F.2.1 0 (s p)).1]; exact (s p).2⟩, x128 := Y.shake128
    more := fun | .hash _ => 0 | .g a y => Y.g a y | .prf k a y => Y.prf k a y }
  refine ⟨X, ?_, rfl⟩
  have g (a y) : Tables.whole (X.call (.g a y)) (X.more (.g a y)) = Y.g a y := by
    funext i; unfold Tables.whole; split
    · rename_i hi
      unfold Tables.call; dsimp only; split
      · rename_i h
        have e := h.2.choose_spec
        dsimp only; split
        · rename_i hn
          unfold nth; rw [dif_pos hn]
          show Y.g (label "tie") (tie (_, _, _)) _ = _
          rw [← h.1]; exact congrArg (fun z => Y.g a z i) e.symm
        · rfl
      · rfl
    · rfl
  have h128 : X.shake128 = Y.shake128 := by
    funext y i; unfold Tables.shake128; split
    · rename_i h
      have e := h.1.choose_spec
      generalize h.1.choose = p at e
      subst e
      show fill (ntt (intt (rej (s (p.1, p.2.1, p.2.2)).1))) (fill 0 (s p).1) _ = _
      rw [F.1.2, (F.2.1 0 (s p)).2.2]; rfl
    · rfl
  have h256 : X.shake256 = Y.shake256 := by funext y i; unfold Tables.shake256; split <;> rfl
  have p (k a y) : Tables.whole (X.call (.prf k a y)) (X.more (.prf k a y)) = Y.prf k a y := by
    funext i; unfold Tables.whole; split <;> rfl
  have e1 : X.core.hash = Y.hash := rfl
  have e2 : X.core.g = Y.g := funext fun a => funext fun y => g a y
  have e3 : X.core.prf = Y.prf := funext fun k => funext fun a => funext fun y => p k a y
  have e4 : X.core.shake256 = Y.shake256 := h256
  have e5 : X.core.shake128 = Y.shake128 := h128
  have ext (A B : moulin_core.Ext) (a : A.hash = B.hash) (b : A.g = B.g) (c : A.prf = B.prf) (d : A.shake256 = B.shake256) (e : A.shake128 = B.shake128) : A = B := by
    cases A; cases B; cases a; cases b; cases c; cases d; cases e; rfl
  exact ext _ _ e1 e2 e3 e4 e5
theorem stream_spot (X : Tables) (p : Spot) : streamAt X.core p = X.spotStream p := by
  funext i
  have h : (∃ p', Tables.spotBytes p = Tables.spotBytes p') ∧ i.val < 1344 := ⟨⟨p, rfl⟩, i.isLt⟩
  have e : X.shake128 (Tables.spotBytes p) i.val = X.spotStream p i := by
    rw [Tables.shake128, dif_pos h, ← spot_inj h.1.choose_spec]
  exact (show streamAt X.core p i = X.shake128 (Tables.spotBytes p) i.val by unfold streamAt Tables.core; rfl).trans e
theorem table_full (X : Tables) : FullStreams X.core := fun p => by
  rw [stream_spot, Tables.spotStream, (ExpandA.facts.2.1 _ _).1]
  exact (X.ux p).2
theorem tabled : Tabled := fun Y K => ⟨fun ⟨X, h, _⟩ => h ▸ table_full X, is_table Y K⟩

theorem whole_lt (g : MoulinHelped.Stream) (more : ℕ → Fin 256) (i : Fin (2 ^ 25)) : Tables.whole g more i.val = g i := dif_pos i.isLt
theorem oracles_read (X : Tables) : OraclesRead X where
  hash _ := rfl
  g s y := funext fun i => (whole_lt _ _ i).symm
  prf k s y := funext fun i => (whole_lt _ _ i).symm
  h y := funext fun i => (dif_pos i.isLt : X.shake256 y i.val = _).symm
  matrix rho r c := by
    rw [stream_spot, Tables.spotStream, (ExpandA.facts.2.1 _ _).2.1, ExpandA.facts.1.1]
  weights d ω r n := by
    have hn : n.val < 1280 := n.isLt
    have big : n.val < 2 ^ 25 := hn.trans (by norm_num)
    have ex : ∃ x : Dig × Omega × Fin 21, encode [List.ofFn d, pack [(false, 12)] (MoulinMajority.ofP (nth ω)), le 2 r.val] =
        encode [List.ofFn x.1, pack [(false, 12)] (MoulinMajority.ofP (nth x.2.1)), le 2 x.2.2] := ⟨(d, ω, r), rfl⟩
    have e : (d, ω, r) = ex.choose := Byte.tie_apart (d, ω, r) _ ex.choose_spec
    refine Eq.trans ?_ (whole_lt (X.call (.g _ _)) (X.more (.g _ _)) ⟨n.val, big⟩).symm
    unfold Tables.call
    dsimp only
    rw [dif_pos ⟨rfl, ex⟩]
    dsimp only
    rw [if_pos hn, ← e]
    unfold nth
    rw [dif_pos n.isLt]

theorem covered : Covered := fun E => ⟨fun ⟨X, h, S⟩ => h ▸ ⟨table_full X, callsOf_laws X.core X.K.gen X.K.enc X.K.dec X.K.key S.key⟩,
  fun ⟨full, L⟩ => by
    obtain ⟨X, c, k⟩ := is_table E.toExt ⟨genOf E L, encOf E, decOf E L, keyOf E, (·.length = 1568)⟩ full
    refine ⟨X, ?_, k ▸ ⟨genOf_length E L, fun ek r _ => encOf_length E ek r, fun _ => Iff.rfl⟩⟩
    show callsOf X.core X.K.gen X.K.enc X.K.dec X.K.key = E
    rw [c, k]
    exact calls_are E L⟩
theorem serves : Serves := fun P C b G E l f k =>
  let ⟨X, e, s⟩ := (covered E).2 ⟨f, k⟩
  ⟨X, e, s, (P b G X l s).1, (P b G X l s).2.1, (P b G X l s).2.2.1, (P b G X l s).2.2.2.1, (P b G X l s).2.2.2.2.1,
    (P b G X l s).2.2.2.2.2.1, (P b G X l s).2.2.2.2.2.2, (C b G X l).2.1, (C b G X l).2.2.1, (C b G X l).2.2.2.1, (C b G X l).2.2.2.2.1⟩
end Refine.Helped
