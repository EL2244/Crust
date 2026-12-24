import Model.AR.Mono
import Model.AR.AvV
import Model.AR.RpDefs
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
set_option linter.unusedVariables false
variable {K : Kem1} {c : Cx} {x : SB K} {z z' : RW K} {σ σ' : Sh K} {s s' : RWorld K} {P Q T : RProc K} {m : Inner} {ρ : Rec K}

def Stp (L L' : List LSt) (n : Nat) (i : Id) : Prop :=
  L'.length = L.length ∧ (∀ a : Nat, a ≠ n → L'[a]? = L[a]?) ∧ ∀ R ω p t, L[n]? = some (some (R, ω, p, t)) →
    ∃ ω' t', L'[n]? = some (some (R, ω', p, t')) ∧ t'.tags = t.tags ∧ t'.join = t.join ∧
      (∀ y, p.s y = true → ∀ n, ω'.1 (y.1, y.2.1, y.2.2.1, y.2.2.2, n) = ω.1 (y.1, y.2.1, y.2.2.1, y.2.2.2, n) ∧
        ω'.2.1 (y.1, y.2.1, y.2.2.1, y.2.2.2, n) = ω.2.1 (y.1, y.2.1, y.2.2.1, y.2.2.2, n)) ∧
      (∀ j, p.b j = true → ∀ u, ω'.2.2 (j, u) = ω.2.2 (j, u)) ∧ ∀ j, j ≠ i → t'.dead j = t.dead j ∧ t'.tr j = t.tr j
theorem Stp.refl (L : List LSt) (n i) : Stp L L n i :=
  ⟨rfl, fun _ _ => rfl, fun R ω p t h => ⟨ω, t, h, rfl, rfl, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩⟩
theorem Stp.at {L L' n i} (S : Stp L L' n i) {a : Nat} {R ω p t} (h : L[a]? = some (some (R, ω, p, t))) :
    ∃ ω' t', L'[a]? = some (some (R, ω', p, t')) ∧ t'.tags = t.tags ∧ t'.join = t.join ∧
      (∀ y, p.s y = true → ∀ n, ω'.1 (y.1, y.2.1, y.2.2.1, y.2.2.2, n) = ω.1 (y.1, y.2.1, y.2.2.1, y.2.2.2, n) ∧
        ω'.2.1 (y.1, y.2.1, y.2.2.1, y.2.2.2, n) = ω.2.1 (y.1, y.2.1, y.2.2.1, y.2.2.2, n)) ∧
      (∀ j, p.b j = true → ∀ u, ω'.2.2 (j, u) = ω.2.2 (j, u)) ∧ ∀ j, (a, j) ≠ (n, i) → t'.dead j = t.dead j ∧ t'.tr j = t.tr j := by
  by_cases e : a = n
  · subst e
    obtain ⟨ω', t', a1, a2, a3, a4, a5, a6⟩ := S.2.2 _ _ _ _ h
    exact ⟨ω', t', a1, a2, a3, a4, a5, fun j q => a6 j fun e => q (by rw [e])⟩
  · exact ⟨ω, t, (S.2.1 a e).trans h, rfl, rfl, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩
theorem Stp.back {L L' n i} (S : Stp L L' n i) (hn : ∃ u, L[n]? = some (some u)) {a : Nat} {R ω' p t'}
    (h : L'[a]? = some (some (R, ω', p, t'))) : ∃ ω t, L[a]? = some (some (R, ω, p, t)) := by
  by_cases e : a = n
  · subst e
    obtain ⟨⟨R₀, ω, p₀, t⟩, q⟩ := hn
    obtain ⟨_, _, a1, _⟩ := S.2.2 _ _ _ _ q
    rw [h] at a1; cases a1; exact ⟨ω, t, q⟩
  · exact ⟨ω', t', (S.2.1 a e).symm.trans h⟩
theorem la_view_s {C : Id → Bool} {j : Id} {J : Join} {ω ω' : Om} {p : Pin} (hl : J.link = fun _ => true)
    (h : ∀ y, Reads j (fun _ => .inl ()) y → p.s y = true)
    (g : ∀ y, p.s y = true → ∀ n, ω'.1 (y.1, y.2.1, y.2.2.1, y.2.2.2, n) = ω.1 (y.1, y.2.1, y.2.2.1, y.2.2.2, n) ∧
      ω'.2.1 (y.1, y.2.1, y.2.2.1, y.2.2.2, n) = ω.2.1 (y.1, y.2.1, y.2.2.1, y.2.2.2, n)) : (view C ω' j J).s = (view C ω j J).s := by
  unfold view; dsimp only; rw [hl]
  rw [av_mix C _ j ω'.1 ω.1 _ fun y r n => (g y (h y r) n).1, av_mix C _ j ω'.2.1 ω.2.1 _ fun y r n => (g y (h y r) n).2]
theorem la_has {ω ω' : Om} {p : Pin} {e : Sl} {v}
    (g : ∀ y, p.s y = true → ∀ n, ω'.1 (y.1, y.2.1, y.2.2.1, y.2.2.2, n) = ω.1 (y.1, y.2.1, y.2.2.1, y.2.2.2, n) ∧
      ω'.2.1 (y.1, y.2.1, y.2.2.1, y.2.2.2, n) = ω.2.1 (y.1, y.2.1, y.2.2.1, y.2.2.2, n))
    (b : ∀ j, p.b j = true → ∀ u, ω'.2.2 (j, u) = ω.2.2 (j, u))
    (h : match e with | .p k l a b => p.s (k, l, a, b) = true | .q k l a b => p.s (k, l, a, b) = true | .b j _ => p.b j = true)
    (H : Has e ω v) : Has e ω' v := by
  cases e with
  | p k l a b => exact fun n => (g _ h n).1.trans (H n)
  | q k l a b => exact fun n => (g _ h n).2.trans (H n)
  | b j a => exact fun n => (b _ h _).trans (H n)

def Kept (A B : Proc) : Prop := B.p = A.p ∧ B.hd = A.hd ∧ B.i = A.i ∧ B.key = A.key ∧ B.name = A.name ∧ B.run = A.run ∧ B.link = A.link
theorem Kept.refl (A : Proc) : Kept A A := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem Alike.kept {rid A B} (h : Alike c σ rid P A) (k : Kept A B) : Alike c σ rid P B := by
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := k; unfold Alike; rw [k1, k2, k3, k4, k5, k6, k7]; exact h
theorem la_num_inj (e : σ.w.rids = s.rids) {a b : Y} (ha : a ∈ s.rids) (hb : b ∈ s.rids) (h : σ.num a = σ.num b) : a = b := by
  unfold Sh.num at h; rw [e] at h
  have u := List.getElem_idxOf (List.idxOf_lt_length_of_mem ha); have v := List.getElem_idxOf (List.idxOf_lt_length_of_mem hb)
  rw [← u, ← v]; congr 1

theorem la_was {y p d} (M : Mono s x σ z s' y σ' z') (h : DiskWas c σ z p d) : DiskWas c σ' z' p d := by
  obtain ⟨a, d', b1, b2, b3, b4⟩ := h
  have hn : ∀ n, some d.name = some n → (look σ.names n).isSome := fun n e => by cases e; exact a
  have e : holderOf c.cap σ' p (some d.name) = holderOf c.cap σ p (some d.name) := by unfold holderOf; rw [M.idx hn]
  exact ⟨M.isSome_names a, d', by rw [e]; exact (M.disk _ _ b1).1, by rw [M.term hn]; exact b2, b3, by rw [e, (M.disk _ _ b1).2]; exact b4⟩
theorem la_disk {y cur p d} (I : Inv0 c cur s x σ z) (M : Mono s x σ z s' y σ' z') (h : d ∈ s.disk p) :
    (Corrupted c.U p ∧ DiskWas c σ' z' p d) ∨ DiskOk c s' y σ' z' p d :=
  (I.disk p d h).imp (fun a => ⟨a.1, la_was M a.2⟩) (M.diskOk I.ground)

structure LStep (c : Cx) (s s' : RWorld K) (x : SB K) (σ σ' : Sh K) (z z' : RW K) (Q : RProc K) (rid : Y) : Prop where
  mono : Mono s x σ z s' x σ' z'
  base : Base c s' x
  sig : σ' = { σ with w := σ'.w, fin := σ'.fin, marked := σ'.marked, names := σ'.names }
  rids : σ'.w.rids = σ.w.rids
  rw : z' = { z with w := z'.w }
  tau : z'.w.2.2.1 = z.w.2.2.1
  world : s' = { s with disk := s'.disk, marks := s'.marks, log := s'.log }
  ideal : z'.w.1 = { z.w.1 with procs := z'.w.1.procs, tags := z'.w.1.tags, disk := z'.w.1.disk, mark := z'.w.1.mark, log := z'.w.1.log }
  fin : ∀ a ∈ σ'.fin, a ∈ σ.fin ∨ a = (rid, Q.i)
  marked : ∀ a ∈ σ'.marked, a ∈ σ.marked ∨ a = (rid, Q.i)
  other : ∀ a : Nat, a ≠ σ.proc rid Q.i → z'.w.1.procs[a]? = z.w.1.procs[a]?
  own : ∀ A, z.w.1.procs[σ.proc rid Q.i]? = some A → ∃ B, z'.w.1.procs[σ.proc rid Q.i]? = some B ∧ Cur c s' x σ' z' Q rid B ∧ Kept A B
  vault : z'.w.2.1.key = z.w.2.1.key ∧ z'.w.2.1.kinds = z.w.2.1.kinds ∧
    ∀ a j, (a, j) ≠ (σ.num rid, Q.i) → z'.w.2.1.out a j = z.w.2.1.out a j
  engs : Stp z.w.2.2.2 z'.w.2.2.2 (σ.num rid) Q.i

namespace LStep
variable {rid : Y} (I : Inv c none s x σ z) (L : LStep c s s' x σ σ' z z' Q rid)
include L
theorem num : σ'.num = σ.num := by funext r; unfold Sh.num; rw [L.rids]
theorem proc : σ'.proc = σ.proc := by funext r i; unfold Sh.proc; rw [L.sig]
theorem two : Two σ' = Two σ := by funext a b; unfold Two; rw [L.sig]
include I
theorem reg : Reg c s' x σ' = Reg c s x σ := by
  have er : σ'.recs = σ.recs := by rw [L.sig]
  funext n P m hs ρ
  refine propext ⟨fun h => ?_, fun h => L.mono.reg I.toInv0.ground h⟩
  obtain ⟨P₀, m₀, hs₀, G⟩ := (I.recs n ρ (er ▸ h.entry)).resolve_right fun q => by
    obtain ⟨_, co, _⟩ := h.sent.core
    have sy := L.base.says co
    exact la_nf sy.static (by have := q.2; rw [sy.entry] at this; exact this)
  obtain ⟨rfl, rfl, rfl⟩ := L.base.one_rec h.sent (G.sent.grow L.mono.ext L.mono.grow)
  exact G
theorem opn : Open c s' x σ' = Open c s x σ := by
  funext P m ρ; unfold Open; rw [L.reg I, show σ'.msgs = σ.msgs by rw [L.sig]]
theorem top : Top c s' x σ' = Top c s x σ := by funext P m ρ; unfold Top; rw [L.opn I]
theorem aud : Aud c s' x σ' = Aud c s x σ := by funext a b d; unfold Aud; rw [L.opn I]
theorem ridI {u} (h : Core c s x P u ρ) : σ'.rid c.cap P.hd P.name ρ.rid = σ.rid c.cap P.hd P.name ρ.rid :=
  L.mono.ridI I.toInv0.ground (I.toInv0.says h).rid.2.1 (I.toInv0.ground.known h.static)
theorem cur {m₁ ρ₁ A} (o : Open c s x σ T m₁ ρ₁) (C : Cur c s x σ z T ρ₁.rid A) (ne : (ρ₁.rid, T.i) ≠ (rid, Q.i)) (hr : rid ∈ s.rids) :
    Cur c s' x σ' z' T ρ₁.rid A := by
  have B := I.toInv0.ground; have M := L.mono
  obtain ⟨u, co⟩ := o.core
  have h1 := (I.toInv0.says co).rid.2.1
  have ne' : (σ.num ρ₁.rid, T.i) ≠ (σ.num rid, Q.i) := fun q => by
    injection q with q1 q2; exact ne (by rw [la_num_inj I.rids h1 hr q1, q2])
  have f1 : (ρ₁.rid, T.i) ∈ σ'.fin → (ρ₁.rid, T.i) ∈ σ.fin := fun q => (L.fin _ q).resolve_right ne
  refine ⟨M.alike B C.alike h1 (B.known co.static), by rw [L.num, L.vault.1]; exact C.key, ?_,
    fun q => by rw [L.num, L.vault.2.2 _ _ ne']; exact C.out q, fun q => C.live fun v => q (M.fin _ v), fun q => ?_⟩
  · obtain ⟨ω, p, t, J, J', a1, a2, a3, a4, a5, a6, a7, a8⟩ := C.eng
    obtain ⟨ω', t', b1, _, b3, b4, b5, b6⟩ := L.engs.at a1
    refine ⟨ω', p, t', J, J', L.num ▸ b1, a2, b3 ▸ a3, a4, a5, a6, by rw [la_view_s a4 a6 b4]; exact a7, fun u v => ?_⟩
    obtain ⟨d1, d2, d3⟩ := a8 u fun q => v (M.fin _ q)
    refine ⟨(b6 _ ne').1.trans d1, (b6 _ ne').2.trans d2, ?_⟩
    split
    · rename_i q; rw [if_pos q] at d3
      have e := av_view_blk (c.U.par T.hd).C J' (b5 _ d3.1)
      exact ⟨d3.1, fun k => (d3.2.1 k).trans (by rw [e]), fun k k' a b => (d3.2.2 k k' a b).trans (by rw [e])⟩
    · rename_i q; rwa [if_neg q] at d3
  · obtain ⟨cm, a1, a2, a3, a4⟩ := C.last (f1 q)
    refine ⟨cm, M.last B a1, a2, fun v => a3 (v.imp_left fun v w => v (M.marked _ w)), ?_⟩
    split
    · rename_i k; rwa [if_pos k] at a4
    · rename_i k; rw [if_neg k] at a4
      obtain ⟨b1, ⟨d', b2, b3, b4, b5, b7⟩, b6⟩ := a4
      rw [L.num]
      exact ⟨b1, ⟨d', (M.disk _ _ b2).1, b3, b4, (M.disk _ _ b2).2.trans b5, M.ilog _ b7⟩, fun j u v => M.ptags _ (b6 j u v)⟩
end LStep

end E2E.AR
