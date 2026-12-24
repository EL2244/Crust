import MoulinHelped.Proof.Packed.AlgCurves
import MoulinHelped.Proof.Redraw.Turn
open MoulinMajority MoulinHelped.Packed
noncomputable section
namespace MoulinHelped
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup}

section
variable {T T' : Table G} (S : SessionView G) (t : Task G) (j : Party G)
theorem SameAt.poly {b : Bool} (h : SameAt (.point b) T T') : Packed.poly t j (S.holds T' j) b = Packed.poly t j (S.holds T j) b := by
  funext x g; simp only [Packed.poly, (h.keys S j _).1]
theorem SameAt.entryK {b : Bool} (h : SameAt (.point b) T T') : Packed.entry t j (S.holds T' j) b = Packed.entry t j (S.holds T j) b := by
  funext k; simp only [Packed.entry, h.poly, (h.keys S j _).1]
theorem SameAt.pointsK {b : Bool} (h : SameAt (.point b) T T') : Packed.points t j (S.holds T' j) b = Packed.points t j (S.holds T j) b := by
  simp only [Packed.points, h.poly, (h.keys S j _).2]
  rfl
theorem SameAt.covers (h : ∀ b, SameAt (.point b) T T') (h' : SameAt (.deal false) T T') :
    toldCovers t j (S.holds T' j) = toldCovers t j (S.holds T j) ∧ Packed.covers t j (S.holds T' j) = Packed.covers t j (S.holds T j) := by
  have tie : Packed.tie t j (S.holds T' j) = Packed.tie t j (S.holds T j) := by funext g s; simp only [Packed.tie, (h _).poly]
  have cover : Packed.cover t j (S.holds T' j) = Packed.cover t j (S.holds T j) := by
    funext k; simp only [Packed.cover, tie, (h'.keys S j _).1]
  exact ⟨by simp only [toldCovers, tie, cover], by funext n; simp only [Packed.covers, cover, (h'.keys S j _).2]⟩
end

namespace Packed.Redraw
variable (t : Task G) (γ : ℕ → Broadcast G)
def under (n : ℕ) : List (Affine × Affine) × Affine :=
  if h : ∃ p : ℕ × ℕ, p.1 ∈ Icc 3 11 ∧ p.2 < openedIn t p.1 ∧ coverOf t (γ 3) p.1 p.2 = n then
    (showsAt t (γ 3) h.choose.1)[h.choose.2]?.elim ([], 0) fun x => (x.pairs, x.l) else ([], 0)
def padded (m : ℕ) : Finset (Party G) := if m = 7 then t.dealers.toFinset else t.parties
def term (m : ℕ) (i : Party G) (v : Dealt) (k : ℕ) : Moulin.Fp :=
  if m = 7 then (weightIn t.dealers.toFinset i).1 * (crossRelations t (γ 3))[k]?.elim 0 (onPoints (read v))
  else if m = 13 then flatten (field2 t (course t γ) v i) k else if m = 15 then flatten (field4 t (course t γ) v i) k else 0
def cxAt (n : ℕ) : ℕ := tieAt t (polysPerUnit t * (n / 256) + n % 256 % polysPerUnit t) (n % 256 / polysPerUnit t)
def cxMove (δ : Vals) : Vals := fun n => ((cut (count t true) δ (cxAt t n)).1, (cut (count t true) δ n).2)
theorem cxMove_neg (δ : Vals) : cxMove t (-δ) = -cxMove t δ := by
  funext n; simp only [cxMove, ← cutL_apply, map_neg, Pi.neg_apply, Prod.fst_neg, Prod.snd_neg, Prod.neg_mk]
end Packed.Redraw
namespace Scene
variable (X : Scene G)
abbrev on (T : Table G) (b : Bool) (j : Party G) : Vals := Packed.points X.d.task j (X.crew.holds T j) b
def veilMove (T T' : Table G) (e : ℕ) : Vals := ofP fun n => onPoints (read (along X.d.task (X.on T') e)) (Redraw.under X.d.task X.d.reply n) -
  onPoints (read (along X.d.task (X.on T) e)) (Redraw.under X.d.task X.d.reply n)
def padMove (T T' : Table G) (m : ℕ) (i : Party G) : Vals := ofP fun k =>
  Redraw.term X.d.task X.d.reply m i (vals X.d.task i (X.crew.holds T i)) k - Redraw.term X.d.task X.d.reply m i (vals X.d.task i (X.crew.holds T' i)) k
def roundMoveK (δ : Vals) (i : Party G) : Vals := (weightIn X.d.task.rounders i * vanishing X.d.task.committee i * (-1, 1)) • Redraw.cxMove X.d.task δ
structure Turned (δ : Bool → Vals) (π : Table G) (ε : Party G → Vals) (T T' : Table G) : Prop where
  entry : ∀ j ∈ X.d.task.parties \ G.corrupt, ∀ b, Packed.entry X.d.task j (X.crew.holds T' j) b = Packed.entry X.d.task j (X.crew.holds T j) b
  points : ∀ j ∈ X.d.task.parties \ G.corrupt, ∀ b, j ∈ dealtTo X.d.task b → X.on T' b j = X.on T b j + moveAt X.d.task δ b (G.point j)
  covers : Deg (#X.d.task.parties - 1) (X.veilMove T T') → (∀ c ∈ X.d.task.parties ∩ G.corrupt, X.veilMove T T' (G.point c) = 0) →
    (∀ s < X.d.task.slots, ∀ n < width X.d.task * coverDealings X.d.task, (X.veilMove T T' (slotAt s) n).1 = tieMove X.d.task δ s n) →
    ∀ j ∈ X.d.task.parties \ G.corrupt, toldCovers X.d.task j (X.crew.holds T' j) = toldCovers X.d.task j (X.crew.holds T j) ∧
      ∀ n < width X.d.task * coverDealings X.d.task,
        Packed.covers X.d.task j (X.crew.holds T' j) n = Packed.covers X.d.task j (X.crew.holds T j) n + (X.veilMove T T' (G.point j) n).1
  shows : ∀ m : Fin 32, ∀ j ∈ Redraw.padded X.d.task m \ G.corrupt, padOver j (Redraw.padded X.d.task m) (X.crew.holds T' j).streams (.opening m) =
    padOver j (Redraw.padded X.d.task m) (X.crew.holds T j).streams (.opening m) + against (Redraw.padded X.d.task m) X.h (X.padMove T T' m) j
  round : ∀ j ∈ X.d.task.rounders \ G.corrupt, padOver j X.d.task.rounders (X.crew.holds T' j).streams .rounding =
    padOver j X.d.task.rounders (X.crew.holds T j).streams .rounding + against X.d.task.rounders X.h (X.roundMoveK (δ true) + ε) j
  late : ∀ j ∈ X.d.task.holders \ G.corrupt, padOver j X.d.task.holders (X.crew.holds T' j).streams .online =
    padOver j X.d.task.holders (X.crew.holds T j).streams .online + padOver j (X.d.task.holders \ G.corrupt) (fun i => (π j i, π i j)) .online
theorem on_congr {T T' : Table G} (h : ∀ b, SameAt (.point b) T T') : X.on T' = X.on T := by
  funext b j; exact (h b).pointsK _ _ _
theorem valsK_congr {T T' : Table G} (h : ∀ b, SameAt (.point b) T T') (i : Party G) :
    vals X.d.task i (X.crew.holds T' i) = vals X.d.task i (X.crew.holds T i) := by
  funext b n; simp only [vals, (h b).pointsK]
theorem turnsK (hs : Packed.Shifts) (hp : PadsMove) (hX : X.Packed) :
    ∃ turn : (Bool → Vals) → Table G → (Party G → Vals) → Table G → Table G, (∀ δ π ε T, X.Turned δ π ε T (turn δ π ε T)) ∧
      ∀ δ π ε T, turn (-δ) (-π) (-ε) (turn δ π ε T) = T := by
  obtain ⟨sh, veil, off, veilOff, spec⟩ := hs G X.d.task hX.ok
  have hG := hX.ok.setup
  have lead := leads_mem hG hX.ok.task hX.leads
  have sub (m : ℕ) : Redraw.padded X.d.task m ⊆ X.d.task.parties := by
    unfold Redraw.padded; split_ifs; exacts [dealers_subset _, subset_rfl]
  have hD (m : ℕ) : X.h ∈ Redraw.padded X.d.task m \ G.corrupt := by
    unfold Redraw.padded; split_ifs
    exacts [mem_sdiff.2 ⟨List.mem_toFinset.2 lead.2.2, (mem_sdiff.1 lead.1).2⟩, lead.1]
  have hR : X.h ∈ X.d.task.rounders \ G.corrupt := mem_sdiff.2 ⟨lead.2.1, (mem_sdiff.1 lead.1).2⟩
  choose mv mvOff mvSpec using fun m : Fin 32 => hp G _ (.opening m) _ (hD m)
  obtain ⟨rd, rdOff, rdSpec⟩ := hp G _ .rounding _ hR
  have rs := (rounders_subset hG hX.ok.task).trans (dealers_subset _)
  let pads (δ : Bool → Vals) (T : Table G) := ∑ m : Fin 32, mv m (X.padMove T (T + sh δ) m)
  let more (δ : Bool → Vals) (π : Table G) (ε : Party G → Vals) (T : Table G) := pads δ T + rd (X.roundMoveK (δ true) + ε) + lateOf π
  let turn (δ : Bool → Vals) (π : Table G) (ε : Party G → Vals) (T : Table G) := T + sh δ + veil (X.veilMove T (T + sh δ)) + more δ π ε T
  have padsOff (δ T i j u) (hu : ∀ m, u ≠ .opening m) : pads δ T i j u = 0 := by
    simp only [pads, Finset.sum_apply]; exact sum_eq_zero fun m _ => mvOff m _ _ _ _ (hu m)
  have moreOff (δ π ε T i j u) (h1 : ∀ m, u ≠ .opening m) (h2 : u ≠ .rounding) (h3 : u ≠ .online) : more δ π ε T i j u = 0 := by
    simp only [more, Pi.add_apply, padsOff δ T i j u h1, rdOff _ i j u h2, lateOf_off π i j h3, add_zero]
  have point (δ π ε T b) : SameAt (.point b) (T + sh δ) (turn δ π ε T) :=
    ((SameAt.refl _ _).add fun i j => veilOff _ i j _ (by simp)).add fun i j => moreOff δ π ε T i j _ (by simp) (by simp) (by simp)
  have vm (δ π ε T) : X.veilMove T (turn δ π ε T) = X.veilMove T (T + sh δ) := by
    funext e; simp only [veilMove, X.on_congr (point δ π ε T)]
  have pm (δ π ε T m) : X.padMove T (turn δ π ε T) m = X.padMove T (T + sh δ) m := by
    funext i; simp only [padMove, X.valsK_congr (point δ π ε T)]
  refine ⟨turn, fun δ π ε T => ⟨fun j hj b => ?_, fun j hj b hb => ?_, fun h1 h2 h3 j hj => ?_, fun m j hj => ?_, fun j hj => ?_,
    fun j hj => ?_⟩, fun δ π ε T => ?_⟩
  · rw [(point δ π ε T b).entryK]; exact ((spec X.crew hX.keyed T δ j hj).1 b).1
  · rw [on, (point δ π ε T b).pointsK]; exact ((spec X.crew hX.keyed T δ j hj).1 b).2 hb
  · rw [vm] at h1 h2 h3 ⊢
    have e := SameAt.covers (T := T + sh δ + veil (X.veilMove T (T + sh δ))) (T' := turn δ π ε T) X.crew X.d.task j
      (fun b => (SameAt.refl _ _).add fun i j => moreOff δ π ε T i j _ (by simp) (by simp) (by simp))
      ((SameAt.refl _ _).add fun i j => moreOff δ π ε T i j _ (by simp) (by simp) (by simp))
    rw [e.1, e.2]
    exact (spec X.crew hX.keyed T δ j hj).2 _ h1 h2 h3
  · have e : SameAt (.opening m) (T + mv m (X.padMove T (T + sh δ) m)) (turn δ π ε T) := fun i k => by
      simp only [turn, more, pads, Pi.add_apply, Finset.sum_apply, off δ i k (.opening m) (by simp), veilOff _ i k (.opening m) (by simp),
        rdOff _ i k (.opening m) (by simp), lateOf, reduceCtorEq, if_false, add_zero]
      rw [sum_eq_single m (fun m' _ hm => mvOff m' _ _ _ _ (by simpa using hm.symm)) (by simp)]
    rw [e.pad, pm]; exact mvSpec m X.crew (hX.keyed.mono (sub m) (sub m)) T _ j hj
  · have e : SameAt .rounding (T + rd (X.roundMoveK (δ true) + ε)) (turn δ π ε T) := fun i k => by
      simp only [turn, more, Pi.add_apply, off δ i k .rounding (by simp), veilOff _ i k .rounding (by simp), padsOff δ T i k .rounding (by simp),
        lateOf, reduceCtorEq, if_false, add_zero, zero_add]
    rw [e.pad]; exact rdSpec X.crew (hX.keyed.mono rs rs) T _ j hj
  · have e : SameAt .online (T + lateOf π) (turn δ π ε T) := fun i k => by
      simp only [turn, more, Pi.add_apply, off δ i k .online (by simp), veilOff _ i k .online (by simp), padsOff δ T i k .online (by simp),
        rdOff _ i k .online (by simp), add_zero, zero_add]
    rw [e.pad]; exact pad_late X.crew (hX.keyed.mono X.d.task.holders_subset X.d.task.holders_subset) T π hj
  · have back : turn δ π ε T + sh (-δ) = T + veil (X.veilMove T (T + sh δ)) + more δ π ε T := by
      simp only [turn, lin_neg]
      funext i j u n; simp only [Pi.add_apply, Pi.neg_apply]; ring
    have home (b) : SameAt (.point b) T (turn δ π ε T + sh (-δ)) := by
      rw [back]
      exact ((SameAt.refl _ _).add fun i j => veilOff _ i j _ (by simp)).add fun i j => moreOff δ π ε T i j _ (by simp) (by simp) (by simp)
    have v : X.veilMove (turn δ π ε T) (turn δ π ε T + sh (-δ)) = -X.veilMove T (T + sh δ) := by
      funext e n; simp only [veilMove, X.on_congr (point δ π ε T), X.on_congr home, ofP, Pi.neg_apply, Prod.neg_mk, neg_sub, neg_zero]
    have p : pads (-δ) (turn δ π ε T) = -pads δ T := by
      simp only [pads, ← sum_neg_distrib, ← lin_neg]
      refine sum_congr rfl fun m _ => congrArg _ (funext fun i => funext fun k => ?_)
      simp only [padMove, X.valsK_congr (point δ π ε T), X.valsK_congr home, ofP, Pi.neg_apply, Prod.neg_mk, neg_sub, neg_zero]
    have r : X.roundMoveK (-δ true) + -ε = -(X.roundMoveK (δ true) + ε) := by
      rw [neg_add]; congr 1
      funext i; simp only [roundMoveK, Redraw.cxMove_neg, smul_neg, Pi.neg_apply]
    show turn δ π ε T + sh (-δ) + veil (X.veilMove (turn δ π ε T) (turn δ π ε T + sh (-δ))) +
      (pads (-δ) (turn δ π ε T) + rd (X.roundMoveK (-δ true) + -ε) + lateOf (-π)) = T
    rw [v, back, p, r, lin_neg, lin_neg, lateOf_neg]
    funext i j u n; simp only [more, Pi.add_apply, Pi.neg_apply]; ring
end Scene
end MoulinHelped
