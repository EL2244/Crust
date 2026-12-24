import Refine.OgiveGame.Proof.Bytes
import Refine.OgiveGame.Proof.Opens.Model
/-! # Gates and opened sums, in the text and in the model -/
noncomputable section
namespace Refine.Ogive.Play.Opens
open Classical Finset Function
open Common hiding part
open Fips204 (part)
open _root_.Ogive (Bits Hash Key Salt Seats below padsOf)
open Single (bind_ok need_ok must_ok pure_ok)
variable {f : Shape} {Y : Setup f} {α : Type}

theorem foldl_xor {n : ℕ} (x : α → Bits n) (L : List α) (s : Bits n) :
    L.foldl (fun z l => xor z (bits (x l))) (bits s) = bits (s + (L.map x).sum) := by
  induction L generalizing s with
  | nil => simp
  | cons a L ih => rw [List.foldl_cons, xor_bits, ih, List.map_cons, List.sum_cons, add_assoc]
theorem ofFn_get {n : ℕ} [Inhabited α] (x : Fin n → α) (l : Fin n) : (List.ofFn x)[l.val]! = x l := by simp
theorem gates_of {n w : ℕ} (P : Fin n → Prop) (T M : ℕ → Bytes) (who : Fin n → ℕ) (t m : Fin n → Bits w) (ht : ∀ l, T (who l) = bits (t l))
    (hm : ∀ l, M (who l) = bits (m l)) (sd : Bits w) :
    let L := ((List.finRange n).filter (P ·)).map (·.val); let others := L.map ((List.ofFn who)[·]!)
    others.foldl (fun z l => xor z (T l)) (bits sd) ++ others.flatMap M =
      bits (sd + ∑ l, if P l then t l else 0) ++ L.flatMap ((List.ofFn fun l => bits (if P l then m l else 0))[·]!) := by
  simp only [List.map_map, List.foldl_map, List.flatMap_map, Function.comp_def, ofFn_get, ht, hm]
  refine congrArg₂ (· ++ ·) ((foldl_xor t _ sd).trans ?_) ?_
  · rw [← List.sum_toFinset _ (.filter _ (List.nodup_finRange _)), ← Finset.sum_filter]
    exact congrArg (fun s => bits (sd + ∑ l ∈ s, t l)) (by ext; simp)
  · exact List.flatMap_congr fun l hl => by rw [if_pos (by simpa using hl)]

variable {φ : Fns} {n : ℕ} {g : Y.Tables}
/-- The reply to Open. -/
theorem gates (R : Reads φ n g) {K : Keeper} {i : Y.Party} (hi : K.s.i = i + 1) (hk : K.s.key = keyName (i + 1)) (S : Seats f Y.Γ)
    (p : Fin f.places) (sd : Salt) (ct : Hash) :
    let others := (partners (formOf f) p).map ((List.ofFn fun l => (S l).val + 1)[·]!)
    others.foldl (fun z l => xor z (K.gate φ l l (bits ct))) (bits sd) ++ others.flatMap (fun l => K.gate φ l K.s.i (bits ct)) =
      bits (sd + ∑ l, gateAt g p l (S l) i ct) ++ (partners (formOf f) p).flatMap ((List.ofFn fun l => bits (gateAt g p l i (S l) ct))[·]!) := by
  rw [partners_eq]
  exact gates_of (f.Partners p) (fun l => K.gate φ l l (bits ct)) (fun l => K.gate φ l K.s.i (bits ct)) _ _ _
    (fun l => by rw [Keeper.gate, hk, keyName_comm]; exact R.2 (.gate (S l) i ct))
    (fun l => by rw [Keeper.gate, hk, hi]; exact R.2 (.gate i (S l) ct)) sd

theorem mapM_ok {β : Type} {F : α → Step β} {G : α → β} : ∀ {l : List α}, (∀ a ∈ l, F a = .ok (G a)) → l.mapM F = .ok (l.map G)
  | [], _ => rfl
  | a :: l, h => by rw [List.mapM_cons, h a (by simp), mapM_ok fun x hx => h x (by simp [hx])]; rfl
theorem of_mapM {β : Type} {F : α → Step β} : ∀ {l : List α} {v}, l.mapM F = .ok v → ∀ a ∈ l, ∃ b, F a = .ok b
  | a :: l, _, h, x, hx => by
    simp only [List.mapM_cons, bind_ok] at h
    obtain ⟨b, hb, w, hw, -⟩ := h
    exact (List.mem_cons.1 hx).elim (fun e => e ▸ ⟨b, hb⟩) (of_mapM hw x)
theorem minus_wrap (x y : Y.Γ.ρ.Wrap) : minus Y.ρ.m (vals x.1 ++ vals x.2) (vals y.1 ++ vals y.2) = vals (x - y).1 ++ vals (x - y).2 := by
  rw [Prod.fst_sub, Prod.snd_sub, ← minus_vals, ← minus_vals]
  exact List.zipWith_append ((vals_length _).trans (vals_length _).symm)
/-- (B2) and step 12. -/
theorem sums (R : Reads φ n g) (a : Rho × Mat) (t) (pid : Hash) (S : Seats f Y.Γ) {b c : ℕ} (hb : b < 2 ^ 16) (hc : c ≤ 64)
    (cm : Fin f.places → Hash) (sum : Fin 64 → Y.Γ.ρ.Wrap) (sd : Fin f.places → Salt) :
    let r := openedSums φ (Y.group a t) (bits pid) (List.ofFn fun l => (S l).val + 1) b c (joined cm) (sumVals c sum) (joined sd)
    if ∀ l, (padAt g pid b c S cm sd l).isSome then
      r = .ok (first c fun t : Fin 64 => Y.Γ.ρ.opened (sum t - f.add fun l => (padAt g pid b c S cm sd l).getD 0 t))
    else ∃ w, r = .error w := by
  let F (p : ℕ) : Step (List (List ℕ)) := do
    let x := commitment φ (Y.group a t) (bits pid) b c (List.ofFn fun l => (S l).val + 1)[p]! (part (joined sd) (48 * p) 48)
    need (x.1 = part (joined cm) (64 * p) 64) .coordinator
    must .nobody x.2
  have step (l : Fin f.places) (v) : F l = .ok v ↔ ∃ x ∈ padAt g pid b c S cm sd l, v = (first c x).map vals := by
    have e : commitment φ (Y.group a t) (bits pid) b c ((S l).val + 1) (bits (sd l)) = _ := R.1 (.commit pid b c (S l) (sd l)) hb hc
    simp only [F, bind_ok, need_ok, must_ok, ofFn_get, part_joined (k := 48) sd rfl l, part_joined (k := 64) cm rfl l, e, bits_inj, padAt,
      exists_and_left, exists_const, Option.map_eq_some_iff, Option.mem_def, Option.ite_none_right_eq_some, and_assoc, eq_comm (a := v)]
  intro r
  have er : r = (List.range f.places).mapM F >>= fun pads => pure (upTo c fun j =>
      let y := addHalves (formOf f) Y.ρ.m fun p => (pads[p]!)[j]!
      Y.ρ.opened (minus Y.ρ.m (part (sumVals c sum) (1536 * j) 1536) (y.1 ++ y.2))) := by
    simp only [r, openedSums, List.length_ofFn]; rfl
  split
  · rename_i h
    let G (p : ℕ) : List (List ℕ) := if hp : p < f.places then (first c ((padAt g pid b c S cm sd ⟨p, hp⟩).getD 0)).map vals else []
    rw [er, mapM_ok (G := G) fun p hp => by
      have hp := List.mem_range.1 hp
      obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 (h ⟨p, hp⟩)
      exact (step ⟨p, hp⟩ _).2 ⟨x, e, by simp only [G, dif_pos hp, e, Option.getD_some]⟩]
    refine congrArg Except.ok (upTo_eq_first hc fun j hj => ?_)
    have e := addHalves_vals (fun l => (padAt g pid b c S cm sd l).getD 0 j) (X := fun p => (((List.range f.places).map G)[p]!)[j.val]!) fun l => by
      rw [show ((List.range f.places).map G)[l.val]! = G l by simp]
      simp only [G, dif_pos l.2]
      rw [first_map, first_get _ _ hj]
    simp only [e]
    rw [part_sumVals hc sum j hj, minus_wrap, opened_vals]
  · rename_i h
    rw [er]
    cases e : (List.range f.places).mapM F with
    | error w => exact ⟨w, rfl⟩
    | ok v => exact absurd (fun l => by
        obtain ⟨y, hy⟩ := of_mapM e l (List.mem_range.2 l.2)
        obtain ⟨x, hx, -⟩ := (step l y).1 hy
        rw [hx]; rfl) h
end Refine.Ogive.Play.Opens
