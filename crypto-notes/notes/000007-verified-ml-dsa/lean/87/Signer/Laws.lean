import Signer.LawsMask
import Quant.Seeds
/-! The laws of ρ, of ExpandS with its pattern and of ExpandMask on uniform bytes, and tables that are drawn again. -/
namespace MlDsa.Signer.Sd
open Skel Skel.Q Skel.Dist Classical Spec
open Problems (Y Rho rhoBytes unifT keyLaw)
open Orc (octets chunk)

theorem rhoBytes_rhoOf {b : Bytes} (hl : b.length = 32) (hb : ∀ x ∈ b, x < 256) : rhoBytes (rhoOf b) = b := Lw.rhoBytes_rhoOf hl hb
theorem law_rho (F : Rho → Rat) : (octets 32).E (fun b => F (rhoOf b)) = (unifT Rho).E F := Lw.law_rho F
theorem secret_short (ss : List Bytes) : Problems.Short (secret ss) := fun n _ => by
  unfold secret
  generalize ss.getD (n / 256) [] = s
  rw [List.getD_eq_getElem?_getD]
  cases e : (Fips.halves s)[n % 256]? with
  | none => exact ⟨by decide, by decide⟩
  | some v =>
    obtain ⟨z, _, hz⟩ := List.mem_filterMap.1 (Fips.halves_eq _ ▸ List.mem_of_getElem? e)
    split at hz
    · cases hz
      show -2 ≤ 2 - (z : Int) % 5 ∧ 2 - (z : Int) % 5 ≤ 2
      omega
    · cases hz
theorem law_secret (F : (Nat → Int) → List (List Nat) → Rat) :
    (iid (octets 512) 15).E (fun ss => if Short (ss.map Fips.halves) then 0 else F (secret ss) (ss.map pattern)) =
      keyLaw.E fun s => (iid (octets 512) 15).E fun ss => if Short (ss.map Fips.halves) then 0 else F s (ss.map pattern) :=
  Lw.law_secret F
theorem law_mask (F : (Nat → Int) → Rat) : (octets 4480).E (fun b => F (cut (unpacked 20 524288 b 0))) = maskLaw.E F :=
  Lw.law_mask F
theorem again_list {X : Type} [DecidableEq X] (y0 : Y) {zs : List X} (hn : zs.Nodup) (l : List X) (hl : ∀ x ∈ l, x ∈ zs)
    (F : (X → Y) → Rat) : (tabs (FinSum.univ Y) y0 zs).E F = (iid (unif (FinSum.univ Y)) l.length).E fun ys =>
      (tabs (FinSum.univ Y) y0 zs).E fun h => F (over (l.zip ys) h) := by
  induction l generalizing F with
  | nil => simp only [List.length_nil, iid, E_pure]; rfl
  | cons x l ih =>
    rw [List.length_cons, Lw.iid_succ, tabs_resample ⟨FinSum.nodup_univ, FinSum.mem_univ⟩ y0 hn (hl x List.mem_cons_self) F, E_comm]
    refine E_congr _ fun y => (ih (fun z hz => hl z (List.mem_cons_of_mem _ hz)) fun h => F (setAt h x y)).trans ?_
    exact E_congr _ fun ys => E_congr _ fun h => by rw [List.zip_cons_cons, over_cons]
/-- The values at k points are drawn again, as the chunks of a uniform string. -/
theorem again_chunks {X : Type} [DecidableEq X] (y0 : Y) {zs : List X} (hn : zs.Nodup) (k : Nat) (f : Nat → X) (hf : ∀ a < k, f a ∈ zs)
    (F : (X → Y) → Rat) : (tabs (FinSum.univ Y) y0 zs).E F = (octets (64 * k)).E fun b => (tabs (FinSum.univ Y) y0 zs).E fun h =>
      F (over ((List.range k).map fun a => (f a, chunk b a)) h) := by
  rw [again_list y0 hn ((List.range k).map f) (fun x hx => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact hf a (List.mem_range.1 ha)) F, List.length_map, List.length_range, Orc.iid_chunks]
  exact E_congr _ fun b => by rw [Orc.chunks, List.zip_map']
/-- A stream whose chunks are those of b. -/
theorem stream_chunks (h : XQ → Y) (d : Dom) (x b : Bytes) (k : Nat) (hl : b.length = 64 * k) (hb : ∀ v ∈ b, v < 256)
    (e : ∀ a < k, h (d, x, a) = chunk b a) : Lang.stream h d x (64 * k) = b := by
  have j := Orc.join_chunks hl hb
  rw [Orc.chunks, List.flatMap_map] at j
  unfold Lang.stream
  rw [show (64 * k + 63) / 64 = k by omega,
    Sig.Encode.flatMap_congr' (g := fun a => Problems.bytesOf (chunk b a)) fun a ha => by rw [e a (List.mem_range.1 ha)]; rfl]
  exact (congrArg _ j).trans (List.take_of_length_le (Nat.le_of_eq hl))
/-- A table that names one value for each point. -/
theorem over_mem {X : Type} [DecidableEq X] {τ : Table X Y} {x : X} {y : Y} (hm : (x, y) ∈ τ) (one : ∀ y', (x, y') ∈ τ → y' = y)
    (h : X → Y) : over τ h x = y := by
  induction τ with
  | nil => cases hm
  | cons e τ ih =>
    obtain ⟨a, b⟩ := e
    by_cases c : a = x
    · subst c
      unfold over look
      rw [if_pos rfl]; exact one b List.mem_cons_self
    · have := ih ((List.mem_cons.1 hm).resolve_left fun z => c (by cases z; rfl)) fun y' m => one y' (List.mem_cons_of_mem _ m)
      unfold over look
      rw [if_neg c]; exact this
end MlDsa.Signer.Sd
