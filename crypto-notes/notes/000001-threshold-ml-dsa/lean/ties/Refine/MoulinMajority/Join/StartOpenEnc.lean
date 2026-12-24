import Refine.MoulinMajority.Join.StartOpen
import Refine.MoulinMajority.Join.StartOpenWire
open MoulinMajority
noncomputable section
namespace Refine.Moulin
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority
open Refine.Moulin.Msg (runW runW_bind runW_pure)
variable {G : Setup} (k : Kit G) (X : Tables) (ch : Pick)

def encOne (s : Wires G) (i : Party G) : W G (Party G × Bytes × ℕ) := do
  let key := committeeKey s i
  need' (k.K.key key)
  let some y ← MoulinMajority.down (.sec (.enc (if i ∈ G.corrupt then .inr key else .inl (k.host i)))) | failure
  pure (i, y)

def encFold (s : Wires G) : List (Party G) → Safe G × KemState G × Feed → List (Party G × Bytes × ℕ) × Safe G × KemState G × Feed
  | [], st => ([], st)
  | i :: xs, (sf, rg, f) =>
    let y := k.K.enc (if i ∈ G.corrupt then committeeKey s i else sf.pk (k.host i)) ((sf.u.read sf.pos 32).getD · 0)
    let sf' : Safe G := { sf with pos := sf.pos + 32, kems := sf.kems ++ [List.ofFn y.2] }
    let rf : KemState G × Feed := if i ∈ G.corrupt then (rg, f) else ((rg.1, rg.2 ++ [ringEntry k ch f.i rg (k.host i)]), ⟨f.u, f.i + 1⟩)
    let r := encFold s xs (sf', rf.1, rf.2)
    ((i, y.1, sf.kems.length) :: r.1, r.2)

namespace Start
theorem runW_need_true (p : Prop) (hp : p) (w : Wires G) (b : GameState G × Safe G × KemState G) (f : Feed) :
    runW k X ch (need' p) w b f = ((some (), w), b, f) := by
  simp only [need', if_pos hp]; rfl
theorem runW_need_false (p : Prop) (hp : ¬ p) (w : Wires G) (b : GameState G × Safe G × KemState G) (f : Feed) :
    runW k X ch (need' p) w b f = ((none, w), b, f) := by
  simp only [need', if_neg hp]; rfl
theorem runW_failure {α : Type} (w : Wires G) (b : GameState G × Safe G × KemState G) (f : Feed) :
    runW k X ch (failure : W G α) w b f = ((none, w), b, f) := rfl
end Start
open Refine.Moulin.Start

theorem runW_encs (s w : Wires G) (xs : List (Party G)) (z : GameState G) (sf : Safe G) (rg : KemState G) (f : Feed)
    (hkey : ∀ i ∈ xs, k.K.key (committeeKey s i)) (hpos : sf.pos + 32 * xs.length ≤ 2 ^ 25)
    (hroom : xs = [] ∨ rg.2.length + (xs.filter (· ∉ G.corrupt)).length ≤ k.m)
    (hhost : ∀ i ∈ xs, i ∉ G.corrupt → k.host (k.host i) = k.host i) :
    runW k X ch (xs.mapM (encOne k s)) w (z, sf, rg) f =
      ((some (encFold k ch s xs (sf, rg, f)).1, w), (z, (encFold k ch s xs (sf, rg, f)).2.1, (encFold k ch s xs (sf, rg, f)).2.2.1),
        (encFold k ch s xs (sf, rg, f)).2.2.2) := by
  induction xs generalizing sf rg f with
  | nil => rfl
  | cons i xs ih =>
    replace hroom := hroom.resolve_left nofun
    have hk := hkey i (List.mem_cons_self ..)
    have hsec : ∀ (x : SecretCall G) (hx : x.kept = false) (w : Wires G) (b : GameState G × Safe G × KemState G) (f : Feed),
        runW k X ch (MoulinMajority.down (.sec x hx)) w b f =
          ((some (safeAt k X ch x b.2 f).1, w), (b.1, (safeAt k X ch x b.2 f).2.1), (safeAt k X ch x b.2 f).2.2) :=
      fun _ _ _ _ _ => rfl
    have hp1 : sf.pos + 32 ≤ 2 ^ 25 := by simp at hpos; omega
    rw [List.mapM_cons, runW_bind]
    unfold encOne
    rw [runW_bind, runW_need_true k X ch _ hk]
    simp only
    rw [runW_bind]
    erw [hsec]
    by_cases hC : i ∈ G.corrupt
    · have e : (if i ∈ G.corrupt then Sum.inr (committeeKey s i) else Sum.inl (k.host i)) = (Sum.inr (committeeKey s i) : Party G ⊕ Bytes) := if_pos hC
      rw [e, safeAt_enc_key k X ch sf rg f _ hp1]
      simp only
      rw [runW_pure]
      simp only
      rw [runW_bind]
      erw [ih]
      · simp only [encFold, if_pos hC]; rfl
      · exact fun i' hi' => hkey i' (List.mem_cons_of_mem _ hi')
      · simp at hpos ⊢; omega
      · exact .inr (by simpa [hC] using hroom)
      · exact fun i' hi' => hhost i' (List.mem_cons_of_mem _ hi')
    · have e : (if i ∈ G.corrupt then Sum.inr (committeeKey s i) else Sum.inl (k.host i)) = (Sum.inl (k.host i) : Party G ⊕ Bytes) := if_neg hC
      rw [e]
      have hm : rg.2.length < k.m := by simp [hC] at hroom; omega
      rw [safeAt_enc_host k X ch sf rg f _ hp1 hm (hhost i (List.mem_cons_self ..) hC)]
      simp only
      rw [runW_pure]
      simp only
      rw [runW_bind]
      erw [ih]
      · simp only [encFold, if_neg hC]; rfl
      · exact fun i' hi' => hkey i' (List.mem_cons_of_mem _ hi')
      · simp at hpos ⊢; omega
      · exact .inr (by simp [hC] at hroom ⊢; omega)
      · exact fun i' hi' => hhost i' (List.mem_cons_of_mem _ hi')

theorem runW_encs_fail (s w : Wires G) (xs : List (Party G)) (z : GameState G) (sf : Safe G) (rg : KemState G) (f : Feed)
    (hbad : ∃ i ∈ xs, ¬ k.K.key (committeeKey s i)) (hpos : sf.pos + 32 * xs.length ≤ 2 ^ 25)
    (hroom : xs = [] ∨ rg.2.length + (xs.filter (· ∉ G.corrupt)).length ≤ k.m)
    (hhost : ∀ i ∈ xs, i ∉ G.corrupt → k.host (k.host i) = k.host i) :
    ∃ b' f', runW k X ch (xs.mapM (encOne k s)) w (z, sf, rg) f = ((none, w), b', f') := by
  induction xs generalizing sf rg f with
  | nil => simp at hbad
  | cons i xs ih =>
    replace hroom := hroom.resolve_left nofun
    have hsec : ∀ (x : SecretCall G) (hx : x.kept = false) (w : Wires G) (b : GameState G × Safe G × KemState G) (f : Feed),
        runW k X ch (MoulinMajority.down (.sec x hx)) w b f =
          ((some (safeAt k X ch x b.2 f).1, w), (b.1, (safeAt k X ch x b.2 f).2.1), (safeAt k X ch x b.2 f).2.2) :=
      fun _ _ _ _ _ => rfl
    have hp1 : sf.pos + 32 ≤ 2 ^ 25 := by simp at hpos; omega
    rw [List.mapM_cons, runW_bind]
    unfold encOne
    by_cases hk : k.K.key (committeeKey s i)
    · have hbad' : ∃ i ∈ xs, ¬ k.K.key (committeeKey s i) := by
        obtain ⟨i', hi', hn⟩ := hbad
        rcases List.mem_cons.1 hi' with rfl | hi'
        · exact absurd hk hn
        · exact ⟨i', hi', hn⟩
      have hh' : ∀ i ∈ xs, i ∉ G.corrupt → k.host (k.host i) = k.host i := fun i' hi' => hhost i' (List.mem_cons_of_mem _ hi')
      rw [runW_bind, runW_need_true k X ch _ hk]
      simp only
      rw [runW_bind]
      erw [hsec]
      by_cases hC : i ∈ G.corrupt
      · have e : (if i ∈ G.corrupt then Sum.inr (committeeKey s i) else Sum.inl (k.host i)) = (Sum.inr (committeeKey s i) : Party G ⊕ Bytes) := if_pos hC
        rw [e, safeAt_enc_key k X ch sf rg f _ hp1]
        simp only
        rw [runW_pure]
        simp only
        rw [runW_bind]
        obtain ⟨b', f', h⟩ := ih { sf with pos := sf.pos + 32, kems := sf.kems ++ [List.ofFn (k.K.enc (committeeKey s i) ((sf.u.read sf.pos 32).getD · 0)).2] } rg f hbad'
          (by simp at hpos ⊢; omega) (.inr (by simpa [hC] using hroom)) hh'
        erw [h]
        exact ⟨_, _, rfl⟩
      · have e : (if i ∈ G.corrupt then Sum.inr (committeeKey s i) else Sum.inl (k.host i)) = (Sum.inl (k.host i) : Party G ⊕ Bytes) := if_neg hC
        rw [e]
        have hm : rg.2.length < k.m := by simp [hC] at hroom; omega
        rw [safeAt_enc_host k X ch sf rg f _ hp1 hm (hhost i (List.mem_cons_self ..) hC)]
        simp only
        rw [runW_pure]
        simp only
        rw [runW_bind]
        obtain ⟨b', f', h⟩ := ih { sf with pos := sf.pos + 32, kems := sf.kems ++ [List.ofFn (k.K.enc (sf.pk (k.host i)) ((sf.u.read sf.pos 32).getD · 0)).2] }
          (rg.1, rg.2 ++ [ringEntry k ch f.i rg (k.host i)]) ⟨f.u, f.i + 1⟩ hbad'
          (by simp at hpos ⊢; omega) (.inr (by simp [hC] at hroom ⊢; omega)) hh'
        erw [h]
        exact ⟨_, _, rfl⟩
    · rw [runW_bind, runW_need_false k X ch _ hk]
      exact ⟨_, _, rfl⟩
end Refine.Moulin
