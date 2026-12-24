import RobustTables.Proof.Coded.TestsRing

/-! # Accounts on finite data: the tests on statements -/
noncomputable section
namespace RobustTables
namespace Coded
open Finset Function Common RobustTools Classical
variable {G : Checks} {W : G.Rg → Type} (pt : ∀ c, G.η c → W c → G.K c) (S : Sheets G W) (t : Talk G) (c : G.Rg)

theorem depth_read : Checks.depth (S.read pt) = depth S := rfl
theorem length_read : t.read.length = t.length := List.length_map _
theorem said_read (n : ℕ) : Checks.said t.read c n = fun m => (said t c n).getD m 0 := by
  simp only [Checks.said, Talk.read, said, List.getElem?_map]
  cases t[n]? with
  | none => funext m; simp
  | some y => rfl
theorem coin_read (n : ℕ) : Checks.coin t.read c n = (coins t c n).2 := by
  simp only [Checks.coin, Talk.read, coins, List.getElem?_map]
  cases t[n]? <;> rfl
theorem omega_read (p : ℕ) : Checks.omega t.read c p = (coins t c 0).1.1 (G.pair c p).1 * (coins t c 0).1.2 (G.pair c p).2 := by
  simp only [Checks.omega, Talk.read, coins, List.getElem?_map]
  cases t[0]? with
  | none => simp
  | some y => rfl
theorem stops_read : Checks.Stops (S.read pt) t.read ↔ Stops S t := by
  simp only [Checks.Stops, Stops, length_read, coin_read]; rfl
theorem sound_read (h : G.Hand) (e : Part G) : Checks.Sound (S.read pt) h e.read ↔ Sound S (fun c => (pt c (h c).1, (h c).2)) e := by
  refine forall_congr' fun c => ?_
  rw [Sheets.read, Sheet.holds_iff]
  exact Iff.of_eq (congrArg (fun v => (S c).holds v = true) ((S c).wires_read (pt c) (h c) (e c)))
end Coded
open Coded

theorem codedTests : CodedTests := fun G _ pt S t =>
  ⟨forall_congr' fun c => (S c).ok_iff (pt c) G.cap, fun ok hp c => (S c).straight (ok c).1 (hp c), rfl,
    fun c => ⟨(S c).length_all (pt c), (S c).length_products (pt c)⟩, stops_read pt S t, sound_read pt S⟩

end RobustTables
