import LargeTables.Proof.Join.Steps
import MoulinTables.Proof.Engine.Normal

/-! # Five tables as one -/
noncomputable section
namespace LargeTables.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame Over
open MoulinTables.Run.Normal (join join_left join_right keeps_inl keeps_inr mean_aside)
open scoped ENNReal
namespace Normal

section Two
variable {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (ν : (z : Z ⊕ Z') → PMF (Two V V' z)) (T : Tab V) (T' : Tab V')
theorem ro_inl (z : Z) : ro ν (.inl z) (join T T') = (ro (V := V) (fun z => ν (.inl z)) z T).map fun r => (r.1, join r.2 T') := by
  rcases h : T z with _ | v
  · rw [ro_none _ h, ro_none ν (z := .inl z) h, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun v => by simp only [comp]; rw [join_left]; congr!)
  · rw [ro_some _ h, ro_some ν (z := .inl z) h, PMF.pure_map]
theorem ro_inr (z : Z') : ro ν (.inr z) (join T T') = (ro (V := V') (fun z => ν (.inr z)) z T').map fun r => (r.1, join T r.2) := by
  rcases h : T' z with _ | v
  · rw [ro_none _ h, ro_none ν (z := .inr z) h, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun v => by simp only [comp]; rw [join_right]; congr!)
  · rw [ro_some _ h, ro_some ν (z := .inr z) h, PMF.pure_map]
theorem join_none : join (V := V) (V' := V') (fun _ => none) (fun _ => none) = fun _ => none := by
  funext z; rcases z with z | z <;> rfl
end Two

variable {p : Profile} {F : Frame p} {α : Type}
variable (a : Tab (Hash.Ans F.setting)) (b : Tab fun _ : Bytes => Out) (c : Tab (Table.Val (F := F))) (d e : Tab (Wire.Table.Val (R := F.rings)))
def J : Tab (ZV F) := join (join (join (join a b) c) d) e
theorem J_none : J (F := F) (fun _ => none) (fun _ => none) (fun _ => none) (fun _ => none) (fun _ => none) = fun _ => none := by
  simp only [J, join_none]
theorem roPrime (z) : ro law (.inl (.inl (.inl (.inl z)))) (J a b c d e) = (ro (Hash.law _) z a).map fun r => (r.1, J r.2 b c d e) := by
  rw [J, ro_inl, ro_inl, ro_inl, ro_inl]; simp only [PMF.map_comp]; rfl
theorem roHash (z) : lawWith (ro law) (onHash z) (J a b c d e) = (ro (fun _ => unif Out) z b).map fun r => (r.1, J a r.2 c d e) := by
  rw [onHash, lawWith_call, J, ro_inl, ro_inl, ro_inl, ro_inr]; simp only [PMF.map_comp]; rfl
theorem roKeys (z) : lawWith (ro law) (onKeys z) (J a b c d e) = (ro Table.law z c).map fun r => (r.1, J a b r.2 d e) := by
  rw [onKeys, lawWith_call, J, ro_inl, ro_inl, ro_inr]; simp only [PMF.map_comp]; rfl
theorem roWire (z) : lawWith (ro law) (onWire z) (J a b c d e) = (ro Wire.Table.law z d).map fun r => (r.1, J a b c r.2 e) := by
  rw [onWire, lawWith_call, J, ro_inl, ro_inr]; simp only [PMF.map_comp]; rfl
theorem roSpare (z) : lawWith (ro law) (onSpare z) (J a b c d e) = (ro Wire.Table.law z e).map fun r => (r.1, J a b c d r.2) := by
  rw [onSpare, lawWith_call, J, ro_inr]; rfl
theorem primed (x : F.setting.Code α) :
    lawWith (ro law) (onPrime x) (J a b c d e) = (lawWith (ro (Hash.law _)) x a).map fun r => (r.1, J r.2 b c d e) := by
  rw [onPrime, lawWith_via]
  exact (lawWith_abs (fun a => J a b c d e) (fun z a => by rw [lawWith_call, roPrime]) x a).symm
theorem hashedP (x : P α) : lawWith (ro law) (x.via (onHash (F := F))) (J a b c d e) =
    (lawWith (ro fun _ => unif Out) x b).map fun r => (r.1, J a r.2 c d e) := by
  rw [lawWith_via]
  exact (lawWith_abs (fun b => J a b c d e) (fun z b => by rw [roHash]) x b).symm
theorem withP (x : Wire.With F.rings Bytes (fun _ => Out) α) :
    lawWith (ro law) (x.via fun | .inl z => onHash (F := F) z | .inr z => onWire z) (J a b c d e) =
    (lawWith (Common.under (ro fun _ => unif Out) (keeps Wire.Table.law)) x (d, b)).map fun r => (r.1, J a r.2.2 c r.2.1 e) := by
  rw [lawWith_via]
  refine (lawWith_abs (fun s : _ × _ => J a s.2 c s.1 e) (fun z s => ?_) x (d, b)).symm
  rcases z with z | z
  · rw [keeps_inl, PMF.map_comp]; exact (by rw [roHash]; rfl : lawWith (ro law) (onHash z) _ = _).symm
  · rw [keeps_inr, PMF.map_comp]; exact (by rw [roWire]; rfl : lawWith (ro law) (onWire z) _ = _).symm
theorem odds_eq (x : O F Prop) : Over.odds x = mean (lawWith (ro law) x fun _ => none) fun r => ind r.1 := by
  rw [Over.odds, ← mean_ind_true, MoulinCores.Blur.lazy_ro, mean_map]
end Normal
end LargeTables.Run
