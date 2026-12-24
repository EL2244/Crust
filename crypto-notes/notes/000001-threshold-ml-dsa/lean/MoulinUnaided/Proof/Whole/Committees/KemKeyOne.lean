import MoulinUnaided.Proof.Whole.Committees.Reuse
import MoulinUnaided.Whole.Pairwise.KemHosts
open Common
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts.KemCode
open Classical
open Common (Layer)
open MoulinUnaided.Whole.Parts.Walk (Paths Only only_via only_serve through_at)
variable {G : Moulin.Engine.Setup} {T : Kinds} {α β ι Q' : Type} {R' : Q' → Type} {I Q₀ : Type} {R₀ : Q₀ → Type} {B : Net G T I R₀}
  {N : Hosts G} {K : Kem} {nb : ℕ} {f : Public N → Prf G T} {Λ : Layer I R₀ α (Public N) Ans Bool} {S : Sight B Λ.σ}
theorem only_read {good : Q' → Prop} (z : Site) : Only good (read (cell Λ) z : Cells Λ T R' _) fun _ => True := by
  rcases z with _ | _ <;> exact fun _ => trivial
theorem only_run {good : Q' → Prop} (p : Code β) : Only good (run (cell Λ) p : Cells Λ T R' _) fun _ => True :=
  only_via _ only_read
theorem only_hosts {good : Q' → Prop} : Only good (hosts K (read (cell Λ)) : Cells Λ T R' (Drawn N)) fun _ => True :=
  fun w => only_via (made K id w.1 w.2) only_read
theorem upon_one {level : ℕ} {start : ι → Cells Λ T R' (Drawn N)} {ora : Drawn N → (y : Ora N T) → Cells Λ T R' y.Reply}
    {good : Drawn N → Q' → Prop} (hs : ∀ i, Only (fun _ => False) (start i) fun _ => True)
    (ho : ∀ k y, Only (good k) (ora k y) fun _ => True) (A) (i) :
    Paths ((upon K Λ nb f S level start ora).run A i) [] fun l => ∃ k, ∀ y ∈ l, good k y := by
  have step (K' : Pairwise.Kem) (x) (s : Drawn N × Notes N T × B.μ × Λ.σ × Vault N T) :
      Only (good s.1) ((atop K' nb f (closed Λ) S level start ora).host x s) fun r => r.2.1 = s.1 := by
    refine Only.map (only_serve _ (fun y w => ?_) _) fun _ => rfl
    rcases y with _ | _ | _ | _ | _ | _ | _ <;> obtain ⟨m, z, v⟩ := w
    all_goals first
      | trivial
      | exact Only.map (only_inside (Λ := closed Λ) _) fun _ => trivial
      | exact Only.map (only_via _ (ho _)) fun _ => trivial
  refine through_at (upon K Λ nb f S level start ora) (fun s => s.1)
    (fun i => (hs i).bind fun _ _ => (only_inside (Λ := closed Λ) _).bind fun _ _ => trivial) ?_
    (fun a s => Only.map (only_inside (Λ := closed Λ) _) fun _ => trivial) A i
  rintro (x | z) s
  · by_cases fit : Fits x
    · exact (congrArg (Only _ · _) (if_pos fit)).mpr ((only_run _).bind fun K' _ => step K' x s)
    · exact (congrArg (Only _ · _) (if_neg fit)).mpr rfl
  · exact Only.map (only_read z) fun _ => rfl
variable (K Λ nb f S) (A : I × Public N → Prog (Up B N ⊕ Site) (Two (Up.Reply B N) Val) α)
theorem table_one : Paths ((toTable K Λ nb f S).run A ()) [] fun l => ∀ y ∈ l, ∀ z ∈ l, y.2.1 = z.2.1 := by
  refine Paths.imp (upon_one (good := fun k y => y.2.1 = k.pk) (fun _ => only_hosts) (fun k y => ?_) A ())
    fun l ⟨c, h⟩ y hy z hz => (h y hy).trans (h z hz).symm
  cases y
  exacts [only_run _, ⟨rfl, fun _ => trivial⟩, trivial]
theorem pair_one : Paths ((toPair K Λ nb f S).run A ()) [] fun l => ∀ y ∈ l, ∀ z ∈ l, y.2.1 = z.2.1 := by
  refine Paths.imp (upon_one (good := fun k y => y.2.1 = k.pk) (fun _ => only_hosts) (fun k y => ?_) A ())
    fun l ⟨c, h⟩ y hy z hz => (h y hy).trans (h z hz).symm
  cases y
  exacts [only_run _, fun _ => trivial, ⟨rfl, fun _ => trivial⟩]
end MoulinUnaided.Whole.Pairwise.OnHosts.KemCode
