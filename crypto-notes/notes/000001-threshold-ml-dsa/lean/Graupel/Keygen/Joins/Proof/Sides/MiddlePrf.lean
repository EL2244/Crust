import Graupel.Keygen.Joins.Proof.Sides.MiddleKem
open Common Common.Hop Graupel.Proof
/-! # Resharing beside a second PRF: the stores over the problem on both functions -/
noncomputable section
namespace Graupel.Reshare.Joins.Sides
open Classical Function Common Graupel.Proof.Hops.Tool _root_.Graupel.Reshare.Keys
open Common (Tab avg laws Game Layer)
open Graupel.Proof.Text (serve_const map_twice map_then)
variable {E : Evaluator} {L : Line} {kem : Kem} {Z W W' : Type} {V : W → Type} {V' : W' → Type} {γ : Key → kem.CT → Z → Key}
  (F : Prims E L (kem.showing γ).CT) (C : Finset (Seat L))

def sideOn (key : kem.CT → Z → Prog W V Key) (k : Lasts L (kem.showing γ)) (y : Side L kem Z) (v : Vault L kem.CT) : Prog W V Key :=
  if (y.1, y.2.1) ∈ v.caps then key y.2.1 y.2.2 else pure (γ (kem.decaps (k.2 y.1).dk y.2.1) y.2.1 y.2.2)
/-- The run at level 4, where key answers for γ on capsules between honest machines. -/
def runAt (use : Keys.Use L kem.CT V) (key : kem.CT → Z → Prog W V Key) (B : Caller L γ) : Prog W V Bool :=
  closed (rings L (kem.showing γ)) >>= fun k => ran (ext (vault F C 4 false (means (bared k) use)) (sideOn (kem := kem) key (bared k))) sound
    (B (issued C (bared k))) (Vault.start (kem := kem.showing γ) C 4 k.2)
theorem runAt_via (ρ : (z : W) → Prog W' V' (V z)) (use : Keys.Use L kem.CT V) (key) (B : Caller L γ) :
    (runAt F C use key B).via ρ = runAt F C (fun n o x => (use n o x).via ρ) (fun c z => (key c z).via ρ) B := by
  simp only [runAt, Hop.via_bind, closed_via, ran_via]
  congr 2; funext k; congr 1; funext x t
  rcases x with x | y
  · exact vault_via ..
  · simp only [ext, sideOn, Hop.via_map, via_ite]; rfl
abbrev Asked (L : Line) (kem : Kem) (Z : Type) := Two (Both.Ans (kem := kem) (Z := Z)) (PrfAsk.Ans (L := L) (CT := kem.CT))
def useB (back : Bool) : Keys.Use L kem.CT (Asked L kem Z) := fun n _ x => match n, back with
  | .capsule c, false => call (Sum.inl (c, Sum.inl x)) | n, _ => call (Sum.inr (n, x))
theorem toBoth_run (back : Bool) (B : Caller L γ) : (toBoth F C back).run B () =
    aside lawL (runAt F C (useB (kem := kem) back) (fun c z => call (R := Asked L kem Z) (Sum.inl (c, Sum.inr z))) B) := by
  have e : (toBoth F C back).host = fun x (t : Lasts L (kem.showing γ) × Vault L kem.CT) => (fun r => (r.1, t.1, r.2)) <$>
      ext (vault F C 4 false (means t.1 (useB (kem := kem) back))) (sideOn (kem := kem) (fun c z => call (R := Asked L kem Z) (Sum.inl (c, Sum.inr z))) t.1) x t.2 := by
    funext x t
    rcases x with x | ⟨d, c, z⟩
    · dsimp only [toBoth, ext]
      congr 3; funext n o x
      cases n <;> cases back <;> rfl
    · dsimp only [ext]
      rw [map_twice]; rfl
  unfold Layer.run runAt ran
  rw [e]
  unfold toBoth
  dsimp only
  rw [map_then]
  congr 2; funext k
  exact (congrArg (· >>= _) (serve_const (fun k : Lasts L (kem.showing γ) => ext (vault F C 4 false (means k (useB (kem := kem) back)))
    (sideOn (kem := kem) (fun c z => call (R := Asked L kem Z) (Sum.inl (c, Sum.inr z))) k)) ..)).trans (map_then ..)
def keyR (γ : Key → kem.CT → Z → Key) (c : kem.CT) (z : Z) : Prog _ (Keys.Both.Ans (L := L) (CT := kem.CT)) Key :=
  (γ · c z) <$> call (Sum.inl (Name.capsule c))
theorem both_true (back : Bool) (B : Caller L γ) : (both F true).chance (fun _ => (toBoth F C back).run B ()) =
    (wins lawR (runAt F C (useR F (if back then 0 else 4)) (keyR γ) B) fun _ => none).toReal := by
  rw [toBoth_run]
  refine (chance_route (r := fun | (c, .inl x) => (F.prf · x) <$> call c | (c, .inr z) => (γ · c z) <$> call c)
    (fun | (_, .inl _) => rfl | (_, .inr _) => rfl) _).trans ?_
  rw [← wins_renamed (ν := laws (fun _ : kem.CT => unif Key) lawL) (ν' := lawR) (Sum.map Name.capsule id) (fun | .inl _ => id | .inr _ => id)
    (Sum.map_injective.2 ⟨fun _ _ => Name.capsule.inj, injective_id⟩) (by rintro (_ | _) <;> exact PMF.map_id (lawR _)),
    runAt_via, runAt_via]
  congr 3
  funext n o x
  cases back <;> cases n <;> rfl
abbrev Cell (L : Line) (kem : Kem) (Z : Type) := PrfAsk L kem.CT ⊕ kem.CT × Z
abbrev Cell.Ans : Cell L kem Z → Type := Two PrfAsk.Ans fun _ => Key
def lawU : (c : Cell L kem Z) → PMF c.Ans := laws lawL fun _ => unif Key
def placed (back : Bool) : Cell L kem Z → Both kem Z ⊕ PrfAsk L kem.CT
  | .inl (n, x) => match n, back with | .capsule c, false => .inl (c, .inl x) | n, _ => .inr (n, x)
  | .inr (c, z) => .inl (c, .inr z)
def unplaced : (back : Bool) → (c : Cell L kem Z) → Asked L kem Z (placed back c) → c.Ans
  | true, .inl (.capsule _, _) | false, .inl (.capsule _, _) | _, .inl (.dealt .., _) | _, .inl (.hk _, _) | _, .inl (.coin .., _)
  | _, .inl (.made .., _) | _, .inl (.stored .., _) | _, .inr _ => id
theorem both_false (back : Bool) (B : Caller L γ) : (both F false).chance (fun _ => (toBoth F C back).run B ()) =
    (wins lawU (runAt F C (fun n _ x => call (R := Cell.Ans) (Sum.inl (n, x))) (fun c z => call (R := Cell.Ans) (Sum.inr (c, z))) B)
      fun _ => none).toReal := by
  rw [toBoth_run]
  refine (chance_route (r := fun c : Both kem Z => call c) (fun _ => rfl) _).trans ?_
  rw [← wins_renamed (ν := lawU) (ν' := laws (fun | (_, .inl x) => x.dist | (_, .inr _) => unif Key) lawL) (placed back) (unplaced back) ?_ ?_,
    runAt_via, runAt_via]
  · congr 3
    · funext n o x
      cases back <;> cases n <;> rfl
    · cases back <;> rfl
  · rintro (⟨n, x⟩ | ⟨c, z⟩) (⟨n', x'⟩ | ⟨c', z'⟩) h <;> cases back <;> (try cases n) <;> (try cases n') <;> simp_all [placed]
  · rintro (⟨n, x⟩ | ⟨c, z⟩) <;> cases back <;> (try cases n) <;> exact PMF.map_id _
end Graupel.Reshare.Joins.Sides
