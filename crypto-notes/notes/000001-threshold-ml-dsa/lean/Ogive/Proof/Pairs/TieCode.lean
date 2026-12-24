import Ogive.Proof.Pairs.TieLogic
/-! # The front with named draws, with its names forgotten, is the front -/
noncomputable section
namespace Ogive.Pairs.Sym.Named
open Classical Finset Function Common Common.Hop
open Ogive.Front (Shadow Inner AllListed)
open Ogive.Pairs.Front (InB Hid)
variable {slots : Bool} {Γ : Setting} {α : Type} {A : Mat}
/-- No named draw stands at a point of the hash of FIPS 204. -/
def Fair (x : Low slots Γ) : Prop := ∀ y, x ≠ .cell (.base (.inl y))
abbrev tied (slots : Bool) (Γ : Setting) (A : Mat) : Pairing (Code slots Γ) (Front.Code slots Γ) := (routed Fair (erase A)).state (Shadow (.pairs slots) Γ)
theorem tied_low {x : Low slots Γ} (f : Fair x) : (tied slots Γ A).T (low x) (erase A x : Ogive.Front.Below _ _) :=
  fun _ => (routed Fair (erase A)).bind ⟨tame_call f, Common.via_call _ _⟩ fun _ => (routed Fair (erase A)).pure _
theorem tied_draw (p : PMF α) : (tied slots Γ A).T (draw p) (Ogive.Front.draw p) :=
  fun _ => (routed Fair (erase A)).bind (x := sample p) (y := sample p) ⟨fun _ => trivial, rfl⟩ fun _ => (routed Fair (erase A)).pure _
theorem tied_look (z : Ora slots Γ) : (tied slots Γ A).T (look z) (Ogive.Front.look z) := by
  rcases z with y | z
  · exact tied_low (x := .hash y) nofun
  · exact (tied slots Γ A).bind Pairing.get fun s => Pairing.elim _ ((tied slots Γ A).bind (tied_low (x := .cell (.base (.inr z))) nofun) fun _ =>
      (tied slots Γ A).bind (Pairing.modify _) fun _ => (tied slots Γ A).pure _) fun _ => (tied slots Γ A).pure _
theorem tied_run (p : Pairs.Code slots Γ α) : (tied slots Γ A).T (run p) (Ogive.Front.run p) := routed_serve tied_look p
theorem tied_write (x : Point slots Γ) (v : x.Ans) : (tied slots Γ A).T (write x v) (Ogive.Front.write x v) := Pairing.modify _
theorem tied_write' (x : Point slots Γ) {v v' : x.Ans} (e : v = v') : (tied slots Γ A).T (write x v) (Ogive.Front.write x v') := e ▸ tied_write x v
theorem tied_done (pid : Hash) (S : Seats slots Γ) (j n : ℕ) {off off' : Γ.ρ.Wrap} (e : off = off') :
    (tied slots Γ A).T (low (.complete pid S j n off)) (Ogive.Front.core (.complete n off')) := e ▸ tied_low (x := .complete pid S j n off) nofun
theorem tied_toss (x : Hash × ℕ) : (tied slots Γ A).T (toss x) (Ogive.Front.toss (M := model slots Γ) () x) :=
  (tied slots Γ A).bind (tied_low (x := .toss) nofun) fun _ => Pairing.ite ((tied slots Γ A).bind (Pairing.modify _) fun _ => (tied slots Γ A).pure _)
    ((tied slots Γ A).pure _)
theorem tied_fails (S : Seats slots Γ) (x : Hash × ℕ × Fin 2) : (tied slots Γ A).T (fails S x) (Ogive.Front.fails A x) :=
  (tied slots Γ A).bind Pairing.get fun _ => Pairing.elim _ ((tied slots Γ A).bind (tied_low (x := .cell (.fail x.1 S x.2.1)) nofun) fun _ =>
    (tied slots Γ A).bind (Pairing.modify _) fun _ => (tied slots Γ A).pure _) fun _ => (tied slots Γ A).pure _
variable (t : Vec 6 Fq) (i : Γ.Party) (pid : Hash) (live : Option (List Bool)) (k : Keeper slots Γ)
theorem tied_commit₀ (a K : ℕ) : (tied slots Γ A).T (commit₀ A i pid k a K) (Ogive.Front.commit A Hid i k pid a K) :=
  Pairing.elim _ ((tied slots Γ A).pure _) fun P => (tied slots Γ A).bind (tied_low (x := .cell (.first pid P.S P.p a K)) nofun) fun _ =>
    Pairing.elim _ ((tied slots Γ A).pure _) fun _ => (tied slots Γ A).bind (Pairing.each fun _ => Pairing.each fun _ =>
      Pairing.ite (Pairing.ite (tied_fails _ _) ((tied slots Γ A).map _ (tied_run _))) ((tied slots Γ A).pure _)) fun _ =>
      Pairing.ite ((tied slots Γ A).pure _) ((tied slots Γ A).bind (Pairing.modify _) fun _ => (tied slots Γ A).pure _)
theorem tied_complete (P : Pool slots Γ) (a K : ℕ) (cm sum) : (tied slots Γ A).T (complete A pid P a K cm sum)
    (Ogive.Front.complete A Hid pid P a K cm sum (fun y => discard (Ogive.Front.toss (M := model slots Γ) () y)) fun _ => 0) := by
  unfold complete Ogive.Front.complete strings Found
  refine (tied slots Γ A).bind Pairing.get fun s => ?_
  dsimp only
  refine (tied slots Γ A).bind (Pairing.each fun t => Pairing.ite ?_ ((tied slots Γ A).pure _)) fun _ => ?_
  · refine (tied slots Γ A).bind (Pairing.discard (tied_toss _)) fun _ => (tied slots Γ A).bind Pairing.get fun s' => ?_
    refine (tied slots Γ A).bind (tied_done _ _ _ _ (by congr!)) fun _ =>
      Pairing.each fun _ => Pairing.ite ((tied slots Γ A).pure _) ((tied slots Γ A).map _ (tied_run _))
  refine (tied slots Γ A).bind (Pairing.discard (Pairing.each fun l => Pairing.ite ?_ ((tied slots Γ A).pure _))) fun _ => ?_
  · exact (tied slots Γ A).bind (tied_low (x := .cell (.rest pid P.S l a K)) nofun) fun _ => (tied slots Γ A).bind (tied_run _) fun _ => tied_write' _ (by congr!)
  · exact Pairing.ite (Pairing.modify _) ((tied slots Γ A).pure _)
theorem tied_open₀ (a K : ℕ) (cm sum) : (tied slots Γ A).T (open₀ A i pid k a K cm sum)
    (Ogive.Front.open A Hid i k pid a K cm sum (fun y => discard (Ogive.Front.toss (M := model slots Γ) () y)) fun _ => 0) :=
  Pairing.orElse _ <| (tied slots Γ A).option.bind (Pairing.need _) fun P => (tied slots Γ A).option.bind (Pairing.lift Pairing.get) fun _ =>
    (tied slots Γ A).option.bind (Pairing.test _) fun _ => Pairing.lift <| (tied slots Γ A).bind (tied_run _) fun _ =>
    (tied slots Γ A).bind (tied_run _) fun _ => (tied slots Γ A).bind (tied_run _) fun _ => (tied slots Γ A).bind (Pairing.modify _) fun _ =>
    (tied slots Γ A).bind Pairing.get fun _ => Pairing.ite
      ((tied slots Γ A).bind (tied_complete pid P a K cm sum) fun _ => (tied slots Γ A).bind (tied_run _) fun _ => (tied slots Γ A).pure _)
      ((tied slots Γ A).bind (tied_run _) fun _ => (tied slots Γ A).pure _)
theorem tied_place (S : Seats slots Γ) (d₁ : Hash) (mu : Bytes) (coin : Fin 2 → Key) {also also'} (h : ∀ x p, (tied slots Γ A).T (also x p) (also' x p))
    (l : List Attempt) (n : ℕ) : (tied slots Γ A).option.T (place pid S d₁ mu coin also l n) (Ogive.Front.place d₁ mu coin also' l n) := by
  induction l generalizing n with
  | nil => exact (tied slots Γ A).option.pure _
  | cons x l ih =>
    exact (tied slots Γ A).option.bind (Pairing.lift Pairing.get) fun _ => (tied slots Γ A).option.bind (Pairing.test _) fun _ =>
      (tied slots Γ A).option.bind (Pairing.need _) fun m =>
      (tied slots Γ A).option.bind (Pairing.mk' (tied_low (x := .place x.pid S x.j pid d₁ (coin (hidden Γ + 1)) n m mu) nofun)) fun _ =>
      (tied slots Γ A).option.bind (Pairing.lift (tied_write _ _)) fun _ =>
      (tied slots Γ A).option.bind (Pairing.lift (Pairing.elim _ ((tied slots Γ A).pure _) (h x))) fun _ =>
      Pairing.ite ((tied slots Γ A).option.pure _) ((tied slots Γ A).option.map _ (ih _))
theorem tied_commit (a K : ℕ) : (tied slots Γ A).T (commit A i pid k a K) (Front.commit A i pid k a K) := by
  refine (tied slots Γ A).bind (tied_commit₀ i pid k a K) fun ⟨r, k'⟩ => ?_
  dsimp only
  cases r <;> cases k'.pools pid <;> first | exact (tied slots Γ A).pure _ | exact tied_run _
theorem tied_open (a K : ℕ) (cm sum x) : (tied slots Γ A).T («open» A i pid k a K cm sum x) (Front.open A i pid k a K cm sum x) :=
  Pairing.elim _ ((tied slots Γ A).pure _) fun _ => (tied slots Γ A).map _ (tied_open₀ i pid k a K cm sum)
theorem tied_released (x : Attempt) : (tied slots Γ A).T (released x) (Front.released x) :=
  (tied slots Γ A).bind Pairing.get fun s => (tied slots Γ A).map _ (tied_low (x := .release ((s.number (x.pid, x.j)).getD 0)) nofun)
theorem tied_flags (d₁ : Hash) (start n : ℕ) (coin) : (tied slots Γ A).T (flags A t live k d₁ start n coin) (Front.flags A t live k d₁ start n coin) :=
  Pairing.orElse _ <| (tied slots Γ A).option.bind (Pairing.need _) fun _ => (tied slots Γ A).option.bind (Pairing.need _) fun _ =>
    (tied slots Γ A).option.bind (Pairing.need _) fun _ => (tied slots Γ A).option.bind (Pairing.test _) fun _ =>
    (tied slots Γ A).option.bind (Pairing.mk' (tied_run _)) fun _ => Pairing.lift <| (tied slots Γ A).bind (tied_run _) fun _ =>
    (tied slots Γ A).bind (tied_run _) fun _ => (tied slots Γ A).bind (Pairing.each fun _ => Pairing.elim _ ((tied slots Γ A).pure _) fun _ =>
      Pairing.ite (tied_released _) ((tied slots Γ A).pure _)) fun _ => Pairing.ite
      ((tied slots Γ A).bind ((tied slots Γ A).pure _) fun _ => (tied slots Γ A).bind (tied_run _) fun _ =>
        (tied slots Γ A).bind (tied_draw _) fun _ => (tied slots Γ A).pure _)
      ((tied slots Γ A).bind ((tied slots Γ A).map _ (tied_draw _)) fun _ => (tied slots Γ A).bind (tied_run _) fun _ =>
        (tied slots Γ A).bind (tied_draw _) fun _ => (tied slots Γ A).pure _)
theorem tied_call (d₁ : Hash) (n : ℕ) (value : Key) : (tied slots Γ A).T («call» k d₁ n value) (Front.call k d₁ n value) :=
  Pairing.orElse _ <| (tied slots Γ A).option.bind (Pairing.need _) fun _ => (tied slots Γ A).option.bind (Pairing.need _) fun _ =>
    (tied slots Γ A).option.bind (Pairing.need _) fun _ => (tied slots Γ A).option.bind (Pairing.test _) fun _ =>
    (tied slots Γ A).option.bind (Pairing.lift (tied_released _)) fun _ => (tied slots Γ A).option.pure _
theorem tied_plain (a : Rho × Mat) (m : Move slots Γ) (σ) : (tied slots Γ A).T (plain a m σ) (Front.plain a m σ) := (tied slots Γ A).map _ (tied_run _)
theorem tied_answer (a : Rho × Mat) (m : Move slots Γ) (σ) : (tied slots Γ a.2).T (answer a m σ) (Front.answer a m σ) := by
  cases m with
  | deal r => exact Pairing.ite ((tied slots Γ a.2).pure _) ((tied slots Γ a.2).map _ (tied_low (x := .deal r) nofun))
  | toss => exact tied_plain _ _ _
  | keep => exact tied_plain _ _ _
  | take => exact tied_plain _ _ _
  | commit => exact Pairing.ite ((tied slots Γ a.2).map _ (tied_commit _ _ _ _ _)) (tied_plain _ _ _)
  | «open» => exact Pairing.ite (Pairing.ite ((tied slots Γ a.2).map _ ((tied slots Γ a.2).map _ (tied_open _ _ _ _ _ _ _ _))) ((tied slots Γ a.2).pure _)) (tied_plain _ _ _)
  | list i r =>
    refine Pairing.orElse _ <| (tied slots Γ a.2).option.bind (Pairing.need _) fun _ => (tied slots Γ a.2).option.bind (Pairing.mk' (tied_run _)) fun _ =>
      Pairing.lift <| Pairing.ite ((tied slots Γ a.2).bind (Pairing.elim _ ((tied slots Γ a.2).pure _) fun _ => (tied slots Γ a.2).bind (tied_run _) fun _ =>
        tied_place _ _ _ _ _ (fun _ _ => (tied slots Γ a.2).map _ (tied_run _)) _ _) fun _ => (tied slots Γ a.2).pure _)
        ((tied slots Γ a.2).bind ((tied slots Γ a.2).pure _) fun _ => (tied slots Γ a.2).pure _)
  | flags => exact Pairing.elim _ ((tied slots Γ a.2).pure _) fun _ => (tied slots Γ a.2).map _ (Pairing.ite (tied_flags _ _ _ _ _ _ _) (tied_run _))
  | «call» => exact Pairing.elim _ ((tied slots Γ a.2).pure _) fun _ => (tied slots Γ a.2).map _ (Pairing.ite (tied_call _ _ _ _) (tied_run _))
/-- The named run around an adversary. -/
def whole (a : Rho × Mat) (B : Foe slots Γ) : Below slots Γ Forgery := Prod.fst <$> B.serve (reply a) (⟨.start, 0, fun _ => none⟩, .start)
theorem tied_whole (𝒜 : Adversary slots Γ) (a : Rho × Mat) : (routed Fair (erase a.2)).T (whole a (𝒜 a)) (front 𝒜 a) :=
  (routed Fair (erase a.2)).map _ (routed_serve (fun
    | .inl z, (_, s) => (routed Fair (erase a.2)).map _ (tied_run z.answer s)
    | .inr m, (σ, s) => (routed Fair (erase a.2)).map _ (tied_answer a m σ s)) _ _)
end Ogive.Pairs.Sym.Named
