import Rime.Proof.Bound.Fit
import Rime.Proof.Bound.RowKey
import Rime.Proof.Bound.Statement
open Common.Hop
noncomputable section
namespace Rime.Bound
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen
section
variable {I Q α I' Q' α' T : Type} {R : Q → Type} {R' : Q' → Type}
theorem sends_on (tl : Tools) {L : Layer I R α I' R' α'} {o o' Inv m c ans} {data : L.σ → T} (r : L.Reads o o' data ans c)
    (s : L.Steps o (onBelow (!o' ·)) Inv m) {A N} (h : Sends o A N) : Sends o' (L.run A) (m * (N + 2)) :=
  (tl.passes _ _ _ _ _ _ _ _ L o o' c (tl.solves _ _ _ _ _ _ _ _ _ L o o' data ans c r).1).2.1 A _
    ((tl.owns _ _ _ _ _ _ _ _ L o _ A N h).1 Inv m s)
theorem _root_.Common.Hop.ShapedAbove.sends (tl : Tools) {L : Layer I R α I' R' α'} {o o' fits c w m j adds} {data : L.σ → T}
    (h : ShapedAbove L o o' data fits c w m j adds) {A N} (s : Sends o A N) : Sends o' (L.run A) (m * (N + 2)) :=
  let ⟨_, _, r, _, t, _⟩ := h; sends_on tl r t s
theorem _root_.Common.Hop.Shaped.reads {L : Layer I R α I' R' α'} {o o' fits c w j adds} {data : L.σ → T} (h : Shaped L o o' data fits c w j adds) :
    ∃ ans, L.Reads o o' data ans c := let ⟨a, _, r, _⟩ := h; ⟨a, r⟩
end
theorem signer_steps (L : Scheme) {ι : Type} [Fintype ι] (i : ι) :
    (toSigner L i).Steps (fun _ => false) (onBelow (!(fun _ => false) ·)) (fun _ => True) 1 := by
  refine ⟨fun _ _ _ => trivial, fun x s _ _ => ?_, fun _ _ _ => trivial⟩
  simp only [toSigner]; split
  exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
theorem pair_steps (K : Kem) {ι : Type} [Fintype ι] (c n : ℕ) (i : ι) :
    (toPair K c n i).Steps (fun _ => false) (onBelow (!(fun _ => false) ·)) (fun _ => True) 1 := by
  refine ⟨fun _ _ _ => trivial, fun x s _ _ => ?_, fun _ _ _ => trivial⟩
  obtain ⟨y, z, l, u, b⟩ := s
  cases x <;> simp only [toPair]
  · trivial
  · split_ifs <;> first | trivial | exact fun _ _ => trivial
  · split_ifs <;> first | trivial | exact ⟨le_rfl, fun _ => trivial⟩
theorem key_steps (F : Prf) {ι : Type} [Fintype ι] (i : ι) :
    (toKey F i).Steps (fun _ => false) (onBelow (!(fun _ => false) ·)) (fun _ => True) 1 := by
  refine ⟨fun _ _ _ => trivial, fun x s _ _ => ?_, fun _ _ _ => trivial⟩
  simp only [toKey]; split_ifs
  exacts [⟨le_rfl, fun _ => trivial⟩, ⟨Nat.zero_le _, fun _ => trivial⟩, trivial]
variable (tl : Tools)
include tl in
theorem asksKey (kem : KemShape) (prf : PrfShape) {G : Setting} {T : Signer G} {C' ld w} (h : Keygen.Fit T C' ld w) (r : ℕ) :
    AsksKey T w C' ld r := by
  refine ⟨fun i A N s y => ?_, fun c j i A N s y => ?_, fun c i A N s y => ?_⟩
  · obtain ⟨a, -, d⟩ := Shell.eufShape G T C' ld w h
    obtain ⟨_, b⟩ := (made_signer G.W.identity i 1).reads
    exact Law.calls_mono (sends_on tl b (signer_steps _ i) (sends_on tl a d s) y) (by beta_reduce; omega)
  · obtain ⟨_, b⟩ := (made_pair G.W.kem (G.n ^ 2) j i 1).reads
    have := sends_on tl (kem G T c C' ld w r (fun _ => false) h).1 (steps_mark _ (kem G T c C' ld w r (fun _ => true) h).2) s
    rw [tl.composes] at this
    exact Law.calls_mono (sends_on tl b (pair_steps _ _ j i) this y) (by beta_reduce; omega)
  · obtain ⟨_, b⟩ := (made_prf G.W.prf i 1).reads
    obtain ⟨Inv, -, d⟩ := (prf G T c C' ld w r (fun _ => true) h).2
    have := sends_on tl (prf G T c C' ld w r (fun _ => false) h).1 (steps_mark _ d) s
    rw [tl.composes] at this
    exact Law.calls_mono (sends_on tl b (key_steps _ i) this y) (by beta_reduce; omega)
include tl in
theorem asksOpen {ℓ : Line} {W : World ℓ.n} {C' : PieceSet (Open.setting ℓ W)} {ld}
    (h : Keygen.Fit (Open.signer ℓ W) C' ld (Sess.work ℓ)) (r : ℕ) : AsksOpen C' ld r := by
  refine ⟨fun weak A N s y => ?_, fun j A N s y => ?_⟩
  · obtain ⟨a, -, d⟩ := Sess.otherShapes.2.1 ℓ W weak
    have := sends_on tl a d ((leads_tries C' le_rfl False).sends tl ((leads_dealt tl h r False).sends tl s)) y
    rwa [one_mul] at this
  · obtain ⟨_, b⟩ := (made_signer W.identity j 1).reads
    obtain ⟨u, -, v⟩ := Sess.otherShapes.1 ℓ W C'
    have z := (leads_dealt tl h r False).sends tl s
    beta_reduce
    generalize (toDealt (Open.signer ℓ W) C' ld r).run A = B at z ⊢
    have a := sends_on tl u v z
    have d := sends_on tl b (signer_steps W.identity j) a y
    exact Law.calls_mono d (by omega)

theorem even {β : Type} {p : PMF β} {f : Fintype β} (h : ∀ n : Nonempty β, p = @unif β f n) :
    ∃ (_ : Fintype β) (_ : Nonempty β), p = unif β := ⟨f, ⟨p.support_nonempty.some⟩, h _⟩
theorem flat_laws {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)}
    (h : Flat ν) (h' : Flat ν') : Flat (laws ν ν') := fun | .inl z => h z | .inr z => h' z
theorem flat_none {V : Empty → Type} (ν : (z : Empty) → PMF (V z)) : Flat ν := fun z => z.elim
theorem flat_use : Flat Use.law := fun u => by cases u <;> exact even fun _ => rfl
variable {G : Setting} {T : Signer G}
theorem flat_name : Flat (DrawName.law (G := G)) := fun u => by cases u <;> exact even fun _ => rfl
theorem flat_deal : Flat (Deal.law (G := G)) := fun u => by cases u <;> exact even fun _ => rfl
theorem flat_pt : Flat (Point.law (G := G)) := fun u => by
  cases u <;> first | exact flat_name _ | exact flat_deal _ | exact even fun _ => rfl
theorem flat_cell : Flat (Cell.law (G := G)) := fun u => by
  cases u
  case seed i x => cases x <;> exact even fun _ => rfl
  all_goals first | exact flat_name _ | exact flat_deal _ | exact flat_use _ | exact even fun _ => rfl
theorem flatKey (h : Flat T.law) (C' : PieceSet G) (ld : Party G) (r : ℕ) : FlatKey T C' ld r :=
  have o : Flat (laws (Ora.law (T := T)) (Cell.law (G := G))) := flat_laws
    (fun | .h x => flat_pt x | .a _ => (even fun _ => rfl) | .s x => h x | .f _ => even fun _ => rfl) flat_cell
  ⟨flat_laws (flat_none _) o, o, fun _ => ⟨o, o⟩,
    fun | .s x => h x | .f _ => (even fun _ => rfl) | .own _ u => flat_use u | .pair _ _ u => flat_use u,
    fun _ c => flat_use c.2, fun _ => flat_none _, fun _ _ => flat_none _, fun _ _ => ⟨fun _ => even fun _ => rfl, flat_none _⟩⟩
theorem flat_open (ℓ : Line) (W : World ℓ.n) : Flat (Open.signer ℓ W).law := fun u => by cases u <;> exact even fun _ => rfl
theorem flat_masked (ρ : Row) (W : World ρ.n) : Flat (Masked.signer ρ W).law := fun u => by cases u <;> exact even fun _ => rfl
theorem flat_own (ℓ : Line) (W : World ℓ.n) : Flat (Sess.Own.law (ℓ := ℓ) (W := W)) :=
  fun | .h x => flat_open ℓ W x | .pad .. => even fun _ => rfl
include tl in
theorem sides_of (kem : KemShape) (prf : PrfShape) : Sides :=
  ⟨fun ℓ h W C' ld _ f _ r => ⟨asksKey tl kem prf (fitOpen h f) r, asksOpen tl (fitOpen h f) r, flatKey (flat_open ℓ W) C' ld r,
      flat_own ℓ W, flat_laws (fun _ => even fun _ => rfl) (flat_own ℓ W), fun _ _ => even fun _ => rfl, flat_none _⟩,
    fun ρ h W C' ld _ f _ r => ⟨asksKey tl kem prf (fitMasked h f) r, flatKey (flat_masked ρ W) C' ld r,
      fun | .s x => flat_masked ρ W x | .f _ | .tok _ | .pad .. | .mk .. => even fun _ => rfl, flat_none _⟩⟩
end Rime.Bound
