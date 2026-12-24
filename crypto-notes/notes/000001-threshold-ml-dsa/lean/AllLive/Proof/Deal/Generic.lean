import AllLive.Proof.Sessions.Keys
/-! # The games of the dealer, over any calls -/
noncomputable section
namespace AllLive.Proof
open Classical Common Common.Hop Function
open Finset hiding image
open Rime (Key)
variable {G : Setting} {Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type}

theorem Fresh.call' {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} {ν' : (z : Z') → PMF (V' z)} (S : Set Z') (z : Z) :
    Fresh ν' S (pub z) (call z : Prog Z V _) := by simpa only [Common.via_call] using Fresh.left (ν' := ν') (S := S) (call z)

/-! ## The dealer -/
def firstG (draw : Fin 32 → Prog Q R Pair) : List (Fin 32) → Prog Q R (Option Pair)
  | [] => pure none
  | n :: l => do let x ← draw n; if G.r.Passes x then pure (some x) else firstG draw l
theorem firstG_via (r : (x : Q) → Prog Q' R' (R x)) (draw l) : (firstG (G := G) draw l).via r = firstG (G := G) (fun n => (draw n).via r) l := by
  induction l with
  | nil => rfl
  | cons n l ih => simp only [firstG, Common.via_bind, Common.via_ite, ih, Common.via_pure]
theorem firstPiece_eq (D : (u : Use G.r) → G.Code u.Ans) (i l) : firstPiece D i l = firstG (G := G) (drawPiece D i) l := by
  induction l with
  | nil => rfl
  | cons n l ih => simp only [firstPiece, firstG, ih]
/-- The dealer from its parts. -/
def dealG (ora : (z : Ora G.r G.κ) → Prog Q R z.Ans) (rho : Prog Q R Rho) (xs : Prog Q R (G.Party → Option Pair))
    (keys : Prog Q R (G.Party → G.Party → Key)) (parcel : Head → G.Party → Share G.r → Prog Q R (Parcel G.r G.κ))
    (ek : G.Party → G.κ.EK) : Prog Q R (Option (Dealt G.r G.κ)) :=
  if G.κ.Fit ek then do
    let rho ← rho
    let x ← xs
    if ∀ i, (x i).isSome then do
      let x (i : G.Party) := (x i).getD 0
      let keys ← keys
      let t := image (← ora (.inr (.expandA rho))) (∑ i, x i); let head : Head := ⟨rho, high t, low t⟩
      let parcels ← each G.r.N fun i => parcel head i (pack (x i), keys i)
      pure (some ⟨⟨head, ← each G.r.N fun i => ora (.inr (.parcel (parcels i)))⟩, parcels, x, keys⟩)
    else pure none
  else pure none
theorem dealG_via (r : (x : Q) → Prog Q' R' (R x)) (ora rho xs keys parcel ek) : (dealG (G := G) ora rho xs keys parcel ek).via r =
    dealG (fun z => (ora z).via r) (rho.via r) (xs.via r) (keys.via r) (fun h i s => (parcel h i s).via r) ek := by
  simp only [dealG, Common.via_bind, Common.via_ite, Common.via_each, Common.via_pure]
theorem deal_eq (D caps ek) : deal (κ := G.κ) D caps ek = dealG call (D .rho) (each _ fun i => firstG (G := G) (drawPiece D i) (List.finRange 32))
    (each _ fun i => each _ fun j => D (.key (min i j) (max i j))) (fun h i s => caps i >>= wrap h i s) ek := by
  simp only [deal, dealG, firstPiece_eq]; rfl
def sorted (table : G.Party → G.Party → Key) (i j : G.Party) : Key := table (min i j) (max i j)
/-- The parcels of the dealer that draws its values. -/
def drawnParcel (blind : Bool) (ek : G.Party → G.κ.EK) (head : Head) (i : G.Party) (s : Share G.r) : G.Code (Parcel G.r G.κ) := do
  let c := G.κ.enc (ek i) (← sample (unif Key))
  if i ∈ G.C then wrap head i s c
  else if blind then (c.1, ·) <$> sample (unif (Share G.r × Key))
  else wrap head i s (c.1, ← sample (unif Key))
theorem dealDrawn_eq (blind ek) : dealDrawn (G := G) blind ek = dealG call (sample (unif _)) (sample (each _ fun i => G.r.dealtLaw i 32))
    (sorted <$> sample (unif _)) (drawnParcel blind ek) ek := rfl
theorem wrap_via (r : (z : Ora G.r G.κ) → Prog Q R z.Ans) (head i s c) : (wrap (κ := G.κ) head i s c).via r = (do
    let e := s.mix (← r (.inr (.parcelPad c.2))); pure (c.1, e, ← r (.inr (.parcelTag c.2 i head e)))) := by
  simp only [wrap, H, Common.via_bind, Common.via_call, Common.via_pure]
theorem calls_dealG {c : Q → Bool} {ora rho xs keys parcel ek} {n : ℕ} (a : ∀ x, Law.Calls c (ora (.inr (.expandA x))) 0)
    (p : ∀ x, Law.Calls c (ora (.inr (.parcel x))) 0) (h₁ : Law.Calls c rho 0) (h₂ : Law.Calls c xs 0) (h₃ : Law.Calls c keys 0)
    (h₄ : ∀ h i s, Law.Calls c (parcel h i s) n) : Law.Calls c (dealG (G := G) (R := R) ora rho xs keys parcel ek) (G.r.N * n) :=
  calls_ite (calls_le h₁ (fun _ => calls_le (k := G.r.N * n) h₂ (fun _ => calls_ite (calls_le h₃ (fun _ => calls_le (k := G.r.N * n) (a _)
    (fun _ => calls_add (m := 0) (calls_each fun _ => h₄ ..) fun _ => calls_le (m := 0) (calls_each fun _ => p _) (fun _ => trivial)
      (by simp)) (by omega)) (Nat.zero_add _).le) trivial) (Nat.zero_add _).le) (by omega)) trivial
theorem fresh_dealG {Z' : Type} {V' : Z' → Type} {ν' : (z : Z') → PMF (V' z)} {rho xs keys parcel rho' xs' keys' parcel' ek}
    {S₁ S₂ S₃ : Set Z'} {U : G.Party → Set Z'} (h₁ : Fresh ν' S₁ rho rho') (h₂ : Fresh ν' S₂ xs xs') (h₃ : Fresh ν' S₃ keys keys')
    (h₄ : ∀ h i s, Fresh ν' (U i) (parcel h i s) (parcel' h i s)) (d : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (d₁ : Disjoint S₁ (S₂ ∪ (S₃ ∪ ⋃ i, U i))) (d₂ : Disjoint S₂ (S₃ ∪ ⋃ i, U i)) (d₃ : Disjoint S₃ (⋃ i, U i)) :
    Fresh ν' Set.univ (dealG (G := G) pub rho xs keys parcel ek) (dealG call rho' xs' keys' parcel' ek) := by
  have one (S) (z : Ora G.r G.κ) := Fresh.call' (ν' := ν') (V := Ora.Ans) S z
  refine .ite ((h₁.bind (fun _ => h₂.bind (fun _ => .ite (h₃.bind (fun _ => .after (one _ _) fun _ =>
    .before (.each (fun i => h₄ _ _ _) d) fun _ => .before ?_ fun _ => .pure' _) d₃) (.pure' _)) d₂) d₁).mono (Set.subset_univ _)) (.pure' _)
  refine (Fresh.each (U := fun _ => ∅) (fun i => ?_) fun _ _ _ => Set.disjoint_empty _).mono (by simp)
  exact one _ _

/-! ## The games -/
abbrev Loader (G : Setting) := (G.Party → Dig) → Dealt G.r G.κ → G.Party → Parcel G.r G.κ → G.Code (Option (Signer G.r))
section
variable (ora adv : (z : Ora G.r G.κ) → Prog Q R z.Ans) (dealer : (G.Party → G.κ.EK) → Prog Q R (Option (Dealt G.r G.κ))) (loader : Loader G)
def dealt (s : (G.Party → Dig) × State G) (d : Option (Dealt G.r G.κ)) : Option (Record G.r × (G.Party → Parcel G.r G.κ)) × (G.Party → Dig) × State G :=
  (d.map fun d => (d.record, d.parcels), s.1, { s.2 with asked := true, dealt := d })
def hostG : (x : Ora G.r G.κ ⊕ Req G) → (G.Party → Dig) × State G → Prog Q R (Reply G x × (G.Party → Dig) × State G)
  | .inl z, s => (·, s) <$> adv z
  | .inr (.deal ek), s => if s.2.asked then pure (none, s) else dealt s <$> dealer (merged (eks s.1) ek)
  | .inr x, s => (fun y => (y.1, s.1, y.2)) <$> (answer (eks s.1) (fun _ => pure none) (loader s.1) x s.2).via ora
def firstStep : Prog Q R (Input G × (G.Party → Dig) × State G) := do
  let seeds ← sample (unif (G.Party → Dig)); pure (shown (eks seeds), seeds, .start)
def playG (A : Adversary G) : Prog Q R Bool := play firstStep (hostG ora adv dealer loader) (fun o s => (verdict o s.2).via ora) A
theorem hostG_via (r : (x : Q) → Prog Q' R' (R x)) (x s) : (hostG ora adv dealer loader x s).via r =
    hostG (fun z => (ora z).via r) (fun z => (adv z).via r) (fun ek => (dealer ek).via r) loader x s := by
  rcases x with z | x
  · exact Common.via_map ..
  · cases x <;> simp only [hostG, Common.via_map, Common.via_ite, Common.via_via, Common.via_pure]
theorem playG_via (r : (x : Q) → Prog Q' R' (R x)) (A) : (playG ora adv dealer loader A).via r =
    playG (fun z => (ora z).via r) (fun z => (adv z).via r) (fun ek => (dealer ek).via r) loader A := by
  simp only [playG, via_play, hostG_via, Common.via_via]; rfl
theorem host_eq (dl : (G.Party → G.κ.EK) → G.Code (Option (Dealt G.r G.κ))) (x : Req G) (seeds s) :
    (fun y => (y.1, seeds, y.2)) <$> (answer (eks seeds) dl (loader seeds) x s).via ora =
      hostG ora adv (fun ek => (dl ek).via ora) loader (.inr x) (seeds, s) := by
  cases x with
  | deal ek =>
    simp only [answer, hostG]
    split_ifs
    · rfl
    · simp only [Common.via_map, Functor.map_map]; rfl
  | _ => rfl
end
def apartLaw : (z : Ora G.r G.κ ⊕ Use G.r) → PMF (Apart G z) := laws Ora.law Use.law
theorem chance_aparted (caps loader) (A : Adversary G) : (aparted caps loader).chance A = (lazy apartLaw
    (playG apart pub (fun ek => (deal own (caps ek) ek).via apart) loader A) (fun _ => none) true).toReal := by
  rw [aparted, chance_on, playG]
  congr 3
  · funext z; cases z <;> rfl
  · congr 1; funext x s
    rcases x with z | x
    · rfl
    · exact host_eq ..
theorem chance_drawn (blind) (A : Adversary G) : (drawn G blind).chance A =
    (lazy Ora.law (playG call call (dealDrawn blind) (fun _ => loadDealt) A) (fun _ => none) true).toReal := by
  rw [drawn, chance_on, playG]
  congr 4
  · funext x s
    rcases x with z | x
    · rfl
    · simpa only [Common.via_self] using host_eq call call (fun _ => loadDealt) (dealDrawn blind) x s.1 s.2
  · funext o s; exact (Common.via_self _).symm

theorem keeps_asked (ek loader) (x : Req G) (s : State G) (h : s.asked) :
    Leaves (·.2.asked = true) (answer ek (fun _ => pure none) loader x s) := by
  cases x <;> rw [answer]
  · rw [if_pos h]; exact h
  · split <;> [split_ifs <;> [exact leaves_map _ fun _ => h; exact h]; exact h]
  · split <;> [split_ifs <;> [exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => h; exact h]; exact h]
  · split <;> [split_ifs <;> [exact leaves_map _ fun o => (by cases o <;> exact h); exact h]; exact h]
  · split <;> [exact leaves_map _ fun _ => h; exact h]
  · split <;> [exact leaves_map _ fun _ => h; exact h]
/-- A dealer that reads cells of its own may draw their values. -/
theorem fresh_playG {Z' : Type} {V' : Z' → Type} {ν' : (z : Z') → PMF (V' z)} {dealer dealer'}
    (h : ∀ ek, Fresh ν' Set.univ (dealer ek) (dealer' ek)) (loader : Loader G) (A : Adversary G) :
    lazy (laws Ora.law ν') (playG pub pub dealer loader A) (fun _ => none) = lazy Ora.law (playG call call dealer' loader A) fun _ => none := by
  refine .trans ?_ (fresh_play (ν' := ν') Ora.law firstStep (h := hostG pub pub dealer loader) (h' := hostG call call dealer' loader)
    (fun o s => (verdict o s.2).via call) (·.2.asked = true) (fun x s => ?_) A)
  · simp only [Common.via_via, Common.via_call]; rfl
  rcases x with z | x
  · exact .inl ⟨by simp only [hostG, Common.via_map, Common.via_call], fun d => leaves_map _ fun _ => d⟩
  have other (e : hostG pub pub dealer loader (.inr x) s = (fun y => (y.1, s.1, y.2)) <$> (answer (eks s.1) (fun _ => pure none) (loader s.1) x s.2).via pub)
      (e' : hostG call call dealer' loader (.inr x) s = (fun y => (y.1, s.1, y.2)) <$> (answer (eks s.1) (fun _ => pure none) (loader s.1) x s.2).via call) :
      hostG pub pub dealer loader (.inr x) s = (hostG call call dealer' loader (.inr x) s).via pub ∧
        (s.2.asked = true → Leaves (·.2.2.asked = true) (hostG call call dealer' loader (.inr x) s)) := by
    rw [e, e', Common.via_self, Common.via_map]
    exact ⟨rfl, fun d => leaves_bind (keeps_asked _ _ x _ d) fun _ m => m⟩
  cases x with
  | deal ek =>
    by_cases d : s.2.asked
    · exact .inl (by simp only [hostG, d, if_true]; exact ⟨rfl, fun _ => d⟩)
    · exact .inr ⟨d, _, _, _, dealt s, if_neg d, if_neg d, h _, fun _ => rfl⟩
  | _ => exact .inl (other rfl rfl)
end AllLive.Proof
