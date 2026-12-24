import AllLive.Proof.Deal.Quiet
/-! # The keys of honest parcels are hidden names -/
noncomputable section
namespace AllLive.Proof
open Classical Common Common.Hop Function
open Rime (Key)
variable {G : Setting}

theorem mix_mix (a b : Share G.r) : a.mix (a.mix b) = b := by
  have x {n : ℕ} (a b : Rime.B n) : Rime.xor a (Rime.xor a b) = b := funext fun i => Fin.ext (Nat.xor_xor_cancel_left ..)
  exact Prod.ext (x ..) (funext fun _ => x ..)
theorem same_prod {Q A B β : Type} {R : Q → Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (f : A × B → Prog Q R β) :
    (sample (unif A) >>= fun a => sample (unif B) >>= fun b => f (a, b)).Same (sample (unif (A × B)) >>= f) := fun _ h u => by
  simp only [lawWith_sample_seq]; exact (Reprogram.unif_prod fun x => lawWith h (f x) u).symm

namespace Blind
abbrev X (G : Setting) := Unit ⊕ G.Party × Head × Share G.r
abbrev Y : X G → Type := Two (fun _ => Share G.r) fun _ => Key
def law : (x : X G) → PMF (Y x) | .inl _ => unif _ | .inr _ => unif _
instance (x : X G) : Countable (Y x) := by cases x <;> infer_instance
abbrev U (G : Setting) := Ask Key (Honest G) (X G) (Ora G.r G.κ)
def asks (a : U G) : Prog (U G) (Ask.Ans Y Ora.Ans) (a.Ans Y Ora.Ans) := call a
def lift : (z : Ora G.r G.κ) → Prog (U G) (Ask.Ans Y Ora.Ans) z.Ans
  | .inr (.parcelPad ss) => asks (.pub ss (.inl ())) | .inr (.parcelTag ss i head e) => asks (.pub ss (.inr (i, head, e)))
  | z => asks (.other z)
/-- A parcel, where `sec h` reads under the key of the honest party `h`. -/
def parcelBy {Q : Type} {R : Q → Type} (ora : (z : Ora G.r G.κ) → Prog Q R z.Ans) (sec : Honest G → (x : X G) → Prog Q R (Y x))
    (ek : G.Party → G.κ.EK) (head : Head) (i : G.Party) (s : Share G.r) : Prog Q R (Parcel G.r G.κ) := do
  let c := G.κ.enc (ek i) (← sample (unif Key))
  if h : i ∈ G.C then (wrap head i s c).via ora else do
    let e := s.mix (← sec ⟨i, h⟩ (.inl ())); pure (c.1, e, ← sec ⟨i, h⟩ (.inr (i, head, e)))
def dealer {Q : Type} {R : Q → Type} (ora : (z : Ora G.r G.κ) → Prog Q R z.Ans) (sec : Honest G → (x : X G) → Prog Q R (Y x))
    (ek : G.Party → G.κ.EK) :=
  dealG ora (sample (unif _)) (sample (each _ fun i => G.r.dealtLaw i 32)) (sorted <$> sample (unif _)) (parcelBy ora sec ek) ek
theorem dealer_via {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (r : (x : Q) → Prog Q' R' (R x)) (ora sec ek) :
    (dealer (G := G) ora sec ek).via r = dealer (fun z => (ora z).via r) (fun h x => (sec h x).via r) ek := by
  rw [dealer, dealG_via, dealer]; congr 1; funext head i s
  simp only [parcelBy, Common.via_bind, Common.via_sample]; congr 1; funext c
  split_ifs <;> simp only [Common.via_via, Common.via_bind, Common.via_pure]

/-- The names, and the cells of the honest parties. -/
abbrev Z (G : Setting) := Honest G ⊕ Honest G × X G
abbrev V : Z G → Type := Two (fun _ => Key) fun p => Y p.2
def cells : (z : Z G) → PMF (V z) | .inl _ => unif _ | .inr p => law p.2
abbrev W (G : Setting) := Cells Key (Honest G) (Y (G := G)) (Ora.Ans (r := G.r) (κ := G.κ))
def place : (z : Ora G.r G.κ ⊕ Z G) → (c : Keyed.Cell Key (Honest G) (X G) ⊕ Ora G.r G.κ) × (W G c → Two Ora.Ans V z)
  | .inl (.inr (.parcelPad ss)) => ⟨.inl (.base ss (.inl ())), id⟩
  | .inl (.inr (.parcelTag ss i head e)) => ⟨.inl (.base ss (.inr (i, head, e))), id⟩
  | .inl z => ⟨.inr z, id⟩ | .inr (.inl h) => ⟨.inl (.name h), id⟩ | .inr (.inr p) => ⟨.inl (.own p.1 p.2), id⟩
def back : Keyed.Cell Key (Honest G) (X G) ⊕ Ora G.r G.κ → Ora G.r G.κ ⊕ Z G
  | .inl (.base ss (.inl _)) => .inl (.inr (.parcelPad ss)) | .inl (.base ss (.inr (i, head, e))) => .inl (.inr (.parcelTag ss i head e))
  | .inl (.own h x) => .inr (.inr (h, x)) | .inl (.name h) => .inr (.inl h) | .inr z => .inl z
theorem back_place (z : Ora G.r G.κ ⊕ Z G) : back (place z).1 = z := by
  rcases z with (_ | x) | _ | _ <;> [rfl; cases x <;> rfl; rfl; rfl]
def renamed (z : Ora G.r G.κ ⊕ Z G) : Prog _ (W G) (Two Ora.Ans V z) := readAt (place z)
theorem lazy_renamed (p : Prog _ (Two Ora.Ans (V (G := G))) Bool) :
    lazy (laws (Keyed.Cell.law law) Ora.law) (p.via renamed) (fun _ => none) = lazy (laws Ora.law cells) p fun _ => none :=
  lazy_rename _ _ _ _ (LeftInverse.injective back_place) (fun z => by
    rcases z with (_ | x) | _ | _ <;> [exact PMF.map_id _; cases x <;> exact PMF.map_id _; exact PMF.map_id _; exact PMF.map_id _]) p
def atKey (ss : Key) : (x : X G) → G.Code (Y x) | .inl _ => H (.parcelPad ss) | .inr (i, head, e) => H (.parcelTag ss i head e)
def inCells (late : Bool) (h : Honest G) (x : X G) : Prog (Ora G.r G.κ ⊕ Z G) (Two Ora.Ans V) (Y x) :=
  if late then call (R := Two Ora.Ans V) (.inr (.inr (h, x))) else do (atKey (← call (R := Two Ora.Ans V) (.inr (.inl h))) x).via pub
def party : Z G → G.Party | .inl h => h | .inr p => p.1
theorem fresh_parcel (late : Bool) (ek head) (i : G.Party) (s) :
    Fresh cells {z | party z = i} (parcelBy pub (inCells late) ek head i s) (drawnParcel late ek head i s) := by
  refine .after (.sample' _) fun coins => ?_
  by_cases h : i ∈ G.C
  · rw [dif_pos h, if_pos h]; exact .left _
  rw [dif_neg h, if_neg h]
  generalize G.κ.enc (ek i) coins = c
  cases late
  · let T : Ora G.r G.κ ⊕ Unit → Type := Two Ora.Ans fun _ => Key
    let rd (x : X G) : Prog _ T (Y x) := do (atKey (← call (R := T) (.inr ())) x).via pub
    have := Fresh.table (ν' := cells) (e := fun _ : Unit => .inl ⟨i, h⟩) (fun _ _ _ => rfl) (redrawn_one (unif Key))
      (do let e := s.mix (← rd (.inl ())); pure (c.1, e, ← rd (.inr (i, head, e))))
    exact (this.mono (by rintro _ ⟨_, rfl⟩; rfl)).same (.sample_map _ _ _)
  · have := (Fresh.cell (ν' := cells) (V := Ora.Ans (r := G.r) (κ := G.κ))
      (.inr (⟨i, h⟩, .inl ()))).bind (S' := {z | ∃ y, z = .inr (⟨i, h⟩, .inr y)})
      (fun pad => ((Fresh.cell (.inr (⟨i, h⟩, .inr (i, head, s.mix pad)))).mono (by rintro _ rfl; exact ⟨_, rfl⟩)).before
        fun tag => .pure' ((c.1, s.mix pad, tag) : Parcel G.r G.κ)) (by simp)
    refine (this.mono (by rintro _ (rfl | ⟨_, rfl⟩) <;> rfl)).same ?_
    exact (Prog.Same.sample_unif_equiv (Involutive.toPerm s.mix (mix_mix s)) fun e => sample (unif Key) >>= fun tag =>
      pure ((c.1, e, tag) : Parcel G.r G.κ)).trans (same_prod fun y => pure (c.1, y))
/-- The run over hidden names. -/
def run (A : Adversary G) := playG lift lift (dealer lift fun h x => asks (.sec h x)) (fun _ => loadDealt) A
theorem world_eq (late : Bool) (A : Adversary G) : world law Ora.law late (run A) = (drawn G late).chance A := by
  have o : (fun z => (lift z).via (route late)) = fun z => (pub z).via (renamed (G := G)) := by
    funext z; rcases z with _ | x <;> [rfl; cases x <;> rfl]
  have s : (fun h x => (asks (.sec h x)).via (route late)) = fun h x => (inCells (G := G) late h x).via renamed := by
    funext h x; cases late <;> rcases x with _ | _ <;> rfl
  have e : (run A).via (route late) = (playG pub pub (dealer pub (inCells late)) (fun _ => loadDealt) A).via renamed := by
    simp only [run, playG_via, dealer_via, o, s]
  rw [world, e, lazy_renamed, chance_drawn, fresh_playG (dealer' := dealDrawn late) fun ek => ?_]
  rw [dealDrawn_eq]
  exact fresh_dealG (S₁ := ∅) (S₂ := ∅) (S₃ := ∅) (.sample' _) (.sample' _) (.map _ (.sample' _)) (fresh_parcel late ek)
    (fun i j ne => Set.disjoint_left.2 fun z a b => ne (a.symm.trans b)) (Set.empty_disjoint _) (Set.empty_disjoint _) (Set.empty_disjoint _)
def isPad : Ora G.r G.κ → Bool | .inr (.parcelPad _) | .inr (.parcelTag ..) => true | _ => false
theorem isPad_le (z : Ora G.r G.κ) (h : isPad z) : ofDealer z := by
  rcases z with _ | x <;> [cases h; cases x <;> first | rfl | cases h]
theorem calls_lift (z : Ora G.r G.κ) : Law.Calls Ask.isPub (lift z) (isPad z).toNat := by
  rcases z with _ | x <;> [skip; cases x] <;> exact ⟨le_rfl, fun _ => trivial⟩
end Blind

theorem blinds : Blinds := fun G A _ _ v M hv hs => by
  have := hide_playG Blind.isPad_le (loader := fun _ => loadDealt) (fun _ d i p => .of_le Blind.isPad_le (zero_loadDealt d i p))
    Blind.law Ora.law (ora := Blind.lift) (adv := Blind.lift) (dealer := Blind.dealer Blind.lift fun h x => Blind.asks (.sec h x))
    Blind.calls_lift (fun z => by rcases z with _ | x <;> [skip; cases x] <;> exact ⟨rfl, one_pos, fun _ => trivial⟩)
    (fun ek => Law.calls_mono (calls_dealG (n := 2) (fun _ => Blind.calls_lift _) (fun _ => Blind.calls_lift _) (calls_sample _)
      (calls_sample _) (calls_map _ (calls_sample _)) fun h i s _ _ => by
        show Law.Calls _ (dite ..) _
        split_ifs
        · exact ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
        · exact ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩) (by unfold effort; omega)) hv hs
  have e := Blind.world_eq false A; have l := Blind.world_eq true A
  unfold Blind.run at e l
  simpa only [e, l, card_key, card_honest, Hidden] using this
end AllLive.Proof
