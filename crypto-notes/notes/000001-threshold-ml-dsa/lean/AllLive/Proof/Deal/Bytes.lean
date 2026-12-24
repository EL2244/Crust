import AllLive.Proof.Deal.Quiet
/-! # The dealer's bytes are a hidden name -/
noncomputable section
namespace AllLive.Proof
open Classical Common Common.Hop Function
variable {G : Setting} {α : Type}

namespace DealBytes
instance (u : Use G.r) : Countable u.Ans := by cases u <;> infer_instance
abbrev U (G : Setting) := Ask Dig Unit (Use G.r) (Ora G.r G.κ)
abbrev W (G : Setting) := Cells Dig Unit (Use.Ans (r := G.r)) (Ora.Ans (r := G.r) (κ := G.κ))
def asks (a : U G) : Prog (U G) (Ask.Ans Use.Ans Ora.Ans) (a.Ans Use.Ans Ora.Ans) := call a
def lift : (z : Ora G.r G.κ ⊕ Use G.r) → Prog (U G) (Ask.Ans Use.Ans Ora.Ans) (Apart G z)
  | .inl (.inr (.deal b u)) => asks (.pub b u) | .inl z => asks (.other z) | .inr u => asks (.sec () u)
def place : (z : Ora G.r G.κ ⊕ Use G.r) → (c : Keyed.Cell Dig Unit (Use G.r) ⊕ Ora G.r G.κ) × (W G c → Apart G z)
  | .inl (.inr (.deal b u)) => ⟨.inl (.base b u), id⟩ | .inl z => ⟨.inr z, id⟩ | .inr u => ⟨.inl (.own () u), id⟩
def back : Keyed.Cell Dig Unit (Use G.r) ⊕ Ora G.r G.κ → Ora G.r G.κ ⊕ Use G.r
  | .inl (.base b u) => .inl (.inr (.deal b u)) | .inl (.own _ u) => .inr u | .inl (.name _) => .inr .rho | .inr z => .inl z
theorem back_place (z : Ora G.r G.κ ⊕ Use G.r) : back (place z).1 = z := by
  rcases z with (_ | x) | _ <;> [rfl; cases x <;> rfl; rfl]
def renamed (z : Ora G.r G.κ ⊕ Use G.r) : Prog _ (W G) (Apart G z) := readAt (place z)
theorem lazy_renamed (p : Prog _ (Apart G) Bool) :
    lazy (laws (Keyed.Cell.law Use.law) Ora.law) (p.via renamed) (fun _ => none) = lazy apartLaw p fun _ => none :=
  lazy_rename _ _ _ _ (LeftInverse.injective back_place)
    (fun z => by rcases z with (_ | x) | _ <;> [exact PMF.map_id _; cases x <;> exact PMF.map_id _; exact PMF.map_id _]) p
theorem lazy_left (p : G.Code Bool) : lazy (laws (Keyed.Cell.law Use.law) Ora.law) (p.via fun z => renamed (.inl z)) (fun _ => none) =
    lazy Ora.law p fun _ => none :=
  lazy_rename _ _ (fun z => (place (.inl z)).1) (fun z => (place (.inl z)).2)
    ((LeftInverse.injective back_place).comp Sum.inl_injective)
    (fun z => by rcases z with _ | x <;> [exact PMF.map_id _; cases x <;> exact PMF.map_id _]) p
def isDeal : Ora G.r G.κ → Bool | .inr (.deal ..) => true | _ => false
theorem isDeal_le (z : Ora G.r G.κ) (h : isDeal z) : ofDealer z := by
  rcases z with _ | x <;> [cases h; cases x <;> first | rfl | cases h]
def opens : Loader G := fun seeds d i => load d.record i (G.κ.gen (seeds i)).2
theorem zero_opens (s d i p) : (opens (G := G) s d i p).Calls isDeal 0 :=
  zero_bind (.call_zero rfl _) fun _ => .ite (zero_bind (.call_zero rfl _) fun _ => .ite (zero_bind (.call_zero rfl _) fun _ =>
    .ite (.map (.of_le isDeal_le (zero_groupOf _))) trivial) trivial) trivial
/-- The run in which the dealer's values lie apart. -/
def apartRun (A : Adversary G) := playG apart pub (fun ek => (deal own (encapsulate own ek) ek).via apart) opens A
/-- Honest code reads the dealer's values at the bytes `b`. -/
def atBytes (b : Dig) : (z : Ora G.r G.κ) → G.Code z.Ans | .inr (.deal _ u) => H (.deal b u) | z => call z
theorem deal_at (b : Dig) (ek) : (deal own (encapsulate own ek) ek).via (atBytes (G := G) b) =
    deal (fun u => H (.deal b u)) (encapsulate (fun u => H (.deal b u)) ek) ek := by
  have d (i n) : (drawPiece own i n).via (atBytes (G := G) b) = drawPiece (fun u => H (.deal b u)) i n := by
    unfold drawPiece; split <;> rfl
  rw [deal_eq, deal_eq, dealG_via]
  simp only [Common.via_each, firstG_via, d, Common.via_call]
  rfl
theorem zero_sec (p : G.Code α) : Law.Calls Ask.isPub (p.via fun z => (apart z).via lift) 0 :=
  calls_via (k := 0) (c := fun _ => false) (Prog.Calls.none p 0).law fun z => by
    rcases z with _ | x <;> [skip; cases x] <;> exact ⟨le_rfl, fun _ => trivial⟩
theorem late_eq (A : Adversary G) : world Use.law Ora.law true ((apartRun A).via lift) = (opening (G := G)).chance A := by
  have e : (fun z => (lift z).via (route true)) = renamed (G := G) := by
    funext z; rcases z with (_ | x) | _ <;> [rfl; cases x <;> rfl; rfl]
  rw [world, Common.via_via, e, lazy_renamed, opening, chance_aparted]; rfl
/-- The run with the bytes `b`. -/
def runAt (A : Adversary G) (b : Dig) :=
  playG call call (fun ek => deal (fun u => H (.deal b u)) (encapsulate (fun u => H (.deal b u)) ek) ek) opens A
theorem named_eq (A : Adversary G) (k : Unit → Dig) :
    ((apartRun A).via lift).via (named k) = (runAt A (k ())).via fun z => renamed (.inl z) := by
  have o : (fun z => ((apart z).via lift).via (named k)) = fun z => (atBytes (G := G) (k ()) z).via fun z => renamed (.inl z) := by
    funext z; rcases z with _ | x <;> [rfl; cases x <;> rfl]
  have a : (fun z => ((pub z).via lift).via (named k)) = fun z => (call z : G.Code _).via fun z => renamed (.inl z) := by
    funext z; rcases z with _ | x <;> [rfl; cases x <;> rfl]
  have q : runAt A (k ()) = playG (atBytes (k ())) call (fun ek => (deal own (encapsulate own ek) ek).via (atBytes (k ()))) opens A := by
    simp only [deal_at]
    exact playG_quiet isDeal_le zero_opens (fun z h => by rcases z with _ | x <;> [rfl; cases x <;> first | rfl | cases h]) ..
  rw [apartRun, playG_via, playG_via, q, playG_via, o, a]
  congr 1; funext ek
  rw [Common.via_via, Common.via_via, Common.via_via, ← o]; simp only [Common.via_via]
theorem early_eq (A : Adversary G) : world Use.law Ora.law false ((apartRun A).via lift) = (game G).chance A := by
  rw [world_named]
  simp only [named_eq]
  rw [← Common.via_sample (fun z => renamed (.inl z)), ← Common.via_bind, lazy_left, game, chance_on]
  refine congrArg (fun p : PMF Bool => (p true).toReal) (Prog.Same.lazy_eq ?_ _ _)
  refine Prog.Same.trans (p' := sample (unif Dig) >>= runAt A)
    (by convert Prog.Same.sample_unif_equiv (Equiv.funUnique Unit Dig) (runAt A) using 4; rfl) ?_
  unfold runAt
  simp only [playG, play, firstStep, LawfulMonad.bind_assoc, pure_bind, Common.via_self]
  refine (Prog.Same.sample_swap _ _ _).trans (.of_eq ?_)
  congr 1; funext seeds; congr 1; funext b
  rw [← serve_abs (fun s : (G.Party → Dig) × State G => (s.1, b, s.2)) (h := hostG call call
    (fun ek => deal (fun u => H (.deal b u)) (encapsulate (fun u => H (.deal b u)) ek) ek) opens) _ _ (seeds, .start), bind_map_left]
  · rfl
  rintro (z | x) s
  · exact Functor.map_map ..
  · have := host_eq call call opens (fun ek => deal (fun u => H (.deal b u)) (encapsulate (fun u => H (.deal b u)) ek) ek) x s.1 s.2
    simp only [Common.via_self] at this
    rw [← this]; exact Functor.map_map ..
end DealBytes

theorem hidesBytes : HidesBytes := fun G A _ _ v M hv hs => by
  have := hide_playG DealBytes.isDeal_le DealBytes.zero_opens Use.law Ora.law (ora := fun z => (apart z).via DealBytes.lift)
    (adv := fun z => (pub z).via DealBytes.lift) (dealer := fun ek => ((deal own (encapsulate own ek) ek).via apart).via DealBytes.lift)
    (fun z => Law.calls_mono (by simpa only [Common.via_call] using DealBytes.zero_sec (call z)) (Nat.zero_le _))
    (fun z => by rcases z with _ | x <;> [skip; cases x] <;> exact ⟨rfl, one_pos, fun _ => trivial⟩)
    (fun ek => by rw [Common.via_via]; exact Law.calls_mono (DealBytes.zero_sec _) (Nat.zero_le _)) hv hs
  rw [← playG_via] at this
  have e := DealBytes.early_eq A; have l := DealBytes.late_eq A
  unfold DealBytes.apartRun at e l
  simpa only [e, l, card_dig, Hidden, Fintype.card_unit] using this
end AllLive.Proof
