import MoulinHelped.Sealed.OnBytes.Proof.CoreBase
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Shared.Games Moulin.Proof
variable {G : Setup} {α β : Type}

/-- The messages read neither the pad nor the term of the deposit. -/
def Numb : PostCommit G β → Prop
  | .send s k => (∀ o o', Same o o' → s.body o' = s.body o) ∧ ∀ r l, Numb (k r l)
  | .ask _ k => ∀ y, Numb (k y)
  | _ => True
/-- The outputs with no pad and no term. -/
def bare (o : OutputShares) : OutputShares
  | .pad => 0 | .part => 0 | .key => o .key | .keyMask => o .keyMask | .tieMask => o .tieMask | .seedCoin => o .seedCoin
  | .quotient => o .quotient | .testBits => o .testBits | .nonce i => o (.nonce i) | .cross i => o (.cross i) | .noise i => o (.noise i)
  | .macKeys => o .macKeys | .tagTest => o .tagTest | x => o x
theorem Same.bare {o o' : OutputShares} (h : Same o o') : bare o' = bare o := funext fun x => by
  cases x <;> first | rfl | exact h _ nofun nofun
theorem Same.of {γ : Type} {f : OutputShares → γ} (u : ∀ o, f (Core.bare o) = f o) {o o'} (h : Same o o') : f o' = f o := by rw [← u o', h.bare, u]
theorem Numb.bind {p : PostCommit G α} {f : α → PostCommit G β} (h : Numb p) (h' : ∀ a, Numb (f a)) : Numb (p >>= f) := by
  induction p with
  | done a => exact h' a
  | fail => trivial
  | send s k ih => exact ⟨h.1, fun r l => ih r l (h.2 r l)⟩
  | ask x k ih => exact fun y => ih y (h y)
theorem numb_fitted (s f l) : Numb (fitted s f l : PostCommit G _) := by unfold fitted; cases fit G.point s f l <;> trivial
theorem numb_require (p : Prop) : Numb (require p : PostCommit G _) := by unfold require; split <;> trivial
theorem numb_listing {i s e step} {x : OutputShares → Vals} (u : ∀ o, x (bare o) = x o) : Numb (listing i s e x step : PostCommit G _) :=
  ⟨fun _ _ h => by dsimp only; rw [Same.of u h], fun _ _ => trivial⟩
theorem numb_checked {t : Task G} {i step} {x : OutputShares → Vals} (u : ∀ o, x (bare o) = x o) : Numb (openChecked t i x step) :=
  (numb_listing u).bind fun _ => (numb_fitted ..).bind fun _ => trivial
theorem numb_batched {t : Task G} {i n step} {x : OutputShares → Vals} (u : ∀ o, x (bare o) = x o) : Numb (openBatched t i n x 0 step) :=
  Numb.bind (p := exchange _) ⟨fun _ _ h => by dsimp only; rw [Same.of u h], fun _ _ => trivial⟩ fun _ => (numb_fitted ..).bind fun _ =>
    (numb_listing fun _ => rfl).bind fun _ => (numb_fitted ..).bind fun _ => trivial
theorem numb_loading (t : Task G) (i key word told) : Numb (some <$> openMaskedKey t i key word told) :=
  Numb.bind (p := openMaskedKey t i key word told) ((numb_batched fun _ => rfl).bind fun _ _ => trivial) fun _ => trivial
theorem numb_signing (t : Task G) (i p ts m) : Numb ((fun _ => none) <$> signing t i p ts m : PostCommit G (Option ReadyBatch)) := by
  refine Numb.bind (p := signing t i p ts m) (fun mu => ?_) fun _ => trivial
  refine Numb.bind (p := exchange _) ⟨fun _ _ _ => rfl, fun _ _ => trivial⟩ fun _ => (numb_batched fun _ => rfl).bind fun _ pick => ?_
  refine (numb_require _).bind fun _ => (numb_checked fun _ => rfl).bind fun _ => (numb_checked fun _ => rfl).bind fun _ => (numb_require _).bind fun _ => ?_
  exact ⟨fun _ _ h => Same.of (fun _ => rfl) h, fun _ _ => trivial⟩
/-- The term reads the pad and the outputs, and not an earlier term. -/
theorem deposit_same (t : Task G) (i p) {o o' : OutputShares} (h : Same o o') (e : o' .pad = o .pad) : depositShare t i p o' = depositShare t i p o := by
  unfold depositShare; rw [e, Same.of (f := depositProducts t p) (fun _ => rfl) h]
/-- The streams agree but for their last part. -/
def Off (κ κ' : Party G → PairStreams × PairStreams) : Prop := ∀ j u, u ≠ .online → (κ' j).1 u = (κ j).1 u ∧ (κ' j).2 u = (κ j).2 u
theorem off_lined (g : Fix G) (K i rid) : Off (streams g K i rid) (lined g K i rid) := fun j u n => by
  unfold lined; dsimp only; split_ifs <;> simp [update_of_ne n]
/-- The messages and the outputs do not read the last part of a stream, and the outputs hold no pad. -/
def Deaf : PreCommit G (PrepResult G) → Prop
  | .send s k => (∀ o κ, Off o.streams κ → s.body { o with streams := κ } = s.body o) ∧ ∀ r l, Deaf (k r l)
  | .done y => ∀ j o κ, Off o.streams κ → y.out j { o with streams := κ } = y.out j o ∧ y.out j o .pad = 0
  | _ => True
def mute (s : PairStreams) : PairStreams
  | .online => 0 | .point b => s (.point b) | .deal b => s (.deal b) | .opening n => s (.opening n) | .rounding => s .rounding
def hush (o : PartyState G) : PartyState G := { o with streams := fun j => (mute (o.streams j).1, mute (o.streams j).2) }
def Hushed {γ : Type} (f : PartyState G → γ) : Prop := ∀ o, f (hush o) = f o
theorem Hushed.off {γ : Type} {f : PartyState G → γ} (h : Hushed f) (o κ) (u : Off o.streams κ) : f { o with streams := κ } = f o := by
  rw [← h o, ← h { o with streams := κ }]
  refine congrArg (fun s => f ⟨s, o.received, o.dither⟩) (funext fun j => Prod.ext (funext fun x => ?_) (funext fun x => ?_)) <;>
    cases x <;> simp only [mute] <;> first | exact (u j _ (by simp)).1 | exact (u j _ (by simp)).2
def Hushes (E : β → Prop) (p : PreCommit G β) : Prop := ∀ n, Along (fun _ m => Hushed m.body) (fun _ b => E b) n p
variable {t : Task G} {i : Party G}
theorem Hushes.bind {E} {p : PreCommit G α} {f : α → PreCommit G β} (h : Hushes (fun _ => True) p) (h' : ∀ a, Hushes E (f a)) : Hushes E (p >>= f) :=
  fun n => (h n).bind fun m a _ => h' a m
theorem hushes_exchange {m : Outgoing G (PartyState G)} (h : Hushed m.body) : Hushes (fun _ => True) (exchange m) := fun _ => ⟨h, fun _ _ => trivial⟩
theorem hushes_fitted (s f x) : Hushes (fun _ => True) (fitted s f x : PreCommit G _) := fun n => (along_fitted s f x n).imp (fun _ _ a => a) fun _ _ _ => trivial
theorem hushes_require (p) : Hushes (fun _ => True) (require p : PreCommit G _) := fun n => (along_require p n).imp (fun _ _ a => a) fun _ _ _ => trivial
theorem hushes_done (a : α) : Hushes (fun _ => True) (pure a : PreCommit G _) := fun _ => trivial
theorem hushes_listing {s e x} (h : Hushed x) : Hushes (fun _ => True) (listing i s e x) := fun _ => ⟨fun o => by simp only [h o], fun _ _ => trivial⟩
theorem hushes_coin {x} (h : Hushed x) : Hushes (fun _ => True) (openCoin t i x) :=
  (hushes_listing h).bind fun _ => (hushes_fitted _ _ _).bind fun _ => hushes_done _
/-- Each result of the program meets P. -/
def Gives {S : Type} (P : β → Prop) : Program S β → Prop | .done b => P b | .fail => True | .step _ k => ∀ r, Gives P (k r)
theorem gives_bind {S : Type} {P : β → Prop} (p : Program S α) {f : α → Program S β} (h : ∀ a, Gives P (f a)) : Gives P (p >>= f) := by
  show Gives P (p.bind f)
  induction p with
  | done a => exact h a
  | fail => trivial
  | step c k ih => exact fun r => ih r
theorem hushes_shows {P : β → Prop} (Pl : Plan) (p : Program Affine β) (g : Gives P p) : ∀ c seen m x, Hushed x → Hushes (P ·.1) (Pl.openings t i p c seen m x) := by
  induction p with
  | done b => exact fun _ _ _ _ _ _ => g
  | fail => exact fun _ _ _ _ _ _ => trivial
  | step c k ih => exact fun _ _ _ x h n => ⟨fun o => by dsimp only; rw [h o]; rfl, fun _ _ => ih _ (g _) _ _ _ _ (fun _ => rfl) _⟩
theorem hushes_check (Pl : Plan) (l m) : Hushes (fun _ => True) (Pl.check t i l m) :=
  have fold (a b) {x} (h : Hushed x) : Hushes (fun _ => True) (foldRound t i a b x) :=
    (hushes_exchange fun o => by dsimp only; rw [h o]; rfl).bind fun _ => hushes_done _
  (hushes_coin fun _ => rfl).bind fun _ => (fold _ _ fun _ => rfl).bind fun _ => (hushes_coin fun _ => rfl).bind fun _ =>
    (fold _ _ fun _ => rfl).bind fun _ => (hushes_coin fun _ => rfl).bind fun _ => (hushes_require _).bind fun _ =>
    (hushes_listing fun _ => rfl).bind fun _ => (hushes_fitted _ _ _).bind fun _ => (hushes_require _).bind fun _ => (hushes_fitted _ _ _).bind fun _ => hushes_done _
theorem hushes_packed {r : Broadcast G} (p : Program Affine β) : ∀ n seen u, Hushes (fun _ => True) (Packed.openings t i r p n seen u) := by
  induction p with
  | done b => exact fun _ _ _ _ => trivial
  | fail => exact fun _ _ _ _ => trivial
  | step c k ih =>
    intro n seen u m
    unfold Packed.openings
    split
    · refine ⟨?_, fun _ _ => ih _ _ _ _ _⟩
      dsimp only
      split_ifs <;> exact fun _ => rfl
    · refine ⟨fun _ => rfl, fun _ _ => ?_⟩
      dsimp only
      split <;> trivial
theorem hushes_packedCheck (l l') : Hushes (fun _ => True) (Packed.check t i l l') :=
  have fold (a b c) {x y z} (h : Hushed x ∧ Hushed y ∧ Hushed z) : Hushes (fun _ => True) (Packed.foldRound t i a b c x y z) :=
    (hushes_exchange fun o => by dsimp only; rw [h.1 o, h.2.1 o, h.2.2 o]; rfl).bind fun _ => hushes_done _
  (hushes_listing fun _ => rfl).bind fun _ => (hushes_fitted _ _ _).bind fun _ => (hushes_require _).bind fun _ =>
    (fold _ _ _ ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩).bind fun _ => (hushes_coin fun _ => rfl).bind fun _ =>
    (fold _ _ _ ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩).bind fun _ => (hushes_coin fun _ => rfl).bind fun _ => (hushes_require _).bind fun _ =>
    (hushes_listing fun _ => rfl).bind fun _ => (hushes_fitted _ _ _).bind fun _ => (hushes_fitted _ _ _).bind fun _ => hushes_require _
/-- The outputs read no last part of a stream, and hold neither pad nor term. -/
def Padless (y : PrepResult G) : Prop := ∀ j, Hushed (y.out j) ∧ ∀ o, y.out j o .pad = 0 ∧ y.out j o .part = 0
theorem hushes_party (b : Batched t) : Hushes Padless (t.plan.party t i) := by
  obtain ⟨S, key, K, rfl⟩ := b
  refine (hushes_exchange fun _ => rfl).bind fun _ => ?_
  split
  · exact (hushes_exchange fun _ => rfl).bind fun _ => (hushes_exchange fun _ => rfl).bind fun _ => (hushes_require _).bind fun _ =>
      (hushes_packed _ _ _ _).bind fun _ => (hushes_packedCheck _ _).bind fun _ => (hushes_exchange fun _ => rfl).bind fun _ =>
      (hushes_require _).bind fun _ _ _ => ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩
  · refine (hushes_exchange fun _ => rfl).bind fun _ => ?_
    rw [if_pos (show (Task.batch S key K).receivers = ∅ from rfl)]
    have gv {e live} : Gives (fun y : Outputs Affine => y.shared .pad = 0 ∧ y.shared .part = 0) ((Task.batch S key K).plan.program e live) :=
      gives_bind _ fun ⟨⟨_, _, _⟩, _⟩ => And.intro rfl rfl
    refine (hushes_exchange fun _ => rfl).bind fun _ => (hushes_require _).bind fun _ n =>
      (hushes_shows (P := fun y : Outputs Affine => y.shared .pad = 0 ∧ y.shared .part = 0) _ _ gv _ _ _ _ ?_ n).bind fun m y e =>
      ((hushes_check _ _ _).bind fun _ => (hushes_exchange fun _ => rfl).bind fun _ _ j => ⟨fun _ => rfl, fun o => ?_⟩) m
    · intro o; split_ifs <;> rfl
    · constructor <;> funext k <;> dsimp only <;> simp only [e.1, e.2] <;> rfl
theorem deaf_of {p : PreCommit G (PrepResult G)} {n} (h : Along (fun _ m => Hushed m.body) (fun _ b => Padless b) n p) : Deaf p := by
  induction p generalizing n with
  | done y => exact fun j o κ u => ⟨(h j).1.off o κ u, ((h j).2 o).1⟩
  | fail => trivial
  | send s k ih => exact ⟨h.1.off, fun r l => ih r l (h.2 r l)⟩
  | ask x => exact x.elim
theorem deaf_party {t : Task G} (b : Batched t) (i) : Deaf (t.plan.party t i) := deaf_of (hushes_party b 0)
end MoulinHelped.Sealed.OnBytes.Core
