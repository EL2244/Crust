import Gyre.Party.Bridge.Proof.DeliverStartBatch
/-! # The dealing of the typed process -/
noncomputable section
namespace Gyre.Party.Bridge
variable [Width]
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Keyed (Key Digest Primitives Seeds Service Book)
open Gyre.Keyed.Typed (In Node Code Record Sent drive Use)
variable {p : Setup} {κ : Fixed} {α β : Type} {gt : (x : In p (prims κ)) → x.Out} {gp : Table} {z : Seeds p.N (prims κ)}
  {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {sign : Seed → Seed32} {w : World p κ}
  {v : Drawn.Vault p} {c : Committee} {c₀ : Record p (prims κ)} {wl : Drawn.Wallet p}
open Gyre.Keyed.Typed (Hellos Head Parcel)
/-- What a dealing reads: the dealer, the list, the objections against it, the name of the batch, the rows, and the drawn keys and coins. -/
structure Deck (p : Setup) (κ : Fixed) where
  (j : Party p) (M : Hellos p (prims κ)) (objects : Party p → Bool) (sid : Digest) (r : ℕ) (links : Party p → (prims κ).kem.CT × Key)
  (k coins : Party p → Key)
namespace Deck
variable (gt) (a : Deck p κ)
def link (l : Party p) : (prims κ).kem.CT × Key := match a.M l, a.objects l with | some m, true => (prims κ).wrap m.2 (a.coins l) | _, _ => a.links l
def kappa (l : Party p) : Digest := gt (.kappa (a.k l) a.sid a.j l)
def stream (l : Party p) : Rows p Fq := Gyre.Keyed.spread a.r (gt (.stream (a.k l) a.sid a.j l))
def poly : Rows p (Poly p) := fun t => Gyre.Keyed.through (Gyre.Keyed.Typed.listed a.M) a.j (a.stream gt · t)
def parcel (l : Party p) : Option (Parcel (prims κ)) := if (a.M l).isSome ∧ l ≠ a.j then
  some ⟨(a.link l).1, a.k l + gt (.mask (a.objects l) (a.link l).2 (a.link l).1 a.sid a.j l (a.kappa gt l)), a.kappa gt l,
    if l ∈ Gyre.Keyed.seeded (Gyre.Keyed.Typed.listed a.M) a.j then [] else
      Gyre.Keyed.Typed.flat a.r fun t => (a.poly gt t).at l - a.stream gt l t⟩ else none
def digests : List Digest := (Gyre.Keyed.Typed.roll (Gyre.Keyed.Typed.listed a.M)).map fun l => gt (.hash (.parcel (a.parcel gt l)))
def gamma : Ext Fq := gt (.coin (gt (.hash (.gamma a.sid a.j (a.digests gt)))))
def head : Head p := ⟨a.digests gt, Gyre.Keyed.Typed.values (Gyre.Keyed.Typed.listed a.M) a.j (header a.r (a.poly gt) (a.gamma gt)).sigma⟩
end Deck
theorem calm_mapM {o} {γ : Type} {f : γ → Code p (prims κ) α} (h : ∀ a, Gyre.Keyed.Typed.Calm o (f a)) (l : List γ) :
    Gyre.Keyed.Typed.Calm o (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => trivial
theorem lawC_then {o R bk x} {c : Code p (prims κ) β} {f : β → Code p (prims κ) α} (a : β) (h : Gyre.Keyed.Typed.Calm o c) (e : evC gt z bk c = a)
    (k : lawC gt z R (f a) bk = x) : lawC gt z R (c >>= f) bk = x := (lawC_step h f bk).trans (e ▸ k)
theorem lawC_deal {R bk} {t : TProc p κ} {M hs os links} (hj : t.party ∉ p.C) (idle : t.batch = none) (own : M t.party = some (t.nonce, t.spare.1))
    (vet : evC gt z bk (Gyre.Keyed.Typed.vetted enc c₀ t.task M hs os)) (many : p.T ≤ #{i | (M i).isSome} ∧ #{i | (M i).isSome} ≤ p.T + p.f)
    (hl : ∀ l, look z bk (.link t.party l) = some (links l)) :
    let o : Finset (Party p × Party p) := {y | (os y.1 y.2).isSome}
    let a (k : (Party p → Key) × (Party p → Key)) : Deck p κ := ⟨t.party, M, fun l => (os l t.party).isSome, gt (.hash (.list t.task M o)),
      Gyre.Keyed.Typed.rows t.job M, links, k.1, k.2⟩
    let m (k) := enc (.header, gt (.hash (.head (a k).sid t.party ((a k).head gt))))
    lawC gt z R (Gyre.Keyed.Typed.deal enc c₀ t M hs os) bk = (unif _).map fun k =>
      (({ head := some ((a k).head gt, (a k).parcel gt), sigs := fun _ => some (signWith z R bk t.party (m k)) }, { t with
        batch := some ⟨(a k).sid, M, o⟩, out := k.1, coins := k.2, own := some ((a k).head gt, (a k).parcel gt)
        mine := fun u => ((a k).poly gt u).at t.party }), { bk with signed := (t.party, m k) :: bk.signed }) := by
  intro o a m
  unfold Gyre.Keyed.Typed.deal
  dsimp only
  rw [lawC_step (o := false) (c := Gyre.Keyed.Typed.vetted ..) (.bind (.each fun _ => .elim (.pure _) fun _ => Gyre.Keyed.Typed.calm_signedBy ..) fun _ =>
      .bind (.each fun _ => .each fun _ => .elim (.pure _) fun _ => .map _ (Gyre.Keyed.Typed.calm_signedBy ..)) fun _ => .pure _),
    if_neg (not_not.2 ⟨idle, own, vet⟩), lawC_step (o := false) (Gyre.Keyed.Typed.calm_hash _)]
  refine congrArg (PMF.bind _) (funext fun k => ?_)
  refine lawC_then (o := false) k (c := pure k) trivial rfl ?_
  refine lawC_then (o := true) (fun l => some ((a k).link l)) (.each fun l => by split; exacts [trivial, ⟨rfl, fun _ => trivial⟩]) ?_ ?_
  · rw [evC_each]; funext l
    simp only [Deck.link, a]
    rcases M l with _ | _ <;> rcases os l t.party with _ | _ <;> first | rfl | exact hl l
  rw [if_neg (not_not.2 ⟨many.1, many.2, fun _ _ => rfl⟩)]
  refine lawC_then (o := false) ((a k).kappa gt) (.each fun _ => Gyre.Keyed.Typed.calm_ask) (evC_each _ _) ?_
  refine lawC_then (o := false) ((a k).stream gt) (.each fun _ => .map _ Gyre.Keyed.Typed.calm_ask) (evC_each _ _) ?_
  refine lawC_then (o := false) ((a k).parcel gt) (.each fun _ => .elim (.pure _) fun _ => .map _ (.map _ Gyre.Keyed.Typed.calm_ask)) ?_ ?_
  · rw [evC_each]; funext l
    unfold Deck.parcel
    rcases e : M l with _ | d
    · simp [a, e]
    · by_cases q : l = t.party
      · simp [a, q]
      · rw [if_pos (show ((a k).M l).isSome ∧ l ≠ (a k).j from ⟨by simp [a, e], q⟩), Option.filter_some, if_pos (by simpa using q)]; rfl
  refine lawC_then (o := false) ((a k).digests gt) (calm_mapM (fun _ => Gyre.Keyed.Typed.calm_hash _) _) (evC_mapM _ _ _) ?_
  refine lawC_then (o := false) ((a k).gamma gt) ((Gyre.Keyed.Typed.calm_hash _).bind fun _ => Gyre.Keyed.Typed.calm_ask) rfl ?_
  rw [Gyre.Keyed.Typed.signOn, LawfulMonad.bind_assoc, lawC_step (o := false) (Gyre.Keyed.Typed.calm_hash _), lawC, lawWith_seq, ← lawC,
    lawC_sign hj, PMF.pure_bind]
  rfl
end Gyre.Party.Bridge
