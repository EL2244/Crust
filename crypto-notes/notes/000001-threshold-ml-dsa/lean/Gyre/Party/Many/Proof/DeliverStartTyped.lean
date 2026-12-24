import Gyre.Party.Many.Proof.DeliverStartBytes
/-! # The dealing of the typed process -/
noncomputable section
namespace Gyre.Party.Many
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Keyed (Key Digest)
open Gyre.Records (Service)
open Gyre.Records.Typed (In Code hellos pairs)
variable {p : Setup} {κ : Fixed} {K : ℕ} {α β S : Type}
  {h : (x : Service p.N (primitives p κ K) ⊕ In p (primitives p κ K)) → S → PMF (Two Service.Reply In.Out x × S)} {s : S}
variable (h s) in
/-- The code has the value a under the host, and leaves its state. -/
def Steady (c : Code p (primitives p κ K) α) (a : α) : Prop := lawWith h c s = .pure (a, s)
namespace Steady
theorem pure (a : α) : Steady h s (Pure.pure a) a := rfl
theorem step {c : Code p (primitives p κ K) α} {a} (d : Steady h s c a) (f : α → Code p (primitives p κ K) β) :
    lawWith h (c >>= f) s = lawWith h (f a) s := by rw [lawWith_seq, d, PMF.pure_bind]
theorem bind {c : Code p (primitives p κ K) α} {f : α → Code p (primitives p κ K) β} {a b} (d : Steady h s c a) (e : Steady h s (f a) b) :
    Steady h s (c >>= f) b := (d.step f).trans e
theorem map {c : Code p (primitives p κ K) α} {a} (f : α → β) (d : Steady h s c a) : Steady h s (f <$> c) (f a) :=
  d.bind (f := fun a => Pure.pure (f a)) (pure _)
theorem each {n : ℕ} {f : Fin n → Code p (primitives p κ K) α} {v : Fin n → α} (d : ∀ i, Steady h s (f i) (v i)) : Steady h s (Common.each n f) v := by
  induction n with
  | zero => exact congrArg (fun u => PMF.pure (u, s)) (funext fun i => i.elim0)
  | succ n ih => rw [each_succ]; exact (d 0).bind ((ih fun i => d i.succ).bind (congrArg (fun u => PMF.pure (u, s)) (Fin.cons_self_tail v)))
theorem mapM {γ : Type} {f : γ → Code p (primitives p κ K) α} {v : γ → α} {l : List γ} (d : ∀ a, Steady h s (f a) (v a)) :
    Steady h s (l.mapM f) (l.map v) := by
  induction l with
  | nil => exact pure _
  | cons a l ih => rw [List.mapM_cons]; exact (d a).bind (ih.bind (pure _))
end Steady
/-- The typed dealing draws keys and coins, and then has the values of its deck. -/
theorem law_deal {gt : (x : In p (primitives p κ K)) → x.Out} {t : Records.Typed.Proc p (primitives p κ K)} {σ M hs os links} {sg : Bytes → Bytes} {s' : Bytes → S}
    (ask : ∀ x, (∀ n i j e, x ≠ .nonce n i j e) → Steady h s (Records.Typed.ask x) (gt x))
    (sign : ∀ m, lawWith h (Records.Typed.use (.sign t.party m)) s = .pure (some (sg m), s' m))
    (idle : t.batch = none) (own : M t.party = some (t.nonce, t.spare.1)) (mem : ∀ i, (M i).isSome → i ∈ t.duty.who.com.members)
    {P : Prop} (vet : Steady h s (Records.Typed.vetted enc t.duty.who t.duty.task M hs os) P) (passed : P)
    (many : t.duty.who.com.T ≤ #{i | (M i).isSome} ∧ #{i | (M i).isSome} ≤ t.duty.who.com.T + t.duty.who.com.f)
    (hl : ∀ l, (M l).isSome → Steady h s (Records.Typed.linkTo σ t.slot t.party t.duty.purpose t.duty.who.com (t.duty.who.keys l)) (some (links l))) :
    let o : Finset (Party p × Party p) := {y | (os y.1 y.2).isSome}
    let a (k : (Party p → Key) × (Party p → Key)) : Deck p κ K := ⟨t.duty.who.com, t.party, M, fun l => (os l t.party).isSome,
      gt (.hash (.list t.duty.task (hellos t.duty.who.com M) (pairs t.duty.who.com o))), t.duty.rows M, links, k.1, k.2⟩
    let m (k) := enc (.header, gt (.hash (.head (a k).sid ((a k).num t.party) (((a k).head gt).lines (a k).com))))
    lawWith h (Records.Typed.deal enc σ t M hs os) s = (unif _).map fun k =>
      (({ head := some ((a k).head gt, (a k).parcel gt), sigs := fun _ => some (sg (m k)) }, { t with
        batch := some ⟨(a k).sid, M, o⟩, out := k.1, coins := k.2, own := some ((a k).head gt, (a k).parcel gt)
        mine := fun u => (a k).com.at ((a k).poly gt u) t.party }), s' (m k)) := by
  intro o a m
  have hash (x) : Steady h s (Records.Typed.hash x) (gt (.hash x)) := ask _ (by simp)
  unfold Records.Typed.deal
  dsimp only
  rw [vet.step, if_neg (not_not.2 ⟨idle, own, mem, passed⟩), (hash _).step]
  refine congrArg (PMF.bind _) (funext fun k => ?_)
  refine ((Steady.pure k).step _).trans ?_
  refine (Steady.step (a := fun l => (M l).map fun _ => (a k).link l) (.each fun l => ?_) _).trans ?_
  · have := hl l
    simp only [Deck.link, a]
    rcases e : M l with _ | _ <;> rcases os l t.party with _ | _ <;> first | exact .pure _ | exact this (by rw [e]; rfl)
  rw [if_neg (not_not.2 ⟨many.1, many.2, fun _ q => by rwa [Option.isSome_map]⟩)]
  refine (Steady.step (a := (a k).kappa gt) (.each fun l => ?_) _).trans ?_
  · unfold Deck.kappa; split_ifs; exacts [ask _ (by simp), .pure _]
  refine (Steady.step (a := (a k).stream gt) (.each fun l => ?_) _).trans ?_
  · unfold Deck.stream; split_ifs; exacts [.map _ (ask _ (by simp)), .pure _]
  refine (Steady.step (a := (a k).parcel gt) (.each fun l => ?_) _).trans ?_
  · unfold Deck.parcel
    rcases e : M l with _ | d
    · rw [if_neg (show ¬ (((a k).M l).isSome ∧ l ≠ (a k).j) by simp [a, e])]; exact .pure _
    · by_cases q : l = t.party
      · rw [if_neg (show ¬ (((a k).M l).isSome ∧ l ≠ (a k).j) by simp [a, q]), Option.filter_some, if_neg (by simp [q])]; exact .pure _
      · rw [if_pos (show ((a k).M l).isSome ∧ l ≠ (a k).j from ⟨by simp [a, e], q⟩), Option.filter_some, if_pos (by simpa using q)]
        simp only [Option.bind_some, e, Option.map_some, Option.elim_some]
        exact .map _ (.map _ (ask _ (by simp)))
  refine (Steady.step (a := (a k).digests gt) (.mapM fun _ => hash _) _).trans ?_
  refine (Steady.step (a := (a k).gamma gt) ((hash _).bind (ask _ (by simp))) _).trans ?_
  rw [Records.Typed.signOn, LawfulMonad.bind_assoc, (hash _).step, lawWith_seq, sign, PMF.pure_bind]
  rfl
end Gyre.Party.Many
