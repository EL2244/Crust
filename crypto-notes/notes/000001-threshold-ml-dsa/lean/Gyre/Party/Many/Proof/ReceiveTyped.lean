import Gyre.Party.Many.Proof.ReceiveRead
import Gyre.Party.Many.Proof.DeliverStartTyped
/-! # The typed newcomer -/
noncomputable section
namespace Gyre.Party.Many
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Keyed (Key Digest)
open Gyre.Records (Service Public Slot Sigs)
open Gyre.Records.Typed (In Code Record Sheet Held Gifts everyone drive)
open Gyre.Reshare (pick)
open Gyre.Party.Bridge (Width)
variable [Width] {p : Setup} {κ : Fixed} {K : ℕ} {S : Type}
  {h : (x : Service p.N (primitives p κ K) ⊕ In p (primitives p κ K)) → S → PMF (Two Service.Reply In.Out x × S)} {s : S}
  {gt : (x : In p (primitives p κ K)) → x.Out} {pub : Public p.N (primitives p κ K)}

/-- A giver's signature holds under its key in the record. -/
def gave (pub : Public p.N (primitives p κ K)) (c : Record p (primitives p κ K)) (i : Party p) (d : Digest) (σ : Bytes) : Prop :=
  if i ∈ p.C then ∃ k ∈ c.vk i, (primitives p κ K).checks k (enc (.given, d)) σ else κ.verify (pub i) (enc (.given, d)) σ
variable (gt) in
def purposeOf (c : Record p (primitives p κ K)) : Digest := gt (.hash (.purpose c.label c.origin c.parent c.f c.T c.ids))
variable (gt) in
def nameOf (c : Record p (primitives p κ K)) : Digest := gt (.hash (.record (purposeOf gt c) c.links))
variable (gt) in
/-- What is public of the share that the newcomer stores. -/
def arrived (disk : List (Held p (primitives p κ K))) (j : Party p) (key : Rho × Vec 6 Fq) (c : Record p (primitives p κ K)) (sid V : Digest) :
    Held p (primitives p κ K) :=
  let k := disk.find? fun h => h.name = c.origin ∧ (h.rho, h.t) = key
  ⟨j, gt (.hash (.name sid V (gt (.hash (.key key.1 key.2))))), key.1, key.2, c, purposeOf gt c, nameOf gt c, k.elim c.origin (·.root),
    k.elim True (·.fit) ∧ c.com.Fit⟩
/-- A newcomer whose public checks pass reads the gifts. If it picks a share, it stores it and signs. If the vectors of honest givers disagree, the mark is set. -/
theorem law_receive {mat Γ H E} {t : Records.Typed.State p (primitives p κ K)} {j key links sid V gifts n} {who c : Sheet (primitives p κ K)} {a} {dk : Bytes}
    (ask : ∀ x, (∀ n i j e, x ≠ .nonce n i j e) → Steady h s (Records.Typed.ask x) (gt x))
    (verify : ∀ i ∉ p.C, ∀ m σ, Steady h s (Records.Typed.use (.verify i m σ)) (κ.verify (pub i) m σ))
    (decaps : ∀ ct, Steady h s (Records.Typed.use (.decaps a ct)) ((primitives p κ K).opens dk ct))
    (slot : (t.seeds.slot fun x => x.1 = j ∧ x.2.1 = purposeOf gt (c.seated pub) ∧ x.2.2.2 = (c.seated pub).keys j) = some a)
    {P : Prop} (sound : Steady h s (Records.Typed.sound enc (purposeOf gt (c.seated pub)) (c.seated pub) links) P) (passed : P)
    (fine : c.parent = nameOf gt (who.seated pub) ∧ j ∈ (c.seated pub).com.members ∧ (who.seated pub).com.Ok ∧ (who.seated pub).com.Fit) :
    let task := gt (.hash (.task (.reshare (c.seated pub).origin n) (nameOf gt (who.seated pub)) (some (gt (.hash (.key key.1 key.2)))) (some (nameOf gt (c.seated pub)))))
    let got := unpadded gt dk (who.seated pub).com (num (c.seated pub).com j) sid V (passing gt (gave pub (who.seated pub)) (who.seated pub).com
      ((everyone (c.seated pub).com).idxOf j) task sid V gifts)
    let k := arrived gt (t.disk.map (·.1)) j key (c.seated pub) sid V
    (lawWith h (drive enc mat Γ H E pub (.receive j who key c links sid V gifts n) t) s =
      (pick (who.seated pub).com {i | (got i).isSome} fun i => (got i).getD []).elim (.pure (({}, t), s)) fun v =>
        (lawWith h (Records.Typed.use (.sign j (enc (.stored, gt (.hash (.receipt k.name k.committee)))))) s).map fun r =>
          (({ sigs := fun _ => r.1, stored := true }, { t with disk := t.disk ++ [(k, v)] }), r.2)) ∧
    (¬ Records.Givers.OnDegree (who.seated pub).com got → ∀ m, ∀ r ∈ (lawWith h (Records.Typed.Givers.marked enc mat Γ H E pub
      (.inr (.receive j who key c links sid V gifts n)) (t, m)) s).support, r.1.2.2) := by
  intro task got k
  have hash (x) : Steady h s (Records.Typed.hash x) (gt (.hash x)) := ask _ (by simp)
  have named (c : Record p (primitives p κ K)) : Steady h s (Records.Typed.named c) (purposeOf gt c, nameOf gt c) := (hash _).bind (.map _ (hash _))
  have welcome : Steady h s (Records.Typed.welcome enc t.seeds (t.disk.map (·.1)) j (who.seated pub) key (c.seated pub) links sid V gifts n)
      (some ⟨a, task, k, passing gt (gave pub (who.seated pub)) (who.seated pub).com ((everyone (c.seated pub).com).idxOf j) task sid V gifts⟩) := by
    refine (named _).bind ((named _).bind ?_)
    dsimp only
    rw [slot]
    refine sound.bind ?_
    rw [if_neg (not_not.2 ⟨fine.1, fine.2.1, fine.2.2.1, fine.2.2.2, passed⟩)]
    refine (hash _).bind ((hash _).bind (.bind (.each fun i => ?_) ((hash _).bind (.pure _))))
    unfold passing
    cases gifts i
    · exact .pure _
    refine (hash _).bind (.bind ((hash _).bind (b := gave pub (who.seated pub) i _ _) ?_) (.pure _))
    unfold gave Records.Typed.checked
    dsimp only [Option.elim_some]
    split_ifs with hi
    exacts [.pure _, verify i hi _ _]
  have reads : Steady h s (each p.N fun i => (passing gt (gave pub (who.seated pub)) (who.seated pub).com ((everyone (c.seated pub).com).idxOf j) task sid V gifts i).elim
      (pure none) fun g => do
        let y : Keyed.Long ← Records.Typed.ask (.give (← Records.Typed.use (.decaps a g.2.1)) g.2.1 sid V (num (who.seated pub).com i) (num (c.seated pub).com j))
        pure (some (List.ofFn fun k => g.2.2 k - nth y k))) got := .each fun i => by
    simp only [got, unpadded]
    cases passing gt _ _ _ task sid V gifts i
    exacts [.pure _, (decaps _).bind ((ask _ (by simp)).bind (.pure _))]
  refine ⟨?_, fun off m r hr => ?_⟩
  swap
  · simp only [Records.Typed.Givers.marked] at hr
    rw [welcome.step] at hr
    dsimp only at hr
    rw [reads.step] at hr
    generalize pick _ _ _ = o at hr
    cases o
    · cases (PMF.mem_support_pure_iff ..).1 hr; exact .inr off
    · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hr; exact .inr off
  simp only [drive]
  rw [welcome.step]
  dsimp only
  refine (reads.step _).trans ?_
  cases pick (who.seated pub).com {i | (got i).isSome} fun i => (got i).getD []
  · rfl
  dsimp only [Option.elim_some]
  rw [Records.Typed.receipt, Functor.map_map, Records.Typed.signOn, map_eq_pure_bind, LawfulMonad.bind_assoc, (hash _).step, lawWith_seq]
  rfl
end Gyre.Party.Many
