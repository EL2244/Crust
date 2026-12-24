import ExactSeeds.SlotRuns.Witness.LabelsForms
import ExactSeeds.SlotRuns.Witness.FurtherMacsRun
import ExactSeeds.Shares.Witness.LabelsPlay
/-! # The attempt in the labels of masks: the changed game and the program

The parties read all streams through a function `f`. With the identity this is the game of the statement. With `unlabelled` the labels of
masks, hidden and known, name the batch only. The program is a coordinator among three honest holders. It makes one batch with two
attempts, starts one run on both in any slots, and passes on the sum of the messages of Top. It then adds the three messages of Fetch, and gives the
difference of the sums of the two attempts at each place of the low part. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Witness
open Classical Finset Function Common Engine
open Protocol (State)
open Shares.Witness (three twoBatch Rows)

section Changed
variable {Γ : Profile} {G : Engine Γ} (f : G.Streams → G.Streams) (ρ : Rule)
/-- The text of `parties`, but that the streams pass through `f`. -/
def reading {Q : Type} {R : Q → Type} (C : Finset G.H) (cap : ℕ) (hash : Bytes → Prog Q R Out) (a : Rho × Mat) (s : Pair)
    (hid : G.Streams) : G.Side ρ Q R (State Γ.N (Held ρ)) :=
  let t (m : G.Mem ρ) := f (hid.mix C m.streams)
  let own (m : G.Mem ρ) (st : State Γ.N (Held ρ)) (j : G.H) := wires (Wire.value a.2 s st.values) m.named (some j)
  { rules := memory ρ C cap hash a s
    macs m i u st := pure (fun v => if i ∈ u.req.S ∧ v ∈ u.req.O.erase i then (t m).mac u.g i v else 0, st)
    admits m i u y st := pure (y = ∑ j ∈ u.req.S.erase i, (t m).mac u.g j i, st)
    passes m i u y st := pure (∀ c, u.Tests (image a.2 s) c → y c + toward a.2 (image a.2 s) (own m st i) (t m) u i i c = 0, st)
    sends m j u _ st := pure (message a.2 (image a.2 s) (own m st j) (t m) u j, st) }
variable (W : World) (C : Finset G.H) (cap : ℕ) {α : Type} (a : Rho × Mat) (s : Pair) (B : G.Caller ρ W α)
/-- A program against these parties. -/
def onReading : W.Prog (Ends α) := sample (unif G.Streams) >>= fun hid =>
  (fun y => (y.1, y.2.2.signed, y.2.2.given)) <$> endsOver W (a, image a.2 s) (reading f ρ C cap (hashIn G W) a s hid) B
/-- With the identity this is the game of the statement. -/
theorem onReading_id : onReading id ρ W C cap a s B = G.onShares ρ W C cap a s B := (onShares_eq ..).symm
end Changed

/-- The text of `Realizes` for parties that read their streams through `f`. -/
def RealizesReading (f : ∀ {Γ : Profile} (G : Engine Γ), G.Streams → G.Streams) : Prop :=
  ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (G : Engine Γ) (ρ : Rule) (C : Finset G.H)
    (cap k : ℕ) (a : Rho × Mat) (s : Pair) (α : Type) (B : G.Caller ρ (.plain H expandA) α) (n : Counts), G.Fits C k → n.Bound B →
  let W : World := .plain H expandA
  statDist (W.env.law (onReading (f G) ρ W C cap a s B))
    (W.env.law (onValues ρ W C cap a s (G.simulated ρ W C (a, image a.2 s) B))) ≤ G.bound n k
/-- With the identity it is `Realizes`. -/
theorem realizesReading_id : RealizesReading (fun _ => id) ↔ Realizes := by
  simp only [RealizesReading, Realizes, onReading_id]
/-- With no corrupt holder the offsets of the simulator are zero. -/
theorem offsets_none {Γ : Profile} {G : Engine Γ} {ρ : Rule} (A : Mat) (t : Vec 6 Fq) (m : G.Mem ρ) (u : G.Sight) :
    offset ∅ A t m u = 0 ∧ ∀ v, offsetTo ∅ A t m u v = 0 :=
  ⟨funext fun _ => funext fun _ => by simp [offset, padding], fun _ => funext fun _ => by simp [offsetTo, sealing]⟩
/-- So its messages read no known stream, and it needs no change of labels. -/
theorem forms_none {Γ : Profile} {G : Engine Γ} {ρ : Rule} (A : Mat) (t : Vec 6 Fq) (m m' : G.Mem ρ) (x u j τ d d' d'') :
    forms ∅ A t m x u j τ d d' d'' = forms ∅ A t m' x u j τ d d' d'' := by
  simp only [forms, (offsets_none A t _ u).1, (offsets_none A t _ u).2, notMem_empty, if_false]

/-! ## The program -/

section General
variable {Γ : Profile} {G : Engine Γ} {ρ : Rule}
/-- The place of Fetch at test slot `j` of the low part. -/
abbrev fetchAt (j : Fin (Γ.σ.count .low)) (h : Fin 24) : G.Spot := .plain .short (.fetch ⟨.low, j⟩ h)
variable (G) in
/-- These places are not packed, so they go under pads. -/
def Padded : Prop := ∀ (j : Fin (Γ.σ.count .low)) (h : Fin 24), ¬ G.packs .short (.fetch ⟨.low, j⟩ h)
/-- The first attempt less the second, at the places of Fetch on the low part. -/
def gap (e : G.Msg) : Rows Γ.σ := fun j h => e.on 0 (fetchAt j h) - e.on 1 (fetchAt j h)
/-- The sum of three messages, if all three holders have sent one. -/
def total : G.Answer ρ → G.Answer ρ → G.Answer ρ → Option G.Msg
  | .sent y₀, .sent y₁, .sent y₂ => some (y₀.1 + y₁.1 + y₂.1)
  | _, _, _ => none
end General

namespace Picks
variable {σ : Slots} {G : Engine (three σ)} {ρ : Rule} (x : Picks G ρ) (W : World)
/-- A run on both attempts and the gate, with the approvers 0 and 1. -/
def both : RunReq 3 := ⟨x.msg, univ, {0, 1}, [(0, 0), (0, 1)], [(0, 0)], false⟩
/-- The known streams, the approvals and the batch. -/
def prepare : G.Caller ρ W Unit :=
  asks W (.fix x.known x.key) >>= fun _ => asks W (.plain (.approve 0 x.msg)) >>= fun _ => asks W (.plain (.approve 1 x.msg)) >>= fun _ =>
  asks W (.plain (.name twoBatch)) >>= fun _ => asks W (.plain (.join 0 0)) >>= fun _ => asks W (.plain (.join 1 0)) >>= fun _ =>
  asks W (.plain (.join 2 0)) >>= fun _ => asks W (.offer x.offer) >>= fun o =>
  asks W (.go (match o with | .digest g => g | _ => Classical.arbitrary _)) >>= fun _ => asks W (.verdict 0 0 true x.points) >>= fun _ =>
  asks W (.verdict 1 0 true x.points) >>= fun _ => asks W (.verdict 2 0 true x.points) >>= fun _ => pure ()
/-- The starts and the first two replies. It gives the reply to Top and the answers of holders 0 and 1 to it. -/
def upToLast : G.Caller ρ W (G.Msg × G.Answer ρ × G.Answer ρ) :=
  x.prepare W >>= fun _ => asks W (.start 0 x.both x.plan) >>= fun o₀ => asks W (.start 1 x.both x.plan) >>= fun o₁ =>
  asks W (.start 2 x.both x.plan) >>= fun o₂ => asks W (.reply 0 0 ((total o₀ o₁ o₂).getD 0) none) >>= fun r₀ =>
  asks W (.reply 1 0 ((total o₀ o₁ o₂).getD 0) none) >>= fun r₁ => pure ((total o₀ o₁ o₂).getD 0, r₀, r₁)
/-- The program. It does not read the public key, and calls no oracle. -/
def twin : G.Caller ρ W (Option (Rows σ)) :=
  x.upToLast W >>= fun y => asks W (.reply 2 0 y.1 none) >>= fun r₂ => pure ((total y.2.1 y.2.2 r₂).map gap)
/-- It makes three starts, three replies and one offer. -/
theorem twin_counts : Counts.Bound (G := G) ⟨0, 6, 1, 0, 0⟩ (x.twin W) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [twin, upToLast, prepare, asks, call, bind, Prog.bind, pure, Prog.Calls]
end Picks

/-- A view in the round after Top. -/
theorem next_top {Γ : Profile} {G : Engine Γ} {t : Vec 6 Fq} {u : G.Sight} (h : u.view = []) (e ch y) :
    u.step t = .top ∧ (∃ w, u.said t e = .tops w ∧ (u.next t e ch y).view = [.tops w]) ∧ (u.next t e ch y).sub = 0 := by
  have s : u.step t = .top := by rw [Sight.step, h]; rfl
  have n : u.Ends t := by simp only [Sight.Ends, s]
  have w : ∃ w, u.said t e = .tops w := by simp only [Sight.said, s]; exact ⟨_, rfl⟩
  obtain ⟨w, hw⟩ := w
  have v : (u.took t e ch).view = [.tops w] := by simp only [Sight.took, if_pos n, h, hw, List.nil_append]
  have k : (u.took t e ch).skips t = [] := by
    have : (u.took t e ch).step t = .shift false := by rw [Sight.step, v]; rfl
    simp only [Sight.skips, this]
  refine ⟨s, ⟨w, hw, ?_⟩, if_pos n⟩
  change (u.took t e ch).view ++ (u.took t e ch).skips t = _
  rw [v, k]; rfl

section Reply
variable {Γ : Profile} {G : Engine Γ} {ρ : Rule} {Q₀ Q τ : Type} {R₀ : Q₀ → Type} {R : Q → Type} (up : (y : Q₀) → Prog Q R (R₀ y))
  (oracle : (z : G.Hash) → Prog Q R z.Ans) (hash : Bytes → Prog Q R Out) (pk : Online.Key) (side : G.Side ρ Q R τ)
  (m : G.Mem ρ) (i : G.H) (n : ℕ)
/-- What a party does with a reply that has passed the test of Verdict, or needs none. -/
def takes (u : G.Sight) (e : G.Msg) (x : τ) : Prog Q R (G.Answer ρ × G.Mem ρ × τ) :=
  oracle (.chain (u.round + 1) u.g e) >>= fun y : G.Dg × G.Coins => if u.Stops pk.2 y.2 then closes side m i n x else
    Protocol.challenges Γ hash pk u.req (u.view ++ [u.said pk.2 e]) >>= fun ch =>
    (u.replies pk.2 e ch).foldlM (fun s z => side.rules (.reply i n z) s.2) (.done, x) >>= fun l =>
    if (u.next pk.2 e ch y).step pk.2 = .stop then pure (.stopped, m.put i n none, l.2)
    else speaks pk side m i n (u.next pk.2 e ch y) l.1 l.2
/-- A reply is refused, or finds an open run. -/
theorem front_reply (e y x) : front up oracle hash pk side (.inr (.reply i n e y)) (m, x) = pure (.refused, m, x) ∨
    ∃ u p, (m.runs i)[n]? = some (some (true, u)) ∧ front up oracle hash pk side (.inr (.reply i n e y)) (m, x) =
      p >>= fun r : Prop × τ => if r.1 then takes oracle hash pk side m i n u (u.keep pk.2 e) r.2 else closes side m i n r.2 := by
  simp only [front]; split
  · rename_i u h
    refine .inr ⟨u, if u.check pk.2 = none then pure (True, x) else y.elim (pure (False, x)) (side.passes m i u · x), h, ?_⟩
    split_ifs <;> simp only [ite_not] <;> rfl
  · exact .inl rfl
/-- In the round of Top there is no test. -/
theorem front_top {u : G.Sight} (h : (m.runs i)[n]? = some (some (true, u))) (v : u.view = []) (e y x) :
    front up oracle hash pk side (.inr (.reply i n e y)) (m, x) = takes oracle hash pk side m i n u (u.keep pk.2 e) x := by
  have c : u.check pk.2 = none := by simp only [Sight.check, (next_top v 0 (fun _ => ([], 0)) (Classical.arbitrary _)).1]
  simp only [front, h, if_pos c, pure_bind, not_true, if_false]; rfl
end Reply
end ExactSeeds.SlotRuns.Witness
