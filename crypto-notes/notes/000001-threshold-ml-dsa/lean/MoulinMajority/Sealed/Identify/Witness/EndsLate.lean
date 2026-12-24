import MoulinMajority.Sealed.Identify.Ends
import MoulinMajority.Sealed.Identify.Witness.RunLate
/-! # The rounds of a phase, with the lists -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Function Common Common.Threshold
open MoulinMajority.Sealed.Seen hiding Round Early Late Ready Wave whole
open MoulinMajority.Sessions (types Mac answered)
open MoulinMajority.Witness (servedW)
open MoulinMajority.Witness.Beside (map_fly map_done served_map)
open Shared.Games Moulin.Proof
variable {G : Setup} {V β : Type} {F : Form G V} {o : Tables G} {a : Answer G} {z : Request (types G V)} {H : Held G} {σ σ' : Bool} {c c' c'' cf : Config (layered F)}
  {key : KeyInfo} {n₀ : ℕ} {h : Record G} {w w' : Party G → Word G} {x : Party G → Input G V} {i : Party G}
  {rd : Reader G} {t : Task G} {ph : Option ℕ} {opens : Bool} {due : Option Vals} {φ : β → Option ReadyBatch} {p : PostCommit G β}
  {s : Outgoing G OutputShares} {k : Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)} {b : Party G → Message G} {y : Party G → Party G → Mac}
  {v : (Finding G ⊕ Option β × Record G) × List Vals}
attribute [local irreducible] Goes
theorem kept_served (p : PostCommit G β) (u : Ends o a z (lateKept rd t i (fun _ => 0) ph (servedW (ora o) p).2 h x opens due) H σ c v σ' cf) :
    Ends o a z (lateKept rd t i (fun _ => 0) ph p h x opens due) H σ c v σ' cf := by
  induction p with
  | ask q k ih =>
    rw [lateKept]
    have : Hop.eval (fun z => o (.inl z)) (answered q) = q.at (ora o) := by cases q <;> rfl
    exact (this ▸ Finds.oracles (answered q)).next (ih (q.at (ora o)) u)
  | _ => exact u
variable (hC : G.corrupt = ∅) (hm : a.mute = ∅) (e : ran o (toAll F 0 x) c = (w, c'))
include hC hm e
theorem kept_fly {k' : Broadcast G → (Party G → Vals) → PostCommit G β} (hw : ∀ j, w j = .clear (b j) (y j)) {pts : Party G → Vals}
    (hp : ∀ j, pts j = if s.spread ∨ s.echo = ∅ then (b j).toCoordinator else (b j).entry j) (hd : ∀ d ∈ due, ∀ j, pts j = codeword (Seen.whole G key n₀).f d (G.point j))
    {f : ℕ → Vals} (hf : (if s.lists ∨ s.echo = ∅ then fit G.point univ (Seen.whole G key n₀).f pts else some 0) = some f)
    (go : ∀ H', H'.procs = H.procs → Ends o a z (if s.echo = ∅ then pure (.inr (none, h), [f 0]) else
      let r := replyTo (Seen.whole G key n₀) s.spread b {}; let l (j : Party G) := if s.spread then (r.priv j).received false else r.broadcast.list
      lateKept rd (Seen.whole G key n₀) i (fun _ => 0) (some 0) (k' r.broadcast (l i)) h (fun j => .online 0 (l j) fun e => y e j) false (if s.spread then f 0 else none) >>= fun u =>
        pure (u.1, f 0 :: u.2)) H' σ c' v σ' cf) :
    Ends o a z (lateKept rd (Seen.whole G key n₀) i (fun _ => 0) (some 0) (.send s k') h x opens due) H σ c v σ' cf := by
  obtain ⟨H₁, g₁, p₁⟩ := ends_give (a := a) (z := z) (h := H) (σ := σ) hC hm i opens e
  obtain ⟨H₂, g₂, p₂⟩ := clear_open (o := o) (z := z) (σ := σ) (c' := c') (h := h) (rd := rd) (key := key) (n₀ := n₀) hC hm hw H₁
  obtain ⟨H₃, g₃, p₃⟩ := go H₂ (p₂.trans p₁)
  refine ⟨H₃, ?_, p₃.trans (p₂.trans p₁)⟩
  rw [lateKept]
  simp only [show (Seen.whole G key n₀).signers = univ from rfl, show (Seen.whole G key n₀).afterCommit = Seen.whole G key n₀ from rfl,
    show (Seen.whole G key n₀).parties = univ from rfl, mem_univ, if_true]
  refine g₁.bind ?_
  obtain rfl : pts = _ := funext hp
  have no : ¬ (Seen.whole G key n₀).sortedParties.filter (fun j => decide (∃ d ∈ due, (if s.spread ∨ s.echo = ∅ then (b j).toCoordinator else (b j).entry j) ≠
      codeword (Seen.whole G key n₀).f d (G.point j))) ≠ [] := not_not.2 (List.filter_eq_nil_iff.2 fun j _ => by simpa using fun d v => hd d v j)
  rw [if_neg nofun] at g₂ ⊢
  refine g₂.bind ?_
  dsimp only
  rw [if_neg no, hf]
  exact g₃
/-- A round of the phase that gets a reply. -/
theorem kept_step (hp : φ <$> (servedW (ora o) p).2 = .send s k) (hw : ∀ j, w j = .clear (b j) (y j))
    (he : s.echo ≠ ∅) {pts : Party G → Vals} (hpts : ∀ j, pts j = if s.spread then (b j).toCoordinator else (b j).entry j)
    (hdue : ∀ d ∈ due, ∀ j, pts j = codeword (Seen.whole G key n₀).f d (G.point j)) {f : ℕ → Vals}
    (hf : (if s.lists then fit G.point univ (Seen.whole G key n₀).f pts else some 0) = some f)
    (e' : ran o (pass F (Seen.whole G key n₀) s.spread w) c' = (w', c'')) {u l}
    (go : ∀ H' x₂ (p' : PostCommit G β), H'.procs = H.procs → ran o (toAll F 0 x₂) c' = (w', c'') →
      φ <$> (servedW (ora o) p').2 = (servedW (ora o) (k (common (Seen.whole G key n₀) s.spread b {})
        (if s.spread then handedTo (Seen.whole G key n₀) s.spread b i false else (common (Seen.whole G key n₀) s.spread b {}).list))).2 →
      Ends o a z (lateKept rd (Seen.whole G key n₀) i (fun _ => 0) (some 0) p' h x₂ false (if s.spread then f 0 else none)) H' σ c' (u, l) σ' cf) :
    Ends o a z (lateKept rd (Seen.whole G key n₀) i (fun _ => 0) (some 0) p h x opens due) H σ c (u, f 0 :: l) σ' cf := by
  refine kept_served p ?_
  obtain ⟨k', ek, hk⟩ := map_fly hp
  rw [ek]
  refine kept_fly hC hm e hw (pts := pts) (fun j => by simp only [hpts, he, or_false]) hdue (f := f) (by simpa only [he, or_false] using hf) fun H' v => ?_
  rw [if_neg he]
  exact (go H' (fun j => .online 0 (if s.spread then handedTo (Seen.whole G key n₀) s.spread b j false else (common (Seen.whole G key n₀) s.spread b {}).list) fun e => y e j)
    (k' (common (Seen.whole G key n₀) s.spread b {}) (if s.spread then handedTo (Seen.whole G key n₀) s.spread b i false else (common (Seen.whole G key n₀) s.spread b {}).list)) v (by
      rw [← e', pass]
      refine congrArg (fun x => ran o (toAll F 0 x) c') (funext fun j => ?_)
      simp only [hw, Word.body, Word.tags]
      cases s.spread
      · exact congrArg (Input.online 0 · _) (funext fun l => if_pos ⟨mem_univ _, nofun⟩)
      · rfl) (by rw [hk, served_map])).bind fun _ _ => .pure _
/-- The last round of the phase. -/
theorem kept_end (hp : φ <$> (servedW (ora o) p).2 = .send s k) (hw : ∀ j, w j = .clear (b j) (y j)) (he : s.echo = ∅) {f : ℕ → Vals}
    (hf : fit G.point univ (Seen.whole G key n₀).f (fun j => (b j).toCoordinator) = some f) :
    Ends o a z (lateKept rd (Seen.whole G key n₀) i (fun _ => 0) (some 0) p h x opens none) H σ c (.inr (none, h), [f 0]) σ c' := by
  refine kept_served p ?_
  obtain ⟨k', ek, -⟩ := map_fly hp
  rw [ek]
  exact kept_fly hC hm e hw (pts := fun j => (b j).toCoordinator) (fun j => by simp only [he, or_true, if_true]) nofun (f := f)
    (by simpa only [he, or_true, if_true] using hf) fun H' u => by rw [if_pos he]; exact .pure _
end MoulinMajority.Sealed.Identify
