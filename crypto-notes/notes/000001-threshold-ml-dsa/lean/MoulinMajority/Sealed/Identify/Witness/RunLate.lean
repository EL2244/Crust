import MoulinMajority.Sealed.Identify.Witness.RunRound
import MoulinMajority.Witness.PhaseBesideCoordinator.Step
/-! # The coordinator after the commit point -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Function Common Common.Threshold
open MoulinMajority.Sealed.Seen hiding Round Early Late Ready Wave
open MoulinMajority.Sessions (types Mac answered)
open MoulinMajority.Witness (servedW)
open MoulinMajority.Witness.Beside (map_fly map_done served_map)
open Shared.Games Moulin.Proof
variable {G : Setup} {V β : Type} {F : Form G V} {o : Tables G} {a : Answer G} {z : Request (types G V)} {H : Held G} {σ σ' : Bool} {c c' c'' cf : Config (layered F)}
  {K : Party G × Party G → Dig} {dec : Bytes → Inner G} {key : KeyInfo} {n₀ d : ℕ} {h : Record G} {w w' : Party G → Word G} {x : Party G → Input G V} {i : Party G}
  {rd : Reader G} {t : Task G} {ph : Option ℕ} {opens : Bool} {due : Option Vals} {P : Finding G ⊕ Option β × Record G → Prop} {φ : β → Option ReadyBatch} {p : PostCommit G β}
  {s : Outgoing G OutputShares} {k : Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)} {b : Party G → Message G} {y : Party G → Party G → Mac}

variable (o a z σ' cf P) in
/-- The code can end at cf with a value that meets P. -/
def Reaches (q : Coordinator F (Finding G ⊕ Option β × Record G)) (H : Held G) (σ : Bool) (c : Config (layered F)) : Prop := ∃ v, P v ∧ Ends o a z q H σ c v σ' cf
attribute [local irreducible] Goes
theorem late_served (p : PostCommit G β) (u : Reaches o a z σ' cf P (late rd t i (fun _ => 0) ph (servedW (ora o) p).2 h x opens due) H σ c) :
    Reaches o a z σ' cf P (late rd t i (fun _ => 0) ph p h x opens due) H σ c := by
  induction p with
  | ask q k ih =>
    obtain ⟨v, pv, e⟩ := ih (q.at (ora o)) u
    refine ⟨v, pv, ?_⟩
    rw [late]
    have : Hop.eval (fun z => o (.inl z)) (answered q) = q.at (ora o) := by cases q <;> rfl
    exact (this ▸ Finds.oracles (answered q)).next e
  | _ => exact u
variable (hC : G.corrupt = ∅) (hm : a.mute = ∅) (e : ran o (toAll F 0 x) c = (w, c'))
include hC hm e
theorem late_fly {k' : Broadcast G → (Party G → Vals) → PostCommit G β} {m : Party G → Inner G × Option Mark} (op : ∀ H, Ends o a z (if ph = none then
      h.opened rd (whole G key n₀) univ (fun _ => False) (fun _ => 0) w else pure (if (sorted univ univ w fun _ x => x matches .clear ..).Nonempty then .inl (sorted univ univ w fun _ x => x matches .clear ..)
        else .inr fun j => (((w j).body, fun _ => none, (w j).tags), none))) H σ c' (.inr m) σ c') {pts : Party G → Vals}
    (hp : ∀ j, pts j = if s.spread ∨ s.echo = ∅ then (m j).1.1.toCoordinator else (m j).1.1.entry j) (hd : ∀ d ∈ due, ∀ j, pts j = codeword (whole G key n₀).f d (G.point j))
    {f : ℕ → Vals} (hf : (if s.lists ∨ s.echo = ∅ then fit G.point univ (whole G key n₀).f pts else some 0) = some f)
    (go : ∀ H', H'.procs = H.procs → Reaches o a z σ' cf P (if s.echo = ∅ then pure (.inr (none, h)) else
      let v := replyTo (whole G key n₀) s.spread (fun j => (m j).1.1) {}; let l (j : Party G) := if s.spread then (v.priv j).received false else v.broadcast.list
      ph.elim (h.wrap univ m v) (fun k => pure (h, fun j => .online k (l j) fun e => (m e).1.2.2 j)) >>= fun y =>
        late rd (whole G key n₀) i (fun _ => 0) ph (k' v.broadcast (l i)) y.1 y.2 false (if s.spread then f 0 else none)) H' σ c') :
    Reaches o a z σ' cf P (late rd (whole G key n₀) i (fun _ => 0) ph (.send s k') h x opens due) H σ c := by
  obtain ⟨H₁, g₁, p₁⟩ := ends_give (a := a) (z := z) (h := H) (σ := σ) hC hm i opens e
  obtain ⟨H₂, g₂, p₂⟩ := op H₁
  obtain ⟨v, pv, H₃, g₃, p₃⟩ := go H₂ (p₂.trans p₁)
  refine ⟨v, pv, H₃, ?_, p₃.trans (p₂.trans p₁)⟩
  rw [late]
  simp only [show (whole G key n₀).signers = univ from rfl, show (whole G key n₀).afterCommit = whole G key n₀ from rfl, show (whole G key n₀).parties = univ from rfl, mem_univ, if_true]
  refine g₁.bind ?_
  obtain rfl : pts = _ := funext hp
  have no : ¬ (whole G key n₀).sortedParties.filter (fun j => decide (∃ d ∈ due, (if s.spread ∨ s.echo = ∅ then (m j).1.1.toCoordinator else (m j).1.1.entry j) ≠
      codeword (whole G key n₀).f d (G.point j))) ≠ [] := not_not.2 (List.filter_eq_nil_iff.2 fun j _ => by simpa using fun d v => hd d v j)
  cases ph with
  | none =>
    rw [if_pos rfl] at g₂ ⊢
    refine g₂.bind ?_
    dsimp only
    rw [if_neg no, hf]
    exact g₃
  | some n =>
    rw [if_neg nofun] at g₂ ⊢
    refine g₂.bind ?_
    dsimp only
    rw [if_neg no, hf]
    exact g₃
theorem late_done {q : β} (quiet : ∀ j, w j = .nothing) (fin : P (.inr (some q, h))) :
    Reaches o a z σ c' P (late rd (whole G key n₀) i (fun _ => 0) ph (.done q) h x opens due) H σ c := by
  refine ⟨_, fin, ?_⟩
  rw [late]
  · refine (ends_give hC hm i false e).bind fun _ _ => ?_
    dsimp only
    rw [if_neg (by simp [sorted, quiet])]; exact .pure _
  all_goals nofun
/-- A round of the load. -/
theorem load_step (hδ : ∀ x y z i c, ditherAt i (o (.inr (.dither x y z i c))) = 0) (hp : φ <$> (servedW (ora o) p).2 = .send s k) (ca : Carried o K dec h.th d w b y) (hd : d ≠ 1)
    (he : s.echo ≠ ∅) {pts : Party G → Vals} (hpts : ∀ j, pts j = if s.spread then (b j).toCoordinator else (b j).entry j)
    (hdue : ∀ d ∈ due, ∀ j, pts j = codeword (whole G key n₀).f d (G.point j)) {f : ℕ → Vals} (hf : (if s.lists then fit G.point univ (whole G key n₀).f pts else some 0) = some f)
    {x'} (e' : ran o (relay F dec (whole G key n₀) s.spread {} (h.th, w)) c' = (x', c''))
    (go : ∀ H' (h' : Record G) x₂ (p' : PostCommit G β), H'.procs = H.procs → h'.th = x'.1 → ran o (toAll F 0 x₂) c' = (x'.2, c'') →
      φ <$> (servedW (ora o) p').2 = (servedW (ora o) (k (common (whole G key n₀) s.spread b {})
        (if s.spread then handedTo (whole G key n₀) s.spread b i false else (common (whole G key n₀) s.spread b {}).list))).2 →
      Reaches o a z σ' cf P (late (fun _ _ _ m => some (dec m)) (whole G key n₀) i (fun _ => 0) none p' h' x₂ false (if s.spread then f 0 else none)) H' σ c') :
    Reaches o a z σ' cf P (late (fun _ _ _ m => some (dec m)) (whole G key n₀) i (fun _ => 0) none p h x opens due) H σ c := by
  refine late_served p ?_
  obtain ⟨k', ek, hk⟩ := map_fly hp
  obtain ⟨sd, sd', -, -, op⟩ := ends_opened (a := a) (z := z) (h := H) (σ := σ) (c := c') (t := whole G key n₀) hδ ca hd (r := h) rfl (last := fun _ => False) (fun _ => id) fun _ => 0
  obtain ⟨sp₁, sp₂⟩ := relay_split ca e'
  rw [ek]
  refine late_fly hC hm e (fun H => by rw [if_pos rfl]; exact op H) (pts := pts) (fun j => by simp only [hpts, he, or_false]) hdue (f := f) (by simpa only [he, or_false] using hf) fun H' u => ?_
  rw [if_neg he]
  have wr := finds_wrap (D := F) (o := o) (a := a) (z := z) (t := whole G key n₀) (K := K) (d := d) (b := b) (y := y) rfl (r := h) rfl (sd := sd) (sd' := sd')
    (m := fun j => (({ b j with seeds := sd j }, sd' j, y j), some (dueAt o K .view h.th univ j))) (fun j => by rw [if_neg hd]) s.spread {}
  obtain ⟨v, pv, g⟩ := go H' { h with
      th := (inputs (V := V) o K (whole G key n₀) s.spread {} h.th d b y).1
      log.rounds := h.log.rounds ++ [(fun j => { b j with seeds := sd j }, replyTo (whole G key n₀) s.spread (fun j => { b j with seeds := sd j }) {})] } _ (k' (common (whole G key n₀) s.spread b {}) (if s.spread then handedTo (whole G key n₀) s.spread b i false else (common (whole G key n₀) s.spread b {}).list))
    u sp₁.symm sp₂ (by rw [hk, served_map])
  exact ⟨v, pv, wr.next g⟩
omit e in
theorem clear_open (hw : ∀ j, w j = .clear (b j) (y j)) (H) : Ends o a z (if some 0 = none then
      h.opened rd (whole G key n₀) univ (fun _ => False) (fun _ => 0) w else pure (if (sorted univ univ w fun _ x => x matches .clear ..).Nonempty then .inl (sorted univ univ w fun _ x => x matches .clear ..)
        else .inr fun j => (((w j).body, fun _ => none, (w j).tags), none))) H σ c' (.inr fun j => ((b j, fun _ => none, y j), none)) σ c' := by
  rw [if_neg nofun, if_neg (sorted_empty fun j => by rw [hw j]; exact ⟨rfl, nofun, nofun⟩)]
  simp only [hw]; exact .pure _
/-- A round of the phase that gets a reply. -/
theorem phase_step (hp : φ <$> (servedW (ora o) p).2 = .send s k) (hw : ∀ j, w j = .clear (b j) (y j))
    (he : s.echo ≠ ∅) {pts : Party G → Vals} (hpts : ∀ j, pts j = if s.spread then (b j).toCoordinator else (b j).entry j)
    (hdue : ∀ d ∈ due, ∀ j, pts j = codeword (whole G key n₀).f d (G.point j)) {f : ℕ → Vals} (hf : (if s.lists then fit G.point univ (whole G key n₀).f pts else some 0) = some f)
    (e' : ran o (pass F (whole G key n₀) s.spread w) c' = (w', c''))
    (go : ∀ H' x₂ (p' : PostCommit G β), H'.procs = H.procs → ran o (toAll F 0 x₂) c' = (w', c'') →
      φ <$> (servedW (ora o) p').2 = (servedW (ora o) (k (common (whole G key n₀) s.spread b {})
        (if s.spread then handedTo (whole G key n₀) s.spread b i false else (common (whole G key n₀) s.spread b {}).list))).2 →
      Reaches o a z σ' cf P (late rd (whole G key n₀) i (fun _ => 0) (some 0) p' h x₂ false (if s.spread then f 0 else none)) H' σ c') :
    Reaches o a z σ' cf P (late rd (whole G key n₀) i (fun _ => 0) (some 0) p h x opens due) H σ c := by
  refine late_served p ?_
  obtain ⟨k', ek, hk⟩ := map_fly hp
  rw [ek]
  refine late_fly hC hm e (clear_open hC hm hw) (pts := pts) (fun j => by simp only [hpts, he, or_false]) hdue (f := f) (by simpa only [he, or_false] using hf) fun H' u => ?_
  rw [if_neg he]
  obtain ⟨v, pv, g⟩ := go H' (fun j => .online 0 (if s.spread then handedTo (whole G key n₀) s.spread b j false else (common (whole G key n₀) s.spread b {}).list) fun e => y e j)
    (k' (common (whole G key n₀) s.spread b {}) (if s.spread then handedTo (whole G key n₀) s.spread b i false else (common (whole G key n₀) s.spread b {}).list)) u (by
      rw [← e', pass]
      refine congrArg (fun x => ran o (toAll F 0 x) c') (funext fun j => ?_)
      simp only [hw, Word.body, Word.tags]
      cases s.spread
      · exact congrArg (Input.online 0 · _) (funext fun l => if_pos ⟨mem_univ _, nofun⟩)
      · rfl) (by rw [hk, served_map])
  exact ⟨v, pv, (Finds.pure _).next g⟩
/-- The last round of the phase. -/
theorem phase_end (hp : φ <$> (servedW (ora o) p).2 = .send s k) (hw : ∀ j, w j = .clear (b j) (y j)) (he : s.echo = ∅) {f : ℕ → Vals}
    (hf : fit G.point univ (whole G key n₀).f (fun j => (b j).toCoordinator) = some f) (fin : P (.inr (none, h))) :
    Reaches o a z σ c' P (late rd (whole G key n₀) i (fun _ => 0) (some 0) p h x opens none) H σ c := by
  refine late_served p ?_
  obtain ⟨k', ek, -⟩ := map_fly hp
  rw [ek]
  exact late_fly hC hm e (clear_open hC hm hw) (pts := fun j => (b j).toCoordinator) (fun j => by simp only [he, or_true, if_true]) nofun (f := f)
    (by simpa only [he, or_true, if_true] using hf) fun H' u => by rw [if_pos he]; exact ⟨_, fin, .pure _⟩
end MoulinMajority.Sealed.Identify
