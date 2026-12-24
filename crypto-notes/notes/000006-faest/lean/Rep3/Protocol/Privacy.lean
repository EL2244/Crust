import Rep3.Protocol.PrivacyRecover
import Rep3.Protocol.Tape
/-! Step 4 of the paper. Each pad, mask and random part is replaced by the message that it covers. -/
namespace Faest.Rep3.Three
namespace Priv
open Paths
variable {F G : Full} {C : Choice} {P : Program} {B r : Nat}

/-- In step V5, `c` is determined by `u`, `v` and the errors. -/
theorem Twin.verify (hc : CheckStep) (hv : ValueStep) (h : Twin F G) (f : F.Good C P B) (g : G.Good C P B) (r p)
    (e : F.op r = .verify p) (d : F.dead r = false) :
    (G.left r).toPrev (.verify p) = (F.left r).toPrev (.verify p) ∧ (G.right r).toPrev (.verify p) = (F.right r).toPrev (.verify p) := by
  have ⟨a, st⟩ : F.agreed r = true ∧ p.stops (F.tosses r 0) = false := by simpa [Full.dead, e, Full.tosses] using d
  have a' : G.agreed r = true := by rw [h.agreed, a]
  obtain ⟨b, ck, er⟩ := f.shape.verify e
  have c := hc p _ ck.valid
  have s := h.same r
  have vf := hv F C P B f
  have vg := hv G C P B g
  have eg := vg.errors b r p _ ((h.op b).trans ck.load) ((h.op r).trans e) er a'
  rw [h.tosses, h.slips] at eg
  have df := c.oblivious _ _ _ _ st eg (vf.errors b r p _ ck.load e er a)
  have iff (x) (hx : x ∈ p.revealed (F.tosses r)) :
      x (G.memory r) = x (F.memory r) ↔ x (G.left r).own.memory = x (F.left r).own.memory := by
    have add := c.revealedAdditive _ x hx fun c => (F.left r).nxt.memory c + (F.right r).own.memory c
    unfold Full.memory
    rw [s.x₀, s.x₁, add, add]
    exact ⟨cancel_left, fun k => by rw [k]⟩
  have uv (x) (hx : x ∈ (p.claim (F.tosses r) p.folds.length).uv.map (·.1) ++ (p.claim (F.tosses r) p.folds.length).uv.map (·.2)) :
      x (G.memory r) = x (F.memory r) := by
    obtain ⟨l, hl, el⟩ := List.getElem_of_mem hx
    have k := h.parts r p e l (by simp only [List.length_append, List.length_map, c.length] at hl; omega)
    have at' : (p.revealed (F.tosses r))[l]? = some x := by
      simp only [Plan.revealed]; rw [List.getElem?_append_left hl, List.getElem?_eq_getElem hl, el]
    simp only [shown, h.tosses, st, Bool.false_eq_true, ite_false, at', Option.elim_some] at k
    exact (iff x (List.mem_append_left _ hx)).2 k
  have all (x) (hx : x ∈ p.revealed (F.tosses r)) : x (G.left r).own.memory = x (F.left r).own.memory := by
    refine (iff x hx).1 ((List.mem_append.1 hx).elim (uv x) fun k => ?_)
    have : inner (p.claim (F.tosses r) p.folds.length).uv (G.memory r) = inner (p.claim (F.tosses r) p.folds.length).uv (F.memory r) :=
      total_congr fun q hq => by
        rw [uv q.1 (List.mem_append_left _ (List.mem_map_of_mem hq)), uv q.2 (List.mem_append_right _ (List.mem_map_of_mem hq))]
    rw [Plan.defect, Plan.defect, this] at df
    rw [List.mem_singleton.1 k]; exact cancel_right df
  simp only [Me.toPrev, Me.shares]
  rw [s.x₀, s.x₁, s.l.tosses, right_tosses, vf.hidden r a, vg.hidden r a']
  constructor <;> exact congrArg elements (List.map_congr_left fun x hx => by rw [all x hx])

open Classical in
/-- The layer in which the mask `n` is used. -/
noncomputable def site (path : List Op) (n : Name) : Option Nat :=
  if h : ∃ s, Publishes (productsOf (opAt path s)) n then some h.choose else none

/-- The new variable for the hidden bits of step `r`. -/
noncomputable def phi (F : Full) (r : Nat) (op : Op) : Bits :=
  match op with
  | .input _ | .layer .. | .reshare .. => (F.right r).toPrev op
  | .random (.mask n) A => (site F.path n).elim (hid F r) fun s => A.encode (unpack (productsOf (F.op s)) ((F.left s).toPrev (F.op s)) n)
  | .parts p => elements ((List.range (2 * p.length)).map (shown F (r + 3) p))
  | _ => hid F r

theorem length_phi (f : F.Good C P B) (r) : (phi F r (F.op r)).length = (F.op r).need (F.c + 2) .main := by
  have a := f.length_rightPrev r
  have b : (hid F r).length = _ := f.blocks (F.c + 2) r .main
  generalize F.op r = op at a b
  cases op with
  | input z => simp only [phi, a, Op.sizeToPrev, Op.need, p22]; split <;> simp [*]
  | layer | reshare => simp only [phi, a, Op.sizeToPrev, Op.need, Option.getD_some]
  | random w A =>
    cases w with
    | mask n => simp only [phi]; cases site F.path n <;> simp [b, Op.need]
    | _ => simp only [phi, b]
  | parts p => simp [phi, Op.need]
  | _ => simp only [phi, b]

def NoCoin (op : Op) : Prop := ∀ k A, op ≠ .random (.coin k) A

theorem Frame.twin (h : Frame F G) (f : F.Good C P B) (k : ∀ r op, F.op r = op → NoCoin op → phi G r op = phi F r op) : Twin F G where
  toFrame := h
  right r := by
    cases e : F.op r with intro p
    | input | layer | reshare => simpa only [phi] using k r _ e (by simp [NoCoin])
    | _ => exact p.elim
  toss r p s e := by simpa only [phi] using k r _ e (by simp [NoCoin])
  left r ps sh e p hp m := by
    obtain ⟨s, -, es⟩ := mask_drawn f e hp m
    have mem : p ∈ productsOf (F.op r) := by rw [e]; exact hp
    have ex : ∃ s, Publishes (productsOf (opAt F.path s)) p.name := ⟨r, p, mem, rfl, m⟩
    obtain ⟨q, hq, en, -⟩ := ex.choose_spec
    have st : site F.path p.name = some r := by rw [site, dite_eq_left ex, layer_unique f hq mem en]
    have := congrArg p.field.decode (k s _ es (by simp [NoCoin]))
    simpa only [phi, h.path, st, Option.elim_some, h.op, e, productsOf, Subfield.decode_encode,
      proj_unpack (f.shape.layerNames e) hp] using this
  unused r n A e no := by
    have st : site F.path n = none := dite_eq_right fun ⟨s, x⟩ => no s x
    simpa only [phi, h.path, st, Option.elim_none] using k r _ e (by simp [NoCoin])
  parts r p e l hl := by
    obtain ⟨b, ck, rfl⟩ := f.shape.verify e
    have := congrArg (element · l) (k _ _ ck.parts (by simp [NoCoin]))
    simpa [phi, hl] using this

section
variable (I : Inst) (sent : Sent) (out : Result)

abbrev blk (σ : BitVec I.B) := block (I.path out) (I.c + 2) σ.getLsbD

theorem full_blocks (σ input) : (I.full σ input sent out).blocks (I.c + 2) = blk I out σ := by
  simp only [Inst.full, Choice.full, Inst.streams, ite_true]; rfl

/-- `τ` is `σ` with other coins. -/
def Near (τ σ : BitVec I.B) : Prop := ∀ r u, (u = .main → NoCoin (opAt (I.path out) r)) → blk I out τ r u = blk I out σ r u

open Classical in
noncomputable def change (input : Party → Bits) (τ σ : BitVec I.B) : BitVec I.B :=
  patch (I.path out) (I.c + 2) (fun r u => if u = .main ∧ NoCoin (opAt (I.path out) r) then
    blk I out σ r u ⊻ phi (I.full τ input sent out) r (opAt (I.path out) r) else []) σ

theorem change_off (input τ σ) {r u} (h : ¬ (u = .main ∧ NoCoin (opAt (I.path out) r))) :
    blk I out (change I sent out input τ σ) r u = blk I out σ r u := block_patch_nil (I.path_reads out _) σ (ite_eq_right h)

theorem change_on (input τ σ) {r} (h : NoCoin (opAt (I.path out) r)) :
    blk I out (change I sent out input τ σ) r .main = phi (I.full τ input sent out) r (opAt (I.path out) r) := by
  have l : (phi (I.full τ input sent out) r (opAt (I.path out) r)).length = (opAt (I.path out) r).need (I.c + 2) .main :=
    length_phi (I.good τ input sent out) r
  unfold change blk
  rw [block_patch (I.path_reads out _), ite_eq_left ⟨rfl, h⟩, fit_self (by simp [l]), xor_cancel_left (by simp [l])]

variable {I sent out}

theorem twin_of_change {a b τ σ τ' σ'} (n : Near I out τ σ) (n' : Near I out τ' σ')
    (e : change I sent out b τ' σ' = change I sent out a τ σ) : Twin (I.full τ a sent out) (I.full τ' b sent out) := by
  refine Frame.twin ⟨rfl, rfl, rfl, rfl, rfl, fun j (hj : j ≠ I.c + 2) => ?_, fun r u hu => ?_⟩ (I.good ..) fun r op eo no => ?_
  · simp only [Inst.full, Choice.full, Inst.streams, ite_eq_right hj]
  · show (I.full τ' b sent out).blocks (I.c + 2) r u = (I.full τ a sent out).blocks (I.c + 2) r u
    rw [full_blocks, full_blocks, n r u (absurd · hu), n' r u (absurd · hu), ← change_off I sent out b τ' σ' (hu ·.1), e,
      change_off I sent out a τ σ (hu ·.1)]
  · have eo : opAt (I.path out) r = op := eo
    subst eo
    rw [← change_on I sent out b τ' σ' no, e, change_on I sent out a τ σ no]

theorem change_inj (hc : CheckStep) {a τ σ τ' σ'} (n : Near I out τ σ) (n' : Near I out τ' σ')
    (e : change I sent out a τ' σ' = change I sent out a τ σ)
    (coin : ∀ r j, opAt (I.path out) r = .random (.coin j) .F2 → blk I out σ' r .main = blk I out σ r .main →
      blk I out τ' r .main = blk I out τ r .main) : σ' = σ := by
  have off {r u} (h : ¬ (u = .main ∧ NoCoin (opAt (I.path out) r))) : blk I out σ' r u = blk I out σ r u := by
    rw [← change_off I sent out a τ' σ' h, e, change_off I sent out a τ σ h]
  have hid' (τ r) : hid (I.full τ a sent out) r = blk I out τ r .main := congrFun (congrFun (full_blocks I sent out τ a) r) _
  have pair : Pair (I.full τ a sent out) (I.full τ' a sent out) I.C I.P I.B :=
    ⟨twin_of_change n n' e, I.good .., I.good .., rfl, fun r j k => by rw [hid', hid']; exact coin r j k (off (·.2 _ _ k))⟩
  refine eq_of_patch e fun r u => Classical.byCases (fun k => ?_) off
  have := pair.recover hc r
  rw [hid', hid', n r _ fun _ => k.2, n' r _ fun _ => k.2] at this
  rw [k.1]; exact this

end
end Priv

open Priv in
theorem privacyStep (hc : CheckStep) (hv : ValueStep) : PrivacyStep := by
  intro I input sent out coins
  have near (σ : BitVec I.B) : Near I out (setCoins (I.path out) I.c I.known coins σ) σ := fun _ _ h => block_setCoins σ h
  have same (σ : BitVec I.B) : Near I out σ σ := fun _ _ _ => rfl
  have onto := surj_of_inj (f := fun σ => change I sent out input (setCoins (I.path out) I.c I.known coins σ) σ) fun σ σ' e =>
    change_inj hc (near σ') (near σ) e fun r j k _ =>
      (block_setCoins_coin (I.path_reads out _) σ k).trans (block_setCoins_coin (I.path_reads out _) σ' k).symm
  obtain ⟨Ψ, hΨ⟩ := Classical.axiomOfChoice fun σ => onto (change I sent out (fun _ => []) σ σ)
  refine ⟨Ψ, fun σ σ' e => change_inj hc (same σ') (same σ) (((hΨ σ).symm.trans (by rw [e])).trans (hΨ σ')) fun _ _ _ => id, fun σ => ?_⟩
  have t := twin_of_change (near (Ψ σ)) (same σ) (hΨ σ).symm
  exact t.conclude (t.line (t.verify hc hv (I.good ..) (I.good ..))) sent

end Faest.Rep3.Three
