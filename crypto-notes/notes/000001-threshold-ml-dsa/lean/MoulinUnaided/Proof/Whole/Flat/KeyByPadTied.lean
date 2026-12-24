import MoulinUnaided.Proof.Whole.Flat.KeyByPadStep
open Common.Hop Moulin MoulinUnaided.Whole.CheckKeys MoulinUnaided.Whole.CheckLayer MoulinUnaided.Whole.LatticeCommit MoulinUnaided.Whole.PadLayer
noncomputable section
namespace MoulinUnaided.Whole.Marking.Spot.Pairs
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Proof.Box (X Ora)
open Common.Hop (fixed_bind fixed_map)
open MoulinUnaided.Whole.LatticeCommit (ComKeys Bits)
variable {G : Setup} {gs : Gates G} {x : Lanes} {s : Bool} {r r' : ℕ} {O : (z : Ora) → z.Ans} {β γ : Type}

structure Logs (gs : Gates G) (l : Log G) (t : Bool → Log G) : Prop where
  past : ∀ y ∈ l, y.2.1 < gs.length
  own : ∀ s, t s = l.filterMap fun y => (gs.pick s y.2.1).map fun r => (y.1, r, y.2.2)
abbrev Newest (G : Setup) := ℕ → Party G → F × Bits
structure Noted (gs : Gates G) (n : Newest G) (t : Bool → Newest G) : Prop where
  past : ∀ r, gs.length ≤ r → n r = 0
  own : ∀ s r r', gs.pick s r = some r' → t s r' = n r
  past' : ∀ s r', gs.count s ≤ r' → t s r' = 0
theorem Logs.add {l : Log G} {t} (h : Logs gs l t) (hp : gs.pick s r = some r') (j y) :
    Logs gs ((j, r, y) :: l) (update t s ((j, r', y) :: t s)) :=
  ⟨List.forall_mem_cons.2 ⟨(Gates.pick_iff.1 hp).1, h.past⟩, each_side (p := fun s' b => b = List.filterMap _ _)
    (by simp [hp, h.own]) fun s' e => by simp [pick_ne hp e, h.own]⟩
theorem Logs.mem {l : Log G} {t} (h : Logs gs l t) (hp : gs.pick s r = some r') {j y} : (j, r', y) ∈ t s ↔ (j, r, y) ∈ l := by
  rw [h.own, List.mem_filterMap]
  refine ⟨fun ⟨⟨i, q, y⟩, m, e⟩ => ?_, fun m => ⟨_, m, by simp [hp]⟩⟩
  obtain ⟨q', e₁, e₂⟩ := Option.map_eq_some_iff.1 e
  cases e₂
  rwa [Gates.pick_inj hp e₁]
theorem Noted.set {n : Newest G} {t} (h : Noted gs n t) (hp : gs.pick s r = some r') (j v) :
    Noted gs (update n r (update (n r) j v)) (update t s (update (t s) r' (update (t s r') j v))) := by
  have lt := (Gates.pick_iff.1 hp).1
  refine ⟨fun k hk => ?_, fun s' => ?_, fun s' => ?_⟩
  · rw [update_of_ne (by omega)]; exact h.past k hk
  · refine each_side (p := fun s' (b : Newest G) => ∀ k k', gs.pick s' k = some k' → b k' = update n r (update (n r) j v) k)
      (fun k k' hk => ?_) (fun s' e k k' hk => ?_) s'
    · have i : k' = r' ↔ k = r := ⟨fun e => Gates.pick_inj (e ▸ hk) hp, fun e => Option.some.inj ((e ▸ hk).symm.trans hp)⟩
      simp only [update_apply, i, h.own s k k' hk, h.own s r r' hp]
    · rw [update_of_ne, h.own s' k k' hk]
      rintro rfl
      rw [pick_ne hp e] at hk; cases hk
  · refine each_side (p := fun s' (b : Newest G) => ∀ k', gs.count s' ≤ k' → b k' = 0) (fun k hk => ?_) (fun s' _ => h.past' s') s'
    have := Gates.pick_lt hp
    rw [update_of_ne (by omega)]; exact h.past' s k hk

abbrev Inner (G : Setup) := CheckLayer.Notes G × PadLayer.State G
def served (O : (z : Ora) → z.Ans) (K : ℕ → ComKeys (eng G)) (p : Prog (Low G) Low.Reply β) (w : Inner G) : PMF (β × Inner G) :=
  fixed O (p.serve (CheckKeys.commits K true CheckLayer.padded) w)
variable {K K' : ℕ → ComKeys (eng G)}
theorem served_ask (y k) (w : Inner G) : served O K (.ask y k : Prog _ _ β) w =
    (fixed O (CheckKeys.commits K true CheckLayer.padded y w)).bind fun a => served O K (k a.1) a.2 := Hop.fixed_bind ..
theorem served_pass (y k) (w : Inner G) : served O K (.ask (.pass y) k : Prog _ _ β) w =
    (fixed O (PadLayer.answer y w.2)).bind fun a => served O K (k a.1) (w.1, a.2) :=
  (served_ask ..).trans ((congrArg (PMF.bind · _) (Hop.fixed_map ..)).trans (PMF.bind_map ..))
theorem served_commit (r j k) (w : Inner G) : served O K (.ask (.commit r j) k : Prog _ _ β) w = (unif Bits).bind fun b =>
    let σ := held (w.2.w.1.place r j).stage + 0
    served O K (k (com (K r j) (sigma (coords σ)) b))
      ((w.1.1, update w.1.2 r (update (w.1.2 r) j (σ, b))), w.2) := by
  refine (served_ask ..).trans ?_
  show PMF.bind (PMF.bind (PMF.pure 0) fun _ => PMF.bind _ _) _ = _
  rw [PMF.pure_bind, PMF.bind_bind]
  exact congrArg _ (funext fun b => PMF.pure_bind ..)

variable {w : Log G × Inner G} {t : Bool → Log G × Inner G}
structure Inside (gs : Gates G) (x : Lanes) (w : Log G × Inner G) (t : Bool → Log G × Inner G) : Prop where
  seven : Seven gs x w.2.2.w.1 fun s => (t s).2.2.w.1
  pads : Pads gs w.2.2.pads fun s => (t s).2.2.pads
  logs : Logs gs w.1 fun s => (t s).1
  notes : Noted gs w.2.1.2 fun s => (t s).2.1.2
theorem part_update (f : β → γ) (t : Bool → β) (s b) : (fun s' => f (update t s b s')) = update (fun s => f (t s)) s (f b) :=
  comp_update f t s b
theorem inside_update {a b : Log G × Inner G} (h₁ : Seven gs x a.2.2.w.1 (update (fun s => (t s).2.2.w.1) s b.2.2.w.1))
    (h₂ : Pads gs a.2.2.pads (update (fun s => (t s).2.2.pads) s b.2.2.pads)) (h₃ : Logs gs a.1 (update (fun s => (t s).1) s b.1))
    (h₄ : Noted gs a.2.1.2 (update (fun s => (t s).2.1.2) s b.2.1.2)) : Inside gs x a (update t s b) :=
  ⟨(part_update (·.2.2.w.1) t s b).symm ▸ h₁, (part_update (·.2.2.pads) t s b).symm ▸ h₂, (part_update (·.1) t s b).symm ▸ h₃,
    (part_update (·.2.1.2) t s b).symm ▸ h₄⟩
def Done (gs : Gates G) (x : Lanes) (s : Bool) (r : ℕ) (relay : Bool) (n : Option ℕ) (w : Log G × Inner G)
    (t : Bool → Log G × Inner G) (a b : Log G × Inner G) : Prop :=
  Inside gs x a (update t s b) ∧ Grew gs r relay False w.2.2.w.1 a.2.2.w.1 ∧ Waved r n w.2.2.w.1 a.2.2.w.1
theorem Inside.done (h : Inside gs x w t) {relay} : Done gs x s r relay none w t w (t s) := ⟨by rwa [update_eq_self], .refl, .refl⟩
theorem Inside.below (h : Inside gs x w t) {relay must n a b} (k : Below gs x s r relay must n w.2.2 (fun s => (t s).2.2) a b) :
    Done gs x s r relay n w t (w.1, w.2.1, a) ((t s).1, (t s).2.1, b) :=
  ⟨inside_update k.1 k.2.1 (by rw [update_eq_self]; exact h.logs) (by rw [update_eq_self]; exact h.notes), k.2.2.1.weak False.elim, k.2.2.2⟩
theorem held_member (a : PartyRun G) : held (gs.member a).stage = held a.stage := by
  rcases a with ⟨_, st⟩; cases st <;> rfl

def Took (gs : Gates G) (x : Lanes) (r : ℕ) (j : Party G) (y : Item G) (w : Log G × Inner G) (t : Bool → Log G × Inner G)
    (a b : (((Option Msg × Option Long) × List ℕ) × Log G) × Inner G) : Prop := a.1.1 = b.1.1 ∧
  Done gs x (gs.side r) r false (if a.1.1.1.1.isSome then gs.tries r j y else none) w t (a.1.2, a.2) (b.1.2, b.2)
theorem took_go (U : UpNet) (h : Inside gs x w t) (j y) (cap : ¬ ∃ n ∈ gs.tries r j y, G.N < w.2.2.w.1.met + n) :
    Couples (served O K (.ask (.pass (net r j y)) fun m => .ret ((m, []), w.1)) w.2)
      (served O K' (.ask (.pass (net (gs.rank r) j y)) fun m => .ret ((m, []), (t (gs.side r)).1)) (t (gs.side r)).2) (Took gs x r j y w t) :=
  .of_eq (served_pass ..) (served_pass ..) ((pad_net U (t := fun s => (t s).2.2) h.seven h.pads r j y cap).bind
    fun _ _ ⟨e, _, k⟩ => .pure ⟨congrArg (·, []) e, h.below k⟩)
theorem took_commit (U : UpNet) (h : Inside gs x w t) (hK : K' (gs.rank r) = K r) (j y L) (hy : gs.tries r j y = none) :
    Couples (served O K (.ask (.pass (net r j y)) fun m => if m.1 = some .quiet then
        .ask (.commit r j) fun u => .ret ((m, u.list), (j, r, L, u.list) :: w.1) else .ret ((m, []), w.1)) w.2)
      (served O K' (.ask (.pass (net (gs.rank r) j y)) fun m => if m.1 = some .quiet then
        .ask (.commit (gs.rank r) j) fun u => .ret ((m, u.list), (j, gs.rank r, L, u.list) :: (t (gs.side r)).1)
        else .ret ((m, []), (t (gs.side r)).1)) (t (gs.side r)).2) (Took gs x r j y w t) := by
  refine .of_eq (served_pass ..) (served_pass ..) ((pad_net U (t := fun s => (t s).2.2) h.seven h.pads r j y (by simp [hy])).bind ?_)
  rintro ⟨m, a⟩ ⟨_, b⟩ ⟨rfl, lt, k⟩
  by_cases q : m.1 = some .quiet
  · simp only [if_pos q]
    have hp := Gates.pick_side (lt (by rw [q]; rfl))
    refine .of_eq (served_commit ..) (served_commit ..) ((Couples.same _).bind ?_)
    rintro c _ rfl
    have e : held (b.w.1.place (gs.rank r) j).stage = held (a.w.1.place r j).stage := by
      rw [k.1.own.member _ _ hp]; exact held_member _
    dsimp only
    rw [e, hK]
    exact .pure ⟨rfl, inside_update k.1 k.2.1 (h.logs.add hp j _) (h.notes.set hp j _), k.2.2.1.weak False.elim, k.2.2.2⟩
  · simp only [if_neg q]
    exact .pure ⟨rfl, h.below k⟩
theorem took_open (U : UpNet) (h : Inside gs x w t) (j y) (hy : gs.tries r j y = none) (k k') {L : Box.Seen G}
    (hk : ∀ σ p w', served O K (k (some (.opening σ), p)) w' = .pure ((((some (.opening (w'.1.2 r j).1), p), (w'.1.2 r j).2.list),
      (j, r, L, (w'.1.2 r j).2.list) :: w.1), w'.1, { w'.2 with w := (retag w'.2.w.1 (w'.1.2 r j).1, w'.2.w.2) }))
    (hk' : ∀ σ p w', served O K' (k' (some (.opening σ), p)) w' = .pure ((((some (.opening (w'.1.2 (gs.rank r) j).1), p),
      (w'.1.2 (gs.rank r) j).2.list), (j, gs.rank r, L, (w'.1.2 (gs.rank r) j).2.list) :: (t (gs.side r)).1), w'.1,
      { w'.2 with w := (retag w'.2.w.1 (w'.1.2 (gs.rank r) j).1, w'.2.w.2) }))
    (rest : ∀ m : Option Msg × Option Long, (¬ ∃ σ, m.1 = some (.opening σ)) →
      k m = .ret ((m, []), w.1) ∧ k' m = .ret ((m, []), (t (gs.side r)).1)) :
    Couples (served O K (.ask (.pass (net r j y)) k) w.2) (served O K' (.ask (.pass (net (gs.rank r) j y)) k') (t (gs.side r)).2)
      (Took gs x r j y w t) := by
  refine .of_eq (served_pass ..) (served_pass ..) ((pad_net U (t := fun s => (t s).2.2) h.seven h.pads r j y (by simp [hy])).bind ?_)
  rintro ⟨m, a⟩ ⟨_, b⟩ ⟨rfl, lt, c⟩
  by_cases q : ∃ σ, m.1 = some (.opening σ)
  · obtain ⟨m, p⟩ := m
    obtain ⟨σ, rfl⟩ : ∃ σ, m = some (.opening σ) := q
    have hp := Gates.pick_side (lt rfl)
    have gr : Grew gs r false True _ _ := c.2.2.1.weak fun _ => ⟨σ, rfl⟩
    obtain ⟨v, l, e, hv⟩ := gr.head
    refine .of_eq (hk ..) (hk' ..) ?_
    simp only [h.notes.own _ _ _ hp]
    exact .pure ⟨rfl, inside_update (c.1.retag hp e hv _) c.2.1 (h.logs.add hp j _) (by rw [update_eq_self]; exact h.notes),
      gr.retag _, c.2.2.2⟩
  · simp only [(rest m q).1, (rest m q).2]
    exact .pure ⟨rfl, h.below c⟩
end MoulinUnaided.Whole.Marking.Spot.Pairs
