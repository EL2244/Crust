import MoulinUnaided.Carries.Proof.Played.EngineMoves
import MoulinUnaided.Proof.Played.EngineLayer
/-! # Paths through the layer of pads, and moves of the relay -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.Played
open Common Common.Channels Moulin.Engine Classical Finset Function MoulinUnaided.Played
open MoulinUnaided.Engine.Witness.Enter (Hops)
variable {G : Setup} {F : Face G} {Γ : Suite G} (W : Way F Γ) {β γ : Type}
attribute [local irreducible] ZMod

def MvC (p : Player F Γ β) (a : Spot Γ) (y : β) (b : Spot Γ) : Prop := Ln W (p.serve (linesC W.Φ W.ρ W.L W.s) a.whole) (y, b.whole)
def PdC (p : Padding F Γ β) (a : Spot Γ) (y : β) (b : Spot Γ) : Prop := Ln W ((p.via down).serve (carriedC W.ρ W.L W.s) a.below) (y, b.below)
variable {W} {a b c : Spot Γ} {P : Name G × Echo → Coins G × Coin → Prop}
theorem MvC.pure (y : β) (a : Spot Γ) : MvC W (pure y) a y a := fun _ _ => .ret _ _
theorem MvC.bind {p : Player F Γ β} {f : β → Player F Γ γ} {y y'} (h : MvC W p a y b) (h' : MvC W (f y) b y' c) : MvC W (p >>= f) a y' c := by
  unfold MvC; rw [serve_seq]; exact Ln.bind h h'
theorem MvC.map {p : Player F Γ β} (f : β → γ) {y} (h : MvC W p a y b) : MvC W (f <$> p) a (f y) b := h.bind (.pure _ _)
theorem PdC.pure (y : β) (a : Spot Γ) : PdC W (pure y) a y a := fun _ _ => .ret _ _
theorem PdC.bind {p : Padding F Γ β} {f : β → Padding F Γ γ} {y y'} (h : PdC W p a y b) (h' : PdC W (f y) b y' c) : PdC W (p >>= f) a y' c := by
  unfold PdC; rw [via_bind, serve_seq]; exact Ln.bind h h'
theorem PdC.map {p : Padding F Γ β} (f : β → γ) {y} (h : PdC W p a y b) : PdC W (f <$> p) a (f y) b := h.bind (.pure _ _)
theorem pd_passC {x : Move F Γ} {y} (h : GoC W (wire W.L W.s.W x a.D) a.h a.u (y, b.D) b.h b.u) : PdC W (pass x) a y b :=
  Ln.bind (p := carriedC W.ρ W.L W.s (.inl (.inl x)) a.below) (a := (y, b.below))
    (Ln.map (fun r : (x.Reply × Desk G) × Held Γ => (r.1.1, r.1.2, r.2)) h) fun _ _ => .ret _ _
theorem mv_moveC {x : Move F Γ} {y} (h : PdC W (padding W.Φ x a.b) a (y, b.b) b) : MvC W (move x) a y b :=
  Ln.bind (p := linesC W.Φ W.ρ W.L W.s (.inl x) a.whole) (a := (y, b.whole))
    (Ln.map (fun r : (x.Reply × Book Γ) × Desk G × Held Γ => (r.1.1, r.1.2, r.2)) h) fun _ _ => .ret _ _
theorem mv_GC {x : Tosses.Hash Γ.plan} {y u} (m : Tz (.G x) a.u y u) : MvC W (move (.G x)) a y { a with u := u } :=
  mv_moveC ((pd_passC (x := .G x) (b := { a with u := u }) ((go_tossC m).map (·, a.D))).map (·, a.b))
theorem mv_onwardC {p : PartyProg G (Option (Kept G))} {r} (h : Hops p r) : MvC W (onward p) a r a := fun _ _ => by
  refine .draw r ?_ (.ret _ _)
  rw [lawD_eq]
  induction h with
  | ret a => exact (PMF.mem_support_pure_iff ..).2 rfl
  | coin i _ ih => exact (PMF.mem_support_bind_iff ..).2 ⟨i, PMF.mem_support_uniformOfFintype i, ih⟩
  | draw z hz _ ih => exact (PMF.mem_support_bind_iff ..).2 ⟨z, hz, ih⟩
  | fly m k => exact (PMF.mem_support_pure_iff ..).2 rfl
theorem MvC.mapM {ι : Type} {f : ι → Player F Γ β} {Q : ι → β → Prop} : ∀ (l : List ι) u, Flat u P →
    (∀ x ∈ l, ∀ u, Flat u P → ∃ y u', MvC W (f x) { a with u := u } y { a with u := u' } ∧ Flat u' P ∧ Q x y) →
    ∃ ys u', MvC W (l.mapM f) { a with u := u } ys { a with u := u' } ∧ Flat u' P ∧ List.Forall₂ Q l ys
  | [], u, hz, _ => ⟨[], u, .pure _ _, hz, .nil⟩
  | x :: l, u, hz, g => by
    obtain ⟨y, z₁, g1, h1, q⟩ := g x (by simp) u hz
    obtain ⟨ys, z₂, g2, h2, q'⟩ := MvC.mapM l z₁ h1 fun y m => g y (by simp [m])
    exact ⟨y :: ys, z₂, by rw [List.mapM_cons]; exact g1.bind (g2.bind (.pure _ _)), h2, .cons q q'⟩
theorem mv_vowsC (hz : Flat a.u P) (s j) : ∃ u, MvC W (vows s j) a (List.replicate 8 0) { a with u := u } ∧ Flat u P := by
  obtain ⟨ys, u, g, f, q⟩ := MvC.mapM (W := W) (a := a) (Q := fun _ y => y = [0, 0]) (f := fun e : Echo => if j ∈ e.pieces s.1 then
      (fun y : Piece × Γ.W => [y.1.val, (Γ.enc.symm (y.2 + Γ.enc 0)).val]) <$> move (.G (.commit (s, e) j 0)) else pure [0, 0])
      [Echo.one, .two, .three, .four] a.u hz fun e _ u hz => by
    split_ifs
    · obtain ⟨u', m, hz'⟩ := hz.hash (s, e) j 0
      exact ⟨_, u', (mv_GC (a := { a with u := u }) m).map _, hz', by simp⟩
    · exact ⟨_, u, .pure _ _, hz, rfl⟩
  rcases q with _ | ⟨rfl, _ | ⟨rfl, _ | ⟨rfl, _ | ⟨rfl, _ | _⟩⟩⟩⟩
  exact ⟨u, g.map List.flatten, f⟩
theorem mv_tossedC (hz : Flat a.u P) (e d r v) (hv : ∀ v', P (nameOf d, e) v' → v' = v) (pv : P (nameOf d, e) v) :
    ∃ u, MvC W (tossed e d r) a v { a with u := u } ∧ Flat u P := by
  obtain ⟨ys, u, g, f, -⟩ := MvC.mapM (W := W) (a := a) (Q := fun _ _ => True) (f := fun i => (fun y : Piece × Γ.W =>
      Γ.enc.symm ((Γ.plan.list (nameOf d, e) (view e d) i).2 - y.2)) <$> move (.G (.commit (nameOf d, e) i (((r.aux i).headD 0 : ℕ) : Piece))))
      ((holders (nameOf d, e)).sort (· ≤ ·)) a.u hz fun i _ u hz => by
    obtain ⟨u', m, hz'⟩ := hz.hash (nameOf d, e) i (((r.aux i).headD 0 : ℕ) : Piece)
    exact ⟨_, u', (mv_GC (a := { a with u := u }) m).map _, hz', trivial⟩
  obtain ⟨u', m, f'⟩ := f.tossed (nameOf d, e) ys.sum v hv pv
  exact ⟨u', g.bind (mv_GC (a := { a with u := u }) m), f'⟩
theorem play_turnC {l : List (Party G)} (hl : l.Nodup) (d : β) (f : ℕ → Party G → Player F Γ β) (I : ℕ → Spot Γ → Prop)
    (Q : ℕ → β → Spot Γ → Prop) (step : ∀ c j st, l[c]? = some j → I c st → ∃ y st', MvC W (f c j) st y st' ∧
      I (c + 1) st' ∧ Q c y st' ∧ ∀ c' < c, ∀ y', Q c' y' st → Q c' y' st') {st} (h0 : I 0 st) :
    ∃ r st', MvC W (turn l d f) st r st' ∧ I l.length st' ∧ (∀ c j, l[c]? = some j → Q c (r j) st') ∧ ∀ j ∉ l, r j = d := by
  have aux : ∀ (l₂ : List (Party G)) n st, (∀ k, l₂[k]? = l[n + k]?) → n + l₂.length = l.length → I n st → ∃ ys st',
      MvC W ((l₂.zipIdx n).mapM fun x => f x.2 x.1) st ys st' ∧ I l.length st' ∧
      ys.length = l₂.length ∧ (∀ k y, ys[k]? = some y → Q (n + k) y st') ∧ ∀ c' < n, ∀ y', Q c' y' st → Q c' y' st' := by
    intro l₂
    induction l₂ with
    | nil => exact fun n st _ hn h => ⟨[], st, .pure _ _, by simpa using hn ▸ h, rfl, by simp, fun _ _ _ => id⟩
    | cons j l₂ ih =>
      intro n st hk hn h
      obtain ⟨y, st₁, h1, h2, h3, h4⟩ := step n j st (by simpa using (hk 0).symm) h
      obtain ⟨ys, st₂, g1, g2, g3, g4, g5⟩ := ih (n + 1) st₁ (fun k => by simpa [add_assoc, add_comm 1] using hk (k + 1))
        (by simp at hn; omega) h2
      refine ⟨y :: ys, st₂, ?_, g2, by simp [g3], fun k y' hy => ?_, fun c' hc y' hq => g5 c' (by omega) y' (h4 c' hc y' hq)⟩
      · rw [List.zipIdx_cons, List.mapM_cons]
        exact h1.bind (g1.bind (.pure _ _))
      · cases k with
        | zero => obtain rfl := Option.some.inj hy; exact g5 n (by omega) _ h3
        | succ k => simpa [add_assoc, add_comm 1] using g4 k y' (by simpa using hy)
  obtain ⟨ys, st', h1, h2, h3, h4, -⟩ := aux l 0 st (by simp) (by simp) h0
  refine ⟨_, st', h1.bind (.pure _ _), h2, fun c j hj => ?_, fun j hj => by simp [List.idxOf_of_notMem hj, ← h3]⟩
  obtain ⟨hc, rfl⟩ := List.getElem?_eq_some_iff.1 hj
  have := h4 c (ys[c]'(h3 ▸ hc)) (by simp)
  simpa [hl.idxOf_getElem, List.getD, h3, hc] using this

/-! ## Pads -/
variable {d : Digest G} {i : Party G}
theorem pd_shareC (f : Fine W d) (hi : i ∈ d.1.old \ G.C) : PdC W (zeroShare W.Φ N₀ i d) a (share W d i) a := by
  have each {g : Party G → Padding F Γ Pad} {v} : ∀ l : List (Party G), (∀ j ∈ l, PdC W (g j) a (v j) a) → PdC W (l.mapM g) a (l.map v) a := by
    intro l m
    induction l with
    | nil => exact .pure _ _
    | cons x l ih => rw [List.mapM_cons]; exact (m x (by simp)).bind ((ih fun y e => m y (by simp [e])).bind (.pure _ _))
  rw [share, ← sort_toFinset (d.1.old.erase i) (· ≤ ·), List.sum_toFinset _ (sort_nodup ..)]
  refine (each _ fun j hj => ?_).map List.sum
  have hj := mem_erase.1 ((mem_sort _).1 hj)
  refine PdC.map (fun y : Pad => if i < j then y else -y) (y := pad W d i j) ?_
  unfold pad; dsimp only
  by_cases c : j ∈ G.C
  · rw [if_pos c, if_pos (.inr c)]; exact .pure _ _
  · rw [if_neg c, if_neg fun q => q.elim (mem_sdiff.1 hi).2 c]
    exact fun _ l => .ask _ l ⟨f i (mem_sdiff.2 ⟨mem_union_left _ (mem_sdiff.1 hi).1, (mem_sdiff.1 hi).2⟩) j
      (mem_sdiff.2 ⟨mem_union_left _ hj.2, c⟩) hj.1.symm, rfl, rfl⟩ (.ret _ _)
end MoulinUnaided.EngineWire.Played
