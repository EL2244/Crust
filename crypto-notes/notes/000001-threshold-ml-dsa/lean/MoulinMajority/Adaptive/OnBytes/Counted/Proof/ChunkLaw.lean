import MoulinMajority.Adaptive.OnBytes.Counted.Proof.ChunkBase
/-! # Light calls of the relay read the first chunk alone -/
open Cost
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Code.Chunk
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Circuits (UniformCell OnCells)
open MoulinMajority.Counted.Programs (Light ownPart trunc funPart read_trunc xor_left xor_right split_same marked_same)
open MoulinMajority.Counted.Forgery.Laws (light_of)
export MoulinMajority.Adaptive.OnBytes.Stored (cell trimmed)
variable {G : Setup} {Q α β : Type} {R : Q → Type}

/-- The program reads each reply through t alone, and it ends in P. -/
def Lit (t : (x : Q) → R x → R x) (P : α → Prop) : Prog Q R α → Prop
  | .ret a => P a | .draw _ k => ∀ b, Lit t P (k b) | .ask x k => (∀ v, k (t x v) = k v) ∧ ∀ v, Lit t P (k v)
theorem Lit.map {t : (x : Q) → R x → R x} {P : β → Prop} {f : α → β} : ∀ {p : Prog Q R α}, Lit t (fun a => P (f a)) p → Lit t P (f <$> p)
  | .ret _, h => h | .draw .., h => fun b => map (h b) | .ask .., h => ⟨fun v => congrArg (f <$> ·) (h.1 v), fun v => map (h.2 v)⟩
theorem light_map {t : (x : Q) → R x → R x} {f : α → β} : ∀ {p : Prog Q R α}, Light t p → Light t (f <$> p)
  | .ret _, _ => trivial | .draw .., h => fun b => light_map (h b) | .ask .., h => ⟨fun v => congrArg (f <$> ·) (h.1 v), fun v => light_map (h.2 v)⟩
theorem trunc_front (u : Stream) : trunc (front u) = trunc u := funext fun i => by
  unfold trunc; split_ifs with h
  exacts [if_pos (by omega), rfl]
def cellPart : (c : UniformCell) → c.Ans → c.Ans | .pub f => funPart f | .own _ => trunc
/-- Cells whose streams are stored may be read in full. -/
def rawPart (raw : Place → Option Stream) : (c : Cell) → c.Ans → c.Ans
  | .pub f => funPart f | .own x => if raw x = none then trunc else id | .dither .. => id | .wide .. => id
variable {raw : Place → Option Stream} {P : α → Prop}
theorem Lit.serve {g : α × Memo → OnCells β} (hg : ∀ a m, P a → Light cellPart (g (a, m))) (p : Sh α) (h : Lit (rawPart raw) P p) :
    ∀ m : Memo, m.raw = raw → Light cellPart ((p.serve cell m).bind g) := by
  induction p with
  | ret a => exact fun m _ => hg a m h
  | draw l f ih => exact fun m e b => ih b (h b) m e
  | ask c f ih =>
    intro m e
    have drawn : ∀ c' (f' : Cell.Ans c' → Sh α), (∀ v m, m.raw = raw → Light cellPart (((f' v).serve cell m).bind g)) → Light cellPart
        (((((fun y => (y.1, { m with drawn := y.2 })) <$> Circuits.streams c' m.drawn : OnCells _)).bind fun r => (f' r.1).serve cell r.2).bind g) :=
      fun c' f' u => by unfold Circuits.streams; cases m.drawn.dlookup c'; exacts [fun _ => u _ _ e, u _ _ e]
    cases c with
    | pub x => exact ⟨fun v => congrArg (fun q => (Prog.serve cell q m).bind g) (h.1 v), fun v => ih v (h.2 v) m e⟩
    | own x =>
      rw [Prog.serve, cell]
      cases a : m.raw x with
      | none => exact ⟨fun v => congrArg (fun q => (Prog.serve cell q m).bind g) (by
          have := h.1 v; rwa [rawPart, if_pos (e ▸ a)] at this), fun v => ih v (h.2 v) m e⟩
      | some u => exact ih u (h.2 u) m e
    | dither => exact drawn _ f fun v => ih v (h.2 v)
    | wide => exact drawn _ f fun v => ih v (h.2 v)

/-- A reader of the first bytes of the stream p is light. -/
def Once (raw : Place → Option Stream) (p : Sh Stream) : Prop := ∀ ⦃α : Type⦄ ⦃P : α → Prop⦄ (f : Stream → Sh α),
  (∀ u, f (trunc u) = f u) → (∀ u, Lit (rawPart raw) P (f u)) → Lit (rawPart raw) P (p.bind f)
theorem once_cell (x : Place) : Once raw (call (Cell.own x)) := fun _ _ f e h =>
  ⟨fun u => by rw [rawPart]; split_ifs; exacts [e u, rfl], h⟩
theorem trunc_headed (u : Stream) (b : Bytes) : trunc (headed (trunc u) b) = trunc (headed u b) := funext fun i => by
  simp only [trunc, headed]; split_ifs <;> rfl
variable {s : HiddenStore G} (H : ∀ x n v j, s.fixed.lookup x = some (.draws n v, j) → raw x ≠ none)
include H
theorem once_own (x : Place) : Once raw (s.own x) := fun _ _ f e h => by
  unfold HiddenStore.own
  split
  · exact ⟨fun u => by rw [rawPart, if_neg (H _ _ _ _ ‹_›)]; rfl, fun _ => h _⟩
  · exact ⟨fun _ => rfl, fun _ => h _⟩
  · exact ⟨fun _ => rfl, fun _ => h _⟩
  · exact once_cell x (fun u => f (headed u _)) (fun u => (e _).symm.trans ((congrArg f (trunc_headed ..)).trans (e _))) fun _ => h _
  · exact once_cell x f e h
theorem once_g (w y : Bytes) : Once raw (s.ask (.g w y)) := by
  rw [HiddenStore.ask]
  split
  · exact once_own H _
  split
  exacts [once_own H _, fun _ _ _ e h => ⟨e, h⟩]
theorem once_prf (key w y : Bytes) : Once raw (s.ask (.prf key w y)) := by
  rw [HiddenStore.ask]
  split
  exacts [once_own H _, fun _ _ _ e h => ⟨e, h⟩]
theorem once_prfAt (kind e w y) : Once raw (s.prfAt kind e w y) := by cases e; exacts [once_cell _, once_prf H ..]
theorem once_gAt (e w y) : Once raw (s.gAt e w y) := by cases e; exacts [once_own H _, once_g H ..]
theorem once_kemAt (e y) : Once raw (s.kemAt e y) := by
  cases e
  · simp only [HiddenStore.kemAt, Sum.elim_inl]; split_ifs; exacts [once_prf H .., once_cell _]
  · exact once_prf H ..
omit H in
theorem note_fixed (s : HiddenStore G) (n x) : (s.note n x).fixed = s.fixed := by unfold HiddenStore.note; split_ifs <;> rfl
variable (k : Kit G)
theorem answer_lit (x : SecretCall G) (e : heavy x = false) : Lit (rawPart raw) (·.2.fixed = s.fixed) (s.answer k x) := by
  cases x
  case ask | onlinePad | draws | dither | wide | refused | disclose | fall => cases e
  case hash => exact ⟨fun _ => rfl, fun _ => rfl⟩
  case hedge | source => rfl
  case nonce => exact fun _ => note_fixed ..
  case seed => exact note_fixed ..
  case enc h =>
    cases h
    · simp only [HiddenStore.answer]
      cases s.owner
      exacts [rfl, fun _ => (note_fixed ..).trans (by split_ifs <;> rfl)]
    · exact fun _ => note_fixed ..
  case pair h ct n x y =>
    refine Lit.map ?_
    dsimp only
    split
    · exact once_kemAt (by exact H) _ _ _ (fun u => by simp only [xor_left]) fun u =>
        once_kemAt (by exact H) _ _ _ (fun v => by rw [xor_right]) fun _ => rfl
    split_ifs
    exacts [rfl, once_kemAt (by exact H) _ _ _ (fun u => by rw [comp_apply, comp_apply, read_trunc]) fun _ => rfl]
  case outside => exact once_kemAt H _ _ _ (fun u => by rw [comp_apply, comp_apply, read_trunc]) fun _ => rfl
  case tag => exact once_prfAt H _ _ _ _ _ (fun u => by rw [comp_apply, comp_apply, read_trunc]) fun _ => rfl
  case commitHash => exact once_gAt H _ _ _ _ (fun u => by rw [comp_apply, comp_apply, read_trunc]) fun _ => rfl
  case run n y =>
    refine Lit.map ?_
    dsimp only
    split
    · exact once_prf (by exact H) _ _ _ _ (fun u => by rw [comp_apply, comp_apply, read_trunc]) fun _ => rfl
    split_ifs
    exacts [once_own (by exact H) _ _ (fun u => by rw [comp_apply, comp_apply, read_trunc]) fun _ => rfl, rfl]
  case check =>
    simp only [HiddenStore.answer]; split_ifs
    exacts [rfl, once_prfAt H _ _ _ _ _ (fun u => by rw [comp_apply, comp_apply, read_trunc]) fun _ => rfl]
omit H
theorem trimmed_raw (m : Memo) (x n v j) (h : (trimmed s m).fixed.lookup x = some (.draws n v, j)) : m.raw x ≠ none := by
  obtain ⟨l, l', e, -⟩ := List.lookup_eq_some_iff.1 h
  have := List.of_mem_filter (show (x, Stated.draws n v, j) ∈ (trimmed s m).fixed by simp [e])
  simpa using this
theorem relay_light : ∀ x t, heavier x = false → Light (ownPart cellFront) ((Stored.guarded k α).host x t)
  | .inr x, ((s, m), o), e => by
    have : Light cellPart (Stored.once k x (s, m)) := by
      have := Lit.serve (g := fun y => (y.1.2.fixed.drop (trimmed s m).fixed.length).foldlM Stored.keep y.2 >>= fun m => pure (y.1.1, y.1.2, m))
        (fun a m e => by rw [e, List.drop_length]; trivial) _ (answer_lit (trimmed_raw m) k x e) m rfl
      cases x <;> first | exact this | cases e
    exact light_map (light_of (fun | .pub (.hash _), _ => rfl | .pub (.g ..), _ => trunc_front _ | .pub (.prf ..), _ => trunc_front _ | .own _, _ => trunc_front _) this).side
theorem _root_.MoulinMajority.Adaptive.OnBytes.Code.chunkLaw : ChunkLaw k := fun α B => Moulin.Counted.Same.trans (split_same (L := Stored.guarded k α) pieces_cells B ())
  (marked_same (relay_light k) (fun P c => ⟨_, worth_way P c, worth_light P c⟩) B ())
end MoulinMajority.Adaptive.OnBytes.Code.Chunk
