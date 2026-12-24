import MoulinMajority.Model.Bytes.UniformRelay
import MoulinMajority.Proof.Combined.KemRowCore
noncomputable section
namespace MoulinMajority.UniformRelay.Cap
open Classical Shared.Games Moulin.Proof Common MoulinMajority.ByteMove.YCount
open MoulinMajority.OnBytes.KemSolverCalls (ends_map)
variable {G : Setup} {β γ : Type} {F F' : List (Place × Stated × ℕ)}

def Known (F : List (Place × Stated × ℕ)) (x : DitherKey) : Prop := ∃ p j, (p, Stated.dither x.1 x.2.1 x.2.2, j) ∈ F
def Tidy (F : List (Place × Stated × ℕ)) (H : DrawnStreams) : Prop := (H.map (·.1)).Nodup ∧ ∀ x ∈ H.map (·.1), Known F x
theorem Tidy.mono {H : DrawnStreams} (h : Tidy F H) (l : F ⊆ F') : Tidy F' H := ⟨h.1, fun x m => let ⟨p, j, u⟩ := h.2 x m; ⟨p, j, l u⟩⟩
theorem Tidy.length {H : DrawnStreams} (h : Tidy F H) : H.length ≤ F.length := by
  let key : Place × Stated × ℕ → Option DitherKey := fun | (_, .dither y r d, _) => some (y, r, d) | _ => none
  have := (List.subperm_of_subset h.1 (l₂ := F.filterMap key) fun x m =>
    let ⟨_, _, u⟩ := h.2 x m; List.mem_filterMap.2 ⟨_, u, rfl⟩).length_le
  rw [List.length_map] at this
  exact this.trans (List.length_filterMap_le ..)
theorem streams_tidy {x : DitherKey} {H : DrawnStreams} (hx : Known F x) (h : Tidy F H) : ByteMove.YCount.Ends (fun r => Tidy F r.2) (streams x H) := by
  unfold streams
  cases e : H.lookup x
  · refine ends_map (ends_all (fun v => ?_) _)
    have new : x ∉ H.map (·.1) := fun m => by
      obtain ⟨p, u, rfl⟩ := List.mem_map.1 m
      simpa using List.lookup_eq_none_iff.1 e p u
    refine ⟨?_, fun y m => ?_⟩
    · rw [List.map_append, List.nodup_append]
      exact ⟨h.1, List.nodup_singleton _, fun a m b u e => new ((e.trans (List.mem_singleton.1 u) : a = x) ▸ m)⟩
    · rw [List.map_append, List.mem_append] at m
      exact m.elim (h.2 y) fun u => List.mem_singleton.1 u ▸ hx
  · exact h
theorem fill_tidy : ∀ (l : List DitherKey) (H : DrawnStreams), (∀ x ∈ l, Known F x) → Tidy F H → ByteMove.YCount.Ends (Tidy F) (fill l H)
  | [], _, _, h => h
  | x :: l, _, u, h => ends_bind ((streams_tidy (u x (.head _)) h).mono fun _ v => fill_tidy l _ (fun y m => u y (.tail _ m)) v)
theorem due_known (s : HiddenStore G) (x : DitherKey) (m : x ∈ due s) : Known s.fixed x := by
  obtain ⟨⟨p, t, j⟩, u, e⟩ := List.mem_filterMap.1 m
  cases t
  · cases e
  · dsimp only at e
    split_ifs at e
    cases e
    exact ⟨p, j, u⟩

def Good (F : List (Place × Stated × ℕ)) (P : β → Prop) : Sh β → Prop
  | .ret a => P a
  | .draw _ k => ∀ b, Good F P (k b)
  | .ask c k => (∀ y r d, c = .dither y r d → Known F (y, r, d)) ∧ ∀ v, Good F P (k v)
theorem good_bind {P : β → Prop} {P' : γ → Prop} {p : Sh β} {f : β → Sh γ} (h : Good F P p) (u : ∀ b, P b → Good F P' (f b)) :
    Good F P' (p >>= f) := by
  show Good F P' (p.bind f)
  induction p with
  | ret a => exact u a h
  | draw q g ih => exact fun b => ih b (h b)
  | ask c g ih => exact ⟨h.1, fun v => ih v (h.2 v)⟩
theorem good_map {P : β → Prop} {P' : γ → Prop} {p : Sh β} {f : β → γ} (h : Good F P p) (u : ∀ b, P b → P' (f b)) :
    Good F P' (f <$> p) := good_bind (f := fun b => pure (f b)) h u
theorem good_serve {P : β → Prop} {p : Sh β} (h : Good F P p) {H : DrawnStreams} (t : Tidy F H) :
    ByteMove.YCount.Ends (fun r => P r.1 ∧ Tidy F r.2) (p.serve cell H) := by
  induction p generalizing H with
  | ret a => exact ⟨h, t⟩
  | draw q g ih => exact fun b _ => ih b (h b) t
  | ask c g ih =>
    have u : ByteMove.YCount.Ends (fun r => Tidy F r.2) (cell c H) := by
      cases c
      exacts [fun _ => t, fun _ => t, streams_tidy (h.1 _ _ _ rfl) t]
    exact ends_bind (u.mono fun r v => ih r.1 (h.2 r.1) v)
abbrev Any : β → Prop := fun _ => True
theorem pub_good (f : Fun) : Good F Any (call (Cell.pub f)) := ⟨fun _ _ _ e => (nomatch e), fun _ => trivial⟩
theorem side_good (x : Place) : Good F Any (call (Cell.own x)) := ⟨fun _ _ _ e => (nomatch e), fun _ => trivial⟩
theorem draw_good (p : PMF β) : Good F Any (sample p) := fun _ => trivial
theorem each_good (m : ℕ) (f : Fin m → Sh β) (h : ∀ i, Good F Any (f i)) : Good F Any (each m f) := by
  induction m with
  | zero => trivial
  | succ m ih => exact good_bind (h 0) fun _ _ => good_bind (ih _ fun i => h i.succ) fun _ _ => trivial
variable (s : HiddenStore G)
theorem own_good (x : Place) : Good s.fixed Any (s.own x) := by
  dsimp only [HiddenStore.own]
  split
  · exact good_map (side_good x) fun _ _ => trivial
  · rename_i y r d j e
    obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 e
    exact ⟨fun _ _ _ u => by cases u; exact ⟨x, j, by simp [e]⟩, fun _ => trivial⟩
  · exact side_good x
theorem ask_good (f : Fun) : Good s.fixed Any (s.ask f) := by
  cases f with
  | g w y =>
    dsimp only [HiddenStore.ask]
    split
    exacts [own_good .., pub_good _]
  | _ => exact pub_good _
theorem prf_good (kind : Fin 3) (e : ℕ ⊕ Bytes) (w : String) (y : List Bytes) : Good F Any (HiddenStore.prfAt kind e w y) := by
  cases e; exacts [side_good _, pub_good _]
theorem gAt_good (e : ℕ ⊕ Bytes) (w : String) (y : List Bytes) : Good s.fixed Any (s.gAt e w y) := by
  cases e; exacts [own_good .., (ask_good s (.g (label w) _) :)]

def size (s : HiddenStore G) : ℕ := s.disclosed.length + 2 * s.fixed.length
def cost : Disclosure → ℕ | .draws .. => 1 | .dither .. => 8
def weight : SecretCall G → ℕ | .onlinePad .. | .draws .. => 2 | .dither .. => 16 | .disclose _ l => 1 + 2 * (l.map cost).sum | _ => 0
def Step (s : HiddenStore G) (n : ℕ) (t : HiddenStore G) : Prop := s.fixed ⊆ t.fixed ∧ size t ≤ size s + n
theorem step_same {n : ℕ} {t : HiddenStore G} (a : t.disclosed = s.disclosed := by rfl) (b : t.fixed = s.fixed := by rfl) : Step s n t :=
  ⟨b ▸ List.Subset.refl _, by unfold size; rw [a, b]; exact Nat.le_add_right ..⟩
theorem points_le (c : ℕ) (l : List Disclosure) : (l.flatMap (·.points c)).length ≤ (l.map cost).sum := by
  induction l with
  | nil => exact le_rfl
  | cons f l ih =>
    rw [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
    refine Nat.add_le_add ?_ ih
    cases f
    · rw [Disclosure.points, List.length_map]; exact Option.length_toList_le
    · simp [Disclosure.points, cost]
theorem draws_good (x : Place) (h : Bool) : Good s.fixed (fun r => Step s 2 r.2) (s.draws x h) := by
  dsimp only [HiddenStore.draws]
  split
  · exact step_same s
  · split_ifs
    · exact good_map (own_good ..) fun _ _ => step_same s
    · exact good_map (draw_good _) fun _ _ => ⟨List.subset_append_left .., by simp [size]; omega⟩
theorem answer_good (k : Kit G) (x : SecretCall G) : Good s.fixed (fun r => Step s (weight x) r.2) (s.answer k x) := by
  cases x with
  | ask f => exact good_map (ask_good s f) fun _ _ => step_same s
  | hash y => exact good_map (pub_good _) fun _ _ => step_same s
  | hedge y n => exact step_same s
  | source => exact step_same s
  | nonce => exact fun _ => step_same s
  | seed => exact step_same s
  | enc h =>
    cases h with
    | inl h =>
      dsimp only [HiddenStore.answer]
      split_ifs
      exacts [fun _ => step_same s, step_same s]
    | inr key => exact fun _ => step_same s
  | pair h ct n x y =>
    dsimp only [HiddenStore.answer]
    refine good_map (P := Step s 0) ?_ fun _ u => u
    split
    · exact good_bind (prf_good ..) fun _ _ => good_bind (prf_good ..) fun _ _ => step_same s
    · show Step s 0 _
      split_ifs <;> exact step_same s
  | outside h ct y => exact good_map (prf_good ..) fun _ _ => step_same s
  | run n y =>
    dsimp only [HiddenStore.answer]
    refine good_map (P := Step s 0) ?_ fun _ u => u
    split
    · exact good_map (prf_good ..) fun _ _ => step_same s
    · exact step_same s
  | tag n y => exact good_map (prf_good ..) fun _ _ => step_same s
  | check n y τ =>
    dsimp only [HiddenStore.answer]
    split_ifs
    · exact step_same s
    · exact good_map (prf_good ..) fun _ _ => step_same s
  | commitHash n key y => exact good_map (gAt_good ..) fun _ _ => step_same s
  | onlinePad n y h =>
    dsimp only [HiddenStore.answer]
    rcases s.pairs.getD n (.inr []) with c | b
    · exact draws_good ..
    · exact good_map (prf_good ..) fun _ _ => step_same s
  | draws n x =>
    dsimp only [HiddenStore.answer]
    rcases x.input with _ | y
    · exact step_same s
    · rcases s.names.getD n (.inr []) with c | b
      · exact draws_good ..
      · exact good_map (gAt_good ..) fun _ _ => step_same s
  | dither n y r =>
    dsimp only [HiddenStore.answer]
    split_ifs
    · exact good_map (draw_good _) fun _ _ => ⟨List.subset_append_left .., by simp [size, weight, Disclosure.points]; omega⟩
    · exact good_map (each_good 8 _ fun _ => gAt_good ..) fun _ _ => step_same s
  | wideMask => exact fun _ => step_same s
  | disclose n l =>
    dsimp only [HiddenStore.answer]
    split
    · exact step_same s
    · rename_i c _
      refine good_map (P := Any) ?_ fun _ _ => ⟨List.subset_append_left .., ?_⟩
      · rcases s.disclosed.lookup c with _ | b
        exacts [fun _ => trivial, trivial]
      · have := points_le c l
        simp only [size, weight, List.length_append, List.length_singleton]; omega
  | refused n x =>
    rcases x with x | ⟨y, h⟩
    · dsimp only [HiddenStore.answer]
      rcases x.input with _ | y
      · exact step_same s
      · rcases s.names.getD n (.inr []) with c | b
        · exact good_map (prf_good 2 (.inl c) y.1 y.2) fun _ _ => step_same s
        · exact good_map (gAt_good s (.inr b) y.1 y.2) fun _ _ => step_same s
    · exact good_map (prf_good ..) fun _ _ => step_same s
theorem twin_grows (k : Kit G) (x : SecretCall G) (t : HiddenStore G × DrawnStreams) (h : Tidy t.1.fixed t.2) :
    ByteMove.YCount.Ends (fun r => Tidy r.2.1.fixed r.2.2 ∧ size r.2.1 ≤ size t.1 + weight x) (answer k x t) := by
  have u : ByteMove.YCount.Ends (fun r => Tidy r.2.1.fixed r.2.2 ∧ size r.2.1 ≤ size t.1 + weight x) (do
      let (y, H) ← (t.1.answer k x).serve cell t.2; pure (y.1, y.2, ← fill (due y.2) H) : OnCells (x.Reply × HiddenStore G × DrawnStreams)) :=
    ends_bind ((good_serve (answer_good t.1 k x) h).mono fun r v =>
      ends_bind ((fill_tidy _ _ (due_known r.1.2) (v.2.mono v.1.1)).mono fun _ w => ⟨w, v.1.2⟩))
  cases x
  case ask f => exact ends_map (ends_all (fun _ => ⟨h, Nat.le_add_right ..⟩) _)
  all_goals exact u
end MoulinMajority.UniformRelay.Cap
