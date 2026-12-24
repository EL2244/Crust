import MoulinMajority.Sealed.Identify.Proof.SeekPin
import MoulinMajority.Sealed.Witness.Steps
import MoulinMajority.Sealed.Proof.NodesLog
/-! # The last step, where all cells are fixed but the streams under false sums -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Seek
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions (types pairOf)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {V α β : Type} {D : Form G V}

abbrev Pinned (G : Setup) := (z : Cell G ⊕ Ora) → Below G z
def covers : Cell G ⊕ Ora → Bool | .inl (.base (.cover ..)) => true | _ => false
abbrev coverAt (l : Label) (y : Mark) (v : Dig) (i : Party G) : Cell G ⊕ Ora := .inl (.base (.cover l y v i))
variable (g g' : Pinned G)
def sumAt (l : Label) (v : Dig) (i : Party G) : Mark := g (.inl (.mark l i i v))
def Aims : Cell G ⊕ Ora → Prop | .inl (.base (.cover l y v i)) => y = sumAt g l v i | _ => False
def target (l : Label) (v : Dig) (i : Party G) : Stream := g' (coverAt l (sumAt g l v i) v i)
def stiff (z : Cell G ⊕ Ora) : Low G (Below G z) := (pin (fun z => ¬ covers z) g z).via (pin (Aims g) g')
def rare : (z : Cell G ⊕ Ora) → Set (Below G z)
  | .inl (.base (.cover l _ v i)) => {s | first48 s = first48 (target g g' l v i)} | _ => ∅
theorem stiff_plain {z : Cell G ⊕ Ora} (h : ¬ covers z) : stiff g g' z = pure (g z) := by unfold stiff pin; rw [if_pos h]; rfl
theorem stiff_cover (l y v i) : stiff g g' (coverAt l y v i) = pin (Aims g) g' (coverAt l y v i) := by
  unfold stiff; rw [pin, if_neg (by simp [covers])]; exact bind_pure (m := Low G) _
/-- The code gives the value a and calls nothing. -/
def Is (p : Low G α) (a : α) : Prop := p.via (stiff g g') = pure a
variable {g g'}
theorem Is.pure (a : α) : Is g g' (pure a) a := rfl
theorem Is.bind {p : Low G α} {f : α → Low G β} {a b} (h : Is g g' p a) (h' : Is g g' (f a) b) : Is g g' (p >>= f) b := by
  unfold Is at *; rw [Hop.via_bind, h]; exact h'
theorem Is.map {p : Low G α} (f : α → β) {a} (h : Is g g' p a) : Is g g' (f <$> p) (f a) := h.bind (.pure _)
theorem Is.look {c : Cell G} (h : ¬ covers (.inl c)) : Is g g' (look c) (g (.inl c)) := by
  show (stiff g g' (.inl c)).bind _ = _; rw [stiff_plain g g' h]; rfl
theorem Is.mapM {γ : Type} {f : γ → Low G α} {v : γ → α} (l : List γ) (h : ∀ j, Is g g' (f j) (v j)) : Is g g' (l.mapM f) (l.map v) := by
  induction l with
  | nil => exact .pure _
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind (ih.bind (.pure _))
variable (g) (K : Keys G)
def markOf (l : Label) (a b : Party G) (v : Dig) : Mark :=
  if a ∈ G.corrupt ∨ b ∈ G.corrupt then g (.inl (.base (.keyed (K.1 (pairOf a b)) (.mark l a b v)))) else g (.inl (.mark l a b v))
def tagAt (S : Finset (Party G)) (l : Label) (j i : Party G) (v : Dig) : Mark :=
  if i ∉ G.corrupt ∧ pivot S i = some j then total (sumAt g l v i :: ((others S i).erase j).map (markOf g K l · i v)) else markOf g K l j i v
variable {g K}
theorem is_mark (s : Mid G) (l a b v) : Is g g' (s.mark l a b v) (markOf g s.keys l a b v) := by
  unfold Mid.mark markOf; split <;> exact .look (by simp [covers])
theorem is_tag (s : Mid G) (S l j i v) : Is g g' (tag s S l j i v) (tagAt g s.keys S l j i v) := by
  unfold tag tagAt; split
  · exact (Is.mapM _ fun _ => is_mark ..).bind ((Is.look (by simp [covers])).bind (.pure _))
  · exact is_mark ..
theorem total_erase {γ : Type} [DecidableEq γ] (f : γ → Mark) {j : γ} : ∀ {l : List γ}, j ∈ l → total (l.map f) = total (f j :: (l.erase j).map f)
  | a :: l, m => by
    by_cases c : a = j
    · subst c; simp
    · rw [List.erase_cons_tail (by simpa using c)]
      have := total_erase f ((List.mem_cons.1 m).resolve_left (Ne.symm c))
      funext n
      show f a n ^^^ total (l.map f) n = f j n ^^^ (f a n ^^^ total ((l.erase j).map f) n)
      rw [this]
      show f a n ^^^ (f j n ^^^ total ((l.erase j).map f) n) = _
      refine Fin.ext ?_
      simp only [Fin.xor_val_of_two_pow (w := 8), ← Nat.xor_assoc, Nat.xor_comm (f a n).val]
/-- The tags for i add up to the cell of the sum. -/
theorem total_tags {S : Finset (Party G)} {i} (hi : i ∉ G.corrupt) (h : ∃ j ∈ S.erase i, j ∉ G.corrupt) (l v) :
    total ((others S i).map (tagAt g K S l · i v)) = sumAt g l v i := by
  obtain ⟨j, mj, cj⟩ := h
  obtain ⟨p, e⟩ : ∃ p, pivot S i = some p := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨j, (mem_sort _).2 mj, by simpa using cj⟩)
  have mp := List.mem_of_find?_eq_some e
  have nd : (others S i).Nodup := sort_nodup ..
  rw [total_erase _ mp, show ((others S i).erase p).map (tagAt g K S l · i v) = ((others S i).erase p).map (markOf g K l · i v) from
    List.map_congr_left fun k m => if_neg fun u => ((List.Nodup.mem_erase_iff nd).1 m).1 (Option.some.inj (u.2.symm.trans e)), tagAt, if_pos ⟨hi, e⟩]
  exact funext fun n => Seal.xor_back ..
/-- What party i seals for no bytes. -/
def blank (g g' : Pinned G) (K : Keys G) (e : Entry G) : Closed :=
  ((others e.2.2.1 e.2.2.2.1).map (tagAt g K e.2.2.1 e.1 e.2.2.2.1 · e.2.1), [], List.ofFn (first48 (target g g' e.1 e.2.1 e.2.2.2.1)))
theorem under_blank (s : Stream) : under s (List.replicate 48 0 ++ []) = List.ofFn (first48 s) := by
  refine List.ext_getElem (by simp [under]) fun k h _ => Fin.ext ?_
  have : k < 48 := by simpa [under] using h
  simp only [under, List.getElem_mapIdx, List.append_nil, List.getElem_replicate, List.getElem_ofFn, first48, Moulin.Engine.nth,
    dif_pos (this.trans (show 48 < 2 ^ 25 by norm_num)), Fin.xor_val_of_two_pow (w := 8), Fin.val_zero, Nat.zero_xor]
theorem is_close (s : Mid G) (e : Entry G) (hi : e.2.2.2.1 ∉ G.corrupt) (h : ∃ j ∈ e.2.2.1.erase e.2.2.2.1, j ∉ G.corrupt) :
    Is g g' (pivoted (.want e.2.2.2.1 (.close e.1 e.2.1 e.2.2.1 false [])) s) (if ¬ s.Agrees e.1 e.2.1 e.2.2.1 then (([], [], []), s) else
      (blank g g' s.keys e, if s.Gave e.1 e.2.1 e.2.2.2.1 then s else { s with formed := ((e.1, e.2.1, e.2.2.2.1), e.2.2.1) :: s.formed })) := by
  rw [pivoted]; split
  · exact .pure _
  refine (Is.mapM _ fun _ => is_tag ..).bind ((Is.mapM _ fun _ => is_tag ..).bind (Is.bind (a := []) (.pure _) (Is.bind (a := target g g' e.1 e.2.1 e.2.2.2.1) ?_ ?_)))
  · rw [total_tags hi h]
    show (stiff g g' (coverAt ..)).bind _ = _
    rw [stiff_cover, pin, if_pos (by exact rfl)]; rfl
  · rw [under_blank]; exact .pure _

/-! ## Runs with the log -/
variable (g g')
def Ends (p : Served G α) (s : Mid G) (L : Hop.Seen (Below G)) (T : α → Mid G → Hop.Seen (Below G) → Prop) : Prop :=
  Leaves (fun r => T r.1.1 r.1.2 r.2) (((p.serve pivoted s).via (stiff g g')).serve (logger covers) L)
variable {g g'} {s : Mid G} {L : Hop.Seen (Below G)} {T : α → Mid G → Hop.Seen (Below G) → Prop} {T' : β → Mid G → Hop.Seen (Below G) → Prop}
theorem Ends.pure {a : α} (h : T a s L) : Ends g g' (pure a) s L T := h
theorem Ends.bind {p : Served G α} {f : α → Served G β} (h : Ends g g' p s L T) (h' : ∀ a s L, T a s L → Ends g g' (f a) s L T') : Ends g g' (p >>= f) s L T' := by
  unfold Ends; rw [Sessions.serve_bind', Hop.via_bind, Sessions.serve_bind']
  exact Rule.leaves_bind h fun r u => h' _ _ _ u
theorem Ends.ask {x : Svc G} {k : x.Ans → Served G α} {a s'} (e : Is g g' (pivoted x s) (a, s')) (h : Ends g g' (k a) s' L T) : Ends g g' (.ask x k) s L T := by
  unfold Ends
  show Leaves _ (Prog.serve _ (Prog.via _ (pivoted x s >>= fun r => (k r.1).serve pivoted r.2)) L)
  rw [Hop.via_bind, e]; exact h
theorem Ends.mapM {γ : Type} {f : γ → Served G α} (J : List γ → List α → Mid G → Hop.Seen (Below G) → Prop) (l : List γ)
    (h : ∀ a ∈ l, ∀ done out s L, J done out s L → Ends g g' (f a) s L fun y => J (done ++ [a]) (out ++ [y])) :
    ∀ done out s L, J done out s L → Ends g g' (l.mapM f) s L fun ys => J (done ++ l) (out ++ ys) := by
  induction l with
  | nil => exact fun _ _ _ _ u => .pure (by simpa using u)
  | cons a l ih =>
    intro done out s L u
    rw [List.mapM_cons]
    exact (h a (.head _) _ _ _ _ u).bind fun y s L u => (ih (fun b m => h b (.tail _ m)) _ _ _ _ u).bind fun ys s L u => .pure (by simpa using u)
/-- Each seal so far is true and its set stands, or it was refused and stays so. -/
def Sealed' (g g' : Pinned G) (K : Keys G) (s : Mid G) (z : Entry G × Closed) : Prop :=
  z.2 = blank g g' K z.1 ∧ s.Agrees z.1.1 z.1.2.1 z.1.2.2.1 ∧ (∃ k, ((z.1.1, z.1.2.1, k), z.1.2.2.1) ∈ s.formed) ∨ z.2 = ([], [], []) ∧ ¬ s.Agrees z.1.1 z.1.2.1 z.1.2.2.1
theorem ends_closes {E : List (Entry G)} {H} (fair : ∀ e ∈ E, Fair H E e) :
    Ends g g' (E.mapM fun e => (e, ·) <$> wish e.2.2.2.1 (.close e.1 e.2.1 e.2.2.1 false [])) s L fun Z s' _ =>
      s'.keys = s.keys ∧ Z.map (·.1) = E ∧ ∀ z ∈ Z, Sealed' g g' s.keys s' z := by
  refine Ends.mapM (fun done Z s' _ => s'.keys = s.keys ∧ Z.map (·.1) = done ∧ ∀ z ∈ Z, Sealed' g g' s.keys s' z) E (fun e m done Z s' L u => ?_) [] [] s L ⟨rfl, rfl, nofun⟩
  have c := is_close (g := g) (g' := g') s' e (mem_sdiff.1 (fair e m).1).2 (fair e m).2.2.2.1
  have app {P : Entry G × Closed → Prop} {y} (a : ∀ z ∈ Z, P z) (b : P y) : ∀ z ∈ Z ++ [y], P z := fun z m =>
    (List.mem_append.1 m).elim (a z) fun m => List.mem_singleton.1 m ▸ b
  split_ifs at c with a b
  · exact .ask c (.pure ⟨u.1, by simp [u.2.1], app u.2.2 (.inl ⟨u.1 ▸ rfl, a, let ⟨S, e'⟩ := Option.isSome_iff_exists.1 b; by
      obtain ⟨l₁, l₂, q, -⟩ := List.lookup_eq_some_iff.1 e'
      have m : ((e.1, e.2.1, e.2.2.2.1), S) ∈ s'.formed := by rw [q]; simp
      exact ⟨_, (show S = e.2.2.1 from (a _ m rfl).2) ▸ m⟩⟩)⟩)
  · refine .ask c (.pure ⟨u.1, by simp [u.2.1], app (fun z m => (u.2.2 z m).imp (fun ⟨p, q, k, w⟩ => ⟨p, fun y my ey => ?_, k, .tail _ w⟩)
      fun ⟨p, q⟩ => ⟨p, fun w => q fun y my => w y (.tail _ my)⟩) (.inl ⟨u.1 ▸ rfl, fun y my ey => ?_, _, .head _⟩)⟩)
    · rcases List.mem_cons.1 my with rfl | my
      exacts [let ⟨x, y⟩ := a _ w ey.symm; ⟨x.symm, y.symm⟩, q y my ey]
    · rcases List.mem_cons.1 my with rfl | my
      exacts [⟨rfl, rfl⟩, a y my ey]
  · exact .ask c (.pure ⟨u.1, by simp [u.2.1], app u.2.2 (.inr ⟨rfl, a⟩)⟩)
theorem zip_lookup {γ δ : Type} {_ : BEq γ} [LawfulBEq γ] (f : γ → δ) {i} {l : List γ} (h : i ∈ l) : (l.zip (l.map f)).lookup i = some (f i) := by
  induction l with
  | nil => cases h
  | cons j l ih =>
    by_cases c : i = j
    · subst c; simp
    · simp only [List.map_cons, List.zip_cons_cons, List.lookup_cons, beq_eq_false_iff_ne.2 c]; exact ih ((List.mem_cons.1 h).resolve_left c)
def Hit (g g' : Pinned G) (L : Hop.Seen (Below G)) : Prop := ∃ x ∈ L, x.2 ∈ rare g g' x.1
theorem ends_tag {E : List (Entry G)} {H Z e} (fair : Fair H E e) (all : Z.map (·.1) = E) (true' : ∀ z ∈ Z, Sealed' g g' s.keys s z) {j} (mj : j ∈ others e.2.2.1 e.2.2.2.1) :
    Ends g g' (tagOf Z e j) s L fun y s' L' => s' = s ∧ L' = L ∧ (s.Agrees e.1 e.2.1 e.2.2.1 → y = tagAt g s.keys e.2.2.1 e.1 j e.2.2.2.1 e.2.1) := by
  obtain ⟨l, v, S, i, y⟩ := e
  have mj' : j ∈ S.erase i := (mem_sort _).1 mj
  simp only [tagOf]; split
  · rename_i c
    refine .ask (.pure _) (.ask (a := g (.inl (.base (.keyed _ (.mark l j i v))))) (s' := s) (Is.map (fun y => (y, s)) (.look (by simp [covers]))) (.pure ⟨rfl, rfl, fun _ => ?_⟩))
    have shut : ¬ Shut (pairOf i j) := fun u => (le_total i j).elim (fun o => u.2 (show max i j ∈ _ by rwa [max_eq_right o])) fun o => u.1 (show min i j ∈ _ by rwa [min_eq_right o])
    rw [if_neg shut, tagAt, if_neg fun u => by simpa [c] using List.find?_some u.2, markOf, if_pos (.inl c), Seen.swap]
  · rename_i c
    refine .pure ⟨rfl, rfl, fun a => ?_⟩
    obtain ⟨y', m⟩ := fair.2.2.2.2 j (mem_sdiff.2 ⟨mem_of_mem_erase mj', c⟩)
    obtain ⟨z, mz, ez⟩ := List.mem_map.1 (all ▸ m)
    obtain ⟨z', e'⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (p := fun z : Entry G × Closed => decide (z.1.1 = l ∧ z.1.2.1 = v ∧ z.1.2.2.1 = S ∧ z.1.2.2.2.1 = j))).2 ⟨z, mz, by simp [ez]⟩)
    obtain ⟨rfl, rfl, rfl, rfl⟩ : z'.1.1 = l ∧ z'.1.2.1 = v ∧ z'.1.2.2.1 = S ∧ z'.1.2.2.2.1 = j := by simpa using List.find?_some e'
    rw [e', Option.bind_some, ((true' z' (List.mem_of_find?_eq_some e')).resolve_right fun u => u.2 a).1, blank]
    dsimp only
    rw [zip_lookup _ (show i ∈ others z'.1.2.2.1 z'.1.2.2.2.1 from (mem_sort _).2 (mem_erase.2 ⟨(mem_erase.1 mj').1.symm, (mem_sdiff.1 fair.1).1⟩))]
    rfl
theorem ends_opens {E : List (Entry G)} {H Z z} (fair : Fair H E z.1) (all : Z.map (·.1) = E) (true' : ∀ z ∈ Z, Sealed' g g' s.keys s z) (mz : z ∈ Z) :
    Ends g g' (opens Z z) s L fun b s' L' => s' = s ∧ L ⊆ L' ∧ (b → Hit g g' L') := by
  refine Ends.bind (Ends.mapM (fun done out s' L' => s' = s ∧ L' = L ∧ (s.Agrees z.1.1 z.1.2.1 z.1.2.2.1 →
    out = done.map (tagAt g s.keys z.1.2.2.1 z.1.1 · z.1.2.2.2.1 z.1.2.1))) _ (fun j m done out s' L' u => ?_) [] [] s L ⟨rfl, rfl, fun _ => rfl⟩) fun u s' L' w => ?_
  · obtain ⟨rfl, rfl, u⟩ := u
    exact leaves_imp (ends_tag fair all true' m) fun r w => ⟨w.1, w.2.1, fun a => by simp [u a, w.2.2 a]⟩
  obtain ⟨rfl, rfl, w⟩ := w
  have key (x : Stream) (q : z.1.2.2.2.2 ≠ total u ∧ List.ofFn (first48 x) = z.2.2.2) :
      z.1.2.2.2.2 ≠ sumAt g z.1.1 z.1.2.1 z.1.2.2.2.1 ∧ first48 x = first48 (target g g' z.1.1 z.1.2.1 z.1.2.2.2.1) := by
    obtain ⟨a, b, -⟩ := (true' z mz).resolve_right fun c => by have := congrArg List.length q.2; rw [c.1] at this; simp at this
    rw [show u = _ from w b, List.nil_append, total_tags (mem_sdiff.1 fair.1).2 fair.2.2.2.1, a] at q
    exact ⟨q.1, List.ofFn_injective q.2⟩
  unfold Ends
  show Leaves _ (Prog.serve _ (Prog.via _ (((·, s') <$> s'.ask false (.cover ..) : Low G _) >>= _)) _)
  rw [ask_plain]
  show Leaves _ (Prog.serve _ ((stiff g g' (coverAt ..)).bind _) _)
  rw [stiff_cover, pin]; split
  · rename_i c
    exact ⟨rfl, List.Subset.refl _, fun b => ((key _ (of_decide_eq_true b)).1 c).elim⟩
  · exact fun x => ⟨rfl, List.subset_cons_self .., fun b => ⟨_, .head _, (key x (of_decide_eq_true b)).2⟩⟩
theorem ends_tested (R H) : Ends g g' (tested R H) s L fun b _ L' => b → Hit g g' L' := by
  unfold tested; dsimp only; split
  · exact .pure nofun
  rename_i e E he
  split
  swap; · exact .pure nofun
  rename_i fair
  refine Ends.bind (T := fun _ _ _ => True) (Rule.leaves_true _) fun y s L _ => ?_
  split
  swap; · exact .pure nofun
  refine (ends_closes fair).bind fun Z s' L' u => Ends.bind (Ends.mapM (fun _ out s'' L'' => s'' = s' ∧ (out.any id → Hit g g' L'')) Z
    (fun z m done out s'' L'' w => ?_) [] [] s' L' ⟨rfl, nofun⟩) fun out _ _ w => .pure w.2
  obtain ⟨rfl, w⟩ := w
  refine leaves_imp (ends_opens (fair _ (u.2.1 ▸ List.mem_map_of_mem m)) u.2.1 (u.1 ▸ u.2.2) m) fun r q => ⟨q.1, fun a => ?_⟩
  rw [List.any_append, Bool.or_eq_true] at a
  exact a.elim (fun a => let ⟨x, m, e⟩ := w a; ⟨x, q.2.1 m, e⟩) fun a => q.2.2 (by simpa using a)
end MoulinMajority.Sealed.Identify.Seek
