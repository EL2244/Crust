import GyreHelped.Links.Proof.Hide.Near
/-! # Unmade MACs may be skipped -/
noncomputable section
namespace GyreHelped.Links.Hide
open Classical Finset Function Common Common.Channels Net
open scoped BigOperators ENNReal
variable [Slots] {N : Net} {κ : Capsule Key} {α β : Type} (z : Kem.Seeds κ (N.Pair Slots.n) (N.Link Slots.n))

/-- A cell of a MAC of an honest pair was made. -/
def Made (l : List (Hidden N κ)) : Cell N κ → Prop
  | .inr w@(.link ..) | .inr w@(.tag ..) => w ∈ l
  | _ => True
theorem Made.mono {l l' : List (Hidden N κ)} (h : l ⊆ l') {w} (m : Made l w) : Made l' w := by
  rcases w with w | w
  · trivial
  · cases w <;> first | trivial | exact h m
theorem reads_enclose (x e) (P) : Reads P (enclose z x e) := by cases x; exacts [Reads.sample _, trivial]
theorem reads_keyWith (f r σ a p x m c) (l) : Reads (fun _ w => Made l w) (keyWith z f r σ a p x m c) := by
  unfold keyWith; dsimp only
  split_ifs
  · exact (Reads.rd (P := fun _ w => Made l w) fun _ _ h => by cases h).map fun _ _ => id
  · exact Reads.rd fun _ _ h => by cases h; trivial
  · exact Reads.rd fun _ _ h => by cases h; trivial
theorem reads_peers {a : N.P} {f : N.P → SCode N κ α} {P : N.P → α → Cell N κ → Prop} (h : ∀ p, Reads (P p) (f p)) :
    Reads (fun v w => ∃ p, ∃ y ∈ v p, P p y w) (peers a f) :=
  Reads.eachOf (P := fun p (o : Option α) w => ∃ y ∈ o, P p y w) fun p => by
    split; exacts [(h p).map fun y w m => ⟨y, rfl, m⟩, trivial]
theorem reads_tested {l : List (Hidden N κ)} {made : Prop} {a : Read N κ} (h) (m : made → ∀ w ∈ cellOf (.inl a), Made l w) :
    Reads (fun _ w => Made l w) (tested true made a h) := by
  unfold tested; split
  · next c => exact (Reads.rd (P := fun _ w => Made l w) fun _ => m (c.resolve_right (by simp))).map fun _ _ => id
  · exact (Reads.skip (P := fun _ w => Made l w)).map fun _ _ => id
theorem reads_pub (x : Raw N κ) (f) {P : x.Out → Cell N κ → Prop} (h : ∀ r, P r (.inl x)) : Reads P (rd (.pub x f)) :=
  Reads.rd fun r _ e => by cases e; exact h r
theorem reads_sym (x : Ask N κ) (b : Book N κ) (l) : Reads (fun y w => Made y.2.1.made w) (sym z true x (b, l)) := by
  cases x with
  | first r a keys =>
    simp only [sym]; split
    · split
      · exact (reads_peers (P := fun _ _ _ => False) fun p => reads_enclose ..).bind (fun _ => trivial) fun _ _ ⟨_, _, _, h⟩ => h.elim
      · trivial
    · trivial
  | second r a fresh cts =>
    simp only [sym]; split
    · next sent σ _ _ =>
      refine (reads_peers (P := fun p (y : Key × (κ.CT × Key) × Key) w => Made (if p ∈ N.honest then
        [.link r a p ((sent p).map fun x : κ.CT × Key => (x.1, cts p)) (z.keys (some σ, a)).1 (fresh p) y.2.1.1] else []) w) fun p => ?_).bind
        (fun _ => trivial) fun v w ⟨p, y, hy, m⟩ => m.mono fun c hc => ?_
      · refine (reads_keyWith z _ _ _ _ _ _ _ _ []).bind (fun k => (reads_enclose z _ _ fun _ _ => False).bind (fun c => ?_)
          fun _ _ => False.elim) fun k w m => leaves_all (fun _ => m.mono (List.nil_subset _)) _
        split
        · next h => exact (Reads.rd (P := fun _ w => Made [.link r a p ((sent p).map fun x : κ.CT × Key => (x.1, cts p)) (z.keys (some σ, a)).1 (fresh p) c.1] w)
            fun _ _ e => by cases e; exact List.mem_singleton_self _).bind (fun _ => trivial) fun _ _ m => m
        · exact (reads_pub _ _ (P := fun _ w => Made [] w) fun _ => trivial).bind (fun _ => trivial) fun _ _ m => m.mono (List.nil_subset _)
      · split at hc
        · next h =>
          rw [List.mem_singleton.1 hc]
          exact List.mem_append_left _ (List.mem_filterMap.2 ⟨p, by simpa using h, by rw [hy]; rfl⟩)
        · cases hc
    · trivial
  | third r a cts tags =>
    simp only [sym]; split
    · refine (reads_peers (P := fun _ _ w => Made b.made w) fun p => ?_).bind (fun _ => ?_) fun _ _ ⟨_, _, _, m⟩ => ?_
      · split
        · exact (reads_tested _ fun m _ e => by cases e; exact m).map fun _ _ => id
        · exact (reads_pub _ _ (P := fun _ w => Made b.made w) fun _ => trivial).map fun _ _ => id
      · split
        · exact (reads_peers fun p => reads_keyWith z _ _ _ _ _ _ _ _ b.made).bind (fun _ => trivial) fun _ _ ⟨_, _, _, m⟩ => m
        · trivial
      · split; exacts [lv_seq _ fun _ => m, m]
    · trivial
  | raw x => exact (reads_pub _ _ (P := fun _ w => Made b.made w) fun _ => trivial).map fun _ _ => id
  | use r me p out y =>
    simp only [sym]
    cases b.ends.key r me p (.inl y) with
    | none => trivial
    | some k =>
      simp only [Option.elim]; split
      · split <;> exact (Reads.rd (P := fun _ w => Made b.made w) fun _ _ e => by cases e; trivial).map fun _ _ => id
      · refine Reads.map (P := fun _ w => Made b.made w) ?_ fun _ _ => id
        split <;> exact reads_pub _ _ fun _ => trivial
  | tag r me p t =>
    simp only [sym]
    cases b.ends.key r me p (.inr t) with
    | none => trivial
    | some k =>
      simp only [Option.elim]; split
      · exact (Reads.rd (P := fun _ w => Made (.tag r me p t :: b.made) w) fun _ _ e => by cases e; exact List.mem_cons_self).map fun _ _ => id
      · exact (reads_pub _ _ (P := fun _ w => Made b.made w) fun _ => trivial).map fun _ _ => id
  | test r me S t τ =>
    simp only [sym]; split_ifs
    · refine (Reads.eachOf (P := fun _ _ w => Made b.made w) fun p => ?_).bind (fun _ => trivial) fun _ _ ⟨_, m⟩ => m
      split
      · cases b.ends.key r me p (.inr (t p)) with
        | none => trivial
        | some k =>
          simp only [Option.elim]; split
          · exact reads_tested _ fun m _ e => by cases e; exact m
          · exact reads_pub _ _ fun _ => trivial
      · trivial
    · trivial
  | nonce r me x =>
    simp only [sym]; split_ifs
    · exact (Reads.sample (P := fun _ _ => False) _).bind (fun _ => (Reads.rd (P := fun _ w => Made b.made w)
        fun _ _ e => by cases e; trivial).map fun _ _ => id) fun _ _ => False.elim
    · trivial

/-- The end of `a` in the run that started as `σ` has taken step 3. -/
def Done (b : Ends N κ) (l : List N.R) (x : Fin Slots.n × N.P) : Prop :=
  ∃ r, N.slot Slots.n l r = some x.1 ∧ match b r x.2 with | .linked .. | .failed => True | _ => False
/-- The ends whose step 3 may still test a MAC of an honest peer. -/
def Open (b : Book N κ) : Finset (Fin Slots.n × N.P) := univ.filter fun x => x.2 ∈ N.honest ∧ (∃ p ∈ N.honest, p ≠ x.2) ∧
  ¬ Done b.ends b.started x
theorem done_put {b : Ends N κ} {l l' r a} (e : End N κ) (h : match b r a with | .linked .. | .failed => False | _ => True)
    (hl : ∀ r σ, N.slot Slots.n l r = some σ → N.slot Slots.n l' r = some σ) {x} (d : Done b l x) : Done (b.put r a e) l' x := by
  obtain ⟨r', h1, h2⟩ := d
  refine ⟨r', hl _ _ h1, ?_⟩
  have : b.put r a e r' x.2 = b r' x.2 := by
    unfold Ends.put
    by_cases e1 : r' = r
    · subst e1
      rw [update_self, update_of_ne fun e2 => ?_]
      rw [e2] at h2; revert h h2; cases b r' a <;> simp
    · rw [update_of_ne e1]
  rwa [this]
theorem open_sub {b b' : Book N κ} {r a e} (he : b'.ends = b.ends.put r a e)
    (h : match b.ends r a with | .linked .. | .failed => False | _ => True)
    (hl : ∀ r σ, N.slot Slots.n b.started r = some σ → N.slot Slots.n b'.started r = some σ) : Open b' ⊆ Open b := fun x hx => by
  simp only [Open, mem_filter] at hx ⊢
  exact ⟨hx.1, hx.2.1, hx.2.2.1, fun d => hx.2.2.2 (he ▸ done_put e h hl d)⟩
/-- One guess for a step 3 that may test a MAC of an honest peer. -/
def drop (b : Book N κ) : Ask N κ → ℕ
  | .third r a .. => match b.ends r a, N.slot Slots.n b.started r with
    | .second .., some σ => if (σ, a) ∈ Open b then 1 else 0
    | _, _ => 0
  | _ => 0
theorem open_done {b b' : Book N κ} {r a e σ} (he : b'.ends = b.ends.put r a e) (hs : b'.started = b.started)
    (h₀ : match b.ends r a with | .linked .. | .failed => False | _ => True) (hσ : N.slot Slots.n b.started r = some σ)
    (h : match e with | .linked .. | .failed => True | _ => False) :
    #(Open b') + (if (σ, a) ∈ Open b then 1 else 0) ≤ #(Open b) := by
  have : Open b' ⊆ (Open b).erase (σ, a) := fun x hx => mem_erase.2 ⟨fun c => by
    subst c
    refine (mem_filter.1 hx).2.2.2 ⟨r, hs ▸ hσ, ?_⟩
    simp only [he, Ends.put, update_self]
    cases e <;> first | trivial | exact h.elim, open_sub he h₀ (fun _ _ c => hs ▸ c) hx⟩
  have := card_le_card this
  split
  · next m => rw [card_erase_of_mem m] at this; have := card_pos.2 ⟨_, m⟩; omega
  · exact this.trans card_erase_le
theorem sym_grows (x : Ask N κ) (b : Book N κ) (l) :
    Leaves (fun y => b.made ⊆ y.2.1.made ∧ #(Open y.2.1) + drop b x ≤ #(Open b)) (sym z true x (b, l)) := by
  have s : b.made ⊆ b.made := List.Subset.refl _
  cases x with
  | first r a keys =>
    simp only [sym]; split
    · next e _ =>
      split
      · exact lv_seq _ fun _ => ⟨s, card_le_card (open_sub rfl (by simp [e]) fun _ _ => slot_enter r)⟩
      · exact ⟨s, le_rfl⟩
    · exact ⟨s, le_rfl⟩
  | second r a fresh cts =>
    simp only [sym]; split
    · next e _ => exact lv_seq _ fun _ => ⟨List.subset_append_right .., card_le_card (open_sub rfl (by simp [e]) fun _ _ => id)⟩
    · exact ⟨s, le_rfl⟩
  | third r a cts tags =>
    simp only [sym, drop]
    cases e : b.ends r a <;> cases e' : N.slot Slots.n b.started r
    case second.some =>
      refine lv_seq _ fun ok => ?_
      by_cases c : ∀ p, ∀ y ∈ ok p, y
      · rw [if_pos c]; exact lv_seq _ fun _ => ⟨s, open_done rfl rfl (by simp [e]) e' trivial⟩
      · rw [if_neg c]; exact ⟨s, open_done rfl rfl (by simp [e]) e' trivial⟩
    all_goals exact ⟨s, le_rfl⟩
  | raw x => exact lv_map _ fun _ => ⟨s, le_rfl⟩
  | use r me p out y =>
    simp only [sym]
    cases b.ends.key r me p (.inl y) with
    | none => exact ⟨s, le_rfl⟩
    | some k =>
      simp only [Option.elim]; split
      · split <;> exact lv_map _ fun _ => ⟨s, le_rfl⟩
      · exact lv_map _ fun _ => ⟨s, le_rfl⟩
  | tag r me p t =>
    simp only [sym]
    cases b.ends.key r me p (.inr t) with
    | none => exact ⟨s, le_rfl⟩
    | some k =>
      simp only [Option.elim]; split
      · exact lv_map _ fun _ => ⟨List.subset_cons_self .., le_rfl⟩
      · exact lv_map _ fun _ => ⟨s, le_rfl⟩
  | test r me S t τ =>
    simp only [sym]; split_ifs
    · exact lv_seq _ fun _ => ⟨s, le_rfl⟩
    · exact ⟨s, le_rfl⟩
  | nonce r me x =>
    simp only [sym]; split_ifs
    · exact lv_seq _ fun _ => lv_map _ fun _ => ⟨s, le_rfl⟩
    · exact ⟨s, le_rfl⟩
end GyreHelped.Links.Hide
