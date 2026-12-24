import LedgerRules.Leak
/-! Anchors rounded over empty blocks: the item ancBlock adds nothing to L0. -/
namespace LedgerRules.AllowedLeakage
abbrev onCoreOrd : On := fun i => onCore i || i = .ord
abbrev onAnchor : On := fun j => onCore j || j = .ord || j = .ancBlock
/-- the anchor of each stamp that is sent or mined, and of each job, is the first block with its class anchor (Node.cls) -/
def roundE (t : Tab) : Ev → Bool
  | .send v _ => (t.node (t.pack v).1.anchor).cls == (t.pack v).1.anchor
  | .block _ _ _ vs .. => vs.all fun v => (t.node (t.pack v).1.anchor).cls == (t.pack v).1.anchor
  | .job _ _ _ a _ => (t.node a).cls == a | _ => true
def rounds (d : Decl) : List Ev → Bool | [] => true | e :: l => roundE (l.reverse.foldl (lowerEv onCoreOrd) { d }) e && rounds d l
def rounded (d : Decl) (x : List Ev) : Bool := rounds d x.reverse
theorem step_eq {t e} (h : roundE t e = true) : lowerEv onAnchor t e = lowerEv onCoreOrd t e := by
  have a : ∀ k : Stamp, ((t.node k.anchor).cls == k.anchor) = true → t.anc onAnchor k = t.anc onCoreOrd k := fun k h => by
    show ite _ _ k = ite _ _ { k with anchor := _ }; rw [beq_iff_eq.1 h]
  cases e with
  | send => simp only [lowerEv, a _ h]; rfl
  | job => simp only [lowerEv, a ⟨_, [], 0, []⟩ h]; rfl
  | block _ _ _ vs =>
    have : (vs.map fun v => (t.pack v).1).map (t.anc onAnchor) = (vs.map fun v => (t.pack v).1).map (t.anc onCoreOrd) :=
      List.map_congr_left (List.forall_mem_map.2 fun v m => a _ (List.all_eq_true.1 h v m))
    simp only [lowerEv, this]; rfl
  | reveal x => cases x <;> rfl
  | _ => rfl
theorem run_eq {d} : ∀ {l}, rounds d l = true → l.reverse.foldl (lowerEv onAnchor) { d } = l.reverse.foldl (lowerEv onCoreOrd) { d }
  | [], _ => rfl
  | _ :: _, h => by
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 h
    rw [List.reverse_cons, List.foldl_append, List.foldl_append, run_eq b]; exact step_eq a
def nk : LEv → Prop | .plan k .. => k ≠ .ancBlock | .both x y => nk x ∧ nk y | _ => True
theorem nfc_eq : nfc onAnchor = nfc onCoreOrd := funext fun n => by unfold nfc; split <;> rfl
theorem pair_eq : pair onAnchor = pair onCoreOrd := by unfold pair; rw [nfc_eq]
theorem form_eq : form onAnchor = form onCoreOrd := by unfold form; rw [pair_eq]; rfl
theorem stamp_eq : stamp onAnchor = stamp onCoreOrd := by unfold stamp; rw [form_eq]; rfl
theorem nm_eq : Src.nm onAnchor = Src.nm onCoreOrd := by unfold Src.nm; rw [nfc_eq]
theorem ev_eq {C} : ∀ {x}, nk x → ev onAnchor C x = ev onCoreOrd C x := by
  intro x; induction x with
  | both _ _ i j => exact fun h => by rw [ev, ev, i h.1, j h.2]
  | plan k => intro h; cases k <;> first | rfl | exact absurd rfl h
  | _ => intro; simp only [ev, stamp_eq, form_eq, nm_eq] <;> rfl
theorem ok_eq {vis notes fees pak op} : ∀ x, known.ok onAnchor vis notes fees pak op x = known.ok onCoreOrd vis notes fees pak op x := by
  intro x; induction x with
  | rdW _ _ _ i => rw [known.ok, known.ok, i]
  | nf => rw [known.ok, known.ok, nfc_eq]; rfl
  | _ => rfl
theorem known_eq : known onAnchor = known onCoreOrd := by unfold known; simp only [ok_eq]
theorem fold_congr {α β} {f g : β → α → β} : ∀ {l : List α} {b}, (∀ x ∈ l, ∀ b, f b x = g b x) → l.foldl f b = l.foldl g b
  | [], _, _ => rfl | a :: _, _, h => by rw [List.foldl_cons, List.foldl_cons, h a (.head _), fold_congr fun x m => h x (.tail _ m)]
theorem leakN_eq {C X} (h : ∀ x ∈ X, nk x) : leakN onAnchor C X = leakN onCoreOrd C X := by
  unfold leakN; rw [known_eq]; dsimp only
  rw [fold_congr (l := X) fun x m b => by rw [ev_eq (h x m)]]; rfl
theorem nk_step {t} (h : ∀ x ∈ t.out, nk x) (e) : ∀ x ∈ (lowerEv onCoreOrd t e).out, nk x := by
  have a : ∀ {u : Tab} {x}, u.out = t.out → nk x → ∀ y ∈ (u.emit x).out, nk y := fun p q => List.forall_mem_cons.2 ⟨q, p ▸ h⟩
  have b : ∀ {u : Tab} {x n}, u.out = t.out → nk x → ∀ y ∈ (u.emit? onCoreOrd x n).out, nk y := fun p q => a p (by split; exact q; trivial)
  have f : ∀ (l : List LEv) z, (∀ y ∈ l, nk y) → nk z → nk (l.foldl .both z) := fun l => by
    induction l with | nil => exact fun _ _ => id | cons y _ i => exact fun _ p q => i _ (fun y m => p y (.tail _ m)) ⟨q, p y (.head _)⟩
  cases e with
  | reveal x => cases x with
    | seed => exact a rfl (f _ _ (List.forall_mem_map.2 fun _ _ => nofun) ⟨trivial, trivial⟩)
    | plan => exact b rfl (f _ _ (List.forall_mem_map.2 fun _ _ => nofun) nofun)
    | note => exact b rfl trivial
    | _ => exact a rfl trivial
  | block _ _ _ _ _ hon ok => cases hon <;> cases ok <;> first | exact a rfl ⟨trivial, ⟨trivial, trivial⟩, trivial⟩ | exact b rfl ⟨trivial, ⟨trivial, trivial⟩, trivial⟩
  | absorb _ _ _ hon => cases hon <;> exact a rfl trivial
  | credit => exact a ((apply_ite Tab.out ..).trans (ite_self _)) (by repeat' first | trivial | split)
  | join => exact a rfl (by split <;> trivial)
  | ask => exact b rfl (by split; exact ⟨trivial, trivial⟩; trivial)
  | press | part => exact b rfl nofun
  | send => exact b rfl ⟨trivial, trivial⟩
  | offer | deliver => exact a rfl ⟨trivial, trivial⟩
  | job => exact b rfl trivial
  | _ => exact a rfl trivial
/-- on rounded runs the leak with the anchor's block is L0 -/
theorem round_eq {d C x} (h : rounded d x = true) : leakBaseAnd .ancBlock d C x = leakBaseD d C x := by
  have r := run_eq h; rw [List.reverse_reverse] at r
  have n : ∀ (l : List Ev) (t : Tab), (∀ x ∈ t.out, nk x) → ∀ x ∈ (l.foldl (lowerEv onCoreOrd) t).out, nk x := fun l => by
    induction l with | nil => exact fun _ => id | cons e _ i => exact fun t p => i _ (nk_step p e)
  show number (leakN onAnchor _ (lower onAnchor x d)) = number (leakN onCoreOrd _ (lower onCoreOrd x d))
  rw [lower, r, leakN_eq]; rfl
  exact List.forall_mem_map.2 fun y m => ⟨n x { d } (fun _ q => nomatch q) _ (List.mem_reverse.1 (List.of_mem_zip m).1), trivial⟩
end LedgerRules.AllowedLeakage
