import MoulinHelped.Counted.Proof.Programs.LawMaskLow
noncomputable section
namespace MoulinHelped.Counted.Programs.Mask
open Classical Shared.Games Moulin.Proof MoulinHelped Common
variable {G : Setup} {α β γ : Type} {k : Kit G} {T : Tasks G}

def Inv (T : Tasks G) (s : Wires G) : Prop := ∀ l ∈ s.links, Fine T l
structure Stays (T : Tasks G) (m : W G β) (P : β → Prop) : Prop where
  out : ∀ s, Inv T s → Blind (vaults G) (m s) T fun r T' => T' = T ∧ Inv T r.2 ∧ ∀ b, r.1 = some b → P b
structure Holds (T : Tasks G) (m : W G β) : Prop where
  out : ∀ s, Inv T s → Blind (vaults G) (m s) T fun r T' => Inv T' r.2
abbrev Calm (T : Tasks G) (m : W G β) : Prop := Stays T m fun _ => True
variable {m : W G β} {f : β → W G γ} {P : β → Prop} {P' : γ → Prop}
theorem Stays.bind (h : Stays T m P) (u : ∀ b, P b → Stays T (f b) P') : Stays T (m >>= f) P' := ⟨fun s i =>
  Blind.bind (h.out s i) fun
    | (some b, s'), _, ⟨e, j, p⟩ => e ▸ (u b (p b rfl)).out s' j
    | (none, _), _, ⟨e, j, _⟩ => ⟨e, j, nofun⟩⟩
theorem Stays.then (h : Stays T m P) (u : ∀ b, P b → Holds T (f b)) : Holds T (m >>= f) := ⟨fun s i =>
  Blind.bind (h.out s i) fun
    | (some b, s'), _, ⟨e, j, p⟩ => e ▸ (u b (p b rfl)).out s' j
    | (none, _), _, ⟨e, j, _⟩ => e ▸ j⟩
theorem Stays.holds (h : Stays T m P) : Holds T m := ⟨fun s i => (h.out s i).mono fun _ _ ⟨e, j, _⟩ => e ▸ j⟩
theorem calm_bind (h : Calm T m) (u : ∀ b, Stays T (f b) P') : Stays T (m >>= f) P' := Stays.bind h fun b _ => u b
theorem calm_then (h : Calm T m) (u : ∀ b, Holds T (f b)) : Holds T (m >>= f) := Stays.then h fun b _ => u b
theorem stays_pure {b : β} (h : P b) : Stays T (pure b : W G β) P := ⟨fun _ i => ⟨rfl, i, fun _ e => Option.some.inj e ▸ h⟩⟩
theorem calm_pure (b : β) : Calm T (pure b : W G β) := stays_pure trivial
theorem stays_fail : Stays T (failure : W G β) P := ⟨fun _ i => ⟨rfl, i, nofun⟩⟩
theorem calm_map (g : β → γ) (h : Calm T m) : Calm T (g <$> m) := calm_bind (f := fun b => pure (g b)) h fun _ => calm_pure _
theorem stays_get : Stays T (get : W G (Wires G)) (Inv T) := ⟨fun _ i => ⟨rfl, i, fun _ e => Option.some.inj e ▸ i⟩⟩
theorem calm_modify {g : Wires G → Wires G} (h : ∀ s, Inv T s → Inv T (g s)) : Calm T (modify g : W G Unit) :=
  ⟨fun s i => ⟨rfl, h s i, fun _ _ => trivial⟩⟩
theorem calm_set {s : Wires G} (h : Inv T s) : Calm T (set s : W G Unit) := ⟨fun _ _ => ⟨rfl, h, fun _ _ => trivial⟩⟩
theorem calm_need (p : Prop) : Calm T (need' p : W G Unit) := by
  unfold need'; split
  exacts [calm_pure _, stays_fail]
theorem calm_down {x : Vault G} (g : (vaults G).good T x) (h : ∀ y T', stepV x T y T' → T' = T) : Calm T (down x) :=
  ⟨fun _ i => ⟨g, fun _ => rfl, fun y T' e => ⟨h y T' e, i, fun _ _ => trivial⟩⟩⟩
theorem calm_sec (x : SecretCall G) (h) : Calm T (down (.sec x h)) := calm_down nofun fun _ _ => id
theorem calm_ora (z) : Calm T (down (G := G) (.ora z)) := calm_down nofun fun _ _ => id
theorem calm_look : Calm T (down (G := G) .look) := calm_down nofun fun _ _ => id
theorem calm_audit (l : Link G) (b) : Calm T (down (.audit l b)) := calm_down nofun fun _ _ => id
theorem calm_step (l : Link G) (r p) : Calm T (down (.step l r p)) := calm_down nofun fun _ _ => id
theorem calm_wave (c ts y) : Calm T (down (G := G) (.sign c ts y)) := calm_down nofun fun _ _ => id
theorem calm_brief (l : Link G) (c ts y) : Calm T (down (.fastSign l c ts y)) := calm_down nofun fun _ _ => id
theorem calm_stop {l : Link G} (h : Fine T l) : Calm T (down (.abort l)) :=
  calm_down (fun _ e => by cases e; exact h) fun _ _ => id
theorem calm_hash (s parts) : Calm T (Hash (G := G) s parts) := calm_sec ..
theorem calm_facts (l : Link G) (x s y) : Calm T (l.facts x s y) := by
  unfold Link.facts; split_ifs
  exacts [calm_map _ (calm_down nofun fun _ _ => id), calm_pure _, calm_pure _]
theorem calm_mapM {ι : Type} {g : ι → W G β} (h : ∀ i, Calm T (g i)) : ∀ L : List ι, Calm T (L.mapM g)
  | [] => calm_pure _
  | i :: L => by rw [List.mapM_cons]; exact calm_bind (h i) fun _ => calm_bind (calm_mapM h L) fun _ => calm_pure _
theorem calm_filterAuxM {ι : Type} {g : ι → W G Bool} (h : ∀ i, Calm T (g i)) : ∀ L L' : List ι, Calm T (List.filterAuxM g L L')
  | [], _ => calm_pure _
  | i :: L, _ => calm_bind (h i) fun _ => calm_filterAuxM h L _
theorem calm_filterM {ι : Type} {g : ι → W G Bool} (h : ∀ i, Calm T (g i)) (L : List ι) : Calm T (L.filterM g) :=
  calm_bind (calm_filterAuxM h L []) fun _ => calm_pure _
theorem inv_set {s : Wires G} (i : Inv T s) {l : Link G} (h : Fine T l) (c : ℕ) : ∀ l' ∈ s.links.set c l, Fine T l' :=
  fun l' e => (List.mem_or_eq_of_mem_set e).elim (i l') (· ▸ h)
theorem inv_add {s : Wires G} (i : Inv T s) {l : Link G} (h : Fine T l) : ∀ l' ∈ s.links ++ [l], Fine T l' :=
  fun l' e => (List.mem_append.1 e).elim (i l') fun e => List.mem_singleton.1 e ▸ h

theorem calm_entry (l : Link G) (b f) : Calm T (l.entry b f) := by
  cases f <;> try exact calm_pure _
  simp only [Link.entry]
  split
  exacts [calm_map _ (calm_mapM (fun _ => by exact calm_sec ..) _), calm_map _ (calm_mapM (fun _ => by exact calm_sec ..) _), calm_audit ..]
theorem calm_message (l : Link G) (b) : Calm T (l.message b) := by
  refine calm_map _ (calm_mapM (fun f => calm_bind (calm_entry ..) fun x => ?_) _)
  dsimp only
  split
  exacts [calm_map _ (calm_mapM (fun _ => by exact calm_sec ..) _), calm_map _ (calm_mapM (fun _ => by exact calm_sec ..) _), calm_pure _]
theorem calm_put {l : Link G} (h : Fine T l) (c x) : Calm T (l.put c x) := by
  cases x
  case sent b => exact calm_bind (calm_modify fun s i => by exact inv_set i (by exact h) c) fun _ => calm_message ..
  all_goals exact calm_bind (calm_modify fun s i => by exact inv_set i (by exact h) c) fun _ => calm_pure _
theorem calm_spoiled (l : Link G) (x) : Calm T (l.spoiled x) := by
  refine calm_map _ (calm_filterM (fun ((f, j), y) => ?_) _)
  dsimp only
  split
  exacts [calm_map _ (calm_sec ..), calm_map _ (calm_sec ..), calm_pure _]
theorem stays_keyed {l : Link G} (h : Fine T l) (x s) : Stays T (l.keyed k x s) (Fine T) := by
  unfold Link.keyed
  dsimp only
  split
  all_goals
    refine calm_bind (by first | exact calm_pure _ | exact calm_hash ..) fun y => calm_bind (calm_mapM (fun _ => ?_) _) fun _ =>
      calm_bind (calm_mapM (fun _ => calm_map _ (calm_sec ..)) _) fun _ => stays_pure (by exact h)
    exact calm_bind (calm_need _) fun _ => calm_map _ (calm_sec ..)
theorem stays_owing {l : Link G} (h : Fine T l) (r) : Stays T (l.owing r) (Fine T) := by
  have d {x : Vault G} {g : x.Reply → Link G} (c : Calm T (down x)) (u : ∀ y, Fine T (g y)) : Stays T (g <$> down x) (Fine T) :=
    calm_bind (f := fun b => pure (g b)) c fun y => stays_pure (u y)
  unfold Link.owing; split_ifs
  exacts [calm_bind (calm_hash ..) fun _ => d (calm_down nofun fun _ _ => id) fun _ => by exact h, stays_pure (by exact h),
    d (calm_down nofun fun _ _ => id) fun _ => by exact h, stays_pure h]
theorem calm_keyHash (key : KeyInfo) : Calm T (keyHash (G := G) key) :=
  calm_bind (calm_ora _) fun _ => calm_bind (calm_hash ..) fun _ => calm_hash ..
end MoulinHelped.Counted.Programs.Mask
