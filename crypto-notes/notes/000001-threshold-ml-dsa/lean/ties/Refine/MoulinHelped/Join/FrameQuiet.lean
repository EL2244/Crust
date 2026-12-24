import Refine.MoulinHelped.Join.FrameVault
import Refine.MoulinHelped.Join.Idle
open MoulinHelped
noncomputable section
namespace Refine.Helped.Frame
open Classical Finset Shared.Games Moulin.Proof Common Refine.Helped.Msg
variable {G : Setup} {α β : Type} {k : Kit G} {X : Tables} {ch : Pick}

variable (k X ch) in
def Quiet (p : W G α) (Q : α → Under G → Prop := fun _ _ => True) : Prop := ∀ w b f,
  (runW k X ch p w b f).1.2 = w ∧ Below none b (runW k X ch p w b f).2.1 ∧
    ∀ v, (runW k X ch p w b f).1.1 = some v → Q v (runW k X ch p w b f).2.1
theorem Quiet.ret {Q : α → Under G → Prop} {v : α} (h : ∀ b, Q v b) : Quiet k X ch (Pure.pure v) Q :=
  fun _ b _ => ⟨rfl, .refl _ b, fun _ e => Option.some.inj e ▸ h b⟩
theorem Quiet.pure (v : α) : Quiet k X ch (Pure.pure v) := .ret fun _ => trivial
theorem Quiet.fail {Q : α → Under G → Prop} : Quiet k X ch failure Q := fun _ b _ => ⟨rfl, .refl _ b, nofun⟩
theorem Quiet.need (p : Prop) : Quiet k X ch (need' p) := by
  unfold need'; split
  exacts [.pure _, .fail]
theorem Quiet.down {x : Vault G} (h : Calm k X ch none x) : Quiet k X ch (MoulinHelped.down x) := fun _ b f => ⟨rfl, h b f, fun _ _ => trivial⟩
theorem Quiet.sec (x : SecretCall G) (h) : Quiet k X ch (MoulinHelped.down (.sec x h)) := .down (calm_sec x h)
theorem Quiet.step {p : W G α} {g : α → W G β} {P : α → Under G → Prop} {Q : β → Under G → Prop} (h : Quiet k X ch p P)
    (hg : ∀ v, ∃ Q', Quiet k X ch (g v) Q' ∧ ∀ b u b', P v b → Below none b b' → Q' u b' → Q u b') : Quiet k X ch (p >>= g) Q := by
  intro w b f
  have h := h w b f
  rw [runW_bind]
  rcases e : runW k X ch p w b f with ⟨⟨_ | v, w'⟩, b', f'⟩ <;> rw [e] at h
  · exact ⟨h.1, h.2.1, nofun⟩
  · obtain ⟨Q', q, u⟩ := hg v
    have q := q w' b' f'
    exact ⟨q.1.trans h.1, h.2.1.trans q.2.1, fun y ey => u _ _ _ (h.2.2 v rfl) q.2.1 (q.2.2 y ey)⟩
theorem Quiet.bind {p : W G α} {g : α → W G β} {Q : β → Under G → Prop} (h : Quiet k X ch p) (hg : ∀ v, Quiet k X ch (g v) Q) :
    Quiet k X ch (p >>= g) Q := h.step fun v => ⟨Q, hg v, fun _ _ _ _ _ a => a⟩
theorem Quiet.map {p : W G α} (h : Quiet k X ch p) (g : α → β) : Quiet k X ch (g <$> p) := by
  rw [map_eq_pure_bind]; exact h.bind fun _ => .pure _
theorem Quiet.mapM {g : α → W G β} (h : ∀ x, Quiet k X ch (g x)) : ∀ l : List α, Quiet k X ch (l.mapM g)
  | [] => .pure _
  | x :: l => by rw [List.mapM_cons]; exact (h x).bind fun _ => (Quiet.mapM h l).bind fun _ => .pure _
theorem Quiet.filterM {g : α → W G Bool} (h : ∀ x, Quiet k X ch (g x)) (l : List α) : Quiet k X ch (l.filterM g) := by
  have aux (l : List α) : ∀ accept, Quiet k X ch (List.filterAuxM g l accept) := by
    induction l with
    | nil => exact fun _ => .pure _
    | cons x l ih => exact fun _ => (h x).bind fun _ => ih _
  exact (aux l []).bind fun _ => .pure _
theorem Quiet.hash (s p) : Quiet k X ch (Hash s p) := .sec _ _
theorem Quiet.keyHash (key : KeyInfo) : Quiet k X ch (MoulinHelped.keyHash key) :=
  (Quiet.down (calm_ora _)).bind fun _ => (Quiet.hash _ _).bind fun _ => .hash _ _
theorem Quiet.entry (l : Link G) (b : Message G) (f : MoulinHelped.Field G) : Quiet k X ch (l.entry b f) := by
  unfold Link.entry
  repeat' split
  all_goals first | exact .pure _ | exact (Quiet.mapM (fun _ => by exact .sec _ _) _).map _ | exact .down (calm_audit _ _)
theorem Quiet.message (l : Link G) (b : Message G) : Quiet k X ch (l.message b) := by
  unfold Link.message
  refine (Quiet.mapM (fun f => (Quiet.entry l b f).bind fun _ => ?_) _).map _
  dsimp only
  split
  all_goals first | exact .pure _ | exact (Quiet.mapM (fun _ => by exact .sec _ _) _).map _
theorem Quiet.spoiled (l : Link G) (x : Cut G) : Quiet k X ch (l.spoiled x) := by
  unfold Link.spoiled
  refine (Quiet.filterM (fun ⟨⟨f, j⟩, y⟩ => ?_) _).map _
  dsimp only
  split
  all_goals first | exact .pure _ | exact (Quiet.sec _ _).map _
theorem Quiet.facts (l : Link G) (x s common) : Quiet k X ch (l.facts x s common) := fun w b f => by
  obtain ⟨_, e⟩ := facts_run k X ch w b f l x s common
  rw [e]; exact ⟨rfl, .refl _ b, fun _ _ => trivial⟩

def Named (l : Link G) (b : Under G) : Prop := ∀ j ∈ l.task.partners l.party, l.runs j < b.2.1.names.length
theorem Named.below {a l} {b b' : Under G} (h : Named l b) (e : Below a b b') : Named l b' :=
  fun j hj => (h j hj).trans_le e.2.1.2.2.length_le
theorem Quiet.runs (n : Party G → ℕ) (y : Party G → List Bytes) : ∀ l : List (Party G),
    Quiet k X ch (l.mapM fun j => (j, ·) <$> MoulinHelped.down (.sec (.run (n j) (y j))))
      fun v b => ∀ j ∈ l, (v.lookup j).getD 0 < b.2.1.names.length
  | [] => .ret fun _ => nofun
  | i :: l => by
    rw [List.mapM_cons]
    refine Quiet.step (P := fun v b => v.1 = i ∧ v.2 < b.2.1.names.length)
      (fun w b f => ⟨rfl, calm_sec (.run (n i) (y i)) rfl b f, fun v e => Option.some.inj e ▸ ⟨rfl, vault_run _ _ b f⟩⟩) fun v =>
      ⟨fun u b => ∃ r, u = v :: r ∧ ∀ j ∈ l, (r.lookup j).getD 0 < b.2.1.names.length,
        (Quiet.runs n y l).step fun r => ⟨(fun u _ => u = v :: r), .ret fun _ => rfl,
          fun _ _ _ h e q => ⟨r, q, fun j hj => (h j hj).trans_le e.2.1.2.2.length_le⟩⟩, ?_⟩
    rintro b _ b' ⟨rfl, h⟩ e ⟨r, rfl, q⟩ j hj
    rw [List.lookup]
    split
    · exact h.trans_le e.2.1.2.2.length_le
    · next ne => exact q j ((List.mem_cons.1 hj).resolve_left (by simpa using ne))
theorem Quiet.keyed (l : Link G) (x : Cut G) (s : Wires G) :
    Quiet k X ch (l.keyed k x s) fun l' b => l'.runBelow = l.runBelow ∧ l'.task = l.task ∧ l'.party = l.party ∧ l'.n = l.n ∧ Named l' b := by
  unfold Link.keyed
  dsimp only
  split <;> refine Quiet.bind (by first | exact .pure _ | exact .hash _ _) fun _ => ?_
  all_goals
    refine (Quiet.mapM (fun ⟨⟨_, _⟩, _⟩ => (Quiet.need _).bind fun _ => (Quiet.sec _ _).map _) _).bind fun _ => ?_
    exact (Quiet.runs _ _ _).step fun r => ⟨fun u _ => u = _, .ret fun _ => rfl,
      fun _ _ _ h e q => q ▸ ⟨rfl, rfl, rfl, rfl, fun j hj => (h j hj).trans_le e.2.1.2.2.length_le⟩⟩
end Refine.Helped.Frame
