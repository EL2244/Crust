import MoulinHelped.Counted.Proof.Programs.LawMaskSim
import MoulinHelped.Proof.LinkKeepField
noncomputable section
namespace MoulinHelped.Counted.Programs.Mask
open Classical Shared.Games Moulin.Proof MoulinHelped Common
variable {G : Setup} {α β γ : Type} {k : Kit G} {T : Tasks G}

def beneath (G : Setup) : Ghost (Beneath G) (Tasks G) where
  good _ _ := True
  mask T | .inl (.move x), y => maskM T x y | _, y => y
  step | .inl (.move x), T, y, T' => stepM x T y T' | _, T, _, T' => T' = T
def Fine (T : Tasks G) (l : Link G) : Prop := ∀ e, l.runBelow = .inl e → T[e]? = some l.task
def stepV : (x : Vault G) → Tasks G → x.Reply → Tasks G → Prop
  | .count, T, y, T' => y = T.length ∧ T' = T
  | .start _ t, T, y, T' => T' = T ++ [t] ∨ T' = T ∧ y = .quiet
  | _, T, _, T' => T' = T
def vaults (G : Setup) : Ghost (Vault.Reply (G := G)) (Tasks G) := ⟨fun T x => ∀ l, x = .abort l → Fine T l, fun _ _ y => y, stepV⟩

theorem relay_blind {p : Low G β} {P} (h : Blind (beneath G) p T P) (s : HiddenStore G) :
    Blind ((moves G).sum Cell.Ans) (p.serve (relay k α).host s) T fun r => P r.1 := by
  induction p generalizing T s with
  | ret a => exact h
  | draw l f ih => exact fun b => ih b (h b) s
  | ask x f ih =>
    rcases x with (x | _ | _ | _ | _) | x
    · exact ⟨trivial, fun y => congrArg (Prog.serve (relay k α).host · s) (h.2.1 y), fun y T' e => ih y (h.2.2 y T' e) s⟩
    iterate 4 exact ⟨trivial, fun y => rfl, fun y T' e => ih y (h.2.2 y T' e) s⟩
    · exact (Blind.side (S := moves G) (s.answer k x) T).bind fun r T' e => e ▸ ih r.1 (h.2.2 r.1 T rfl) r.2
theorem relay_run {B : (Party G → Bytes) → Low G α} (h : ∀ i, Blind (beneath G) (B i) T fun _ _ => True) :
    Blind (moves G) ((relay k α).run B ()) T fun _ _ => True :=
  Blind.aside _ fun _ => (relay_blind (h _) _).bind fun _ _ _ => trivial

def Free (T : Tasks G) (p : Low G β) : Prop := Blind (beneath G) p T fun _ T' => T' = T
theorem Free.bind {p : Low G β} {f : β → Low G γ} (h : Free T p) (u : ∀ a, Free T (f a)) : Free T (p >>= f) :=
  Blind.bind h fun a _ e => e ▸ u a
theorem free_pure (a : β) : Free T (pure a : Low G β) := rfl
theorem Free.map {p : Low G β} (f : β → γ) (h : Free T p) : Free T (f <$> p) := h.bind fun _ => free_pure _
theorem Free.two {δ : Type} {p : Low G β} {q : Low G γ} (f : β → γ → δ) (h : Free T p) (h' : Free T q) :
    Free T (f <$> p <*> q) := Free.bind (p := f <$> p) (f := fun g => g <$> q) (h.map f) fun g => h'.map g
theorem free_mapM {ι : Type} {f : ι → Low G β} (h : ∀ i, Free T (f i)) : ∀ L : List ι, Free T (L.mapM f)
  | [] => free_pure _
  | i :: L => by rw [List.mapM_cons]; exact (h i).bind fun _ => (free_mapM h L).bind fun _ => free_pure _
theorem free_safely (x : SecretCall G) : Free T (safely x) := ⟨trivial, fun _ => rfl, fun _ _ e => e⟩
theorem free_arc (l : Link G) (o i j : Party G) : Free T (l.streamsFor o i j) := by
  unfold Link.streamsFor
  refine (free_mapM (fun u => Free.two _ ?_ ?_) _).bind fun _ => free_pure _
  all_goals
    dsimp only
    split_ifs
    exacts [free_safely _, free_safely _, free_pure _]
theorem free_seeds (ideal : Bool) (l : Link G) (L : List ℕ) (d : ℕ → Pair) : Free T (l.discloseSeeds ideal L d) :=
  (free_mapM (fun _ => by exact free_safely _) L).map _
theorem free_keys (ideal : Bool) (l : Link G) (keys) : Free T (l.discloseKeys ideal keys) :=
  (free_mapM (fun _ => by exact free_safely _) _).map _
theorem partner_seat {t : Task G} {i j : Party G} (h : j ∈ t.partners i) : j ∈ seats t := by
  have := List.mem_of_mem_erase h
  split_ifs at this
  exacts [this, List.mem_append_left _ (Linking.Keep.dealers_sub this)]
theorem free_pads (ideal : Bool) (l : Link G) : Free T (l.pads ideal) :=
  (free_mapM (fun _ => Free.two _ (free_safely _) (free_safely _)) _).map _
theorem free_repad (ideal : Bool) (l : Link G) : Free T (l.repad ideal) :=
  have s (y j) : Free T (l.signed y j) := Free.two _ (free_safely _) (free_safely _)
  (free_mapM (fun j => (s _ j).bind fun _ => Free.map _ (by split_ifs; exacts [s _ j, free_pure _])) _).map _
theorem mapM_congr {ι : Type} {f g : ι → Low G β} : ∀ L : List ι, (∀ i ∈ L, f i = g i) → L.mapM f = L.mapM g
  | [], _ => rfl
  | i :: L, h => by rw [List.mapM_cons, List.mapM_cons, h i (by simp), mapM_congr L fun j m => h j (by simp [m])]
theorem keys_congr (ideal : Bool) (l : Link G) {keys keys' : Party G → PairStreams × PairStreams} (h : ∀ j ∈ seats l.task, keys j = keys' j) :
    l.discloseKeys ideal keys = l.discloseKeys ideal keys' :=
  congrArg (List.flatten <$> ·) (mapM_congr _ fun j m => by rw [h j (partner_seat m)])
theorem vault_blind (ideal : Bool) (x : Vault G) (h : (vaults G).good T x) : Blind (beneath G) (x.answer ideal) T (stepV x T) := by
  cases x with
  | ora z => exact ⟨trivial, fun _ => rfl, fun _ _ e => e⟩
  | count => exact ⟨trivial, fun _ => rfl, fun _ _ e => e⟩
  | look => exact ⟨trivial, fun _ => rfl, fun _ _ e => e⟩
  | start j t => exact ⟨trivial, fun _ => rfl, fun _ _ e => e⟩
  | sign c ts msg => exact ⟨trivial, fun _ => rfl, fun _ _ e => e⟩
  | peek c r => exact ⟨trivial, fun _ => rfl, fun _ _ e => e⟩
  | fastSign l c ts msg => exact (free_pads ..).bind fun _ => ⟨trivial, fun _ => rfl, fun _ _ e => e⟩
  | sec y free => exact free_safely _
  | audit l b => exact free_seeds ..
  | owed l => exact free_repad ..
  | step l r p =>
    have one (e r p d v) : Free T (bare (.reply e r p d v)) := ⟨trivial, fun _ => rfl, fun _ _ e => e⟩
    show Free T (l.runBelow.elim _ _)
    rcases l.runBelow with e | e
    · refine (free_mapM (fun j => Free.two _ (free_arc ..) (free_arc ..)) _).bind fun _ => ?_
      have u := free_mapM (T := T) (fun y : ℕ × ℕ => free_safely (G := G) (.dither y.1 (l.dither y.2) l.task.roundingRow)) l.seeds.zipIdx
      dsimp only
      split_ifs
      · exact u.bind fun _ => (free_safely _).bind fun _ => one ..
      · exact u.bind fun _ => one ..
      · exact (free_safely _).bind fun _ => one ..
      · exact one ..
    · dsimp only [Sum.elim_inr]
      split_ifs
      exacts [(free_pads ..).bind fun _ => ⟨trivial, fun _ => rfl, fun _ _ e => e⟩, ⟨trivial, fun _ => rfl, fun _ _ e => e⟩]
  | abort l =>
    have f := h l rfl
    show Free T (match l.runBelow with | .inl e => _ | _ => _)
    unfold Fine at f
    rcases a : l.runBelow with e | e
    · refine ⟨trivial, fun y => ?_, fun y T' e => (show T' = T from e) ▸ ?_⟩
      · rcases y with _ | _ | _ | ⟨keys, d⟩ <;> try rfl
        exact congrArg (fun p => (fun x y => some (x ++ y)) <$> l.discloseSeeds ideal (List.range l.seeds.length) d <*> p)
          (keys_congr ideal l fun j m => if_pos ⟨l.task, f e a, m⟩)
      · rcases y with _ | _ | _ | ⟨keys, d⟩ <;> try exact free_pure _
        exact Free.two _ (free_seeds ..) (free_keys ..)
    · exact free_pure _
theorem vault_run (ideal : Bool) {B : (Party G → Bytes) → Prog (Vault G) Vault.Reply α} {i}
    (h : Blind (vaults G) (B i) T fun _ _ => True) : Blind (beneath G) ((vault ideal _ α).run B i) T fun _ _ => True :=
  Blind.aside _ ((Blind.guard (S := vaults G) (h := (vault ideal (Party G → Bytes) α).host)
    (fun x s t g => Blind.map (f := (·, s)) (P := fun r => stepV x t r.1) (vault_blind ideal x g).below) h ()).bind fun _ _ _ => trivial)
end MoulinHelped.Counted.Programs.Mask
