import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Stored
import MoulinMajority.Counted.Proof.Programs.LawMaskBase
/-! # The relay and the vault read disclosed streams for the parties of the session alone -/
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Code.Mask
open Classical Shared.Games Moulin.Proof Common MoulinMajority.Counted.Programs.Mask
variable {G : Setup} {α β γ : Type} {k : Kit G}

/-- The runs that have begun, each with its party and task. -/
abbrev Begun (G : Setup) := List (Party G × Task G)
variable {T : Begun G}
def stepM : (x : Move G) → Begun G → x.Reply → Begun G → Prop
  | .look, T, y, T' => y.2 = T.length ∧ T' = T
  | .start j t, T, y, T' => T' = T ++ [(j, t)] ∨ T' = T ∧ ∀ b, y ≠ .sent b
  | _, T, _, T' => T' = T
def maskM (T : Begun G) : (x : Move G) → x.Reply → x.Reply
  | .abort c, .disclosed keys d => .disclosed (fun j => if ∃ a ∈ T[c]?, j ∈ a.2.partyList ++ a.2.receiverList then keys j else 0) d
  | _, y => y
def acts (G : Setup) : Ghost (Act.Reply (G := G)) (Begun G) where
  good _ _ := True
  mask T | .move x, y => maskM T x y | _, y => y
  step | .move x, T, y, T' => stepM x T y T' | _, T, _, T' => T' = T
def beneath (G : Setup) : Ghost (Beneath G) (Begun G) where
  good _ _ := True
  mask T | .inl (.move x), y => maskM T x y | _, y => y
  step | .inl (.move x), T, y, T' => stepM x T y T' | _, T, _, T' => T' = T
/-- The link names the party and the task of its run. -/
def Fine (T : Begun G) (l : Link G) : Prop := ∀ e, l.runBelow = .inl e → T[e]? = some (l.party, l.task)
def stepV : (x : Vault G) → Begun G → x.Reply → Begun G → Prop
  | .count, T, y, T' => y = T.length ∧ T' = T
  | .start j t, T, y, T' => stepM (.start j t) T y T'
  | _, T, _, T' => T' = T
def vaults (G : Setup) : Ghost (Vault.Reply (G := G)) (Begun G) := ⟨fun T x => ∀ l, x = .abort l → Fine T l, fun _ _ y => y, stepV⟩

theorem pass_blind {x : Move G} (h : ∀ y, maskM T x y = y) (j o) : Blind (acts G) (passOn x j o) T fun r => stepM x T r.1 :=
  ⟨trivial, fun y => by rw [show (acts G).mask T (.move x) y = y from h y], fun y T' e => by
    cases j
    · exact e
    · exact ⟨trivial, fun _ => rfl, fun _ _ e' => ⟨trivial, fun _ => rfl, fun _ _ e'' => (show _ = T' from e''.trans e'.2) ▸ e⟩⟩⟩
theorem relay_blind {p : Low G β} {P} (h : Blind (beneath G) p T P) (s) :
    Blind ((acts G).sum Cell.Ans) (p.serve (relay k α).host s) T fun r => P r.1 := by
  induction p generalizing T s with
  | ret a => exact h
  | draw l f ih => exact fun b => ih b (h b) s
  | ask x f ih =>
    have on {x : Move G} {j} {g : x.Reply → Low G β} (m : ∀ y, maskM T x y = y)
        (u : ∀ y T' s, stepM x T y T' → Blind ((acts G).sum Cell.Ans) ((g y).serve (relay k α).host s) T' fun r => P r.1) :=
      (((pass_blind m j s.2).below (V := Cell.Ans)).map (f := fun r : x.Reply × Owners G => (r.1, s.1, r.2))
        (P := fun r => stepM x T r.1)).bind fun r T' e => u r.1 T' r.2 e
    rcases x with ((_ | _ | _ | _ | _) | _ | _ | _) | x
    · exact on (fun _ => rfl) fun y T' s e => ih y (h.2.2 y T' e) s
    · exact on (fun _ => rfl) fun y T' s e => ih y (h.2.2 y T' e) s
    · exact ⟨trivial, fun y => congrArg (Prog.serve (relay k α).host · s) (h.2.1 y), fun y T' e => ih y (h.2.2 y T' e) s⟩
    · exact on (fun _ => rfl) fun y T' s e => ih y (h.2.2 y T' e) s
    · exact on (fun _ => rfl) fun y T' s e => ih y (h.2.2 y T' e) s
    · exact on (x := .reply ..) (fun _ => rfl) fun y T' s e => ih y (h.2.2 y T' e) s
    · exact on (x := .online (.next ..)) (fun _ => rfl) fun y T' s e => ih y (h.2.2 y T' e) s
    · exact ⟨trivial, fun y => rfl, fun y T' e => ih _ (h.2.2 _ T' e) s⟩
    · exact ((Blind.side (S := acts G) (s.1.answer k x) T).map (f := fun r => (r.1, r.2, s.2)) (P := fun _ T' => T' = T)).bind
        fun r T' e => e ▸ ih r.1 (h.2.2 r.1 T rfl) r.2
theorem relay_run {B : (Party G → Bytes) → Low G α} (h : ∀ i, Blind (beneath G) (B i) T fun _ _ => True) :
    Blind (acts G) ((relay k α).run B ()) T fun _ _ => True :=
  Blind.aside _ fun _ => (relay_blind (h _) _).bind fun _ _ _ => trivial

/-- The program begins no run and reads no disclosure. -/
def Free (T : Begun G) (p : Low G β) : Prop := Blind (beneath G) p T fun _ T' => T' = T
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
theorem free_reply (e r p d v) : Free T (bare (.reply e r p d v)) := ⟨trivial, fun _ => rfl, fun _ _ e => e⟩
theorem free_online (x) : Free T (bare (.move (.online x))) := ⟨trivial, fun _ => rfl, fun _ _ e => e⟩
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
theorem free_wide (ideal : Bool) (x e r p d) : Free T (wideStep ideal x e r p d) := by
  unfold wideStep
  split
  · refine (free_online _).bind fun _ => (free_reply ..).bind fun _ => (free_online _).bind fun _ => ?_
    split
    exacts [free_pure _, (free_safely _).map _]
  · exact (free_safely _).bind fun _ => free_reply ..
theorem partner_seat {t : Task G} {i j : Party G} (h : j ∈ t.partners i) : j ∈ t.partyList ++ t.receiverList := by
  have d : j ∈ t.dealers → j ∈ t.partyList := by cases t <;> first | exact List.mem_of_mem_take | exact id
  have := List.mem_of_mem_erase h
  split_ifs at this
  exacts [this, List.mem_append_left _ (d this)]
theorem mapM_congr {ι : Type} {f g : ι → Low G β} : ∀ L : List ι, (∀ i ∈ L, f i = g i) → L.mapM f = L.mapM g
  | [], _ => rfl
  | i :: L, h => by rw [List.mapM_cons, List.mapM_cons, h i (by simp), mapM_congr L fun j m => h j (by simp [m])]
theorem keys_congr (ideal : Bool) (l : Link G) {keys keys' : Party G → PairStreams × PairStreams}
    (h : ∀ j ∈ l.task.partyList ++ l.task.receiverList, keys j = keys' j) : l.discloseKeys ideal keys = l.discloseKeys ideal keys' :=
  congrArg (List.flatten <$> ·) (mapM_congr _ fun j m => by rw [h j (partner_seat m)])
theorem vault_blind (ideal : Bool) (x : Vault G) (h : (vaults G).good T x) : Blind (beneath G) (x.answer ideal) T (stepV x T) := by
  cases x with
  | ora z => exact free_online _
  | count => exact ⟨trivial, fun _ => rfl, fun _ _ e => e⟩
  | look => exact (free_online _).map _
  | start j t => exact ⟨trivial, fun _ => rfl, fun _ _ e => e⟩
  | sign c ts msg => exact free_online _
  | sec y free => exact free_safely _
  | audit l b => exact free_seeds ..
  | fall h P F L =>
    exact (free_mapM (fun j => Free.map (p := bare (.fall j)) _ ⟨trivial, fun _ => rfl, fun _ _ e => e⟩) _).bind fun _ => (free_safely _).map _
  | step l r p =>
    show Free T (l.runBelow.elim _ _)
    rcases l.runBelow with e | e
    · refine (free_mapM (fun j => Free.two _ (free_arc ..) (free_arc ..)) _).bind fun _ => ?_
      dsimp only
      split_ifs
      · refine (free_mapM (fun _ => by exact free_safely _) _).bind fun _ => ?_
        split
        exacts [free_reply .., free_wide ..]
      · refine (free_pure _).bind fun _ => ?_
        split
        exacts [free_reply .., free_wide ..]
    · exact ⟨trivial, fun _ => rfl, fun _ _ e => e⟩
  | abort l =>
    have f := h l rfl
    show Free T (match l.runBelow with | .inl e => _ | _ => _)
    unfold Fine at f
    rcases a : l.runBelow with e | e
    · refine ⟨trivial, fun y => ?_, fun y T' e => (show T' = T from e) ▸ ?_⟩
      · rcases y with _ | _ | _ | ⟨keys, d⟩ <;> try rfl
        exact congrArg (fun p => (fun x y => some (x ++ y)) <$> l.discloseSeeds ideal (List.range l.seeds.length) d <*> p)
          (keys_congr ideal l fun j m => if_pos ⟨_, f e a, m⟩)
      · rcases y with _ | _ | _ | ⟨keys, d⟩ <;> try exact free_pure _
        exact Free.two _ (free_seeds ..) (free_keys ..)
    · exact free_pure _
theorem vault_run (ideal : Bool) {B : (Party G → Bytes) → Prog (Vault G) Vault.Reply α} {i}
    (h : Blind (vaults G) (B i) T fun _ _ => True) : Blind (beneath G) ((vault ideal _ α).run B i) T fun _ _ => True :=
  Blind.aside _ ((Blind.guard (S := vaults G) (h := (vault ideal (Party G → Bytes) α).host)
    (fun x s t g => Blind.map (f := (·, s)) (P := fun r => stepV x t r.1) (vault_blind ideal x g).below) h ()).bind fun _ _ _ => trivial)
end MoulinMajority.Adaptive.OnBytes.Code.Mask
