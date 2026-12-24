import MoulinMajority.Adaptive.Counted.Witness.Shapes
import MoulinMajority.Adaptive.OnBytes.Counted.Witness.Parsed
import MoulinMajority.Adaptive.OnBytes.Witness.Always
/-! # The links of reached states meet the premises on parsing -/
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Counted.Witness
open Classical Finset Shared.Games Moulin.Proof Common
open MoulinMajority.Adaptive.OnBytes.Witness
namespace Taken
variable {G : Setup} {k : Kit G} {l : Link G} {α β ι : Type} {P : α → Prop} {Q : β → Prop}

/-- The steps start a run on a task that they take, and a session on attempts in rising order. -/
def Sane : (x : Vault G) → x.Reply → Prop
  | .start _ t, y => y = .quiet ∨ t.Ok | .sign _ ts _, y => y = .quiet ∨ ts.Pairwise (· < ·) | _, _ => True
theorem handler_sane (x : Vault G) (m) : Leaves (fun r => Sane x r.1) (handler k x m) := by
  let _ := Bad.of m.1.2.fallen
  rw [show handler k x m = _ from hand_vault k x m.1.2 m.2]
  cases x with
  | start j t =>
    refine .map _ (.bind (.map _ (lv_via _ (.map _ (P := fun r : Response G × _ => r.1 = .quiet ∨ t.Ok) ?_))) fun _ h => h)
    by_cases h : t.Ok
    exacts [.of_forall (fun _ => .inr h) _, by simp only [begin, h, false_and, if_false]; exact .bind (lv_any _) fun _ _ => .inl rfl]
  | sign c ts y =>
    refine .map _ (.bind (.map _ (lv_via _ (.map _ (P := fun r : Response G × _ => r.1 = .quiet ∨ ts.Pairwise (· < ·)) ?_))) fun _ h => h)
    by_cases h : ts.Pairwise (· < ·)
    exacts [.of_forall (fun _ => .inr h) _, by simp only [State.open, h, false_and, and_false, if_false]; (repeat' split) <;> exact .inl rfl]
  | _ => exact .map _ (lv_any _)
/-- Each result on such replies meets P. -/
def Sure (P : α → Prop) : Prog (Vault G) Vault.Reply α → Prop
  | .ret a => P a | .draw _ f => ∀ b, Sure P (f b) | .ask x f => ∀ y, Sane x y → Sure P (f y)
theorem Sure.bind {f : α → Prog (Vault G) Vault.Reply β} (h : ∀ a, P a → Sure Q (f a)) : ∀ {p}, Sure P p → Sure Q (p.bind f)
  | .ret a, u => h a u
  | .draw .., u => fun b => Sure.bind h (u b)
  | .ask .., u => fun y s => Sure.bind h (u y s)
theorem Sure.mono {P' : α → Prop} (h : ∀ a, P a → P' a) : ∀ {p}, Sure (G := G) P p → Sure P' p
  | .ret a, u => h a u
  | .draw .., u => fun b => Sure.mono h (u b)
  | .ask .., u => fun y s => Sure.mono h (u y s)
theorem Sure.serve : ∀ {p : Prog (Vault G) Vault.Reply α} (m), Sure P p → Leaves (fun r => P r.1) (p.serve (handler k) m)
  | .ret _, _, u => u
  | .draw .., m, u => fun b => Sure.serve m (u b)
  | .ask x _, m, u => .bind (handler_sane x m) fun r s => Sure.serve r.2 (u _ s)

def Fine (l : Link G) : Prop := l.task.Ok ∧ l.attempts ≤ 256 ∧ l.live ≤ 32 ∧ l.taken ≤ 32
def Inv (s : Wires G) : Prop := ∀ l ∈ s.links, Fine l
/-- The code keeps the links fine, and its result meets Q. -/
def J (p : W G β) (Q : β → Prop := fun _ => True) : Prop := ∀ s, Inv s → Sure (fun r => Inv r.2 ∧ ∀ x ∈ r.1, Q x) (p s)
theorem j_pure {x : β} (h : Q x := by exact True.intro) : J (pure x : W G β) Q := fun _ i => ⟨i, fun _ e => Option.some.inj e ▸ h⟩
theorem j_fail : J (failure : W G β) Q := fun _ i => ⟨i, nofun⟩
theorem j_then {p : W G α} {f : α → W G β} (h : J p P) (u : ∀ x, P x → J (f x) Q) : J (p >>= f) Q := fun s i =>
  (h s i).bind fun | (none, _), m => ⟨m.1, nofun⟩ | (some x, s'), m => u x (m.2 x rfl) s' m.1
theorem j_next {p : W G α} {f : α → W G β} (h : J p) (u : ∀ x, J (f x) Q) : J (p >>= f) Q := j_then h fun x _ => u x
theorem j_cond {p q : W G β} {c : Prop} [Decidable c] (h : J p Q) (h' : J q Q) : J (if c then p else q) Q := by split_ifs <;> assumption
theorem j_ite {p q : W G α} {f : α → W G β} {c : Prop} [Decidable c] (h : J p P) (h' : J q P) (u : ∀ x, P x → J (f x) Q) :
    J (if c then p >>= f else q >>= f) Q := j_cond (j_then h u) (j_then h' u)
theorem j_map {p : W G α} {f : α → β} (h : J p) : J (f <$> p) := j_next (f := fun x => pure (f x)) h fun _ => j_pure
theorem j_get {f : Wires G → W G β} (h : ∀ s, Inv s → J (f s) Q) : J (get >>= f) Q := fun s i => h s i s i
theorem j_set {s : Wires G} {f : Unit → W G β} (i : Inv s) (h : J (f ()) Q) : J (set s >>= f) Q := fun _ _ => h s i
theorem j_modify {u : Wires G → Wires G} {f : Unit → W G β} (i : ∀ s, Inv s → Inv (u s)) (h : J (f ()) Q) : J (modify u >>= f) Q :=
  fun s m => h (u s) (i s m)
theorem j_need {p : Prop} {f : Unit → W G β} (h : J (f ()) Q) : J (need' p >>= f) Q := by unfold need'; split_ifs; exacts [h, j_fail]
theorem j_sane (x : Vault G) : J (down x) (Sane x) := fun _ i _ s => ⟨i, fun _ e => Option.some.inj e ▸ s⟩
theorem j_down (x : Vault G) : J (down x) := fun _ i _ _ => ⟨i, fun _ _ => trivial⟩
theorem j_mapM {f : ι → W G α} (h : ∀ x, J (f x)) : ∀ L : List ι, J (L.mapM f)
  | [] => j_pure
  | x :: L => by rw [List.mapM_cons]; exact j_next (h x) fun _ => j_next (j_mapM h L) fun _ => j_pure
theorem j_filter {f : ι → W G Bool} (h : ∀ x, J (f x)) : ∀ L acc : List ι, J (List.filterAuxM f L acc)
  | [], _ => j_pure
  | x :: L, _ => j_next (h x) fun _ => j_filter h L _
theorem inv_set (h : Fine l) (c : ℕ) (s : Wires G) (i : Inv s) : Inv { s with links := s.links.set c l } :=
  fun x m => (List.mem_or_eq_of_mem_set m).elim (i x) (· ▸ h)
theorem inv_add (h : Fine l) (s : Wires G) (i : Inv s) : Inv { s with links := s.links ++ [l] } :=
  fun x m => (List.mem_append.1 m).elim (i x) fun m => List.mem_singleton.1 m ▸ h

theorem j_entry (b : Message G) (f : Field G) : J (l.entry b f) := by
  unfold Link.entry
  (repeat' split) <;> first | exact j_pure | exact j_down _ | exact j_map (j_mapM (fun _ => by exact j_down _) _)
theorem j_put (h : Fine l) (c : ℕ) (y : Response G) : J (l.put c y) := by
  cases y <;> refine j_modify (fun s i => inv_set (by exact h) c s i) ?_ <;> try exact j_pure
  refine j_map (j_mapM (fun f => j_next (j_entry _ f) fun _ => ?_) _)
  cases f <;> first | exact j_pure | exact j_map (j_mapM (fun _ => by exact j_down _) _)
theorem j_spoiled (x : Cut G) : J (l.spoiled x) := by
  refine j_map (j_next (j_filter ?_ _ _) fun _ => j_pure)
  rintro ⟨⟨f, j⟩, y⟩
  cases f <;> first | exact j_pure | exact j_map (j_down _)
theorem j_keyed (h : Fine l) (x : Cut G) (s : Wires G) : J (l.keyed k x s) fun l' => Fine l' ∧ l'.task = l.task := by
  unfold Link.keyed
  refine j_ite j_pure (j_down _) fun _ _ => j_need (j_next (j_mapM ?_ _) fun _ => j_next (j_mapM (fun _ => by exact j_map (j_down _)) _) fun _ => j_pure ⟨h, rfl⟩)
  rintro ⟨⟨f, j⟩, ct⟩
  exact j_need (j_map (j_down _))
theorem j_reply (hG : G.Fit) (h : Fine l) (c u v) : J (l.reply k c u v) fun _ => u.length + v.length ≤ 2 ^ 29 := by
  unfold Link.reply
  refine j_get fun s _ => j_need (j_modify (fun s i => inv_set (by exact h) c s i) ?_)
  rcases e : l.cut u v with _ | x
  · exact j_fail
  simp only [parsed G l u v hG h.1 h.2.1 h.2.2.1 h.2.2.2 (by rw [e]; rfl)]
  suffices rest : J _ by
    rcases x.listed l.party with _ | y
    exacts [rest, j_next (j_entry _ _) fun _ => j_need rest]
  refine j_next (j_spoiled x) fun _ => j_ite (j_down _) j_pure fun _ _ => j_next (j_down _) fun _ =>
    j_ite (j_keyed (by exact h) x s) (j_pure ⟨h, rfl⟩) fun l' h' => j_ite (j_down _) j_pure fun a _ => ?_
  have live (o : Option Step) : (match o with | some (.testValue y) => (List.range 32).countP (y · ≠ none) | _ => l'.live) ≤ 32 := by
    split; exacts [List.countP_le_length, h'.1.2.2.1]
  have taken {γ : Type} (o : Option γ) (p : γ → ℕ → Bool) {n} (w : n ≤ 32) : (o.elim 0 fun y => (List.range n).countP (p y)) ≤ 32 := by
    cases o; exacts [Nat.zero_le _, List.countP_le_length.trans (List.length_range.trans_le w)]
  have turn {c : Prop} [Decidable c] {L : Link G} (e : Fine L) : Fine (if c then { L with task := l.task.afterCommit, n := 17 } else L) := by
    split_ifs; exacts [⟨@Task.Ok.after (Bad.of ∅) _ _ hG h.1, e.2⟩, e]
  refine j_cond (j_next (j_down _) fun _ => j_next (j_map (j_down _)) fun _ => ?_) (j_next j_pure fun _ => ?_)
  all_goals
    refine j_next (j_down _) fun _ => j_next (j_down _) fun _ => j_next (j_down _) fun _ => j_cond (j_modify (fun _ i => i) ?_) ?_ <;>
      exact j_put (by exact ⟨(turn (by exact h'.1)).1, (turn (by exact h'.1)).2.1, live _, taken _ _ (live _)⟩) c _
theorem j_opening (j : Party G) (data : Bytes) : J (startRun k j data) := by
  have key (x : KeyInfo) : J (keyHash (G := G) x) := j_next (j_down _) fun _ => j_next (j_down _) fun _ => j_down _
  unfold startRun
  refine j_get fun s _ => ?_
  split
  swap; · exact j_fail
  dsimp only
  split
  swap; · exact j_fail
  split <;> (try split) <;> try exact j_fail
  all_goals
    try refine j_next (key _) fun _ => ?_
    refine j_need (j_need (j_next (j_down _) fun _ => j_then (j_sane _) fun y ok => ?_))
    cases y <;> try exact j_fail
    replace ok := ok.resolve_left nofun
    refine j_next (j_down _) fun _ => j_next (j_mapM (fun _ => j_need (j_next (j_down _) fun y => by cases y; exacts [j_fail, j_pure])) _) fun _ => ?_
    refine j_cond (j_next (j_down _) fun _ => ?_) ?_ <;> exact j_next (j_down _) fun _ => j_next (j_mapM (fun _ => by exact j_down _) _) fun _ =>
      j_modify (inv_add ⟨ok, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩) (j_put ⟨ok, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩ _ _)
theorem j_link {c : ℕ} {f : Wires G → Link G → W G β} (h : ∀ s l, Inv s → Fine l → J (f s l) Q) :
    J (get >>= fun s => match s.links[c]? with | some l => f s l | _ => failure) Q := j_get fun s i => by
  rcases e : s.links[c]? with _ | l
  exacts [j_fail, h s l i (i l (List.mem_of_getElem? e))]
theorem j_act (hG : G.Fit) : ∀ x : ByteMove G, J (act k x)
  | .committee .. => j_get fun s i => j_next (j_down _) fun _ => j_need (j_set (by exact i) j_pure)
  | .outside _ _ y .. => j_get fun s i => j_next (by cases y <;> exact j_down _) fun _ => j_need (j_set (by exact i) (j_down _))
  | .hedge .. => j_next (j_down _) fun _ => j_pure
  | .refused .. => j_link fun _ _ _ _ => j_need (j_map (j_mapM (fun _ => by exact j_down _) _))
  | .start j d => j_opening j d
  | .reply .. => j_link fun _ _ _ h s i => (j_reply hG h _ _ _ s i).mono fun _ m => ⟨m.1, fun _ _ => trivial⟩
  | .abort c => j_link fun _ _ _ h => j_need (j_modify (inv_set (by exact h) c) (j_next (j_down _) fun y => by cases y; exacts [j_fail, j_pure]))
  | .sign .. => j_link fun s l i h => by
    dsimp only
    split
    swap; · exact j_fail
    refine j_need (j_next (j_down _) fun _ => j_then (j_sane _) fun y up => ?_)
    cases y <;> try exact j_fail
    have few := (List.Nodup.length_le_card ((List.pairwise_map.1 (up.resolve_left nofun)).imp fun h => (Fin.lt_def.2 h).ne)).trans_eq
      (Fintype.card_fin _)
    exact j_next (j_down _) fun _ => j_set (inv_add (by exact ⟨h.1, few, Nat.zero_le _, h.2.2.2⟩) s i) (j_put (by exact ⟨h.1, few, Nat.zero_le _, h.2.2.2⟩) _ _)
  | .ora _ | .fn _ | .fall _ => j_fail
theorem j_fall (h : Party G) : J (fallHost k h) := j_get fun s i => j_need (j_set (fun l m => by
  obtain ⟨l', m', rfl⟩ := List.mem_map.1 m
  split_ifs <;> exact i l' m') (j_down _))
theorem host_inv (hG : G.Fit) (x : ByteMove G) (s : OnBytes.Witness.St k) (i : Inv s.wire) : Leaves (fun r => Inv (OnBytes.Witness.St.wire r.2)) ((Γ k).host x s) := by
  rw [host_serve]
  refine .map _ (Sure.serve (P := fun r : x.Reply × Wires G => Inv r.2) _ ?_)
  cases x with
  | ora => exact fun _ _ => i
  | fn f =>
    refine Sure.bind (P := fun _ => True) (fun _ _ => by exact i) ?_
    cases f <;> intro _ _ <;> (try dsimp only) <;> (try split) <;> first | trivial | exact fun _ _ => trivial
  | fall h => exact (j_fall h _ i).mono fun _ m => m.1
  | _ => simp only [Wires.answer]; exact (j_act hG _ _ i).mono fun _ m => m.1
end Taken
open Taken in
theorem taken : Taken := fun G k g pk s c u v y s' hG ⟨s₀, _, a, p⟩ e hc => by
  have i₀ : Inv (OnBytes.Witness.St.wire s₀) := Threshold.Witness.leaves_support (P := fun r : _ × OnBytes.Witness.St k => Inv r.2.wire) g _
    (lv_via _ (show Leaves _ ((Γ k).first ()) from fun _ _ => nofun)) _ a
  have j : J (act k (.reply c u v)) fun _ => u.length + v.length ≤ 2 ^ 29 := j_link fun _ _ _ h => j_reply hG h c u v
  have short := Threshold.Witness.leaves_support (P := fun r : Option Bytes × OnBytes.Witness.St k => ∀ x ∈ r.1, u.length + v.length ≤ 2 ^ 29) g _ (lv_via _ (by
    rw [host_serve]
    exact .map _ ((Sure.serve _ (j _ (Always.along (B := fun t => Inv t.wire) (host_inv hG) p i₀))).mono fun _ m => m.2))) _ e y rfl
  have := Adaptive.Counted.Witness.nat_size hc
  show Nat.size 5 + 1 + ((Cost.Data.code c).size + ((Cost.Data.code u).size + (Cost.Data.code v).size + 1) + 1) + 1 ≤ _
  rw [Cost.Met.bytes_size', Cost.Met.bytes_size', show Nat.size 5 = 3 from rfl]; omega
end MoulinMajority.Adaptive.OnBytes.Counted.Witness
