import Refine.Yedoma.Proof.Party.Starts
import Refine.Yedoma.Proof.Pool.Keeps
/-! # Where attempts and gates come from -/
namespace Refine.Yedoma.PartyProof
open Aeneas Aeneas.Std Rust yedoma
variable {α β γ σ : Type} {P Q R : Pool}

/-- Q holds no attempt and no gate that P lacks. -/
def Sub (P Q : Pool) : Prop := (∀ a ∈ Q.attempts, a ∈ P.attempts) ∧ ∀ x ∈ Q.gates, ∃ y ∈ P.gates, y.item = x.item
theorem Sub.refl (P : Pool) : Sub P P := ⟨fun _ h => h, fun x h => ⟨x, h, rfl⟩⟩
theorem Sub.trans (a : Sub P Q) (b : Sub Q R) : Sub P R := ⟨fun x h => a.1 x (b.1 x h), fun x h => by
  obtain ⟨y, hy, e⟩ := b.2 x h
  obtain ⟨z, hz, e'⟩ := a.2 y hy
  exact ⟨z, hz, e'.trans e⟩⟩
theorem Sub.of_eq (a : Q.attempts = P.attempts) (g : Q.gates = P.gates) : Sub P Q := ⟨fun _ h => a ▸ h, fun x h => ⟨x, g ▸ h, rfl⟩⟩
theorem Sub.fold (f : Pool → α → Pool) (h : ∀ P a, Sub P (f P a)) (l : List α) (P : Pool) : Sub P (l.foldl f P) := by
  induction l generalizing P with
  | nil => exact .refl P
  | cons a l ih => exact (h P a).trans (ih _)
theorem mem_swap {l : List α} {i : ℕ} {x : α} (h : x ∈ swapOut l i) : x ∈ l := by
  unfold swapOut at h
  cases e : l.getLast? with
  | none => simpa [e] using h
  | some z =>
    rw [e] at h
    rcases List.mem_or_eq_of_mem_set (List.dropLast_subset _ h) with h | rfl
    · exact h
    · exact List.mem_of_getLast? e
theorem mem_thin {p : α → Prop} {x : α} : ∀ {k i : ℕ} {l : List α}, x ∈ (thin p k i l).1 → x ∈ l
  | 0, _, _, h => h
  | k + 1, i, l, h => by
    unfold thin at h
    cases e : l[i]? with
    | none => simpa [e] using h
    | some y =>
      simp only [e, Option.elim] at h
      split at h
      · exact mem_swap (mem_thin h)
      · exact mem_thin h
theorem item_release {p} {l : List (Pool.Held α)} {x} (h : x ∈ Pool.release p l) : ∃ y ∈ l, y.item = x.item := by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
  exact ⟨y, hy, by split <;> rfl⟩
theorem item_mark {l : List (Pool.Held α)} {i s x} (h : x ∈ Pool.mark l i s) : ∃ y ∈ l, y.item = x.item := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
  have : j < l.length := by simpa [Pool.mark] using hj
  refine ⟨l[j], List.getElem_mem _, ?_⟩
  simp only [Pool.mark, List.getElem_modify]
  split <;> rfl
theorem sub_shut (P : Pool) (g) : Sub P (P.shut g) := ⟨fun _ h => mem_thin h, fun x h => ⟨x, h, rfl⟩⟩
theorem sub_unhook (P : Pool) (s) : Sub P (P.unhook s) := by
  unfold Pool.unhook
  split
  · next a =>
    cases P.attempt a with
    | none => exact .refl P
    | some i => exact ⟨fun _ h => mem_swap h, fun x h => ⟨x, h, rfl⟩⟩
  · exact .of_eq rfl rfl
  · exact .refl P
theorem sub_closeRun (P : Pool) : Sub P P.closeRun := ⟨fun _ h => mem_thin h, fun x h => by
  obtain ⟨y, hy, e⟩ := item_release (p := fun _ => True) (l := (without (·.state = .spent) P.gates).1) h
  exact ⟨y, mem_thin hy, e⟩⟩
theorem closeRun_idle (P : Pool) : ∀ a ∈ P.closeRun.attempts, a.started = false := fun a h => by
  simpa using (Proof.cleared_attempts.1 h).2
theorem sub_dropParts (short) : ∀ (k i : ℕ) (P : Pool), Sub P (Pool.dropParts short k i P)
  | 0, _, P => .refl P
  | k + 1, i, P => by
    unfold Pool.dropParts
    cases P.parts[i]? with
    | none => exact .refl P
    | some x =>
      simp only [Option.elim]
      split
      · exact (Sub.trans (Q := { P with parts := swapOut P.parts i }) (.of_eq rfl rfl) (sub_unhook _ _)).trans (sub_dropParts short k i _)
      · exact sub_dropParts short k _ P
theorem sub_dropNamed (P : Pool) (short) : Sub P (P.dropNamed short) := by
  refine (sub_dropParts short P.parts.length 0 P).trans (Sub.trans ?_ (sub_shut _ _))
  exact ⟨fun _ h => h, fun x h => ⟨x, mem_thin h, rfl⟩⟩
theorem sub_dropAll (P : Pool) (b) : Sub P (P.dropAll b) := Sub.fold _ (fun P _ => sub_dropNamed P _) _ _
theorem sub_lock (P : Pool) (places) : Sub P (P.lock places) := Sub.fold _ (fun P i => by
  dsimp only
  cases P.parts[i]? with
  | none => exact .of_eq rfl rfl
  | some x => exact (sub_unhook P x.state).trans (.of_eq rfl rfl)) _ _
theorem sub_fail (P : Pool) : Sub P P.fail := .of_eq rfl rfl
theorem sub_spend (P : Pool) (places listed) : Sub P (P.spend places listed) := Sub.fold _ (fun P x => by
  split
  · exact .of_eq rfl rfl
  · exact .refl P) _ _
theorem sub_spendGate (P : Pool) (i) : Sub P (P.spendGate i) := ⟨fun _ h => h, fun _ h => item_mark h⟩

/-- A pass adds attempts that are ready, on the low parts of the batch, and the gates of the batch. -/
theorem pass_from (P : Pool) (o made) : (∀ a ∈ (P.pass o made).attempts, a ∈ P.attempts ∨ a.started = false ∧ some a.low ∈ made.attempts) ∧
    ∀ x ∈ (P.pass o made).gates, x ∈ P.gates ∨ x.item ∈ made.gates := by
  unfold Pool.pass
  dsimp only
  have hl : ∀ x ∈ (made.attempts.zip o.attempts).zipIdx.reverse, x.1.1 ∈ made.attempts := fun x hx =>
    (List.of_mem_zip (List.fst_mem_of_mem_zipIdx (List.mem_reverse.1 hx))).1
  generalize (made.attempts.zip o.attempts).zipIdx.reverse = l at hl
  have key : ∀ Q : Pool, let Z := l.foldl (fun (Q : Pool) x => Q.bind ⟨made.digest, o.index .Low x.2⟩ (o.nameOf made.digest (x.1.2.1, .Kept))
      (o.nameOf made.digest (x.1.2.2, .Fresh)) x.1.1) Q
      (∀ a ∈ Z.attempts, a ∈ Q.attempts ∨ a.started = false ∧ some a.low ∈ made.attempts) ∧ Z.gates = Q.gates := by
    induction l with
    | nil => exact fun Q => ⟨fun _ h => .inl h, rfl⟩
    | cons x l ih =>
      intro Q
      obtain ⟨a, g⟩ := ih (fun y hy => hl y (by simp [hy])) (Q.bind ⟨made.digest, o.index .Low x.2⟩ (o.nameOf made.digest (x.1.2.1, .Kept))
        (o.nameOf made.digest (x.1.2.2, .Fresh)) x.1.1)
      have hx := hl x (by simp)
      refine ⟨fun y hy => (a y hy).elim (fun h => ?_) .inr, g.trans ?_⟩
      · unfold Pool.bind at h
        dsimp only at h
        split at h
        · next e _ _ =>
          rcases List.mem_append.1 h with h | h
          · exact .inl h
          · obtain rfl := List.mem_singleton.1 h
            exact .inr ⟨rfl, e ▸ hx⟩
        · exact .inl h
      · unfold Pool.bind
        dsimp only
        split <;> rfl
  refine ⟨(key _).1, fun x hx => ?_⟩
  rw [(key _).2] at hx
  refine (List.mem_append.1 hx).imp_right fun h => ?_
  obtain ⟨y, hy, e⟩ := List.mem_filterMap.1 h
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 e
  have := List.fst_mem_of_mem_zipIdx (List.mem_reverse.1 hy)
  rw [hz] at this
  simpa using this

theorem mapM_each {g : γ → Does σ β} {p : β → Prop} (h : ∀ c s b t, g c s = some (b, t) → p b) :
    ∀ {l : List γ} {s m t}, l.mapM g s = some (m, t) → ∀ b ∈ m, p b
  | [], _, _, _, e => by cases e; nofun
  | c :: l, s, m, t, e => by
    rw [List.mapM_cons] at e
    simp only [run_bind] at e
    obtain ⟨b, s1, e1, m', s2, e2, e3⟩ := e
    cases e3
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h _ _ _ _ e1
    · exact mapM_each h e2 x hx

variable [X : Engine]
theorem origin_online {b : Mind} {i s x t} (e : b.origin i s = some (x, t)) : x.online = b.o.online := by
  simp only [Mind.origin, run_bind] at e
  obtain ⟨_, _, -, _, _, -, e⟩ := e
  cases e; rfl
/-- The low parts and gates of a batch name the online set of its order. -/
theorem made_online {b : Mind} {g s out t} (e : b.made g s = some (out, t)) :
    (∀ x, some x ∈ out.attempts → x.origin.online = b.o.online) ∧ ∀ x ∈ out.gates, x.origin.online = b.o.online := by
  simp only [Mind.made, run_bind] at e
  obtain ⟨_, _, -, _, _, -, good, _, -, gates, _, eg, hot, _, -, e⟩ := e
  have hg := mapM_each (p := fun x : Gate => x.origin.online = b.o.online) (fun i s x t e => by
    simp only [run_bind] at e
    obtain ⟨_, _, -, y, _, ey, e⟩ := e
    cases e; exact origin_online ey) eg
  refine foldlM_keeps (fun _ (o : Outputs) _ => (∀ x, some x ∈ o.attempts → x.origin.online = b.o.online) ∧
    ∀ x ∈ o.gates, x.origin.online = b.o.online) e ⟨nofun, hg⟩ fun i hi o s o' t ho e => ?_
  simp only [run_bind] at e
  obtain ⟨zeta, _, -, e⟩ := e
  refine foldlM_keeps (fun _ (o : Outputs) _ => (∀ x, some x ∈ o.attempts → x.origin.online = b.o.online) ∧
    ∀ x ∈ o.gates, x.origin.online = b.o.online) e ho fun j hj o s o' t ho e => ?_
  generalize (b.layout.slots[i]).2.lots[j] = z at e
  cases hz : z.kind <;> simp only [hz, run_bind] at e <;> obtain ⟨m, _, em, e⟩ := e <;> cases e
  rotate_left
  · exact ho
  · exact ho
  · refine ⟨fun x hx => (List.mem_append.1 hx).elim (ho.1 x) fun hx => ?_, ho.2⟩
    refine mapM_each (p := fun y : Option Low => ∀ x, y = some x → x.origin.online = b.o.online) (fun a s y t e => ?_) em _ hx x rfl
    simp only [run_bind] at e
    obtain ⟨ok, _, -, e⟩ := e
    split at e
    · simp only [run_bind] at e
      obtain ⟨z, _, ez, e⟩ := e
      generalize Slot.rounding _ = r at e
      cases r with
      | none => cases e; nofun
      | some r =>
        simp only [Option.mapM, run_bind, run_map] at e
        obtain ⟨_, _, ⟨_, _, -, _, _, -, e⟩, e'⟩ := e
        cases e; cases e'
        rintro _ ⟨⟩
        exact origin_online ez
    · cases e; nofun

end Refine.Yedoma.PartyProof
