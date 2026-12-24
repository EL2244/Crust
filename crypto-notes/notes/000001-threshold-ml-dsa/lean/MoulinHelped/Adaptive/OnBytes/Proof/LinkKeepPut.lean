-- Counterpart under static corruption: `MoulinHelped.Proof.LinkKeepPut`.
import MoulinHelped.Adaptive.OnBytes.Proof.LinkKeepCall
import MoulinHelped.Adaptive.OnBytes.Proof.LinkKeepField
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Keep
open Classical Finset Function Shared.Games Moulin.Proof Common
attribute [local instance] noBad
variable {G : Setup} {k : Kit G} {g : Fix'} {s : Wires G} {σ σ' : Mach G} {l : Link G} {b : Message G}

structure Facts : Prop where
  (readsFun : ReadsFun) (chainInj : ChainInj) (freshly : Freshly) (logs : Logs) (unnamed : Unnamed) (openCalm : OpenCalm)
  (pairCalm : PairCalm) (inherited : Inherited) (named : Named') (early : StepsEarly) (late : StepsLate) (wave : StartsWave)
  (shapes : Shapes) (padsCalm : PadsCalm) (short : StepsShort) (brief : StartsShort) (sealsCalm : SealsCalm)
def putLink (l : Link G) (b : Message G) : Link G :=
  { l with last := b, isOpen := !l.fields.any fun
    | .echo name _ to' .. => l.party ∉ to' ∧ (l.task.slots = 0 ∨ name = "locked") | .toCoordinator .. => l.attempts ≠ 0
    | .sum .. => if l.fast then l.n = l.start + 3 else if l.task.receivers = ∅ then l.n = 19 ∧ l.task.attempts ≠ 0 else l.party ∈ l.task.parties
    | _ => false }
theorem putLink_hears (o : (putLink l b).isOpen) : Hears (putLink l b) ∧ ∀ by' f, Field.toCoordinator by' f ∈ (putLink l b).fields → (putLink l b).attempts = 0 := by
  simp only [putLink, Bool.not_eq_true', List.any_eq_false] at o
  refine ⟨fun _ _ _ _ _ m => ?_, fun _ _ m => by simpa [putLink] using o _ m⟩
  have := o _ m; simp only [decide_eq_true_eq] at this; show l.party ∈ _ ∨ l.task.slots ≠ 0 ∧ _; tauto
theorem putLink_ready (c : l.attempts = 0) (sh : l.fast = false) (nw : l.task.receivers = ∅) (k0 : l.task.slots = 0) (n : l.n = 19) (tr : l.task.attempts ≠ 0) :
    (putLink l b).isOpen = false := by
  obtain ⟨a, f, e⟩ := ready_fields c k0 n tr
  simp [putLink, e, sh, nw, n, tr]
theorem Turn.number {t : Task G} (h : Turn t l) : t.number = l.task.number := by
  rcases h with e | ⟨-, e, -⟩ <;> rw [e]
  funext j; simp only [Task.number, Task.after_new]
variable (g s σ) in
def Told (l : Link G) (b : Message G) : Prop := l.n = 0 ∧ l.attempts = 0 ∨ Snap σ l ∧ (∃ d, Digests g s σ l d ∧
    ∀ f, l.fields.find? Field.Tags = some f → l.party ∈ f.senders l.task → (l.party, d, b.entry) ∈ tagsAt σ d ∧ ∀ j, b.entry j =
      if f matches .batched .. then cut (Form.span (f.piece l.task).1) (b.entry j) else cut (Form.span (f.entry l.task l.party)) (b.entry l.party)) ∧
  ∀ R, Field.octets R ∈ l.fields → 2 ≤ l.n → l.party ∈ R → σ.2.Places σ.1.1 (sh σ) (.audit l b) []
theorem Told.mono (h : Still k g s σ σ') (u : Told g s σ l b) : Told g s σ' l b := u.imp_right fun ⟨a, ⟨d, c, e⟩, f⟩ =>
  ⟨a.mono h.grows, ⟨d, c.mono h.grows, fun x m n => ⟨tagsAt_mono h.grows (e x m n).1, (e x m n).2⟩⟩, fun R m n o => by
    have := f R m n o; simp only [Watch.Places, Watch.Knows, h.z, h.firsts, h.seconds] at this ⊢; exact this⟩
theorem some_of_getD {L : List (ℕ ⊕ Bytes)} {n c : ℕ} (h : L.getD n (.inr []) = .inl c) : L[n]? = some (.inl c) := by
  rw [List.getD] at h; rcases e : L[n]? with _ | v <;> rw [e] at h
  · cases h
  · exact congrArg some h
theorem ok_briefs {ι : Type} (L : List ι) (f : ι → ℕ × Bool × List Bytes) (i : Inv k g s σ)
    (p : ∀ x, (f x).2.1 = true → ∃ y ∈ σ.2.firsts, ∃ j, (f x).2.2 = y.2.2.sid :: (y.2.2.ends j).map (le 2 ∘ y.2.2.task.number)) :
    Ok k g (L.mapM fun x => down (.sec (.commitHash (f x).1 (f x).2.1 (f x).2.2))) s σ fun _ s' σ' => s' = s ∧ Still k g s σ σ' :=
  ok_each (fun s' σ' => s' = s ∧ Still k g s σ σ') L (by
    rintro x _ _ _ ⟨rfl, r⟩
    refine ok_mono (ok_idle r.inv trivial fun _ => ?_) fun _ _ _ _ u => ⟨u.1, r.trans u.2.1⟩
    have := p x; revert this; rcases f x with ⟨_, _ | _, _⟩
    exacts [fun _ => trivial, fun h => (h rfl).imp fun _ u => ⟨r.firsts ▸ u.1, u.2⟩]) ⟨rfl, .refl i⟩
theorem ok_entry {f} (i : Inv k g s σ) (t : Told g s σ l b) (m : f ∈ l.fields) (u : l.party ∈ f.senders l.task) :
    Ok k g (l.entry b f) s σ fun x s' σ' => s' = s ∧ Still k g s σ σ' ∧
      (f matches .echo .. → x = pack (f.entry l.task l.party) (b.entry l.party)) := by
  cases f with
  | octets R =>
    simp only [Link.entry]
    split
    · exact ok_map (ok_mono (ok_briefs _ (fun x : ℕ × ℕ => (x.1, false, [l.nonce, le 2 (l.task.number l.party), le 2 x.2])) i nofun)
        fun _ _ _ _ r => ⟨r.1, r.2, nofun⟩)
    · rename_i n1
      obtain ⟨y, my, -, e, e', -, -, -, tn⟩ := (t.resolve_left fun e => by omega).1
      have e1 := tn.number
      have e2 : y.2.2.party = l.party := congrArg (·.party) e
      exact ok_map (ok_mono (ok_briefs _ (fun j => (l.runs j, true, l.sid :: (l.ends j).map (le 2 ∘ l.task.number))) i
        fun j _ => ⟨y, my, j, by simp only [Link.ends, e1, e2, e']⟩) fun _ _ _ _ r => ⟨r.1, r.2, nofun⟩)
    · rename_i n0 n1
      have n : 2 ≤ l.n := by have : l.n ≠ 0 := n0; have : l.n ≠ 1 := n1; omega
      exact ok_mono (ok_idle i trivial fun _ => (t.resolve_left fun e => by omega).2.2 R m n u) fun _ _ _ _ r => ⟨r.1, r.2.1, nofun⟩
  | _ => exact ok_pure fun _ => ⟨rfl, .refl i, by simp⟩
theorem ok_tags {f} (i : Inv k g s σ) (t : Told g s σ l b) (m : f ∈ l.fields) (u : l.party ∈ f.senders l.task) (tg : Field.Tags f)
    (hp : Brief l)
    (y : Party G → Bytes) (hy : ∀ j, y j = pack (formOf l.task l.party f) (b.entry (if f matches .batched .. then j else l.party))) :
    Ok k g ((f.targets l.task l.party).mapM fun j => down (.sec (.tag (l.keys j) (l.tagged (nameOf' f) l.party j (y j))))) s σ
      fun _ s' σ' => s' = s ∧ Still k g s σ σ' := by
  refine ok_each (fun s' σ' => s' = s ∧ Still k g s σ σ') _ ?_ ⟨rfl, .refl i⟩
  rintro j mj _ σ' ⟨rfl, r⟩
  refine ok_mono (ok_tag r.inv fun c e => ?_) fun _ _ _ _ u => ⟨u.1, r.trans u.2⟩
  obtain ⟨a, ⟨d, c', e'⟩, -⟩ := (t.mono r).resolve_left fun n => by simpa [tg] using (no_tag_first n.1 n.2).2 f m
  obtain ⟨e1, e2⟩ := e' f (one_tag m tg) u
  refine ⟨l, d, f, j, y j, b.entry, a, c', one_tag m tg, mj, rfl, some_of_getD e, e1, by rw [hy, Byte.pack_length], ?_, hp⟩
  rw [hy, Byte.unpack_pack]; have := e2 j
  cases f <;> exact this.symm
theorem ok_message (i : Inv k g s σ) (t : Told g s σ l b) (hp : Brief l) : Ok k g (l.message b) s σ fun _ s' σ' => s' = s ∧ Still k g s σ σ' := by
  refine ok_map (ok_each (fun s' σ' => s' = s ∧ Still k g s σ σ') _ ?_ ⟨rfl, .refl i⟩)
  rintro f mf _ σ' ⟨rfl, r⟩
  obtain ⟨m, u⟩ := List.mem_filter.1 mf; replace u := of_decide_eq_true u
  refine ok_then (ok_entry r.inv (t.mono r) m u) ?_
  rintro x _ σ'' - ⟨rfl, r', e⟩
  have r2 := r.trans r'
  cases f with
  | echo name by' to' f more =>
    exact ok_map (ok_mono (ok_tags r2.inv (t.mono r2) m u rfl hp (fun _ => x) fun _ => e rfl) fun _ _ _ _ w => ⟨w.1, r2.trans w.2⟩)
  | batched name w =>
    exact ok_map (ok_mono (ok_tags r2.inv (t.mono r2) m u rfl hp _ fun _ => rfl) fun _ _ _ _ w => ⟨w.1, r2.trans w.2⟩)
  | _ => exact ok_pure fun _ => ⟨rfl, r2⟩
theorem ok_put_sent {c} (i : Inv k g { s with links := s.links.set c (putLink l b) } σ)
    (t : Told g { s with links := s.links.set c (putLink l b) } σ l b) (hp : Brief l) : Ok k g (l.put c (.sent b)) s σ fun _ => Inv k g :=
  ok_modify (ok_mono (ok_message i t hp) fun _ _ _ _ r => r.1 ▸ r.2.inv)
theorem ok_put_end {c x} (n : ¬ x matches .sent _) (i : Inv k g { s with links := s.links.set c { l with isOpen := false } } σ) :
    Ok k g (l.put c x) s σ fun _ => Inv k g := by
  cases x <;> first | exact ok_modify (ok_pure fun _ => i) | simp at n
end MoulinHelped.Adaptive.OnBytes.Linking.Keep
