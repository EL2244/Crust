import Nunatak.Engine.Keygen.Proof.Bind.Twins
/-! # The two sides in step: calls, starts, reads and instances outside the pair -/
noncomputable section
namespace Nunatak.Engine.Keygen.Bind
open Classical Function Common Nunatak.Protocol Nunatak.Whole Sound
variable {G : FieldQ} {κ : Kem} {Yb Y α : Type} {L : ℕ}
variable {c : Party} (C : Wire.Code G L) (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Wire.Tag)
  (F : Str32 → Name → (Yb × Wire.Link L) × KRec G) (expandA : Rho → Mat) (dg : Digest G κ) {K : Party → ℕ} {w : Draws κ}

theorem getElem?_snoc_ne {β : Type} (l : List β) (b : β) {m : ℕ} (h : m ≠ l.length) : (l ++ [b])[m]? = l[m]? := by
  by_cases x : m < l.length
  · exact List.getElem?_append_left x
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
theorem alike_start (k : ℕ) (ρ : Roles) (v : Draws κ) :
    Alike c K k (started ρ (planted c K w k v) : Keygen.Run G κ Y) (started ρ v) := fun i _ =>
  ⟨rfl, rfl, rfl, fun h => by simp only [started, planted, if_neg fun x : k = K i ∧ i ≠ c => h x.1, and_self]⟩
theorem Alike.after {k : ℕ} {r r' : Keygen.Run G κ Y} (h : Alike c K k r r') {i : Party} (hi : i ≠ c) (hk : k ≠ K i) (m o) :
    Alike c K k (r.after i m o) (r'.after i m o) := fun j hj => by
  by_cases e : j = i
  swap
  · simp only [after_sent_ne _ e, after_party_ne _ e, after_coins]
    exact h j hj
  subst e
  obtain ⟨a, -, -, b⟩ := h j hj
  obtain ⟨p, q⟩ := b hk
  have party : (r'.after j m o).party j = (r.after j m o).party j := by
    rcases o with _ | ⟨out, st⟩ <;> simp only [Run.after, update_self, p]
  refine ⟨?_, by rw [party], by rw [party], fun _ => ⟨party, by simp only [after_coins, q]⟩⟩
  by_cases x : 1 = m
  swap
  · simp only [after_sent_other _ _ x, a]
  subst x
  rcases o with _ | ⟨out, st⟩
  · exact a
  · simp only [Run.after, update_self]
theorem Tied.append {s : List (Run G κ Y)} {W : Keygen.Run G κ Y} (h : Tied c K w s W) {ρ : Roles}
    (ro : ∀ i ≠ c, K i = s.length → ρ = W.roles) (v : Draws κ) : Tied c K w (s ++ [⟨started ρ v, blank ρ⟩]) W := fun i hi => by
  obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := h i hi
  by_cases x : K i = s.length
  · have e : s[K i]? = none := List.getElem?_eq_none x.ge
    rw [e] at a₃ a₅
    rw [x, List.getElem?_concat_length]
    refine ⟨a₁, a₂, a₃, fun r e' => ?_, fun _ => a₅ nofun⟩
    cases e'
    exact ⟨ro i hi x, fun z => absurd rfl z⟩
  · rw [getElem?_snoc_ne _ _ x]
    exact ⟨a₁, a₂, a₃, a₄, a₅⟩
theorem greeted_tied {s : List (Run G κ Y)} (ρ : Roles) (l : s.length ≤ low c K) : Tied c K w s (greeted c w ρ) := fun i hi => by
  have out : (ahead (G := G) w ρ i).1 (third i c) = some (.hello (greeting w i)) := if_neg (third_facts i c hi).2.1
  have ne := (by decide : ∀ c : Party, c + 1 ≠ c + 2) c
  rw [List.getElem?_eq_none (l.trans (low_le hi))]
  refine ⟨rfl, ?_, ?_, nofun, fun _ => ?_⟩
  · rcases honest_cases c i hi with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · rw [greeted, after_sent_ne _ ne]
      simpa only [Run.after, update_self] using out
    · simpa only [greeted, Run.after, update_self] using out
  · rw [greeted, after_sent_other _ _ one_ne_zero, after_sent_other _ _ one_ne_zero]; rfl
  · rcases honest_cases c i hi with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · rw [greeted, after_party_ne _ ne]; exact update_self ..
    · exact update_self ..
theorem broken_start {N : List (Note κ)} {i : Party} (hi : i ≠ c) (x : K i = N.length) {n : Note κ}
    (e : N[K (third i c)]? = some n) {ρ : Roles} (ne : n.roles ≠ ρ) : Broken c K w (N ++ [blank ρ]) :=
  ⟨i, hi, blank ρ, by rw [x, List.getElem?_concat_length], .inr (.inr (.inr ⟨n,
    (List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1).trans e, ne⟩))⟩
theorem broken_opens {s : List (Run G κ Y)} {i : Party} (hi : i ≠ c) {r : Run G κ Y} (e : s[K i]? = some r) :
    Broken c K w ((s.set (K i) (openAt r i)).map Run.note) :=
  ⟨i, hi, _, at_note (List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1), .inl (by simp [openAt])⟩
variable {s : Runs G κ Yb L} {u : Both G κ Yb L}
theorem Near.set (n : Near c K w s u) {k : ℕ} {r v v' : Run G κ (Yb × Wire.Link L)} (e : s[k]? = some r) (no : v'.note = v.note)
    (al : Alike c K k v.run v'.run) (ro : v.note.roles = r.note.roles) (same : ∀ i ≠ c, k = K i →
      v.run.party i = r.run.party i ∧ v.run.sent 1 i (third i c) = r.run.sent 1 i (third i c)) :
    Near c K w (s.set k v) ((u.1.1.set k v', u.1.2), u.2) :=
  ⟨n.1.set k no al, fun lt => let ⟨W, a, b⟩ := n.2 (by simpa using lt); ⟨W, a, b.set e ro same⟩⟩
/-- A read that shows nothing of the corrupt party, or of a party before round 2, has one answer on the two sides. -/
theorem read_eq (l : Left c K w s) (n : Near c K w s u) (k : ℕ) (i : Party) {β : Type} (φ : PState G κ → Option β)
    (h₀ : i = c → ∀ st, φ st = none) (h₁ : ∀ st, st.stage ≤ 1 → st.kept = none → φ st = none) :
    (((s.map Run.run)[k]?).bind fun r => φ (r.party i)) = if k = K i ∧ k < u.1.1.length then
      (u.2[0]?).bind fun r => φ (r.party i) else ((u.1.1.map Run.run)[k]?).bind fun r => φ (r.party i) := by
  by_cases hi : i = c
  · simp [h₀ hi]
  rw [List.getElem?_map, List.getElem?_map]
  rcases e : s[k]? with _ | r
  · rw [if_neg fun x => (n.1.1 ▸ List.getElem?_eq_none_iff.1 e).not_gt x.2, n.1.none e]
  have lt := (List.getElem?_eq_some_iff.1 e).1
  split_ifs with x
  · obtain ⟨rfl, -⟩ := x
    obtain ⟨W, a, b⟩ := n.2 ((low_le hi).trans_lt lt)
    obtain ⟨-, -, -, b₁, b₂⟩ := b i hi
    rw [a]
    show φ (r.run.party i) = φ (W.party i)
    by_cases z : (r.run.party i).stage = 0
    · rw [(l.seeded i hi r e).2 z, b₂ fun r' e' => Option.some.inj (e.symm.trans e') ▸ z, h₁ _ (Nat.zero_le _) rfl, h₁ _ le_rfl rfl]
    · rw [(b₁ r e).2 z]
  · obtain ⟨r', e', -, al⟩ := n.1.get e
    rw [e']
    show φ (r.run.party i) = φ (r'.run.party i)
    rw [((al i hi).2.2.2 fun y => x ⟨y, n.1.1 ▸ lt⟩).1]
variable [Fintype Yb] [Nonempty Yb]
theorem step_oracle (n : Near c K w s u) (x) : InStep c C nm Mac F expandA dg K w (.inl x) s u := by
  refine .inl ?_
  simp only [hostOn, sideOn, alone, Functor.map_map]
  exact Lock.all _ fun _ => ⟨rfl, n⟩
theorem step_start (l : Left c K w s) (r : Right c K w u) (n : Near c K w s u) (ρ) :
    InStep c C nm Mac F expandA dg K w (.inr (.start ρ)) s u := by
  have twins (v : Draws κ) := n.1.append (u := ⟨started ρ (planted c K w s.length v), blank ρ⟩) (u' := ⟨started ρ v, blank ρ⟩) rfl
    (alike_start _ ρ v)
  unfold InStep
  by_cases hl : u.1.1.length = low c K
  · rw [start_low C nm Mac F expandA dg ρ hl (r.before hl.le)]
    simp only [hostOn, alone, plant, Functor.map_map]
    exact .inl (Lock.all _ fun v => ⟨trivial, twins v, fun _ =>
      ⟨_, rfl, (greeted_tied ρ (n.1.1.symm.trans hl).le).append (fun _ _ _ => rfl) _⟩⟩)
  simp only [hostOn, sideOn, if_neg hl, alone, plant, Functor.map_map]
  by_cases lt : low c K < s.length
  swap
  · exact .inl (Lock.all _ fun v => ⟨trivial, twins v, fun x => by
      have := n.1.1
      rw [List.length_append, List.length_singleton] at x
      omega⟩)
  obtain ⟨W, a, b⟩ := n.2 lt
  by_cases ro : ∀ i ≠ c, K i = s.length → ρ = W.roles
  · exact .inl (Lock.all _ fun v => ⟨trivial, twins v, fun _ => ⟨W, a, b.append ro _⟩⟩)
  simp only [not_forall] at ro
  obtain ⟨i, hi, x, ne⟩ := ro
  have h : K (third i c) < s.length := (low_eq hi (x ▸ lt)).trans_lt lt
  have br : Broken c K w (s.map Run.note ++ [blank ρ]) :=
    broken_start hi (x.trans (List.length_map _).symm) (at_note (List.getElem?_eq_getElem h)) fun y =>
      ne (y.symm.trans ((b _ (third_facts i c hi).1).2.2.2.1 _ (List.getElem?_eq_getElem h)).1)
  refine .inr ⟨leaves_map _ (leaves_all (fun v => ?_) _), leaves_map _ (leaves_all (fun v => ?_) _)⟩
  · simpa only [List.map_append, List.map_singleton] using br
  · simpa only [List.map_append, List.map_singleton, n.1.notes] using br
theorem step_share (l : Left c K w s) (n : Near c K w s u) (k i) : InStep c C nm Mac F expandA dg K w (.inr (.share k i)) s u := by
  have form (t : Wired G κ Yb L) (k : ℕ) :
      shareOf c t k i = (t[k]?).bind fun r => if i = c then none else (r.party i).kept := by
    unfold shareOf
    split <;> simp
  have e := read_eq l n k i (fun st => if i = c then none else st.kept) (fun x _ => if_pos x) fun _ _ x => by simp [x]
  refine .inl ?_
  simp only [hostOn, sideOn, alone, map_pure, form]
  split_ifs at e ⊢ <;> exact Lock.pure ⟨e, n⟩
theorem step_batch (l : Left c K w s) (n : Near c K w s u) (k i p x) :
    InStep c C nm Mac F expandA dg K w (.inr (.batch k i p x)) s u := by
  have e := read_eq l n k i (fun st => if i = c ∨ p = i ∨ st.kept.isNone then none else some (F (st.keys p) (.inl x)).1.1)
    (fun x _ => if_pos (.inl x)) fun _ _ x => if_pos (by simp [x])
  refine .inl ?_
  simp only [hostOn, sideOn, alone, map_pure]
  by_cases y : k = K i ∧ k < u.1.1.length
  · rw [if_pos y] at e ⊢; exact Lock.pure ⟨e, n⟩
  · rw [if_neg y] at e ⊢; exact Lock.pure ⟨e, n⟩
theorem step_link (l : Left c K w s) (n : Near c K w s u) (k i) : InStep c C nm Mac F expandA dg K w (.inr (.link k i)) s u := by
  have e := read_eq l n k i (fun st => if i ≠ c ∧ 3 ≤ st.stage then some (st.sid, st.keys (third i c)) else none)
    (fun x _ => if_neg fun y => y.1 x) fun _ x _ => if_neg fun y => by omega
  refine .inl ?_
  simp only [hostOn, sideOn, alone, map_pure]
  by_cases y : k = K i ∧ k < u.1.1.length
  · rw [if_pos y] at e ⊢; exact Lock.pure ⟨e, n⟩
  · rw [if_neg y] at e ⊢; exact Lock.pure ⟨e, n⟩
theorem step_opens (n : Near c K w s u) (k i) : InStep c C nm Mac F expandA dg K w (.inr (.opens k i)) s u := by
  unfold InStep
  simp only [hostOn, sideOn, alone]
  rcases e : s[k]? with _ | r
  · rw [n.1.none e]
    exact .inl (Lock.pure ⟨rfl, n⟩)
  obtain ⟨r', e', no, al⟩ := n.1.get e
  rw [e']
  by_cases hi : i = c
  · simp only [if_pos hi]
    exact .inl (Lock.pure ⟨rfl, n⟩)
  simp only [if_neg hi]
  by_cases x : k = K i
  · subst x
    exact .inr ⟨broken_opens hi e, broken_opens hi e'⟩
  obtain ⟨p, q⟩ := (al i hi).2.2.2 x
  exact .inl (Lock.pure ⟨by rw [p, q], n.set (v := openAt r i) (v' := openAt r' i) e (by simp only [openAt, no]) al rfl
    fun _ _ _ => ⟨rfl, rfl⟩⟩)
theorem step_outside (n : Near c K w s u) {k i} (h : k ≠ K i ∨ i = c ∨ ∀ r, s[k]? = some r → (r.run.party i).done)
    (bad peer d src xs) : InStep c C nm Mac F expandA dg K w (.inr (.deliver k i bad peer d src xs)) s u := by
  refine .inl ?_
  simp only [hostOn, sideOn, alone]
  rcases e : s[k]? with _ | r
  · rw [n.1.none e]
    exact Lock.pure ⟨rfl, n⟩
  obtain ⟨r', e', no, al⟩ := n.1.get e
  have dn : (i = c ∨ (r'.run.party i).done) ↔ (i = c ∨ (r.run.party i).done) :=
    or_congr_right' fun hi => by rw [PState.done, PState.done, (al i hi).2.1, (al i hi).2.2.1]
  rw [e']
  dsimp only
  rw [if_pos (h.imp_right fun x => dn.2 (x.imp_right fun y => y r e))]
  by_cases g : i = c ∨ (r.run.party i).done
  · rw [if_pos g, if_pos (dn.2 g)]
    exact Lock.pure ⟨rfl, n⟩
  rw [if_neg g, if_neg (mt dn.1 g)]
  have hi : i ≠ c := fun x => g (.inl x)
  have hk : k ≠ K i := h.resolve_right fun x => g (x.imp_right fun y => y r e)
  obtain ⟨p, q⟩ := (al i hi).2.2.2 hk
  have same : moves c C nm Mac F expandA u.1.1 r' i bad peer d src xs = moves c C nm Mac F expandA s r i bad peer d src xs := by
    simp only [moves, given, inboxOf, p, q, n.1.checks no, n.1.named hi, Bool.false_eq_true, false_and, if_false]
  simp only [same, map_bind, mark_eq, Functor.map_map, p, no, n.1.checks no]
  refine Lock.same (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun y _ => Lock.all _ fun z => ⟨rfl, ?_⟩
  refine n.set e rfl (al.after hi hk _ _) (noteAfter_roles ..) fun j _ x => ?_
  have ne : j ≠ i := fun a => hk (a ▸ x)
  exact ⟨after_party_ne _ ne _ _, congrFun (after_sent_ne _ ne ..) _⟩
end Nunatak.Engine.Keygen.Bind
