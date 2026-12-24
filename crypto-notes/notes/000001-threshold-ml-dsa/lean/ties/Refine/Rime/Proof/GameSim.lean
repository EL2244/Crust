import Refine.Rime.Proof.GameSteps
/-! # The relation between the game on the code and the model's game behind the front -/
noncomputable section
namespace Rime.Tie
variable [Form]
set_option linter.unusedSectionVars false
open Classical Function Aeneas Aeneas.Std Result Rust rime Rime.Encoding Rime.Masked
open Common hiding fixed
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {α β γ : Type}

/-! ## Three lists that match place by place -/
def Rel3 (P : α → β → γ → Prop) (a : List α) (b : List β) (d : List γ) : Prop :=
  a.length = b.length ∧ d.length = b.length ∧ ∀ (n : ℕ) x y z, a[n]? = some x → b[n]? = some y → d[n]? = some z → P x y z
section
variable {P P' : α → β → γ → Prop} {a : List α} {b : List β} {d : List γ}
theorem Rel3.cases (h : Rel3 P a b d) (n : ℕ) : (a[n]? = none ∧ b[n]? = none ∧ d[n]? = none) ∨
    ∃ x y z, a[n]? = some x ∧ b[n]? = some y ∧ d[n]? = some z ∧ P x y z := by
  obtain ⟨h1, h2, h3⟩ := h
  by_cases l : n < b.length
  · exact .inr ⟨a[n]'(by omega), b[n], d[n]'(by omega), by simp, by simp, by simp, h3 n _ _ _ (by simp) (by simp) (by simp)⟩
  · exact .inl ⟨by simp; omega, by simp; omega, by simp; omega⟩
theorem Rel3.mono (h : Rel3 P a b d) (hP : ∀ x y z, P x y z → P' x y z) : Rel3 P' a b d :=
  ⟨h.1, h.2.1, fun n x y z e1 e2 e3 => hP _ _ _ (h.2.2 n x y z e1 e2 e3)⟩
theorem Rel3.append (h : Rel3 P a b d) {x y z} (hP : P x y z) : Rel3 P (a ++ [x]) (b ++ [y]) (d ++ [z]) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simp [h1], by simp [h2], fun n x' y' z' e1 e2 e3 => ?_⟩
  by_cases l : n < b.length
  · rw [List.getElem?_append_left (by omega)] at e1 e2 e3; exact h3 n _ _ _ e1 e2 e3
  · rw [List.getElem?_append_right (by omega)] at e1 e2 e3
    rw [h1] at e1; rw [h2] at e3
    cases hn : n - b.length <;> simp_all
theorem Rel3.set (h : Rel3 P a b d) (m : ℕ) {x y z} (hP : P x y z) : Rel3 P (a.set m x) (b.set m y) (d.set m z) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simp [h1], by simp [h2], fun n x' y' z' e1 e2 e3 => ?_⟩
  by_cases e : m = n
  · subst e; simp only [List.getElem?_set_self', Option.map_eq_map, Option.map_eq_some_iff] at e1 e2 e3
    obtain ⟨_, -, rfl⟩ := e1; obtain ⟨_, -, rfl⟩ := e2; obtain ⟨_, -, rfl⟩ := e3; exact hP
  · rw [List.getElem?_set_ne e] at e1 e2 e3; exact h3 n _ _ _ e1 e2 e3
theorem Rel3.set_last (h : Rel3 P a b d) (m : ℕ) {z} (hP : ∀ x y, a[m]? = some x → b[m]? = some y → P x y z) : Rel3 P a b (d.set m z) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, by simp [h2], fun n x' y' z' e1 e2 e3 => ?_⟩
  by_cases e : m = n
  · subst e; simp only [List.getElem?_set_self', Option.map_eq_map, Option.map_eq_some_iff] at e3
    obtain ⟨_, -, rfl⟩ := e3; exact hP _ _ e1 e2
  · rw [List.getElem?_set_ne e] at e3; exact h3 n _ _ _ e1 e2 e3
end

/-! ## States under handles -/
/-- The code keeps x under a handle where the model keeps y and the front has not marked the handle. -/
def Slot (x : Option α) (y : Option β) (dropped : Bool) (P : α → β → Prop) : Prop :=
  match x with | some x => dropped = false ∧ ∃ y' ∈ y, P x y' | none => y = none ∨ dropped = true
theorem Slot.mono {x : Option α} {y : Option β} {b} {P P' : α → β → Prop} (h : Slot x y b P) (hP : ∀ x y, P x y → P' x y) :
    Slot x y b P' := by
  cases x with
  | none => exact h
  | some x => obtain ⟨h1, y', h2, h3⟩ := h; exact ⟨h1, y', h2, hP _ _ h3⟩
/-- All handles of one kind. -/
def Slots (x : Dig → Option α) (y : Dig → Option β) (dropped : Dig → Bool) (P : Dig → α → β → Prop) : Prop :=
  ∀ hd, Slot (x hd) (y hd) (dropped hd) (P hd)
section
variable {x : Dig → Option α} {y : Dig → Option β} {b : Dig → Bool} {P : Dig → α → β → Prop} (h : Slots x y b P) (hd : Dig)
include h
theorem Slots.both : Slots (update x hd none) (update y hd none) b P := fun k => by
  by_cases e : k = hd
  · subst e; simp [Slot]
  · simpa [update_of_ne e] using h k
theorem Slots.drop : Slots (update x hd none) y (update b hd true) P := fun k => by
  by_cases e : k = hd
  · subst e; simp [Slot]
  · simpa [update_of_ne e] using h k
theorem Slots.put {u w} (hP : P hd u w) : Slots (update x hd (some u)) (update y hd (some w)) (update b hd false) P := fun k => by
  by_cases e : k = hd
  · subst e; simp [Slot, hP]
  · simpa [update_of_ne e] using h k
theorem Slots.swap {u w} (hP : Slot u w (b hd) (P hd)) : Slots (update x hd u) (update y hd w) b P := fun k => by
  by_cases e : k = hd
  · subst e; simpa only [update_self] using hP
  · simpa [update_of_ne e] using h k
theorem Slots.mark (e : x hd = none) : Slots x y (update b hd true) P := by
  have := h.drop hd; rwa [← e, update_eq_self] at this
end
def flagged (f : Dig → Bool) (hd : Dig) : Option Unit := if f hd then some () else none
theorem flagged_update (f : Dig → Bool) (hd : Dig) (b : Bool) :
    flagged (update f hd b) = update (flagged f) hd (if b then some () else none) := by
  funext k; by_cases e : k = hd
  · subst e; simp [flagged]
  · simp [flagged, update_of_ne e]

variable [X : rime.Ext] (O : Oracles φ κ) (D : Description (G φ κ) → Slice U8) (L : Description (G φ κ) → Links φ κ)
/-- What the claims on calls give for each description that the game accepts. -/
def Meets : Prop := ∀ p, Names p → slice (paramsBytes (wire φ κ) p) = ok (D p) ∧ Keys O p (D p) (L p) ∧
  ∀ x g a st, (L p).signer x g a → Signs O (L p) x g a st
omit X
/-- P holds for the named description and the model's process n. -/
def At (m : Model.State ρ (φ.world κ)) (n : ℕ) (P : Links φ κ → Group (G φ κ) → Held (G φ κ) → Prop) : Prop :=
  ∃ p ∈ m.description, ∃ y ∈ m.processes[n]?, P (L p) y.1 y.2
structure KeptIs (m : Model.State ρ (φ.world κ)) (n : ℕ) (k : Kept φ κ) (st : Model.Store ρ (φ.world κ)) (b : ℕ → Dig → Bool)
    (sg : Dig → Option (SignerSet (G φ κ))) : Prop where
  offered : Slots k.offered (flagged st.offered) (b 0) fun hd o _ => At L m n fun R g a => R.offer g a o hd
  committed : Slots k.committed st.committed (b 1) fun hd c v => At L m n fun R g a => R.committed g a c hd v
  revealed : Slots k.revealed st.revealed (b 2) fun hd z y => y.2 = z.2 ∧ sg hd = some z.2.S ∧ At L m n fun R g a => R.revealed g a z.1 hd y
def RunIs (m : Model.State ρ (φ.world κ)) (x : Fin ρ.n × Option keygen.KeyGen) (y : Fin ρ.n × Option (Run (G φ κ))) (z : Fin ρ.n × ℕ) : Prop :=
  x.1 = y.1 ∧ z.1 = y.1 ∧ ∃ p ∈ m.description, match x.2, y.2 with
    | some a, some a' => (L p).run y.1 (m.seed y.1) a a' ∧ z.2 = roundOf a'
    | none, none => True
    | _, _ => False
def ProcessIs (m : Model.State ρ (φ.world κ)) (x : session.Signer × Fin ρ.n × Group (G φ κ)) (y : Group (G φ κ) × Held (G φ κ))
    (z : Fin ρ.n) : Prop := x.2.1 = y.2.i ∧ x.2.2 = y.1 ∧ z = y.2.i ∧ ∃ p ∈ m.description, (L p).signer x.1 y.1 y.2
/-- The notes that the win reads: all, but for answers under the option of wanted attempts. -/
def read (x : Note (G φ κ)) : Bool := Form.mode ≠ .wanted || !(x matches .answer ..)
def heard (l : Model.Log ρ (φ.world κ)) : Model.Log ρ (φ.world κ) := l.filter fun x => read x.2.2
/-- The states that wait for Respond, and the responses that the front holds for them. -/
def HeldIs (m : Model.State ρ (φ.world κ)) (n : ℕ) (x : Dig → Option session.Flagged) (y : Dig → Option (Fin ρ.K → Option (Vec 5 Fq))) : Prop :=
  Slots x y (fun _ => false) fun hd c z => At L m n fun R g a => R.flagged g a c hd z
structure Sim (Z : Finset (Fin ρ.n)) (vk : Model.Keys ρ (φ.world κ)) (s : State φ κ) (f : Front φ κ) (m : Model.State ρ (φ.world κ)) : Prop where
  alive : s.crashed = false
  seed : s.seed = m.seed
  vk1 : s.vk = vk
  vk2 : m.vk = vk
  keys : ∀ j ∉ κ.C, φ.made (hk O (.identity (m.seed j))) ∧ vk j = some (φ.pub (hk O (.identity (m.seed j))))
  desc : s.description = m.description
  desc' : f.description = m.description
  names : ∀ p ∈ m.description, Names p ∧ ∀ j ∉ κ.C, j ∉ Z → vk j = some (p.keys j)
  log : heard s.log = heard m.log
  runs : Rel3 (RunIs L m) s.runs m.runs f.runs
  processes : Rel3 (ProcessIs L m) s.processes m.processes f.processes
  kept : ∀ n, KeptIs L m n (s.kept n) (m.kept n) (f.dropped n) (f.signers n)
  held : ∀ n, HeldIs L m n (s.kept n).flagged (f.held n)
variable {O L}
theorem At.mono {m m' : Model.State ρ (φ.world κ)} {n P} (h : At L m n P) (hd : ∀ p ∈ m.description, p ∈ m'.description)
    (hp : ∀ y ∈ m.processes[n]?, y ∈ m'.processes[n]?) : At L m' n P := by
  obtain ⟨p, h1, y, h2, h3⟩ := h; exact ⟨p, hd p h1, y, hp y h2, h3⟩
theorem KeptIs.mono {m m' : Model.State ρ (φ.world κ)} {n k st b sg} (h : KeptIs L m n k st b sg)
    (hd : ∀ p ∈ m.description, p ∈ m'.description) (hp : ∀ y ∈ m.processes[n]?, y ∈ m'.processes[n]?) : KeptIs L m' n k st b sg :=
  ⟨fun hd' => (h.1 hd').mono fun _ _ a => a.mono hd hp, fun hd' => (h.2 hd').mono fun _ _ a => a.mono hd hp,
    fun hd' => (h.3 hd').mono fun _ _ a => ⟨a.1, a.2.1, a.2.2.mono hd hp⟩⟩
theorem HeldIs.mono {m m' : Model.State ρ (φ.world κ)} {n x y} (h : HeldIs L m n x y)
    (hd : ∀ p ∈ m.description, p ∈ m'.description) (hp : ∀ y ∈ m.processes[n]?, y ∈ m'.processes[n]?) : HeldIs L m' n x y :=
  fun hd' => (h hd').mono fun _ _ a => a.mono hd hp
theorem At.get {m : Model.State ρ (φ.world κ)} {n P p g a} (h : At L m n P) (hp : m.description = some p)
    (hy : m.processes[n]? = some (g, a)) : P (L p) g a := by
  obtain ⟨p', h1, y, h2, h3⟩ := h
  rw [hp] at h1; rw [hy] at h2; cases h1; cases h2; exact h3
/-- A step of process n that changes its stores and the log alone. -/
theorem Sim.move {Z vk s f m} (h : Sim O L Z vk s f m) (n gid i l l') {k st} {f' : Front φ κ} (e1 : f'.description = f.description)
    (e2 : f'.runs = f.runs) (e3 : f'.processes = f.processes) (e4 : ∀ n' ≠ n, f'.dropped n' = f.dropped n' ∧ f'.signers n' = f.signers n')
    (hk : KeptIs L m n k st (f'.dropped n) (f'.signers n)) (e5 : ∀ n' ≠ n, f'.held n' = f.held n') (hh : HeldIs L m n k.flagged (f'.held n))
    (hl : l.filter read = l'.filter read) : Sim O L Z vk (s.note n k gid i l) f' (after m n gid i st l') :=
  { h with
    desc' := e1.trans h.desc'
    log := by
      have e (u : List (Note (G φ κ))) : (u.map (gid, i, ·)).filter (fun x => read x.2.2) = (u.filter read).map (gid, i, ·) := by
        rw [List.filter_map]; rfl
      have := h.log
      simp only [State.note, after, heard, List.filter_append, e, hl] at this ⊢; rw [this]
    runs := e2 ▸ h.runs, processes := e3 ▸ h.processes
    kept := fun n' => by
      by_cases e : n' = n
      · subst e; simp only [State.note, after, update_self]; exact hk.mono (fun _ a => a) fun _ a => a
      · simp only [State.note, after, update_of_ne e, e4 n' e]; exact (h.kept n').mono (fun _ a => a) fun _ a => a
    held := fun n' => by
      by_cases e : n' = n
      · subst e; simp only [State.note, update_self]; exact hh
      · simp only [State.note, update_of_ne e, e5 n' e]; exact h.held n' }
theorem Sim.step {Z vk s f m} (h : Sim O L Z vk s f m) (n gid i l) {k st} {f' : Front φ κ} (e1 : f'.description = f.description)
    (e2 : f'.runs = f.runs) (e3 : f'.processes = f.processes) (e4 : ∀ n' ≠ n, f'.dropped n' = f.dropped n' ∧ f'.signers n' = f.signers n')
    (hk : KeptIs L m n k st (f'.dropped n) (f'.signers n)) (e5 : f'.held = f.held := by rfl) (e6 : k.flagged = (s.kept n).flagged := by rfl) :
    Sim O L Z vk (s.note n k gid i l) f' (after m n gid i st l) :=
  h.move n gid i l l e1 e2 e3 e4 hk (fun _ _ => by rw [e5]) (by rw [e5, e6]; exact h.held n) rfl
theorem after_nil (m : Model.State ρ (φ.world κ)) (n gid i) : after m n gid i (m.kept n) [] = m := by simp [after]
theorem note_nil (s : State φ κ) (n gid i) : s.note n (s.kept n) gid i [] = s := by simp [State.note]
theorem mark_other (f : Front φ κ) (n j hd b) : ∀ n' ≠ n, (f.mark n j hd b).dropped n' = f.dropped n' ∧ (f.mark n j hd b).signers n' = f.signers n' :=
  fun _ e => ⟨update_of_ne e .., rfl⟩
theorem mark_self (f : Front φ κ) (n j hd b) : (f.mark n j hd b).dropped n = update (f.dropped n) j (update (f.dropped n j) hd b) :=
  update_self ..
theorem hold_self (f : Front φ κ) (n hd z) : (f.hold n hd z).held n = update (f.held n) hd (z.filter fun _ => Form.mode = .flags) :=
  update_self ..
theorem hold_other (f : Front φ κ) (n hd z) : ∀ n' ≠ n, (f.hold n hd z).held n' = f.held n' := fun _ e => update_of_ne e ..
/-- The front marks a handle under which the code keeps nothing. -/
theorem Sim.mark {Z vk s f m} (h : Sim O L Z vk s f m) (n j hd) (h0 : j = 0 → (s.kept n).offered hd = none)
    (h1 : j = 1 → (s.kept n).committed hd = none) (h2 : j = 2 → (s.kept n).revealed hd = none) : Sim O L Z vk s (f.mark n j hd true) m := by
  refine { h with desc' := h.desc', runs := h.runs, processes := h.processes, held := h.held, kept := fun n' => ?_ }
  by_cases e : n' = n
  · subst e
    have k := h.kept n'
    rw [mark_self]
    refine ⟨?_, ?_, ?_⟩
    · by_cases c : j = 0
      · subst c; rw [update_self]; exact k.1.mark hd (h0 rfl)
      · rw [update_of_ne (Ne.symm c)]; exact k.1
    · by_cases c : j = 1
      · subst c; rw [update_self]; exact k.2.mark hd (h1 rfl)
      · rw [update_of_ne (Ne.symm c)]; exact k.2
    · by_cases c : j = 2
      · subst c; rw [update_self]; exact k.3.mark hd (h2 rfl)
      · rw [update_of_ne (Ne.symm c)]; exact k.3
  · rw [(mark_other f n j hd true n' e).1, (mark_other f n j hd true n' e).2]; exact h.kept n'
/-- A process without a model process keeps nothing. -/
theorem Sim.empty {Z vk s f m} (h : Sim O L Z vk s f m) {n} (e : m.processes[n]? = none) (hd : Dig) :
    (s.kept n).offered hd = none ∧ (s.kept n).committed hd = none ∧ (s.kept n).revealed hd = none := by
  have no {P} : ¬ At L m n P := fun ⟨_, _, _, h2, _⟩ => by rw [e] at h2; cases h2
  have k := h.kept n
  refine ⟨?_, ?_, ?_⟩
  · cases c : (s.kept n).offered hd; rfl; have := k.1 hd; rw [c] at this; exact (no this.2.choose_spec.2).elim
  · cases c : (s.kept n).committed hd; rfl; have := k.2 hd; rw [c] at this; exact (no this.2.choose_spec.2).elim
  · cases c : (s.kept n).revealed hd; rfl; have := k.3 hd; rw [c] at this; exact (no this.2.choose_spec.2.2.2).elim
theorem decode_some {P : α → Prop} {y} (h : decode P = some y) : P y := by
  unfold decode at h; split at h
  · cases h; exact Exists.choose_spec ‹_›
  · cases h
theorem decode_none {P : α → Prop} (h : decode P = none) (y) : ¬ P y := fun a => by
  unfold decode at h; rw [dif_pos ⟨y, a⟩] at h; cases h
theorem reply_none {i n b} (h : decode (ReadsReply (φ := φ) (κ := κ) i n b) = none) (y : Reply (G φ κ)) :
    ¬ (Fits i n y ∧ replyBytes i y = b) := fun a => by
  cases y with
  | three e x =>
    refine decode_none h (.three e fun j => if j ∈ below (G := G φ κ) i then x j else ((0 : B 1568), [])) ⟨⟨⟨a.1.1, a.1.2.1, fun j hj => ?_⟩, ?_⟩, ?_⟩
    · simp only [if_pos hj]; exact a.1.2.2 j hj
    · rw [← a.2]; exact congrArg (_ ++ ·) (List.flatMap_congr fun j hj => congrArg parcelBytes (if_pos hj))
    · rintro _ _ ⟨⟩ j hj; exact if_neg hj
  | _ => exact decode_none h _ ⟨a, nofun⟩
theorem reveal_none {i b} (h : decode (ReadsReveal (φ := φ) (κ := κ) i b) = none) (y) : ¬ IsReveal (φ := φ) (κ := κ) i b y := fun a => by
  cases y with
  | reveal hd S cms sum ctx msg =>
    refine decode_none h (.reveal hd S (fun j => if j ∈ S.1 then cms j else 0) sum ctx msg) ⟨⟨a.1, a.2.1, a.2.2.trans ?_⟩, ?_⟩
    · unfold revealBytes; congr 5; funext j; exact (if_pos j.2).symm
    · rintro _ _ _ _ _ _ ⟨⟩ j hj; exact if_neg hj
  | _ => exact a
theorem sign_none {hd S b} (h : decode (ReadsSign (φ := φ) (κ := κ) hd S b) = none) (y) : ¬ IsSign hd S b y := fun a => by
  refine decode_none h (fun j => if j ∈ S.1 then y.1 j else 0, if Form.mode = .wanted then y.2 else fun _ => true)
    ⟨a.trans ?_, fun j hj => if_neg hj, fun e => if_neg e⟩
  refine congrArg₂ (· ++ ·) (congrArg (hd.bytes ++ ·) (List.flatMap_congr fun j hj => ?_)) (by split <;> rfl)
  exact congrArg B.bytes (if_pos (by simpa [listOf] using hj)).symm
theorem returned_ok (x : α) : returned (ok x) = some x := by
  have e : ∃ y, (ok x : Result α) = ok y := ⟨x, rfl⟩
  simp only [returned, decode, dif_pos e]; exact congrArg some (Result.ok_injective e.choose_spec).symm
theorem key_arr (k : Key) : key (arr 32#usize k) = k := fixed_arr 32#usize k
theorem seed_arr (k : Seed) : seed (arr 48#usize k) = k := fixed_arr 48#usize k
omit [Form] in
theorem dig_arr (k : Dig) : dig (arr 64#usize k) = k := fixed_arr 64#usize k
omit [Form] in
/-- Under the own key, the approval of the other values decides. -/
theorem own_key {P A B C : Prop} {_ : Decidable (¬ (P ∧ A))} [Decidable (¬ A)] (p : P) (h : if ¬ (P ∧ A) then B else C) :
    if ¬ A then B else C := by
  by_cases a : A
  · rw [if_neg (not_not.2 a)]; rwa [if_neg (not_not.2 ⟨p, a⟩)] at h
  · rw [if_pos a]; rwa [if_pos fun w => a w.2] at h
theorem slice_ok (b : Bytes) (h : b.length ≤ Usize.max) : ∃ d, slice b = ok d ∧ bytes d.val = b := by
  obtain ⟨v, e, hv⟩ := WP.spec_imp_exists (vec_spec b h)
  exact ⟨v.deref, by rw [slice, e, map_eq_pure_bind, bind_tc_ok]; rfl, by simpa [alloc.vec.Vec.deref] using hv⟩
end Rime.Tie
