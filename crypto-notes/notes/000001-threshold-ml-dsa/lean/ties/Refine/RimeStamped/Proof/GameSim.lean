import Refine.RimeStamped.Proof.GameModel
/-! # The relation between the game on the code and the model's game behind the front -/
noncomputable section
namespace Rime.Mldsa87.StampedTie
attribute [local instance] plainForm someShown
open Classical Function Aeneas Aeneas.Std Result Rust rime Rime.Mldsa87.Encoding
open Common hiding fixed
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {α β : Type}

/-! ## States under handles -/
/-- Both sides keep a state under each handle, or neither does. -/
def Both (x : Dig → Option α) (y : Dig → Option β) (P : Dig → α → β → Prop) : Prop :=
  ∀ hd, (x hd = none ∧ y hd = none) ∨ ∃ a ∈ x hd, ∃ b ∈ y hd, P hd a b
section
variable {x : Dig → Option α} {y : Dig → Option β} {P P' : Dig → α → β → Prop} (h : Both x y P)
include h
theorem Both.mono (hP : ∀ hd a b, P hd a b → P' hd a b) : Both x y P' := fun hd =>
  (h hd).imp id fun ⟨a, h1, b, h2, h3⟩ => ⟨a, h1, b, h2, hP _ _ _ h3⟩
theorem Both.drop (hd : Dig) : Both (update x hd none) (update y hd none) P := fun j => by
  by_cases e : j = hd
  · subst e; exact .inl ⟨update_self .., update_self ..⟩
  · rw [update_of_ne e, update_of_ne e]; exact h j
theorem Both.put (hd : Dig) {a b} (hP : ∀ j a b, j ≠ hd → P j a b → P' j a b) (n : P' hd a b) :
    Both (update x hd (some a)) (update y hd (some b)) P' := fun j => by
  by_cases e : j = hd
  · subst e; exact .inr ⟨a, update_self .., b, update_self .., n⟩
  · rw [update_of_ne e, update_of_ne e]; exact (h j).imp id fun ⟨a, h1, b, h2, h3⟩ => ⟨a, h1, b, h2, hP _ _ _ e h3⟩
theorem Both.none {hd} (e : x hd = none) : y hd = none := (h hd).elim And.right fun ⟨_, a, _⟩ => by rw [e] at a; cases a
theorem Both.some {hd a} (e : x hd = some a) : ∃ b, y hd = some b ∧ P hd a b :=
  (h hd).elim (fun c => by rw [e] at c; cases c.1) fun ⟨_, h1, b, h2, h3⟩ => by rw [e] at h1; cases h1; exact ⟨b, h2, h3⟩
end

variable [X : rime.Ext] (O : Oracles φ κ) (D : Description (G φ κ) → Slice U8) (L : Description (G φ κ) → Links φ κ)
/-- The claims on calls, with a choice of bytes and relations for each description. -/
def Meets : Prop := ∀ p, Names p → slice (paramsBytes (wire φ κ) p) = ok (D p) ∧ Keys O p (D p) (L p) ∧
  ∀ x g a, (L p).signer x g a → Signs O (L p) x g a
omit X
/-- P holds for the named description and the model's process n. -/
def At (m : Model.State ρ (φ.world87 κ)) (n : ℕ) (P : Links φ κ → Group (G φ κ) → Held (G φ κ) → Prop) : Prop :=
  ∃ p ∈ m.description, ∃ y ∈ m.processes[n]?, P (L p) y.1 y.2
structure KeptIs (m : Model.State ρ (φ.world87 κ)) (n : ℕ) (k : Kept φ κ) (st : Model.Store ρ (φ.world87 κ))
    (c r : Dig → Option (SignerSet (G φ κ))) : Prop where
  offered : Both k.offered (flagged st.offered) fun hd o _ => At L m n fun R g a => R.offer g a o hd
  drawn : Both k.drawn st.drawn fun hd x y => y.u = hd ∧ y.S = x.2 ∧ c hd = some x.2 ∧ At L m n fun R g a => R.drawn g a x.1 y
  bound : Both k.bound st.bound fun hd x y => y.1.u = hd ∧ y.1.S = x.2.1 ∧ y.2 = x.2.2 ∧ r hd = some x.2.1 ∧
    At L m n fun R g a => R.bound g a x.1 y.1 y.2
def RunIs (m : Model.State ρ (φ.world87 κ)) (x : Fin ρ.n × Option keygen.KeyGen) (y : Fin ρ.n × Option (Run (G φ κ))) (z : Fin ρ.n × ℕ) : Prop :=
  x.1 = y.1 ∧ z.1 = y.1 ∧ ∃ p ∈ m.description, match x.2, y.2 with
    | some a, some a' => (L p).run y.1 (m.seed y.1) a a' ∧ z.2 = roundOf a'
    | none, none => True
    | _, _ => False
def ProcessIs (m : Model.State ρ (φ.world87 κ)) (x : session.Signer × Fin ρ.n × Group (G φ κ)) (y : Group (G φ κ) × Held (G φ κ))
    (z : Fin ρ.n) : Prop := x.2.1 = y.2.i ∧ x.2.2 = y.1 ∧ z = y.2.i ∧ ∃ p ∈ m.description, (L p).signer x.1 y.1 y.2
/-- The model's notes are among the code's, and are the same where the coin ends no session. -/
def Among (φ : Fns) (ρ : Row) (l' l : List α) : Prop := l'.Sublist l ∧ (Stays φ ρ → l' = l)
theorem Among.refl (l : List α) : Among φ ρ l l := ⟨.refl _, fun _ => rfl⟩
structure Sim (vk : Model.Keys ρ (φ.world87 κ)) (s : State φ κ) (f : Front φ κ) (m : Model.State ρ (φ.world87 κ)) : Prop where
  (alive : s.crashed = false) (seed : s.seed = m.seed) (vk1 : s.vk = vk) (vk2 : m.vk = vk)
  (keys : ∀ j ∉ κ.C, φ.made (hk O (.identity (m.seed j))) ∧ vk j = some (φ.pub (hk O (.identity (m.seed j)))))
  (desc : s.description = m.description) (desc' : f.description = m.description)
  (names : ∀ p ∈ m.description, Names p ∧ ∀ j ∉ κ.C, vk j = some (p.keys j)) (log : Among φ ρ m.log s.log)
  (runs : Rel3 (RunIs L m) s.runs m.runs f.runs) (processes : Rel3 (ProcessIs L m) s.processes m.processes f.processes)
  (kept : ∀ n, KeptIs L m n (s.kept n) (m.kept n) (f.drawn n) (f.bound n)) (second : s.second = m.log)
variable {O D L} {m : Model.State ρ (φ.world87 κ)} {vk : Model.Keys ρ (φ.world87 κ)} {s : State φ κ} {f : Front φ κ}
theorem At.get {n P p g a} (h : At L m n P) (hp : m.description = some p) (e : m.processes[n]? = some (g, a)) : P (L p) g a := by
  obtain ⟨q, h1, y, h2, h3⟩ := h
  rw [hp] at h1; rw [e] at h2; cases h1; cases h2; exact h3
theorem KeptIs.mono {m' n k st c r} (h : KeptIs L m n k st c r) (h1 : ∀ p ∈ m.description, p ∈ m'.description)
    (h2 : ∀ y ∈ m.processes[n]?, y ∈ m'.processes[n]?) : KeptIs L m' n k st c r :=
  have t {P} : At L m n P → At L m' n P := fun ⟨p, a, y, b, c⟩ => ⟨p, h1 p a, y, h2 y b, c⟩
  ⟨h.1.mono fun _ _ _ => t, h.2.mono fun _ _ _ a => ⟨a.1, a.2.1, a.2.2.1, t a.2.2.2⟩,
    h.3.mono fun _ _ _ a => ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, t a.2.2.2.2⟩⟩
theorem Sim.step (h : Sim O L vk s f m) (n gid i) {l l'} (hl : Among φ ρ l' l) {k st} {c r} (hk : KeptIs L m n k st c r) :
    Sim O L vk (s.note n k gid i l l') { f with drawn := update f.drawn n c, bound := update f.bound n r } (after m n gid i st l') :=
  { h with
    log := ⟨(hl.1.map _).append h.log.1, fun e => by simp only [State.note, after, hl.2 e, h.log.2 e]⟩
    second := by simp only [State.note, after, h.second]
    kept := fun n' => by
      by_cases e : n' = n
      · subst e; simp only [State.note, after, update_self]; exact hk.mono (fun _ a => a) fun _ a => a
      · simp only [State.note, after, update_of_ne e]; exact (h.kept n').mono (fun _ a => a) fun _ a => a }
theorem Sim.same (h : Sim O L vk s f m) (n gid i) {l l'} (hl : Among φ ρ l' l) {k st} (hk : KeptIs L m n k st (f.drawn n) (f.bound n)) :
    Sim O L vk (s.note n k gid i l l') f (after m n gid i st l') := by simpa only [update_eq_self] using h.step n gid i hl hk
theorem Sim.idle (h : Sim O L vk s f m) (n gid i) {st} (e : st = m.kept n) : Sim O L vk s f (after m n gid i st []) := by
  subst e; simpa only [after, update_eq_self, List.map_nil, List.nil_append] using h
/-- A process without a model process keeps nothing. -/
theorem Sim.empty (h : Sim O L vk s f m) {n} (e : m.processes[n]? = none) (hd : Dig) :
    (s.kept n).offered hd = none ∧ (s.kept n).drawn hd = none ∧ (s.kept n).bound hd = none := by
  have no {P} : ¬ At L m n P := fun ⟨_, _, _, h2, _⟩ => by rw [e] at h2; cases h2
  have k := h.kept n
  exact ⟨(k.1 hd).elim And.left fun ⟨_, _, _, _, a⟩ => (no a).elim, (k.2 hd).elim And.left fun ⟨_, _, _, _, a⟩ => (no a.2.2.2).elim,
    (k.3 hd).elim And.left fun ⟨_, _, _, _, a⟩ => (no a.2.2.2.2).elim⟩

/-! ## Readings -/
theorem reply_none {i n b} (h : decode (ReadsReply (φ := φ) (κ := κ) i n b) = none) (y : Reply (G φ κ)) :
    ¬ (Fits i n y ∧ replyBytes i y = b) := fun a => by
  cases y with
  | three e x =>
    refine decode_none h (.three e fun j => if j ∈ below (G := G φ κ) i then x j else ((0 : B 1568), [])) ⟨⟨⟨a.1.1, a.1.2.1, fun j hj => ?_⟩, ?_⟩, ?_⟩
    · simp only [if_pos hj]; exact a.1.2.2 j hj
    · rw [← a.2]; exact congrArg (_ ++ ·) (List.flatMap_congr fun j hj => congrArg parcelBytes (if_pos hj))
    · rintro _ _ ⟨⟩ j hj; exact if_neg hj
  | _ => exact decode_none h _ ⟨a, nofun⟩
theorem head_eq {b : Slice U8} {hd : Dig} {rest : Bytes} (h : bytes b.val = hd.bytes ++ rest) : handle b = hd := by
  rw [handle, fixed, h, fix_append]
theorem bind_none {b : Slice U8} {S : SignerSet (G φ κ)} (h : decode (ReadsBind (handle b) S (bytes b.val)) = none) (u : Dig) (c) :
    bytes b.val ≠ u.bytes ++ listedBytes S c := fun a => by
  obtain rfl := head_eq a
  refine decode_none h ⟨fun j => if j ∈ S.1 then c.cms j else 0, c.total⟩ ⟨a.trans ?_, fun j hj => if_neg hj⟩
  unfold listedBytes; congr 3; funext j; exact (if_pos j.2).symm
theorem ask_none {b : Slice U8} {S : SignerSet (G φ κ)} (h : decode (ReadsAsk (handle b) S (bytes b.val)) = none) (u y) :
    ¬ IsAsk S (bytes b.val) u y := fun a => by
  obtain rfl := head_eq a.2
  refine decode_none h ⟨fun j => if j ∈ S.1 then y.sd j else 0, y.ctr, y.ctx, y.msg⟩ ⟨⟨a.1, a.2.trans ?_⟩, fun j hj => if_neg hj⟩
  unfold askedBytes; congr 4
  exact List.flatMap_congr fun j hj => congrArg B.bytes (if_pos (by simpa [listOf] using hj)).symm
end Rime.Mldsa87.StampedTie
