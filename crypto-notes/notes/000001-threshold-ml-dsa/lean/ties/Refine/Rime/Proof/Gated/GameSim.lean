import Refine.Rime.Proof.Gated.GameSteps
import Refine.Rime.Proof.GameReveal
/-! # Bound sessions: the relation between the two games -/
noncomputable section
namespace Rime.Tie.Gated.Play
variable [Form]
set_option linter.unusedSectionVars false
open Classical Function Aeneas Aeneas.Std Result Rust rime Rime.Encoding
open Common hiding fixed
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {α β γ : Type}
variable [X : rime.Ext] (O : Oracles φ κ) (D : Description (G φ κ) → Slice U8) (L : Description (G φ κ) → Links φ κ)
def Meets : Prop := ∀ p, Names p → slice (paramsBytes (wire φ κ) p) = ok (D p) ∧ Keys O p (D p) (L p) ∧
  ∀ x g a st, (L p).signer x g a → Signs O (L p) x g a st
omit X
def At (m : Table φ κ) (n : ℕ) (P : Links φ κ → Group (G φ κ) → Held (G φ κ) → Prop) : Prop :=
  ∃ p ∈ m.description, ∃ y ∈ m.processes[n]?, P (L p) y.1 (loose y.2)
structure KeptIs (m : Table φ κ) (n : ℕ) (k : Kept φ κ) (l : Dig → Fin ρ.n → Dig) (st : Store φ κ) (b : ℕ → Dig → Bool)
    (sg : Dig → Option (SignerSet (G φ κ))) : Prop where
  offered : Slots k.offered (flagged st.offered) (b 0) fun hd o _ => At L m n fun R g a => R.offer g a o hd
  committed : Slots k.committed st.committed (b 1) fun hd c v => v.2.2 = l hd ∧ At L m n fun R g a => R.stamped g a c hd v
  revealed : Slots k.revealed st.revealed (b 2) fun hd z y => bare y.2 = z.2 ∧ sg hd = some z.2.S ∧ At L m n fun R g a => a.i ∈ y.2.S.1 ∧ R.opened g a z.1 hd y
def RunIs (m : Table φ κ) (x : Fin ρ.n × Option keygen.KeyGen) (y : Fin ρ.n × Option (Run φ κ)) (z : Fin ρ.n × ℕ) : Prop :=
  x.1 = y.1 ∧ z.1 = y.1 ∧ ∃ p ∈ m.description, match x.2, y.2 with
    | some a, some a' => (L p).locked y.1 (m.seed y.1) a a' ∧ z.2 = roundOf a'
    | none, none => True
    | _, _ => False
def ProcessIs (m : Table φ κ) (x : session.Signer × Fin ρ.n × Group (G φ κ)) (y : Group (G φ κ) × BoundSessions.Held (G φ κ))
    (z : Fin ρ.n) : Prop := x.2.1 = y.2.i ∧ x.2.2 = y.1 ∧ z = y.2.i ∧ ∃ p ∈ m.description, (L p).signer x.1 y.1 (loose y.2)
def HeldIs (m : Table φ κ) (n : ℕ) (x : Dig → Option session.Flagged) (y : Dig → Option (Fin ρ.K → Option (Vec 5 Fq))) : Prop :=
  Slots x y (fun _ => false) fun hd c z => At L m n fun R g a => R.flagged g a c hd z
structure Sim (vk : Model.Keys ρ (φ.world κ)) (s : Tie.State φ κ) (l : ℕ → Dig → Fin ρ.n → Dig) (f : Front φ κ) (m : Table φ κ) : Prop where
  alive : s.crashed = false
  seed : s.seed = m.seed
  vk1 : s.vk = vk
  vk2 : m.vk = vk
  keys : ∀ j ∉ κ.C, φ.made (Tie.hk O (.identity (m.seed j))) ∧ vk j = some (φ.pub (Tie.hk O (.identity (m.seed j))))
  desc : s.description = m.description
  desc' : f.description = m.description
  names : ∀ p ∈ m.description, Names p ∧ ∀ j ∉ κ.C, vk j = some (p.keys j)
  log : s.log = m.log
  runs : Rel3 (RunIs L m) s.runs m.runs f.runs
  processes : Rel3 (ProcessIs L m) s.processes m.processes f.processes
  kept : ∀ n, KeptIs L m n (s.kept n) (l n) (m.kept n) (f.dropped n) (f.signers n)
  held : ∀ n, HeldIs L m n (s.kept n).flagged (f.held n)
variable {O L}
theorem At.mono {m m' : Table φ κ} {n P} (h : At L m n P) (hd : ∀ p ∈ m.description, p ∈ m'.description)
    (hp : ∀ y ∈ m.processes[n]?, y ∈ m'.processes[n]?) : At L m' n P := by
  obtain ⟨p, h1, y, h2, h3⟩ := h; exact ⟨p, hd p h1, y, hp y h2, h3⟩
theorem KeptIs.mono {m m' : Table φ κ} {n k l st b sg} (h : KeptIs L m n k l st b sg)
    (hd : ∀ p ∈ m.description, p ∈ m'.description) (hp : ∀ y ∈ m.processes[n]?, y ∈ m'.processes[n]?) : KeptIs L m' n k l st b sg :=
  ⟨fun hd' => (h.1 hd').mono fun _ _ a => a.mono hd hp, fun hd' => (h.2 hd').mono fun _ _ a => ⟨a.1, a.2.mono hd hp⟩,
    fun hd' => (h.3 hd').mono fun _ _ a => ⟨a.1, a.2.1, a.2.2.mono hd hp⟩⟩
theorem HeldIs.mono {m m' : Table φ κ} {n x y} (h : HeldIs L m n x y)
    (hd : ∀ p ∈ m.description, p ∈ m'.description) (hp : ∀ y ∈ m.processes[n]?, y ∈ m'.processes[n]?) : HeldIs L m' n x y :=
  fun hd' => (h hd').mono fun _ _ a => a.mono hd hp
theorem At.get {m : Table φ κ} {n P p g a} (h : At L m n P) (hp : m.description = some p)
    (hy : m.processes[n]? = some (g, holding a)) : P (L p) g a := by
  obtain ⟨p', h1, y, h2, h3⟩ := h
  rw [hp] at h1; rw [hy] at h2; cases h1; cases h2; exact h3
theorem at_of {m : Table φ κ} {n p g a} {P : Links φ κ → Group (G φ κ) → Held (G φ κ) → Prop} (hp : m.description = some p)
    (e : m.processes[n]? = some (g, holding a)) (h : P (L p) g a) : At L m n P := ⟨p, hp, (g, holding a), e, h⟩
theorem Sim.move {vk s l f m} (h : Sim O L vk s l f m) (n gid i u) {k l' st} {f' : Front φ κ} (e1 : f'.description = f.description)
    (e2 : f'.runs = f.runs) (e3 : f'.processes = f.processes) (e4 : ∀ n' ≠ n, f'.dropped n' = f.dropped n' ∧ f'.signers n' = f.signers n')
    (hk : KeptIs L m n k (l' n) st (f'.dropped n) (f'.signers n)) (e5 : ∀ n' ≠ n, f'.held n' = f.held n') (hh : HeldIs L m n k.flagged (f'.held n))
    (e6 : ∀ n' ≠ n, l' n' = l n') : Sim O L vk (s.note n k gid i u) l' f' (after m n gid i st u) :=
  { h with
    desc' := e1.trans h.desc'
    log := by simp only [State.note, after, h.log]
    runs := e2 ▸ h.runs, processes := e3 ▸ h.processes
    kept := fun n' => by
      by_cases e : n' = n
      · subst e; simp only [State.note, after, update_self]; exact hk.mono (fun _ a => a) fun _ a => a
      · simp only [State.note, after, update_of_ne e, e4 n' e, e6 n' e]; exact (h.kept n').mono (fun _ a => a) fun _ a => a
    held := fun n' => by
      by_cases e : n' = n
      · subst e; simp only [State.note, update_self]; exact hh
      · simp only [State.note, update_of_ne e, e5 n' e]; exact h.held n' }
theorem Sim.step {vk s l f m} (h : Sim O L vk s l f m) (n gid i u) {k st} {f' : Front φ κ} (e1 : f'.description = f.description)
    (e2 : f'.runs = f.runs) (e3 : f'.processes = f.processes) (e4 : ∀ n' ≠ n, f'.dropped n' = f.dropped n' ∧ f'.signers n' = f.signers n')
    (hk : KeptIs L m n k (l n) st (f'.dropped n) (f'.signers n)) (e5 : f'.held = f.held := by rfl) (e6 : k.flagged = (s.kept n).flagged := by rfl) :
    Sim O L vk (s.note n k gid i u) l f' (after m n gid i st u) :=
  h.move n gid i u e1 e2 e3 e4 hk (fun _ _ => by rw [e5]) (by rw [e5, e6]; exact h.held n) fun _ _ => rfl
theorem after_nil (m : Table φ κ) (n gid i) : after m n gid i (m.kept n) [] = m := by simp [after]
theorem Sim.mark {vk s l f m} (h : Sim O L vk s l f m) (n j hd) (h0 : j = 0 → (s.kept n).offered hd = none)
    (h1 : j = 1 → (s.kept n).committed hd = none) (h2 : j = 2 → (s.kept n).revealed hd = none) : Sim O L vk s l (f.mark n j hd true) m := by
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
theorem Sim.empty {vk s l f m} (h : Sim O L vk s l f m) {n} (e : m.processes[n]? = none) (hd : Dig) :
    (s.kept n).offered hd = none ∧ (s.kept n).committed hd = none ∧ (s.kept n).revealed hd = none := by
  have no {P} : ¬ At L m n P := fun ⟨_, _, _, h2, _⟩ => by rw [e] at h2; cases h2
  have k := h.kept n
  refine ⟨?_, ?_, ?_⟩
  · cases c : (s.kept n).offered hd; rfl; have := k.1 hd; rw [c] at this; exact (no this.2.choose_spec.2).elim
  · cases c : (s.kept n).committed hd; rfl; have := k.2 hd; rw [c] at this; exact (no this.2.choose_spec.2.2).elim
  · cases c : (s.kept n).revealed hd; rfl; have := k.3 hd; rw [c] at this; exact (no this.2.choose_spec.2.2.2).elim
/-- The code drops its state after Commit, and the front marks the handle. The model keeps its state or drops it too. -/
theorem Sim.dropped {vk s l f m} (h : Sim O L vk s l f m) (n gid i hd) (st : Store φ κ) (e : st = m.kept n ∨
    st = { m.kept n with committed := update (m.kept n).committed hd none }) :
    Sim O L vk (s.note n { s.kept n with committed := update (s.kept n).committed hd none } gid i []) l (f.mark n 1 hd true)
      (after m n gid i st []) := by
  have k := h.kept n
  refine h.step n gid i [] rfl rfl rfl (mark_other f n 1 _ true) ?_
  rw [mark_self]
  obtain rfl | rfl := e
  · exact ⟨by rw [update_of_ne (by decide)]; exact k.1, by rw [update_self]; exact k.2.drop _, by rw [update_of_ne (by decide)]; exact k.3⟩
  · exact ⟨by rw [update_of_ne (by decide)]; exact k.1, by rw [update_self]; exact (k.2.both hd).mark hd (update_self ..),
      by rw [update_of_ne (by decide)]; exact k.3⟩
theorem Sim.dropped' {vk s l f m} (h : Sim O L vk s l f m) (n gid i hd) :
    Sim O L vk (s.note n { s.kept n with committed := update (s.kept n).committed hd none } gid i []) l (f.mark n 1 hd true) m := by
  have := h.dropped n gid i hd _ (.inl rfl); rwa [after_nil] at this
theorem reply_none {i n b} (h : decode (ReadsReply (φ := φ) (κ := κ) i n b) = none) (y : Reply φ κ) :
    ¬ (Fits i n y ∧ replyBytes i y = b) := fun a => by
  cases y with
  | three e x =>
    refine decode_none h (.three e fun j => if j ∈ below (G := G φ κ) i then x j else ((0 : B 1568), [])) ⟨⟨⟨a.1.1, a.1.2.1, fun j hj => ?_⟩, ?_⟩, ?_⟩
    · simp only [if_pos hj]; exact a.1.2.2 j hj
    · rw [← a.2]; exact congrArg (_ ++ ·) (List.flatMap_congr fun j hj => congrArg parcelBytes (if_pos hj))
    · rintro _ _ ⟨⟩ j hj; exact if_neg hj
  | _ => exact decode_none h _ ⟨a, nofun⟩
theorem commit_none {i hd b} (h : decode (ReadsCommit (φ := φ) (κ := κ) i hd b) = none) (salt) (S : SignerSet (G φ κ)) (hds) (hi : i ∈ S.1) (hh : hds i = hd) :
    b ≠ commitRequest hd salt S hds := fun a => by
  refine decode_none h (salt, S, fun j => if j ∈ S.1 then hds j else 0) ⟨a.trans ?_, hi, (if_pos hi).trans hh, fun j hj => if_neg hj⟩
  unfold commitRequest; congr 2; funext j; exact (if_pos j.2).symm
theorem sign_none {i hd S b} (h : decode (ReadsSign (φ := φ) (κ := κ) i hd S b) = none) (sd tags) : b ≠ signRequest i hd S sd tags := fun a => by
  refine decode_none h (fun j => if j ∈ S.1 then sd j else 0, fun j => if j ∈ S.1.erase i then tags j else 0)
    ⟨a.trans ?_, fun j hj => if_neg hj, fun j hj => if_neg hj⟩
  refine congrArg₂ (· ++ ·) (congrArg (hd.bytes ++ ·) (List.flatMap_congr fun j hj => ?_)) (List.flatMap_congr fun j hj => ?_)
  · exact congrArg B.bytes (if_pos (by simpa [listOf] using hj)).symm
  · exact congrArg B.bytes (if_pos (by simpa [beside, listOf] using hj)).symm

variable [X : rime.Ext] {D} {vk : Model.Keys ρ (φ.world κ)} {s : Tie.State φ κ} {l : ℕ → Dig → Fin ρ.n → Dig} {f : Front φ κ} {m : Table φ κ}
  (τ : Key × Seed)
def Keeps (O : Oracles φ κ) (L : Description (G φ κ) → Links φ κ) (vk : Model.Keys ρ (φ.world κ)) (τ : Key × Seed) (y : Call φ κ)
    (s : Tie.State φ κ) (l : ℕ → Dig → Fin ρ.n → Dig) (f : Front φ κ) (m : Table φ κ) : Prop :=
  ∃ s' l', serve O τ.1 τ.2 y (s, l) = ok ((under O τ (front vk (.inr y) f) m).1.1, s', l') ∧
    Sim O L vk s' l' (under O τ (front vk (.inr y) f) m).1.2 (under O τ (front vk (.inr y) f) m).2
theorem Keeps.of {y r s' l' f' m'} (e : serve O τ.1 τ.2 y (s, l) = ok (r, s', l')) (e' : under O τ (front vk (.inr y) f) m = ((r, f'), m'))
    (h : Sim O L vk s' l' f' m') : Keeps O L vk τ y s l f m := ⟨s', l', by rw [e', e], by rw [e']; exact h⟩
/-- A call that the plain host answers. -/
theorem Keeps.pass {y r s' f' m'} (e : Tie.serve O τ.1 τ.2 y s = ok (r, s')) (e' : under O τ (front vk (.inr y) f) m = ((r, f'), m'))
    (h : Sim O L vk s' l f' m') (c : serve O τ.1 τ.2 y (s, l) = (fun z => (z.1, z.2, l)) <$> Tie.serve O τ.1 τ.2 y s := by rfl) :
    Keeps O L vk τ y s l f m := .of τ (by rw [c, e, map_ok]) e' h
theorem Sim.process (M : Meets O D L) (h : Sim O L vk s l f m) (n : ℕ) :
    (s.processes[n]? = none ∧ m.processes[n]? = none ∧ f.processes[n]? = none) ∨ ∃ x g a p, s.processes[n]? = some (x, a.i, g) ∧
      m.processes[n]? = some (g, holding a) ∧ f.processes[n]? = some a.i ∧ m.description = some p ∧ ∀ st, Signs O (L p) x g a st := by
  obtain e | ⟨⟨x, i, g⟩, ⟨g', a⟩, j, e1, e2, e3, c1, c2, c3, p, hp, hx⟩ := h.processes.cases n
  · exact .inl e
  · dsimp only at c1 c2 c3 hx; subst c1 c2 c3
    exact .inr ⟨x, _, loose a, p, e1, e2, e3, hp, fun st => (M p (h.names p hp).1).2.2 x _ _ st hx⟩
end Rime.Tie.Gated.Play
