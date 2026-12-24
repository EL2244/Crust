import Refine.RimeSeeded.Proof.GameSteps
import Refine.Rime.Proof.GameSim
/-! # The relation between the game on the code and the model's game behind the front -/
noncomputable section
namespace Rime.Tie.Seeded.Play
attribute [local instance] flagsForm
open Classical Function Aeneas Aeneas.Std Result Rust rime
open Common hiding fixed
open Rime.Encoding hiding entryBytes publicBytes
open Rime.Estimates.Masked (Wraps Req Session Flagged Link)
open Rime.Estimates.Repair (Home)
open Rime.Estimates.Repair.Model (Store)
variable {φ : Fns} {ρ : Estimates.Row} {κ : Tie.Caps ρ.n} {α β : Type}

/-- The code keeps x under a handle just where the front has marked it, and then P holds. -/
def Seat (x : Option α) (b : Bool) (P : α → Prop) : Prop := match x with | some x => b = true ∧ P x | none => b = false
theorem Seat.mono {x : Option α} {b} {P P' : α → Prop} (h : Seat x b P) (hP : ∀ x, P x → P' x) : Seat x b P' := by
  cases x with
  | none => exact h
  | some x => exact ⟨h.1, hP _ h.2⟩
def put (o : ℕ → Dig → Bool) (j : ℕ) (hd : Dig) (b : Bool) : ℕ → Dig → Bool := update o j (update (o j) hd b)
theorem put_apply (o j hd l j' hd') : put o j hd l j' hd' = if j' = j ∧ hd' = hd then l else o j' hd' := by
  by_cases a : j' = j
  · subst a; by_cases b : hd' = hd
    · subst b; simp [put]
    · simp [put, update_of_ne b, b]
  · simp [put, update_of_ne a, a]
theorem seat_other {x : Dig → Option α} {o j} {P : Dig → α → Prop} (a : ∀ hd, Seat (x hd) (o j hd) (P hd)) (j') (e : j ≠ j') (hd l) :
    ∀ h', Seat (x h') (put o j' hd l j h') (P h') := fun h' => by rw [put_apply, if_neg fun c => e c.1]; exact a h'
theorem seat_set {x : Dig → Option α} {o j} {P P' : Dig → α → Prop} (a : ∀ hd, Seat (x hd) (o j hd) (P hd)) (hd) {y l} (b : Seat y l (P' hd))
    (hP : ∀ h' ≠ hd, ∀ x, P h' x → P' h' x) : ∀ h', Seat (update x hd y h') (put o j hd l j h') (P' h') := fun h' => by
  rw [put_apply]
  by_cases c : h' = hd
  · subst c; rw [update_self, if_pos ⟨rfl, rfl⟩]; exact b
  · rw [update_of_ne c, if_neg fun d => c d.2]; exact (a h').mono (hP h' c)

variable [X : rime.Ext] (O : Oracles (ρ := ρ.toRow) φ κ) (D : Description (G φ κ) → Slice U8) (K : Description (G φ κ) → KeyLinks φ κ)
  (L : Description (G φ κ) → Links φ κ)
/-- What the claims on calls give for each description that the game accepts. -/
def Meets : Prop := ∀ p, Names p → slice (paramsBytes (wire φ κ) p) = ok (D p) ∧ Keys O p (D p) (K p) ∧
  ∀ x g a, (K p).signer x g a → Signs O (L p) x g a
omit X
/-- P holds for the named description and the model's process n. -/
def At (m : Outer φ κ) (n : ℕ) (P : Links φ κ → Group (G φ κ) → Held (G φ κ) → Prop) : Prop :=
  ∃ p ∈ m.description, ∃ y ∈ m.processes[n]?, P (L p) y.1 y.2
structure KeptIs (m : Outer φ κ) (n : ℕ) (k : Kept φ κ) (st : Store ρ (world φ κ)) (o : ℕ → Dig → Bool)
    (sg : Dig → Option (SignerSet (G φ κ))) : Prop where
  offered : ∀ hd, Seat (k.offered hd) (o 0 hd) fun x => st.offered hd = true ∧ At L m n fun R g a => R.offer g a x hd
  committed : ∀ hd, Seat (k.committed hd) (o 1 hd) fun x => ∃ v ∈ st.committed hd, ∃ salt,
    At L m n fun R g a => v = valuesAt O g a (hd, salt) ∧ R.committed g a x (hd, salt)
  revealed : ∀ hd, Seat (k.revealed hd) (o 2 hd) fun x => sg hd = some x.2.S ∧ ∃ v, st.revealed hd = some (v, x.2) ∧ ∃ salt,
    At L m n fun R g a => v = valuesAt O g a (hd, salt) ∧ R.revealed g a x.1 (hd, salt) x.2
  flagged : ∀ hd, Seat (k.flagged hd) (o 3 hd) fun x => ∃ v ∈ st.flagged hd, ∃ salt,
    At L m n fun R g a => v.1 = valuesAt O g a (hd, salt) ∧ R.flagged g a x (hd, salt) v.2
def RunIs (m : Outer φ κ) (x : Fin ρ.n × Option keygen.KeyGen) (y : Fin ρ.n × Option (Run (G φ κ))) (z : Fin ρ.n × ℕ) : Prop :=
  x.1 = y.1 ∧ z.1 = y.1 ∧ ∃ p ∈ m.description, match x.2, y.2 with
    | some a, some a' => (K p).run y.1 (m.seed y.1) a a' ∧ z.2 = roundOf a'
    | none, none => True
    | _, _ => False
def ProcessIs (m : Outer φ κ) (x : session.Signer × Fin ρ.n × Group (G φ κ) × Home (G φ κ)) (y : Group (G φ κ) × Held (G φ κ)) (z : Fin ρ.n) : Prop :=
  x.2.1 = y.2.i ∧ x.2.2.1 = y.1 ∧ z = y.2.i ∧ ∃ p ∈ m.description, (K p).signer x.1 y.1 y.2 ∧ (K p).seeded x.1 (x.2.2.2.elim m.seed m.devices)
structure Sim (vk : Identities φ κ) (s : State φ κ) (f : Front φ κ) (m : Outer φ κ) : Prop where
  alive : s.crashed = false
  seed : s.seed = m.seed
  devices : s.devices = m.devices
  vk1 : s.vk = vk
  vk2 : m.vk = vk
  keys : ∀ j ∉ κ.C, φ.made (hk O (.identity (m.seed j))) ∧ vk j = some (φ.pub (hk O (.identity (m.seed j))))
  desc : s.description = m.description
  desc' : f.description = m.description
  names : ∀ p ∈ m.description, Names p ∧ ∀ j ∉ κ.C, vk j = some (p.keys j)
  log : s.log = m.log
  made : s.keys = m.keys
  shown : s.shown = m.shown
  helped : s.helped = m.helped
  restores : s.restores = m.restores
  runs : Rel3 (RunIs K m) s.runs m.runs f.runs
  processes : Rel3 (ProcessIs K m) s.processes m.processes f.processes
  homes : m.homes = s.processes.map (·.2.2.2)
  kept : ∀ n, KeptIs O L m n (s.kept n) (m.kept n) (f.live n) (f.signers n)
variable {O K L}
theorem At.mono {m m' : Outer φ κ} {n P} (h : At L m n P) (hd : ∀ p ∈ m.description, p ∈ m'.description)
    (hp : ∀ y ∈ m.processes[n]?, y ∈ m'.processes[n]?) : At L m' n P := by
  obtain ⟨p, h1, y, h2, h3⟩ := h; exact ⟨p, hd p h1, y, hp y h2, h3⟩
theorem KeptIs.mono {m m' : Outer φ κ} {n k st o sg} (h : KeptIs O L m n k st o sg) (hd : ∀ p ∈ m.description, p ∈ m'.description)
    (hp : ∀ y ∈ m.processes[n]?, y ∈ m'.processes[n]?) : KeptIs O L m' n k st o sg :=
  ⟨fun h' => (h.1 h').mono fun _ a => ⟨a.1, a.2.mono hd hp⟩, fun h' => (h.2 h').mono fun _ ⟨v, a, c, b⟩ => ⟨v, a, c, b.mono hd hp⟩,
    fun h' => (h.3 h').mono fun _ ⟨a, v, a', c, b⟩ => ⟨a, v, a', c, b.mono hd hp⟩, fun h' => (h.4 h').mono fun _ ⟨v, a, c, b⟩ => ⟨v, a, c, b.mono hd hp⟩⟩
theorem At.get {m : Outer φ κ} {n P p g a} (h : At L m n P) (hp : m.description = some p) (hy : m.processes[n]? = some (g, a)) : P (L p) g a := by
  obtain ⟨p', h1, y, h2, h3⟩ := h
  rw [hp] at h1; rw [hy] at h2; cases h1; cases h2; exact h3
section
variable {m : Outer φ κ} {n k st o sg} (h : KeptIs O L m n k st o sg) (hd : Dig)
include h
theorem KeptIs.set0 {y l} (w) (b : Seat y l fun x => w = true ∧ At L m n fun R g a => R.offer g a x hd) :
    KeptIs O L m n { k with offered := update k.offered hd y } { st with offered := update st.offered hd w } (put o 0 hd l) sg :=
  ⟨seat_set h.1 hd (by simpa only [update_self] using b) fun _ e _ a => by simpa only [update_of_ne e] using a,
    seat_other h.2 0 (by decide) hd l, seat_other h.3 0 (by decide) hd l, seat_other h.4 0 (by decide) hd l⟩
theorem KeptIs.set1 {y l} (w) (b : Seat y l fun x => ∃ v ∈ w, ∃ salt, At L m n fun R g a => v = valuesAt O g a (hd, salt) ∧ R.committed g a x (hd, salt)) :
    KeptIs O L m n { k with committed := update k.committed hd y } { st with committed := update st.committed hd w } (put o 1 hd l) sg :=
  ⟨seat_other h.1 1 (by decide) hd l, seat_set h.2 hd (by simpa only [update_self] using b) fun _ e _ a => by simpa only [update_of_ne e] using a,
    seat_other h.3 1 (by decide) hd l, seat_other h.4 1 (by decide) hd l⟩
theorem KeptIs.set2 {y l} (w T) (b : Seat y l fun x => T = some x.2.S ∧ ∃ v, w = some (v, x.2) ∧ ∃ salt,
    At L m n fun R g a => v = valuesAt O g a (hd, salt) ∧ R.revealed g a x.1 (hd, salt) x.2) :
    KeptIs O L m n { k with revealed := update k.revealed hd y } { st with revealed := update st.revealed hd w } (put o 2 hd l) (update sg hd T) :=
  ⟨seat_other h.1 2 (by decide) hd l, seat_other h.2 2 (by decide) hd l,
    seat_set h.3 hd (by simpa only [update_self] using b) fun _ e _ a => by simpa only [update_of_ne e] using a, seat_other h.4 2 (by decide) hd l⟩
theorem KeptIs.drop2 (w) : KeptIs O L m n { k with revealed := update k.revealed hd none } { st with revealed := update st.revealed hd w }
    (put o 2 hd false) sg := by simpa only [update_eq_self] using h.set2 hd (y := none) (l := false) w (sg hd) rfl
theorem KeptIs.set3 {y l} (w) (b : Seat y l fun x => ∃ v ∈ w, ∃ salt, At L m n fun R g a => v.1 = valuesAt O g a (hd, salt) ∧ R.flagged g a x (hd, salt) v.2) :
    KeptIs O L m n { k with flagged := update k.flagged hd y } { st with flagged := update st.flagged hd w } (put o 3 hd l) sg :=
  ⟨seat_other h.1 3 (by decide) hd l, seat_other h.2 3 (by decide) hd l, seat_other h.3 3 (by decide) hd l,
    seat_set h.4 hd (by simpa only [update_self] using b) fun _ e _ a => by simpa only [update_of_ne e] using a⟩
end
/-- A step of process n that changes its states and the log alone. -/
theorem Sim.move {vk s f m} (h : Sim O K L vk s f m) (n gid i t) {k st} {f' : Front φ κ}
    (e1 : f'.description = f.description) (e2 : f'.runs = f.runs) (e3 : f'.processes = f.processes)
    (e4 : ∀ n' ≠ n, f'.live n' = f.live n' ∧ f'.signers n' = f.signers n') (hk : KeptIs O L m n k st (f'.live n) (f'.signers n)) :
    Sim O K L vk (s.note n k gid i t) f' (after m n gid i st t) :=
  { h with
    desc' := e1.trans h.desc', log := by simp only [State.note, after, h.log]
    runs := e2 ▸ h.runs, processes := e3 ▸ h.processes
    kept := fun n' => by
      by_cases e : n' = n
      · subst e; simp only [State.note, after, update_self]; exact hk.mono (fun _ a => a) fun _ a => a
      · simp only [State.note, after, update_of_ne e, e4 n' e]; exact (h.kept n').mono (fun _ a => a) fun _ a => a }
theorem put_self (f : Front φ κ) (n j hd l) : (f.put n j hd l).live n = put (f.live n) j hd l := update_self ..
theorem put_other (f : Front φ κ) (n j hd l) {n'} (e : n' ≠ n) : (f.put n j hd l).live n' = f.live n' := update_of_ne e ..
theorem note_nil (s : State φ κ) (n gid i) : s.note n (s.kept n) gid i [] = s := by simp [State.note]
theorem after_nil (m : Outer φ κ) (n gid i) : after m n gid i (m.kept n) [] = m := by simp [after]
/-- One mark of the front changes. -/
theorem Sim.mark {vk s f m} (h : Sim O K L vk s f m) (n gid i j hd b t) {k st} (hk : KeptIs O L m n k st (put (f.live n) j hd b) (f.signers n)) :
    Sim O K L vk (s.note n k gid i t) (f.put n j hd b) (after m n gid i st t) :=
  h.move n gid i t rfl rfl rfl (fun _ e => ⟨put_other f n j hd b e, rfl⟩) (by rw [put_self]; exact hk)
/-- The code drops a state that no move of the model touches. -/
theorem Sim.drop {vk s f m} (h : Sim O K L vk s f m) (n gid i j hd) {k} (hk : KeptIs O L m n k (m.kept n) (put (f.live n) j hd false) (f.signers n)) :
    Sim O K L vk (s.note n k gid i []) (f.put n j hd false) m := by
  simpa only [after_nil] using h.mark n gid i j hd false [] hk
/-- A process without a model process keeps nothing. -/
theorem Sim.empty {vk s f m} (h : Sim O K L vk s f m) {n} (e : m.processes[n]? = none) (hd : Dig) :
    (s.kept n).offered hd = none ∧ (s.kept n).committed hd = none ∧ (s.kept n).revealed hd = none ∧ (s.kept n).flagged hd = none := by
  have no {P} : ¬ At L m n P := fun ⟨_, _, _, h2, _⟩ => by rw [e] at h2; cases h2
  have k := h.kept n
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases c : (s.kept n).offered hd; rfl; have := k.1 hd; rw [c] at this; obtain ⟨-, -, a⟩ := this; exact (no a).elim
  · cases c : (s.kept n).committed hd; rfl; have := k.2 hd; rw [c] at this; obtain ⟨-, _, -, _, a⟩ := this; exact (no a).elim
  · cases c : (s.kept n).revealed hd; rfl; have := k.3 hd; rw [c] at this; obtain ⟨-, -, _, -, _, a⟩ := this; exact (no a).elim
  · cases c : (s.kept n).flagged hd; rfl; have := k.4 hd; rw [c] at this; obtain ⟨-, _, -, _, a⟩ := this; exact (no a).elim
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
theorem sign_none {hd S b} (h : decode (ReadsSign (φ := φ) (κ := κ) hd S b) = none) (sd) : b ≠ signBytes hd S sd := fun a => by
  refine decode_none h (fun j => if j ∈ S.1 then sd j else 0) ⟨a.trans ?_, fun j hj => if_neg hj⟩
  refine congrArg (hd.bytes ++ ·) (List.flatMap_congr fun j hj => ?_)
  exact congrArg B.bytes (if_pos (by simpa [listOf] using hj)).symm

variable [rime.Ext]
/-- The code returns on the call, with the reply that the front gives, and the relation holds again. -/
def Keeps (O : Oracles (ρ := ρ.toRow) φ κ) (K : Description (G φ κ) → KeyLinks φ κ) (L : Description (G φ κ) → Links φ κ) (vk : Identities φ κ)
    (d : ℕ) (τ : Fresh) (y : Call φ κ) (s : State φ κ) (f : Front φ κ) (m : Outer φ κ) : Prop :=
  ∃ s', serve O d τ.1 τ.2 y s = ok ((under O d τ (front vk (.inr y) f) m).1.1, s') ∧
    Sim O K L vk s' (under O d τ (front vk (.inr y) f) m).1.2 (under O d τ (front vk (.inr y) f) m).2
theorem Keeps.of {vk d y r s s' f f' m m'} (τ : Fresh) (e : serve O d τ.1 τ.2 y s = ok (r, s'))
    (e' : under O d τ (front vk (.inr y) f) m = ((r, f'), m')) (h : Sim O K L vk s' f' m') : Keeps O K L vk d τ y s f m :=
  ⟨s', by rw [e', e], by rw [e']; exact h⟩
end Rime.Tie.Seeded.Play
