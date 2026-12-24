import Block.Played.Statement.Game
import Block.Joined.Proof.Path.Keygen
/-! # The rounds after the final check, over any host that answers as the board does -/
noncomputable section
namespace Block.Played
open Common Common.Threshold Common.Channels Moulin Finset Classical Function Block.Middle
open IdealSigner (Oracle)
open Block.Joined (Params kit)
open MoulinUnaided (bitsOf)
open Block.Witness (table mem_pure mem_then mem_unif set_set set_runs dq_zero)
set_option linter.unusedSectionVars false
variable [Params]

def bad (i : ℕ) : Prop := i ∈ ({1, 3} : Finset ℕ)
def Mild : Command τ → Prop | .keygen .. | .reshare .. | .other _ => True | _ => False
abbrev At := Block.rounds.At
/-- What the paths use of the two games: the host `H` of a party's calls, and the host `h` of the relay's cues. -/
structure Desk (σ Γ : Type) where
  H : ℕ → (c : PCall) → σ → PMF (PAns c × σ)
  prep : σ → Prep
  off : ℕ → Option (At × F) → At → σ → σ
  Fine : List (ℕ × ℕ) → List (ℕ × At) → σ → Prop
  Vowed : List (ℕ × ℕ) → ℕ → At → F → σ → Prop
  h : Cue → Γ → Prog Oracle Oracle.Answer (Unit × Γ)
  lab : ℕ → ℕ
  Sits : Γ → List (ℕ × ℕ × Command τ) → List (ℕ × ℕ × Note τ) → (ℕ → Machine) → σ → Prop
  ora : ∀ i z s, H i (.inl (.inl z)) s = .pure (table z, s)
  less : ∀ {U ps s}, Fine U ps s → Fine U [] s
  send : ∀ {U ps s} i a x, Fine U ps s → ∃ s', ((), s') ∈ (H i (.inr (.send a x)) s).support ∧ prep s' = prep s ∧ Fine U ps s'
  passes : ∀ {U ps s} i a, (i, a) ∈ ps → Fine U ps s → ∃ s', (True, s') ∈ (H i (.inr (.passes a)) s).support ∧ prep s' = prep s ∧ Fine U ps s'
  fetch : ∀ {U ps s} i sid t new N f, (prep s).may bad i sid t new = some N → (prep s).drawn sid = some f → Fine U ps s →
    ∃ s', (some (f i), s') ∈ (H i (.inl (.inr (.fetch sid t new))) s).support ∧ prep s' = (prep s).give i sid new f ∧ Fine U ps s'
  commit : ∀ {U s} i a δ, Block.rounds.Member i a → Block.rounds.ctx a.1 ∉ U → Fine U [] s →
    ∃ s', ((), s') ∈ (H i (.inr (.commit a δ)) s).support ∧ prep s' = prep s ∧ Vowed U i a δ s'
  release : ∀ {U s i a δ}, Channels.honest bad a.2 = {i} → Vowed U i a δ s → ∃ s', (True, s') ∈ (H i (.inr (.release a)) (off i (some (a, -δ)) a s)).support ∧
    prep s' = prep s ∧ Fine (Block.rounds.ctx a.1 :: U) [(i, a)] s'
  watch : ∀ {U s i a} j, j ≠ i → Fine U [(i, a)] s → prep (off j none a s) = prep s ∧ Fine U [(j, a), (i, a)] (off j none a s)
  step : ∀ {c k l₀ m s i n x o l m' s'}, Sits c k l₀ m s → ¬ bad i → (∀ t, x = .inl t → (∀ u, (i, n, u) ∉ k) ∧ Mild t) →
    (((o, l), m'), s') ∈ (lawWith (H i) ((m i).step i (lab n) x) s).support →
    ∃ c', ((), c') ∈ (fixed table (h (.step i n x) c)).support ∧
      Sits c' (x.getLeft?.toList.map (i, n, ·) ++ k) (l.map (i, n, ·) ++ l₀) (update m i m') s'
  offer : ∀ {c k l m s} i y a, Sits c k l m s → ∃ c', ((), c') ∈ (fixed table (h (.offer i y a) c)).support ∧ Sits c' k l m (off i y a s)
namespace Desk
variable {σ Γ α β : Type} (D : Desk σ Γ)
def Go (p : Script α) (c : Γ) (P : Γ → Prop) : Prop := ∃ r ∈ (fixed table (p.serve D.h c)).support, P r.2
def At (c : Γ) (k : List (ℕ × ℕ × Command τ)) (l : List (ℕ × ℕ × Note τ)) (m : ℕ → Machine) (b : Prep) (U : List (ℕ × ℕ)) (ps : List (ℕ × Played.At)) : Prop :=
  ∃ s, D.Sits c k l m s ∧ D.prep s = b ∧ D.Fine U ps s
/-- The step notes `l` and ends in `m'`. -/
def Does (i : ℕ) (p : Machine.Result) (b b' : Prep) (l : List (Note τ)) (m' : Machine) (ps : List (ℕ × Played.At)) : Prop := ∀ s U, D.prep s = b → D.Fine U ps s →
  ∃ o s', (((o, l), m'), s') ∈ (lawWith (D.H i) p s).support ∧ D.prep s' = b' ∧ D.Fine U ps s'
variable {D} {c : Γ} {i n : ℕ} {b b' : Prep} {l : List (Note τ)} {m m' : Machine} {ps : List (ℕ × Played.At)} {U : List (ℕ × ℕ)}
theorem Go.then {p : Script α} {f : α → Script β} {P P'} (h : D.Go p c P) (k : ∀ a c, P c → D.Go (f a) c P') : D.Go (p >>= f) c P' := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨r', hr', h⟩ := k r.1 _ h
  exact ⟨r', by rw [serve_seq]; exact mem_then r hr hr', h⟩
theorem Go.mono {p : Script α} {P P'} (h : D.Go p c P) (k : ∀ c, P c → P' c) : D.Go p c P' := let ⟨r, hr, h⟩ := h; ⟨r, hr, k _ h⟩
theorem Go.draw {γ : Type} [Fintype γ] [Nonempty γ] {f : γ → Script β} {P} (x) (h : D.Go (f x) c P) : D.Go (sample (unif γ) >>= f) c P :=
  let ⟨r, hr, h⟩ := h; ⟨r, (PMF.mem_support_bind_iff ..).2 ⟨x, mem_unif x, hr⟩, h⟩
theorem Go.call {x P c'} (h : ((), c') ∈ (fixed table (D.h x c)).support) (p : P c') : D.Go (call x) c P := ⟨_, by rwa [serve_call], p⟩
theorem mem_ask {x r s s'} {k : PAns x → Party α} {y} (h : (r, s') ∈ (D.H i x s).support) (h' : y ∈ (lawWith (D.H i) (k r) s').support) :
    y ∈ (lawWith (D.H i) (.ask x k) s).support := (PMF.mem_support_bind_iff ..).2 ⟨_, h, h'⟩
theorem Does.ret {o} : D.Does i (pure ((o, l), m')) b b l m' ps := fun s _ e f => ⟨o, s, mem_pure _, e, f⟩
theorem Does.ora {z} {k : z.Answer → Machine.Result} (h : D.Does i (k (table z)) b b' l m' ps) : D.Does i (Block.ora z >>= k) b b' l m' ps := fun s U e f =>
  let ⟨o, s', q, r⟩ := h s U e f; ⟨o, s', mem_ask (by rw [D.ora]; exact mem_pure _) q, r⟩
theorem Does.send {a x} {k : Unit → Machine.Result} (h : D.Does i (k ()) b b' l m' ps) : D.Does i (act (.send a x) >>= k) b b' l m' ps := fun _ U e f =>
  let ⟨s₁, q₁, e₁, f₁⟩ := D.send i a x f; let ⟨o, s', q, r⟩ := h s₁ U (e₁.trans e) f₁; ⟨o, s', mem_ask q₁ q, r⟩
theorem Does.passes {a k} (ha : (i, a) ∈ ps) (h : D.Does i k b b' l m' ps) : D.Does i (m.given (act (.passes a)) k) b b' l m' ps := fun _ U e f =>
  let ⟨s₁, q₁, e₁, f₁⟩ := D.passes i a ha f; let ⟨o, s', q, r⟩ := h s₁ U (e₁.trans e) f₁
  ⟨o, s', mem_ask q₁ ((congrArg (fun p => _ ∈ (lawWith (D.H i) p s₁).support) (if_pos trivial)).mpr q), r⟩
theorem Does.fetch {sid t new N f} {k : Option Machine → Machine.Result} (may : b.may bad i sid t new = some N) (old : b.drawn sid = some f)
    (h : D.Does i (k (some (fetched m sid new (f i)))) (b.give i sid new f) b' l m' ps) : D.Does i (m.fetch sid t new >>= k) b b' l m' ps := fun _ U e g =>
  let ⟨s₁, q₁, e₁, f₁⟩ := D.fetch i sid t new N f (e ▸ may) (e ▸ old) g; let ⟨o, s', q, r⟩ := h s₁ U (e ▸ e₁) f₁; ⟨o, s', mem_ask q₁ q, r⟩
variable {k : List (ℕ × ℕ × Command τ)} {l₀ : List (ℕ × ℕ × Note τ)} {M : ℕ → Machine}
theorem go_start {t} (A : D.At c k l₀ M b U ps) (hi : ¬ bad i) (ht : (∀ u, (i, n, u) ∉ k) ∧ Mild t)
    (h : D.Does i ((M i).step i (D.lab n) (.inl t)) b b' l m' ps) :
    D.Go (call (Cue.step i n (.inl t))) c fun c' => D.At c' ((i, n, t) :: k) (l.map (i, n, ·) ++ l₀) (update M i m') b' U ps := by
  obtain ⟨s, A, e, f⟩ := A
  obtain ⟨o, s', q, r⟩ := h s U e f
  obtain ⟨c', q, A⟩ := D.step A hi (fun _ e => by cases e; exact ht) q
  exact .call q ⟨s', A, r⟩
theorem go_tell {x} (A : D.At c k l₀ M b U ps) (hi : ¬ bad i) (h : D.Does i ((M i).step i (D.lab n) (.inr x)) b b' l m' ps) :
    D.Go (tell i n x) c fun c' => D.At c' k (l.map (i, n, ·) ++ l₀) (update M i m') b' U ps := by
  obtain ⟨s, A, e, f⟩ := A
  obtain ⟨o, s', q, r⟩ := h s U e f
  obtain ⟨c', q, A⟩ := D.step (x := .inr x) A hi nofun q
  exact .call q ⟨s', A, r⟩
theorem go_watch {a j} (A : D.At c k l₀ M b U [(i, a)]) (hj : j ≠ i) :
    D.Go (call (Cue.offer j none a)) c fun c' => D.At c' k l₀ M b U [(j, a), (i, a)] := by
  obtain ⟨s, A, e, f⟩ := A
  obtain ⟨c', q, A⟩ := D.offer j none a A
  exact .call q ⟨_, A, (D.watch j hj f).1.trans e, (D.watch j hj f).2⟩
/-- The step commits at `a` and goes on as `m'`. -/
def Vows (D : Desk σ Γ) (i : ℕ) (p : Machine.Result) (a : Played.At) (m' : Machine) : Prop :=
  ∃ δ, ∀ s, lawWith (D.H i) p s = lawWith (D.H i) (act (.commit a δ) >>= fun _ => m'.quiet) s
theorem go_check {sid t x L m₁ m₂} (A : D.At c k l₀ M b U ps) (hi : ¬ bad i) (mem : Block.rounds.Member i (Place.at ⟨sid, t, none, x :: L⟩))
    (one : Channels.honest bad t.S = {i}) (new : (sid, L.length + 1) ∉ U) (h : D.Vows i ((M i).step i (D.lab n) (.inr x)) (Place.at ⟨sid, t, none, x :: L⟩) m₁)
    (g : m₁.step i (D.lab n) (.inr .committed) = m₁.given (act (.release (Place.at ⟨sid, t, none, x :: L⟩))) m₂.quiet) :
    D.Go (check i n sid t x L) c fun c' => D.At c' k l₀ (update M i m₂) b ((sid, L.length + 1) :: U) [(i, Place.at ⟨sid, t, none, x :: L⟩)] := by
  obtain ⟨s, A, e, f⟩ := A
  obtain ⟨δ, h⟩ := h
  obtain ⟨s₁, q₁, e₁, v⟩ := D.commit i _ δ mem new (D.less f)
  obtain ⟨s₂, q₂, e₂, f₂⟩ := D.release one v
  obtain ⟨c₁, p₁, A⟩ := D.step (o := none) (l := []) (m' := m₁) (s' := s₁) A hi (x := .inr x) nofun (by rw [h]; exact mem_ask q₁ (mem_pure _))
  obtain ⟨c₂, p₂, A⟩ := D.offer i (some (_, -δ)) _ A
  obtain ⟨c₃, p₃, A⟩ := D.step (o := none) (l := []) (m' := m₂) (s' := s₂) A hi (x := .inr .committed) nofun (by
    rw [update_self, g]; exact mem_ask q₂ ((congrArg (fun p => _ ∈ (lawWith (D.H i) p s₂).support) (if_pos trivial)).mpr (mem_pure _)))
  rw [update_idem] at A
  exact (Go.call (P := (· = c₁)) p₁ rfl).then fun _ _ e => e ▸ .draw (-δ) ((Go.call (P := (· = c₂)) p₂ rfl).then fun _ _ e => e ▸
    .call p₃ ⟨s₂, A, e₂.trans (e₁.trans ‹_›), f₂⟩)

/-! ## Key generation and the old party of a resharing -/
def km (m : Machine) (n sid : ℕ) (t : Task) (L : List In) : Machine := m.set n (Run.keying sid t L)
variable {sid : ℕ} {t : Task}
theorem km_step (L y) : (km m n sid t L).step i n (.inr y) = (km m n sid t L).keying i n sid t (y :: L) := by simp only [Machine.step, km, set_runs]
theorem km_next (L L') : (km m n sid t L).set n (Run.keying sid t L') = km m n sid t L' := set_set ..
theorem k₁ : D.Does i ((km m n sid t []).step i n (.inr (.sums 0 0 0))) b b [] (km m n sid t first.tail) ps := by
  rw [km_step, ← km_next [] first.tail]; exact .send .ret
theorem k₂ : D.Vows i ((km m n sid t first.tail).step i n (.inr (.seed 0))) (Place.at ⟨sid, t, none, first⟩) (km m n sid t first) := by
  rw [km_step, ← km_next first.tail first]; exact ⟨_, fun _ => rfl⟩
theorem k₃ (L) : (km m n sid t L).step i n (.inr .committed) =
    (km m n sid t L).given (act (.release (Place.at ⟨sid, t, none, L⟩))) (km m n sid t (.committed :: L)).quiet := by
  rw [km_step, ← km_next L (.committed :: L)]; rfl
theorem k₄ (h : (i, Place.at ⟨sid, t, none, first⟩) ∈ ps) :
    D.Does i ((km m n sid t (.committed :: first)).step i n (.inr .go)) b b [] (km m n sid t second.tail) ps := by
  rw [km_step, ← km_next (.committed :: first) second.tail]; exact .passes h (.ora (.ora (.send .ret)))
theorem k₅ : D.Vows i ((km m n sid t second.tail).step i n (.inr (.opened 0 (bitsOf (true, true)) 0))) (Place.at ⟨sid, t, none, second⟩)
    (km m n sid t second) := by
  rw [km_step, ← km_next second.tail second]
  exact ⟨_, fun s => (law_then (law_ora (D.ora i) ..) _).trans (law_then (law_ora (D.ora i) ..) _)⟩
theorem fits (c : Committee τ) (x) : Conforms c (table (.weights x 0)) 0 (dqOf 0 0) 0 :=
  fun j => ⟨0, by simp, by simp [weigh, dq_zero], by simp⟩

variable {f : ℕ → Fetched} {N : Named}
theorem go_making (A : D.At c [] [] (fun _ => .init) b [] []) (hn : b.named 0 = some (.keygen old.com, N)) (hd : b.drawn 0 = some f) (hf : b.fetched = ∅) :
    D.Go making c fun c' => ∃ M U, (M 0).stored 0 = some ⟨old, false, 0, dqOf 0 0⟩ ∧ M 2 = .init ∧ (∀ x ∈ U, x.1 = 0) ∧
      D.At c' [(0, 0, .keygen old.com (.keygen 0))] [(0, 0, .key key)] M (b.give 0 0 false f) U [] := by
  have hi : ¬ bad 0 := by simp [bad]
  have mem (L) : Block.rounds.Member 0 (Place.at ⟨0, .keygen old.com, none, L⟩) := ⟨by simp [Place.at, Task.S, old], by simp [Place.at, Task.S, Task.receivers, old]⟩
  have one : Channels.honest bad (Task.keygen old.com).S = {0} := by ext x; simp [Channels.honest, bad, Task.S, old]; omega
  let m := fetched .init 0 false (f 0)
  refine (go_start (m' := km m _ 0 (.keygen old.com) []) (l := []) A hi ⟨nofun, by trivial⟩
    (.fetch (N := N) (by simp [Prep.may, hn, hf, hi, Task.S, old]) hd (.send .ret))).then fun _ c A => ?_
  refine (go_tell A hi (by rw [update_self]; exact k₁)).then fun _ c A => ?_
  refine (go_check A hi (mem _) one (by simp) (by rw [update_self]; exact k₂) (k₃ _)).then fun _ c A => ?_
  refine (go_tell A hi (by rw [update_self]; exact k₄ (List.mem_singleton_self _))).then fun _ c A => ?_
  refine (go_check A hi (mem _) one (by simp [first, second]) (by rw [update_self]; exact k₅) (k₃ _)).then fun _ c A => ?_
  refine (go_tell (l := [.key key]) (b' := b.give 0 0 false f) (m' := (km m (D.lab 0) 0 (.keygen old.com) (.committed :: second)).store (D.lab 0) 0 ⟨old, false, 0, dqOf 0 0⟩) A hi (by
    rw [update_self]
    erw [km_step]
    refine .passes (List.mem_singleton_self _) (.ora ?_)
    rw [if_pos ⟨⟨rfl, rfl, fun _ => by rw [Pi.zero_apply, ZMod.val_zero]; decide⟩, fits _ _⟩]; exact .ret)).mono fun c ⟨s, A, e, g⟩ => ?_
  exact ⟨_, _, by simp [Machine.store], by simp, by simp, s, A, e, D.less g⟩
theorem go_moving {U} (A : D.At c k l₀ M b U []) (hk : ∀ i u, (i, 1, u) ∉ k) (st : (M 0).stored 0 = some ⟨old, false, 0, dqOf 0 0⟩) (h2 : M 2 = .init)
    (hU : ∀ x ∈ U, x.1 = 0) (hn : b.named 1 = some (.reshare 0 old {0, 1} new.com, N)) (hd : b.drawn 1 = some f) (hf : ∀ i x, (i, 1, x) ∉ b.fetched) :
    D.Go moving c fun c' => ∃ M U k', (M 2).stored 1 = some ⟨new, true, 0, dqOf 0 0⟩ ∧ (M 2).spent = ∅ ∧ (∀ x ∈ U, x.1 ≤ 1) ∧ (∀ x ∈ k', x.2.1 = 1) ∧
      D.At c' (k' ++ k) ((2, 1, .key key) :: l₀) M ((b.give 0 1 false f).give 2 1 true f) U [] := by
  have hi : ¬ bad 0 := by simp [bad]
  have hj : ¬ bad 2 := by simp [bad]
  let t := Task.reshare 0 old {0, 1} new.com
  have mem (L) : Block.rounds.Member 0 (Place.at ⟨1, t, none, L⟩) := ⟨by simp [t, Place.at, Task.S], by simp [t, Place.at, Task.S, Task.receivers, new]⟩
  have one : Channels.honest bad t.S = {0} := by ext x; simp [t, Channels.honest, bad, Task.S]; omega
  have far (j) : (1, j) ∉ U := fun h => nomatch hU _ h
  let m := fetched (M 0) 1 false (f 0)
  let j (x : Bool) (m : Machine) := m.set (D.lab 1) (Run.joining 1 t new x)
  refine (go_start (m' := km m _ 1 t []) (l := []) (b' := b.give 0 1 false f) A hi ⟨hk 0, by trivial⟩ (by
    simp only [Machine.step, Machine.start]
    rw [if_pos ⟨_, st, rfl⟩]
    exact .fetch (N := N) (by simp [Prep.may, hn, hf, hi, Task.S]) hd (.send .ret))).then fun _ c A => ?_
  refine (go_start (m' := j false (M 2)) (l := []) A hj ⟨by simpa using hk 2, by trivial⟩
    (by rw [update_of_ne two_ne_zero]; exact .ret)).then fun _ c A => ?_
  rw [update_comm two_ne_zero.symm] at A
  refine (go_tell A hi (by rw [update_self]; exact k₁)).then fun _ c A => ?_
  refine (go_check A hi (mem _) one (far _) (by rw [update_self]; exact k₂) (k₃ _)).then fun _ c A => ?_
  refine (go_watch A two_ne_zero).then fun _ c A => ?_
  simp only [update_idem] at A
  let m₂ := fetched (j false (M 2)) 1 true (f 2)
  refine (go_tell (l := []) (m' := j true m₂) (b' := (b.give 0 1 false f).give 2 1 true f) A hj (by
    rw [update_of_ne two_ne_zero, update_self]
    simp only [Machine.step, j, set_runs]
    exact .passes List.mem_cons_self (.fetch (N := N) (by simp [t, Prep.may, Prep.give, hn, hf, hj, Task.receivers, new]) (by simp [Prep.give])
      (.ora .ret)))).then fun _ c A => ?_
  rw [update_comm two_ne_zero.symm, update_idem] at A
  refine (go_tell A hi (by rw [update_self]; exact k₄ (List.mem_cons_of_mem _ List.mem_cons_self))).then fun _ c A => ?_
  refine (go_check A hi (mem _) one (by simpa [first, second] using far _) (by rw [update_self]; exact k₅) (k₃ _)).then fun _ c A => ?_
  refine (go_watch A two_ne_zero).then fun _ c A => ?_
  simp only [update_idem] at A
  refine (go_tell (l := [.key key]) (m' := (j true m₂).store (D.lab 1) 1 ⟨new, true, 0, dqOf 0 0⟩) (b' := (b.give 0 1 false f).give 2 1 true f) A hj (by
    rw [update_of_ne two_ne_zero, update_self]
    simp only [Machine.step, j, set_runs]
    refine .passes List.mem_cons_self (.ora ?_)
    rw [if_pos (fits _ _)]; exact .ret)).mono fun c ⟨s, A, e, g⟩ => ?_
  refine ⟨_, _, [_, _], by simp [Machine.store], by simp [Machine.store, Machine.set, j, m₂, fetched, h2, Machine.init], fun x hx => ?_, by simp, s, A, e, D.less g⟩
  simp only [List.mem_cons] at hx
  rcases hx with rfl | rfl | hx
  exacts [le_rfl, le_rfl, (hU x hx).trans_le zero_le_one]
theorem go_loading {U p} (A : D.At c k l₀ M b U []) (hk : ∀ u, (2, 4, u) ∉ k) (st : (M 2).stored 1 = some ⟨new, true, 0, dqOf 0 0⟩)
    (hU : ∀ x ∈ U, x.1 ≤ 1) (hn : b.named 3 = some (.batch 1 new {2, 3} p, N)) (hd : b.drawn 3 = some f) (hf : (2, 3, false) ∉ b.fetched) :
    D.Go loading c fun c' => ∃ M' U b x, (M' 2).loaded 3 = some x ∧ x.hold = new ∧ x.task.S = {2, 3} ∧ (M' 2).spent = (M 2).spent ∧
      D.At c' ((2, 4, .other (.batch 3 1 {2, 3} p)) :: k) l₀ M' b U [] := by
  have hj : ¬ bad 2 := by simp [bad]
  let t := Task.batch 1 new {2, 3} p
  let m := fetched (M 2) 3 false (f 2)
  let bm (L : List In) := m.set (D.lab 4) (Run.batch 3 t 1 new L)
  have stp (L y) : (bm L).step 2 (D.lab 4) (.inr y) = (bm L).batch 2 (D.lab 4) 3 t 1 new (y :: L) := by simp only [Machine.step, bm, set_runs]
  have nxt (L L') : (bm L).set (D.lab 4) (Run.batch 3 t 1 new L') = bm L' := set_set ..
  refine .draw p ((go_start (m' := bm []) (l := []) (b' := b.give 2 3 false f) A hj ⟨hk, by trivial⟩ (by
    simp only [Machine.step, Machine.start, st, Option.elim]
    exact .fetch (N := N) (by simp [Prep.may, hn, hf, hj, Task.S]) hd (.ora (.send .ret)))).then fun _ c A => ?_)
  refine (go_check (m₁ := bm [.loaded 0 0]) (m₂ := bm [.committed, .loaded 0 0]) A hj ⟨by simp [Place.at, Task.S], by simp [Place.at, Task.S, Task.receivers]⟩
    (by ext x; simp [Channels.honest, bad, Task.S]; omega) (fun h => by have := hU _ h; omega)
    (by rw [update_self, stp, ← nxt [] [.loaded 0 0]]; exact ⟨_, fun _ => rfl⟩)
    (by rw [stp, ← nxt [.loaded 0 0] [.committed, .loaded 0 0]]; rfl)).then fun _ c A => ?_
  refine (go_tell (l := []) A hj (by rw [update_self, stp]; exact .passes List.mem_cons_self .ret)).mono fun c A => ?_
  obtain ⟨s, A, e, g⟩ := A
  exact ⟨_, _, _, ⟨t, D.lab 4, 1, new, 0, 0⟩, by simp, rfl, rfl, by simp [bm, m, Machine.set, fetched], s, A, e, D.less g⟩
end Desk
end Block.Played
