import Nunatak.Engine.Keygen.Proof.Sound.Finals
/-! # What the rounds of an honest party say of the tables

Round 2 gives the run's name and the pair key with the corrupt party. A verifier's message that carries a final carries its
digests too (`Sends`), and a verifier that passes its test took such a message with its own digests (`Tests`). -/
noncomputable section
namespace Nunatak.Engine.Keygen.Sound
open Classical Finset Function Common Nunatak.Protocol
variable {G : FieldQ} {κ : Kem} {Yb : Type} (F : Str32 → Name → Yb × KRec G) (c : Party)
  (coins : Party → Party → κ.Coins) (i : Party) (vals : Str64 → Name → Option (Yb × KRec G)) (T : Table G κ) (d : KRec G)

/-- `f` is the party's final of proof `p` on its digests `g`, as first or as second verifier. -/
def Mine (st : PState G κ) (p : Fin 3) (g : Fin 6 → Str64) (f : Final G) : Prop :=
  (st.role = firstRole p ∧ First T st.sid p (valOf F c vals d st) (bodyOf st p) g f ∧
    ∀ d', mkInst p (valOf F c vals d st) = mkInst p (valOf F c vals d' st)) ∨
  (st.role ≠ firstRole p ∧ Second T st.sid p (valOf F c vals d st) (bodyOf st p) g f)
/-- The party's program of its final of proof `p` gives `f`. -/
def Gives (st : PState G κ) (p : Fin 3) (f : Final G) : Prop :=
  (st.role = firstRole p ∧ Ok (allowed F c coins i vals T) (firstFin st p) f) ∨
  (st.role ≠ firstRole p ∧ Ok (allowed F c coins i vals T) (secondFin st p) f)
/-- Two states agree on what a verifier of proof `p` reads. -/
def Same (p : Fin 3) (st st' : PState G κ) : Prop :=
  st'.me = st.me ∧ st'.roles = st.roles ∧ st'.sid = st.sid ∧ st'.keys = st.keys ∧ bodyOf st' p = bodyOf st p
/-- The message to `j` carries the party's final of proof `p`, with its digests. -/
def Sends (st : PState G κ) (out : Outbox G κ) (p : Fin 3) (j : Party) : Prop :=
  ∀ m, out j = some m → ∃ hd B g f, m = .body hd B ∧ hd.2 = some g ∧ finalIn B = some f ∧ Mine F c vals T d st p g f
/-- The message from `j` carries a final of proof `p` with the party's digests, and it passes with the party's final. -/
def Tests (st : PState G κ) (ib : Outbox G κ) (p : Fin 3) (j : Party) : Prop :=
  ∃ hd B g f f', ib j = some (.body hd B) ∧ hd.2 = some g ∧ finalIn B = some f ∧ Mine F c vals T d st p g f' ∧
    (st.role = firstRole p → Passes f' f) ∧ (st.role ≠ firstRole p → Passes f f')

variable {F c coins i vals T d} {st st' : PState G κ} {p : Fin 3}
theorem Same.role (h : Same p st st') : st'.role = st.role := by unfold PState.role; rw [h.1, h.2.1]
theorem Same.val (h : Same p st st') (d : KRec G) : valOf F c vals d st' = valOf F c vals d st := by
  funext K; unfold valOf; rw [h.2.1, h.2.2.1, h.2.2.2.1]
theorem Mine.congr {g : Fin 6 → Str64} {f : Final G} (h : Mine F c vals T d st p g f) (e : Same p st st') :
    Mine F c vals T d st' p g f := by
  unfold Mine at h ⊢
  simp only [e.role, e.val, e.2.2.1, e.2.2.2.2]
  exact h
theorem Sends.congr {out : Outbox G κ} {j : Party} (h : Sends F c vals T d st out p j) (e : Same p st st') :
    Sends F c vals T d st' out p j := fun m hm =>
  let ⟨hd, B, g, f, h1, h2, h3, h4⟩ := h m hm; ⟨hd, B, g, f, h1, h2, h3, h4.congr e⟩
theorem Tests.congr {ib : Outbox G κ} {j : Party} (h : Tests F c vals T d st ib p j) (e : Same p st st') :
    Tests F c vals T d st' ib p j :=
  let ⟨hd, B, g, f, f', h1, h2, h3, h4, h5⟩ := h; ⟨hd, B, g, f, f', h1, h2, h3, h4.congr e, e.role ▸ h5⟩
theorem Gives.mine {f : Final G} (h : Gives F c coins i vals T st p f) (e : Same p st st') {g : Fin 6 → Str64}
    (hg : Ok (allowed F c coins i vals T) (st'.myDigests p) g) : Mine F c vals T d st p g f := by
  have hd := ok_myDigests hg d
  rw [e.role, e.val, e.2.2.1, e.2.2.2.2] at hd
  rcases h with ⟨r, h⟩ | ⟨r, h⟩
  · obtain ⟨g', h1, h2⟩ := ok_firstFin h d
    obtain rfl : g' = g := Option.some.inj (h1.1.symm.trans (hd.resolve_right fun x => x.1 r).2)
    exact .inl ⟨r, h1, h2⟩
  · obtain ⟨g', δ, x, lv, h1, h2, h3⟩ := ok_secondFin h d
    obtain ⟨-, p', δ', x', lv', h4, h5⟩ := hd.resolve_left fun x => r x.1
    rw [h1] at h4; cases h4
    obtain rfl := h2.unique h5
    exact .inr ⟨r, δ, x, lv, h1, h2, h3⟩

section Heads
variable {τ : (x : PCall G κ) → x.Reply → Prop}
theorem ok_mapM {γ δ : Type} {f : γ → PProg G κ δ} {l : List γ} {r : List δ} (h : Ok τ (l.mapM f) r) :
    ∀ y ∈ r, ∃ x ∈ l, Ok τ (f x) y := by
  induction l generalizing r with
  | nil => obtain rfl := ok_pure.1 h; simp
  | cons x l ih =>
    simp only [List.mapM_cons, ok_bind, ok_pure] at h
    obtain ⟨a, ha, r', hr, rfl⟩ := h
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨x, by simp, ha⟩
    · obtain ⟨z, hz, h⟩ := ih hr y hy; exact ⟨z, by simp [hz], h⟩
theorem ok_headsTo {r : ℕ} {j : Party} {hd : Heads} (h : Ok τ (st.headsTo r j) hd)
    (e : finalOf r st.role (st.roles.symm j) = some p) : ∃ g, hd.2 = some g ∧ Ok τ (st.myDigests p) g := by
  simp only [PState.headsTo, e, ok_ite, ok_bind, ok_pure, ok_map] at h
  rcases h with ⟨-, _, -, _, ⟨g, hg, rfl⟩, rfl⟩ | ⟨-, _, -, _, ⟨g, hg, rfl⟩, rfl⟩ <;> exact ⟨g, rfl, hg⟩
theorem ok_take {r : ℕ} {j : Party} {ib : Outbox G κ} {B : Body G} (h : Ok τ (st.take r j ib) (B, st'))
    (e : finalOf r (st.roles.symm j) st.role = some p) :
    ∃ hd g, ib j = some (.body hd B) ∧ hd.2 = some g ∧ Ok τ (st'.myDigests p) g := by
  unfold PState.take at h
  split at h
  next hd b hb =>
    simp only [e, ok_ite, ok_bind, ok_pure, ok_map, ok_need] at h
    obtain ⟨_, -, h⟩ := h
    rcases h with ⟨-, _, -, _, ⟨g, hg, rfl⟩, _, rfl, h⟩ | ⟨-, _, -, _, ⟨g, hg, rfl⟩, _, rfl, h⟩ <;>
    · cases h; exact ⟨_, g, hb, rfl, hg⟩
  next => simp at h
theorem take_eq {r : ℕ} {j : Party} {ib : Outbox G κ} {B : Body G} (h : Ok τ (st.take r j ib) (B, st')) :
    st' = st.keep r j B := post_take _ _ _ _ _ _ h
theorem ok_sendWith {r : ℕ} {ms : List (Party × Body G)} {out : Outbox G κ} (h : Ok τ (st.sendWith r ms) out) {j : Party}
    {m : Msg G κ} (hm : out j = some m) : ∃ B hd, (j, B) ∈ ms ∧ m = .body hd B ∧ Ok τ (st.headsTo r j) hd := by
  simp only [PState.sendWith, ok_bind, ok_pure] at h
  obtain ⟨hs, h, rfl⟩ := h
  obtain ⟨⟨j', m'⟩, hf, rfl⟩ := Option.map_eq_some_iff.1 hm
  obtain rfl : j' = j := by simpa using List.find?_some hf
  obtain ⟨⟨j'', B⟩, hx, h⟩ := ok_mapM h _ (List.mem_of_find?_eq_some hf)
  simp only [ok_bind, ok_pure] at h
  obtain ⟨hd, h, e⟩ := h
  cases e
  exact ⟨B, hd, hx, rfl, h⟩
end Heads

theorem sends_of {r : ℕ} {ms : List (Party × Body G)} {out : Outbox G κ}
    (h : Ok (allowed F c coins i vals T) (st.sendWith r ms) out) {j : Party}
    (e : finalOf r st.role (st.roles.symm j) = some p)
    (hB : ∀ B, (j, B) ∈ ms → ∃ f, finalIn B = some f ∧ Gives F c coins i vals T st p f) : Sends F c vals T d st out p j := by
  intro m hm
  obtain ⟨B, hd, h1, rfl, h2⟩ := ok_sendWith h hm
  obtain ⟨g, h3, h4⟩ := ok_headsTo h2 e
  obtain ⟨f, h5, h6⟩ := hB B h1
  exact ⟨hd, B, g, f, rfl, h3, h5, h6.mine ⟨rfl, rfl, rfl, rfl, rfl⟩ h4⟩
theorem tests_of {r : ℕ} {j : Party} {ib : Outbox G κ} {B : Body G} {st₁ st₂ : PState G κ}
    (h : Ok (allowed F c coins i vals T) (st.take r j ib) (B, st₁)) (e : finalOf r (st.roles.symm j) st.role = some p)
    {f f' : Final G} (hf : finalIn B = some f) (hg : Gives F c coins i vals T st₂ p f') (hs : Same p st₂ st₁)
    (hp : (st₂.role = firstRole p → Passes f' f) ∧ (st₂.role ≠ firstRole p → Passes f f')) :
    Tests F c vals T d st₂ ib p j := by
  obtain ⟨hd, g, h1, h2, h3⟩ := ok_take h e
  exact ⟨hd, B, g, f, f', h1, h2, hf, hg.mine hs h3, hp⟩

/-! ## The rounds -/

variable {ib out : Outbox G κ} {ext : Over}
theorem round₃_D (e : st.role = 0) (h : Ok (allowed F c coins i vals T) (st.round₃ ib) (out, st')) :
    Sends F c vals T d st' out 1 (st.roles 2) := by
  simp only [PState.round₃, e, if_true, ok_bind, ok_pure] at h
  obtain ⟨_, -, ⟨b, st₁⟩, ht, f, hf, _, ho, h⟩ := h
  cases h
  obtain rfl := take_eq ht
  refine (sends_of ho (p := 1) ?_ fun B hB => ⟨f, ?_, .inl ⟨e, hf⟩⟩).congr ⟨rfl, rfl, rfl, rfl, rfl⟩
  · show finalOf 3 st.role (st.roles.symm (st.roles 2)) = _
    rw [e, Equiv.symm_apply_apply]; rfl
  · obtain rfl : B = .final f := by simpa using hB
    rfl
theorem round₃_E₁ (e : st.role = 1) (h : Ok (allowed F c coins i vals T) (st.round₃ ib) (out, st')) :
    Sends F c vals T d st' out 0 (st.roles 2) := by
  simp only [PState.round₃, e, Fin.reduceEq, if_true, if_false, ok_bind, ok_pure] at h
  obtain ⟨_, -, ⟨b, st₁⟩, ht, f, hf, _, ho, h⟩ := h
  cases h
  obtain rfl := take_eq ht
  refine (sends_of ho (p := 0) ?_ fun B hB => ⟨f, ?_, .inl ⟨e, hf⟩⟩).congr ⟨rfl, rfl, rfl, rfl, rfl⟩
  · show finalOf 3 st.role (st.roles.symm (st.roles 2)) = _
    rw [e, Equiv.symm_apply_apply]; rfl
  · obtain rfl : B = .final f := by simpa using hB
    rfl
theorem round₃_E₂ (e : st.role = 2) (h : Ok (allowed F c coins i vals T) (st.round₃ ib) (out, st')) :
    Sends F c vals T d st' out 0 (st.roles 1) ∧ Sends F c vals T d st' out 1 (st.roles 0) := by
  simp only [PState.round₃, e, Fin.reduceEq, if_true, if_false, ok_bind, ok_pure] at h
  obtain ⟨_, -, ⟨b, st₁⟩, ht, ⟨b', st₂⟩, ht', f₀, hf₀, f₁, hf₁, o₂, -, xC, -, sB, -, δ, -, ⟨lv, g⟩, -, _, ho, h⟩ := h
  cases h
  obtain rfl := take_eq ht
  obtain rfl := take_eq ht'
  have e0 : st.role ≠ firstRole 0 := by rw [e]; decide
  have e1 : st.role ≠ firstRole 1 := by rw [e]; decide
  refine ⟨(sends_of ho (p := 0) ?_ fun B hB => ⟨f₀, ?_, .inr ⟨e0, hf₀⟩⟩).congr ⟨rfl, rfl, rfl, rfl, rfl⟩,
    (sends_of ho (p := 1) ?_ fun B hB => ⟨f₁, ?_, .inr ⟨e1, hf₁⟩⟩).congr ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  · show finalOf 3 st.role (st.roles.symm (st.roles 1)) = _
    rw [e, Equiv.symm_apply_apply]; rfl
  · obtain rfl : B = .signerFinal δ _ lv f₀ := by simpa using hB
    rfl
  · show finalOf 3 st.role (st.roles.symm (st.roles 0)) = _
    rw [e, Equiv.symm_apply_apply]; rfl
  · obtain rfl : B = .digestsFinal g f₁ := by simpa using hB
    rfl
theorem round₄_D (e : st.role = 0) (h : Ok (allowed F c coins i vals T) (st.round₄ ib) (out, st')) :
    Tests F c vals T d st' ib 1 (st.roles 2) ∧ Sends F c vals T d st' out 2 (st.roles 1) := by
  simp only [PState.round₄, e, if_true, ok_bind, ok_pure] at h
  obtain ⟨_, -, ⟨b, st₁⟩, ht, _, rfl, h⟩ := h
  dsimp only at h ⊢
  split at h
  swap
  · simp at h
  simp only [ok_bind, ok_pure, ok_need] at h
  obtain ⟨a, ha, _, hp, f, hf, _, ho, h⟩ := h
  cases h
  obtain rfl := take_eq ht
  refine ⟨(tests_of ht (p := 1) ?_ (by rfl) (.inl ⟨e, ha⟩) ⟨rfl, rfl, rfl, rfl, rfl⟩
      ⟨fun _ => hp, fun x => absurd e x⟩).congr ⟨rfl, rfl, rfl, rfl, rfl⟩,
    (sends_of ho (p := 2) ?_ fun B hB => ⟨f, ?_, .inl ⟨e, hf⟩⟩).congr ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  · rw [e, Equiv.symm_apply_apply]; rfl
  · show finalOf 4 st.role (st.roles.symm (st.roles 1)) = _
    rw [e, Equiv.symm_apply_apply]; rfl
  · obtain rfl : B = .final f := by simpa using hB
    rfl
theorem round₄_E₁ (e : st.role = 1) (h : Ok (allowed F c coins i vals T) (st.round₄ ib) (out, st')) :
    Tests F c vals T d st' ib 0 (st.roles 2) ∧ Sends F c vals T d st' out 2 (st.roles 0) := by
  simp only [PState.round₄, e, Fin.reduceEq, if_true, if_false, ok_bind, ok_pure] at h
  obtain ⟨_, -, ⟨b, st₁⟩, ht, _, rfl, h⟩ := h
  dsimp only at h ⊢
  split at h
  swap
  · simp at h
  simp only [ok_bind, ok_pure, ok_need] at h
  obtain ⟨a, ha, _, hp, f, hf, _, ho, h⟩ := h
  cases h
  obtain rfl := take_eq ht
  have e2 : st.role ≠ firstRole 2 := by rw [e]; decide
  refine ⟨(tests_of ht (p := 0) ?_ (by rfl) (.inl ⟨e, ha⟩) ⟨rfl, rfl, rfl, rfl, rfl⟩
      ⟨fun _ => hp, fun x => absurd e x⟩).congr ⟨rfl, rfl, rfl, rfl, rfl⟩,
    (sends_of ho (p := 2) ?_ fun B hB => ⟨f, ?_, .inr ⟨e2, hf⟩⟩).congr ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  · rw [e, Equiv.symm_apply_apply]; rfl
  · show finalOf 4 st.role (st.roles.symm (st.roles 0)) = _
    rw [e, Equiv.symm_apply_apply]; rfl
  · obtain rfl : B = .final f := by simpa using hB
    rfl
theorem round₄_E₂ (e : st.role = 2) (h : Ok (allowed F c coins i vals T) (st.round₄ ib) (out, st')) :
    Tests F c vals T d st' ib 0 (st.roles 1) ∧ Tests F c vals T d st' ib 1 (st.roles 0) := by
  simp only [PState.round₄, e, Fin.reduceEq, if_true, if_false, ok_bind, ok_pure] at h
  obtain ⟨_, -, ⟨b, st₁⟩, ht, ⟨b', st₂⟩, ht', _, rfl, h⟩ := h
  dsimp only at h ⊢
  split at h
  swap
  · simp at h
  simp only [ok_bind, ok_pure] at h
  obtain ⟨_, rfl, h⟩ := h
  split at h
  swap
  · simp at h
  simp only [ok_bind, ok_pure, ok_need] at h
  obtain ⟨a, ha, _, hp, a', ha', _, hp', h⟩ := h
  cases h
  obtain rfl := take_eq ht
  obtain rfl := take_eq ht'
  have e0 : st.role ≠ firstRole 0 := by rw [e]; decide
  have e1 : st.role ≠ firstRole 1 := by rw [e]; decide
  refine ⟨(tests_of ht' (p := 0) ?_ (by rfl) (.inr ⟨e0, ha⟩) ⟨rfl, rfl, rfl, rfl, rfl⟩
      ⟨fun x => absurd x e0, fun _ => hp⟩).congr ⟨rfl, rfl, rfl, rfl, rfl⟩,
    (tests_of ht (p := 1) ?_ (by rfl) (.inr ⟨e1, ha'⟩) ⟨rfl, rfl, rfl, rfl, ?_⟩
      ⟨fun x => absurd x e1, fun _ => hp'⟩).congr ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  · show finalOf 3 (st.roles.symm (st.roles 1)) st.role = _
    rw [e, Equiv.symm_apply_apply]; rfl
  · rw [e, Equiv.symm_apply_apply]; rfl
  · simp [bodyOf, PState.keep]
theorem round₅_D (e : st.role = 0) (h : Ok (allowed F c coins i vals T) (st.round₅ ext ib) (out, st')) :
    Tests F c vals T d st' ib 2 (st.roles 1) := by
  simp only [PState.round₅, e, if_true, ok_bind, ok_pure] at h
  obtain ⟨_, -, ⟨b, st₁⟩, ht, _, rfl, h⟩ := h
  dsimp only at h ⊢
  split at h
  swap
  · simp at h
  simp only [ok_bind, ok_pure, ok_need] at h
  obtain ⟨a, ha, _, hp, h⟩ := h
  cases h
  obtain rfl := take_eq ht
  refine (tests_of ht (p := 2) ?_ (by rfl) (.inl ⟨e, ha⟩) ⟨rfl, rfl, rfl, rfl, rfl⟩
      ⟨fun _ => hp, fun x => absurd e x⟩).congr ⟨rfl, rfl, rfl, rfl, rfl⟩
  rw [e, Equiv.symm_apply_apply]; rfl
theorem round₅_E₁ (e : st.role = 1) (h : Ok (allowed F c coins i vals T) (st.round₅ ext ib) (out, st')) :
    Tests F c vals T d st' ib 2 (st.roles 0) := by
  simp only [PState.round₅, e, Fin.reduceEq, if_true, if_false, ok_bind, ok_pure] at h
  obtain ⟨_, -, ⟨b, st₁⟩, ht, _, rfl, h⟩ := h
  dsimp only at h ⊢
  split at h
  swap
  · simp at h
  simp only [ok_bind, ok_pure, ok_need] at h
  obtain ⟨a, ha, _, hp, _, rfl, ms, -, _, -, h⟩ := h
  cases h
  obtain rfl := take_eq ht
  have e2 : st.role ≠ firstRole 2 := by rw [e]; decide
  refine (tests_of ht (p := 2) ?_ (by rfl) (.inr ⟨e2, ha⟩) ⟨rfl, rfl, rfl, rfl, rfl⟩
      ⟨fun x => absurd x e2, fun _ => hp⟩).congr ⟨rfl, rfl, rfl, rfl, rfl⟩
  rw [e, Equiv.symm_apply_apply]; rfl

/-! ## The run's name and the pair key with the corrupt party -/

theorem third_ne : ∀ i c : Party, i ≠ c → third i c ≠ c ∧ third i c ≠ i := by decide
theorem ok_shared (hi : st.me = i) (hc : i ≠ c) {cs : Party → Option (Cts κ)} {ss : Str32}
    (h : Ok (allowed F c coins i vals T) (st.shared cs c) ss) :
    ssOf c coins i (fun j => (st.heard₀ j).getD default) (fun j => (cs j).getD default) = some ss := by
  subst hi
  unfold PState.shared at h
  unfold ssOf
  split_ifs at h ⊢
  · split at h
    next ct e =>
      obtain ⟨l, e1, e2⟩ := Option.bind_eq_some_iff.1 e
      have := ok_kem.1 h (third_ne _ _ hc).1
      simp only [e1, Option.getD_some, e2, Option.map_some, this]
    next => simp at h
  · split at h
    next ek e =>
      obtain ⟨l, e1, e2⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨y, hy, h⟩ := ok_bind.1 h
      obtain rfl := ok_pure.1 h
      have := ok_kem.1 hy (third_ne _ _ hc).1
      simp only [e1, Option.getD_some, e2, Option.map_some, this]
    next => simp at h
theorem round₂_key (hi : st.me = i) (hc : i ≠ c) (h : Ok (allowed F c coins i vals T) (st.round₂ ib) (out, st')) :
    ∃ b₀ b₁, T (.sha st.roles b₀ b₁) = some st'.sid ∧ b₀ i = (st.heard₀ i).getD default ∧
      st'.keys (third i c) = keyOf F c coins i b₀ b₁ st'.sid := by
  simp only [PState.round₂, ok_bind] at h
  obtain ⟨_, -, _, -, ss₁, h1, ss₂, h2, sid, hs, k₁, hk₁, k₂, hk₂, h⟩ := h
  have e : st'.sid = sid ∧ st'.keys = fun p =>
      if p = third st.me (st.me + 1) then k₁ else if p = third st.me (st.me + 2) then k₂ else 0 := by
    refine (?_ : Post (fun o => o.2.sid = sid ∧ o.2.keys = _) _) _ _ h
    repeat' first
      | with_reducible refine Post.bind fun _ => ?_
      | with_reducible refine Post.pure ?_
      | split
    all_goals exact ⟨rfl, rfl⟩
  refine ⟨_, _, e.1 ▸ hs.tab, rfl, ?_⟩
  rw [e.1, e.2, keyOf]
  have : ∀ i c : Party, i ≠ c → c = i + 1 ∨ (c = i + 2 ∧ third i c ≠ third i (i + 1)) := by decide
  rcases this i c hc with e | ⟨e, ne⟩
  · have hk := ok_kem.1 hk₁ (by rw [hi, ← e]; exact (third_ne _ _ hc).1)
    rw [show st.me + 1 = c by rw [hi, e]] at h1
    rw [ok_shared hi hc h1, Option.getD_some, ← hk, hi, ← e]
    exact if_pos rfl
  · have hk := ok_kem.1 hk₂ (by rw [hi, ← e]; exact (third_ne _ _ hc).1)
    rw [show st.me + 2 = c by rw [hi, e]] at h2
    rw [ok_shared hi hc h2, Option.getD_some, ← hk, hi, ← e]
    exact (if_neg ne).trans (if_pos rfl)

end Nunatak.Engine.Keygen.Sound
