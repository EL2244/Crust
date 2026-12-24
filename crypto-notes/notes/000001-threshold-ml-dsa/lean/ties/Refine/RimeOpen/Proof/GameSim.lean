import Refine.RimeOpen.Proof.GameModel
import Refine.Rime.Proof.GameKeys
import Refine.Rime.Proof.Wire
/-! # The relation between the game on the code of the open form and the model's game behind the front -/
noncomputable section
namespace Rime.Tie.OpenTie.Code
attribute [local instance] plainForm
open Classical Function Aeneas Aeneas.Std Result Rust rime Rime.Encoding Rime.Open
open Common hiding fixed
variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} {α β : Type}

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

variable [X : rime.Ext] (O : Oracles φ κ) (D : Description (G φ κ) → Slice U8) (L : Description (G φ κ) → KeyLinks φ κ × Links φ κ)
/-- The claims on calls, with a choice of bytes and relations for each description. -/
def Meets : Prop := ∀ p, Names p → slice (paramsBytes (wire φ κ) p) = ok (D p) ∧ Keys O p (D p) (L p).1 ∧
  ∀ x g a, (L p).1.signer x g a → Signs O (L p).2 x g a
omit X
variable (m : Outer.State ℓ (φ.world κ))
def At (n : ℕ) (P : Links φ κ → Group (G φ κ) → Held (G φ κ) → Prop) : Prop := ∃ p ∈ m.description, ∃ y ∈ m.processes[n]?, P (L p).2 y.1 y.2
structure KeptIs (n : ℕ) (k : Kept φ κ) (st : Outer.Store ℓ (φ.world κ)) (c r : Dig → Option (SignerSet (G φ κ))) : Prop where
  offered : Both k.offered st.offered fun hd o f => At L m n fun R g a => R.offer g a o (f, hd)
  committed : Both k.committed st.committed fun hd x y => y.u = hd ∧ y.S = x.2 ∧ c hd = some x.2 ∧ At L m n fun R g a => a.i ∈ y.S.1 ∧ R.committed g a x.1 y
  revealed : Both k.revealed st.revealed fun hd x y => y.1.u = hd ∧ y.1.S = x.2.1 ∧ y.2 = x.2.2 ∧ r hd = some x.2.1 ∧
    At L m n fun R g a => a.i ∈ y.1.S.1 ∧ R.revealed g a x.1 y.1 y.2
/-- The session key of the run is made. -/
def Dealt : Run (G φ κ) → Prop
  | .one _ rs _ => φ.made (hk O (.rootKey (hk O (.dealDraw rs .root)))).2
  | a => SessionMade O a
def RunIs (x : Fin ℓ.n × Option keygen.KeyGen) (y : Fin ℓ.n × Option (Run (G φ κ))) (z : Fin ℓ.n × ℕ) : Prop :=
  x.1 = z.1 ∧ y.1 = x.1 ∧ ∃ p ∈ m.description, match x.2, y.2 with
    | some a, some a' => (L p).1.run y.1 (m.seed y.1) a a' ∧ z.2 = roundOf a' ∧ Dealt O a'
    | none, none => True
    | _, _ => False
def ProcessIs (x : session.Signer × Fin ℓ.n × Group (G φ κ)) (y : Group (G φ κ) × Held (G φ κ)) (z : Fin ℓ.n) : Prop :=
  x.2.1 = y.2.i ∧ x.2.2 = y.1 ∧ z = y.2.i ∧ ∃ p ∈ m.description, (L p).1.signer x.1 y.1 y.2
structure Sim (vk : Outer.Keys ℓ (φ.world κ)) (s : State φ κ) (f : Front φ κ) (m : Outer.State ℓ (φ.world κ)) : Prop where
  (alive : s.crashed = false) (valid : s.void = false) (seed : s.seed = m.seed) (vk1 : s.vk = vk) (vk2 : m.vk = vk)
  (keys : ∀ j ∉ κ.C, φ.made (hk O (.identity (m.seed j))) ∧ vk j = some (φ.pub (hk O (.identity (m.seed j)))))
  (desc : s.description = m.description) (desc' : f.description = m.description)
  (names : ∀ p ∈ m.description, Names p ∧ ∀ j ∉ κ.C, vk j = some (p.keys j)) (log : s.log = m.log)
  (runs : Rel3 (RunIs O L m) s.runs m.runs f.runs) (processes : Rel3 (ProcessIs L m) s.processes m.processes f.processes)
  (kept : ∀ n, KeptIs L m n (s.kept n) (m.kept n) (f.committed n) (f.revealed n))
variable {O D L m} {vk : Outer.Keys ℓ (φ.world κ)} {s : State φ κ} {f : Front φ κ}
theorem At.get {n P p g a} (h : At L m n P) (hp : m.description = some p) (e : m.processes[n]? = some (g, a)) : P (L p).2 g a := by
  obtain ⟨q, h1, y, h2, h3⟩ := h
  rw [hp] at h1; rw [e] at h2; cases h1; cases h2; exact h3
theorem KeptIs.mono {m' n k st c r} (h : KeptIs L m n k st c r) (h1 : ∀ p ∈ m.description, p ∈ m'.description)
    (h2 : ∀ y ∈ m.processes[n]?, y ∈ m'.processes[n]?) : KeptIs L m' n k st c r :=
  have t {P} : At L m n P → At L m' n P := fun ⟨p, a, y, b, c⟩ => ⟨p, h1 p a, y, h2 y b, c⟩
  ⟨h.1.mono fun _ _ _ => t, h.2.mono fun _ _ _ a => ⟨a.1, a.2.1, a.2.2.1, t a.2.2.2⟩,
    h.3.mono fun _ _ _ a => ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, t a.2.2.2.2⟩⟩
theorem Sim.step (h : Sim O L vk s f m) (n gid i l) {k st} {c r} (hk : KeptIs L m n k st c r) :
    Sim O L vk (s.note n k gid i l) { f with committed := update f.committed n c, revealed := update f.revealed n r } (after m n gid i st l) :=
  { h with
    log := congrArg (_ ++ ·) h.log
    kept := fun n' => by
      by_cases e : n' = n
      · subst e; simp only [State.note, after, update_self]; exact hk.mono (fun _ a => a) fun _ a => a
      · simp only [State.note, after, update_of_ne e]; exact (h.kept n').mono (fun _ a => a) fun _ a => a }
theorem Sim.same (h : Sim O L vk s f m) (n gid i l) {k st} (hk : KeptIs L m n k st (f.committed n) (f.revealed n)) :
    Sim O L vk (s.note n k gid i l) f (after m n gid i st l) := by simpa only [update_eq_self] using h.step n gid i l hk
theorem Sim.idle (h : Sim O L vk s f m) (n gid i) {st} (e : st = m.kept n) : Sim O L vk s f (after m n gid i st []) := by
  subst e; simpa only [after, update_eq_self, List.map_nil, List.nil_append] using h
/-- A process without a model process keeps nothing. -/
theorem Sim.empty (h : Sim O L vk s f m) {n} (e : m.processes[n]? = none) (hd : Dig) :
    (s.kept n).offered hd = none ∧ (s.kept n).committed hd = none ∧ (s.kept n).revealed hd = none := by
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
theorem head_eq {b : Slice U8} {hd : Dig} {l : ℕ} {rest : Bytes} (h : (bytes b.val).take l = hd.bytes ++ rest) : handle b = hd := by
  rw [handle, fixed, ← List.take_append_drop l (bytes b.val), h, List.append_assoc, fix_append]
theorem ask_none {b : Slice U8} {l} {S : SignerSet (G φ κ)} (h : decode (ReadsAsk (handle b) S ((bytes b.val).take l)) = none) (y) :
    ¬ IsAsk S ((bytes b.val).take l) y := fun a => by
  cases y with
  | reveal u pick cms padded ctx M =>
    obtain rfl : handle b = u := head_eq (by rw [a.2, revealRequestBytes]; simp only [List.append_assoc]; rfl)
    refine decode_none h ⟨pick, fun j => if j ∈ S.1 then cms j else 0, padded, ctx, M⟩ ⟨⟨a.1, a.2.trans ?_⟩, fun j hj => if_neg hj⟩
    unfold revealRequestBytes; congr 5; funext j; exact (if_pos j.2).symm
  | _ => exact a
theorem row_of {n w : ℕ} (S : Finset (Fin n)) (b : Bytes) (h : b.length = w * S.card) (hw : 0 < w) :
    ∃ y : Fin n → B w, b = (listOf S).flatMap (fun j => (y j).bytes) ∧ ∀ j ∉ S, y j = 0 := by
  have hc : (chunks w b).length = (listOf S).length := by rw [chunks_length, listOf_length, h, Nat.mul_div_cancel_left _ hw]
  refine ⟨fun j => (chunks w b).getD ((listOf S).idxOf j) 0, ?_, fun j hj => ?_⟩
  · rw [← List.flatMap_map (f := fun j => (chunks w b).getD ((listOf S).idxOf j) 0) (g := B.bytes), show (listOf S).map _ = chunks w b from
      List.ext_getElem (by simp [hc]) fun k h1 h2 => by
        simp [(listOf_nodup _).idxOf_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2], flatMap_chunks (n := S.card) _ h]
  · exact List.getD_eq_default _ _ (by rw [hc]; exact (List.idxOf_eq_length (by simpa using hj)).ge)
theorem sign_reads {b : Slice U8} {S : SignerSet (G φ κ)} {i : Fin ℓ.n} (hi : i ∈ S.1) (l : b.length = 64 + 48 * ℓ.t + 4627 * (ℓ.t - 1)) :
    ∃ y, ReadsSign (handle b) S i (bytes b.val) y := by
  have l' : (bytes b.val).length = 64 + 48 * ℓ.t + 4627 * (ℓ.t - 1) := (Rust.bytes_length _).trans l
  have c : S.1.card = ℓ.t := S.2
  obtain ⟨x, x1, x2⟩ := row_of (w := 48) S.1 (((bytes b.val).drop 64).take (48 * ℓ.t)) (by simp only [List.length_take, List.length_drop, l', c]; omega) (by decide)
  obtain ⟨y, y1, y2⟩ := row_of (w := 4627) (S.1.erase i) (((bytes b.val).drop 64).drop (48 * ℓ.t))
    (by rw [Finset.card_erase_of_mem hi, c]; simp only [List.length_drop, l']; omega) (by decide)
  refine ⟨(x, y), ?_, x2, y2⟩
  rw [signRequestBytes, ← x1, ← y1, handle, fixed, bytes_fix _ (by omega), List.append_assoc, List.take_append_drop, List.take_append_drop]
end Rime.Tie.OpenTie.Code
