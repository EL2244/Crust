import MoulinMajority.Adaptive.OnBytes.Counted.Witness.Spec
import MoulinMajority.Adaptive.OnBytes.Witness.Run.Top
import MoulinMajority.Counted.Witness.Proof.LibraryWinShort
import Moulin.Proof.Chain.WitLive
/-! # A key generation on bytes by short moves, at a table with a constant H -/
open MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.ByteMove.Run.OnBytes
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinMajority.Approvals (Does)
open MoulinMajority.Adaptive.Witness (three)
open MoulinMajority.Adaptive.OnBytes.Witness.Run (MoveRel)
open MoulinMajority.Counted.Witness (Mv Short short_roster short_start short_reply common_le private_le)
variable {σ : Type} {Got : ℕ → Wires Tri → σ → Prop} {g : Oracles} {h : Bytes → Dig} {L : Low σ g h} {pk : Sit → Bytes}

/-- A move of a key generation on the wire with falls. -/
def fallen : Mv Tri → Adaptive.OnBytes.ByteMove three | .roster ρ d => .committee ρ d | .start j d => .start j d | .reply c u v => .reply c u v
/-- Short moves of a key generation keep Got. -/
def Kept (Got : ℕ → Wires Tri → σ → Prop) (L : Low σ g h) : Prop := ∀ (x : Mv Tri) {y y' n w m w' m'}, Short x → MoveRel x.real y (fallen x) y' →
  Got n w m → L.Makes x.real (w, m) y (w', m') → Got (n + 1) w' m'
theorem Begun'.short (u : Kept Got L) (ky : Keys pk) (j : Sit) {w m} (b : Begun' Got L pk j.val w m) : ∃ w' m', Begun' Got L pk (j.val + 1) w' m' := by
  obtain ⟨b1, ⟨rfl, b2⟩, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := b
  have lt : j.val < 3 := j.2
  have d : Does g (.start j tK) (L.core m) (.sent {}) ((L.core m).1.begun Task.plan j tK, (L.core m).2) :=
    does_start ⟨tK_ok, by simp [Task.parties, Task.receivers, on_zero, show Tri.corrupt = ∅ from rfl], by rw [b9]; show _ < 64; omega, rfl, fun l => by
      have := leads_zero (t := tK) on_zero l
      rw [List.length_eq_zero_iff.1 (b9.trans this)]; decide⟩
  obtain ⟨y, l, m', t, c, kp, r⟩ := walks.2.1 _ g h L w m j _ tK _ _ ⟨ky, b2, .inl ⟨rfl, rfl⟩⟩ (fun _ => by omega) d
  refine ⟨_, m', u (.start j _) (short_start j List.length_ofFn) (.start j _ _ List.length_ofFn) b1 t, ⟨rfl, b2⟩, b3, by simp [b4],
    by have := kp.1; simp [Task.attempts] at this; omega, ?_⟩
  rw [c]
  refine ⟨b6, b7, b8, by simp [World.begun, b9], fun c a e => (get_snoc e).elim (b10 c a) fun e => ⟨j, (e.1.trans b9).symm, e.2⟩,
    fun c l' e => (get_snoc e).elim (b11 c l') fun ⟨e₁, e₂⟩ => ?_⟩
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, -, r13, r14, -⟩ := r
  subst e₂ e₁
  exact ⟨r1 ▸ b4.symm, r2, r3, by rw [r4, b9, b4], by rw [r5, b9, b4], r6, r7, r8, r9, r10, r11, r1 ▸ r13 rfl,
    List.length_eq_zero_iff.1 (by simpa [show tK.candidates = 0 from rfl] using r14)⟩
theorem begun_short (u : Kept Got L) (ky : Keys pk) {m} (a : Got 0 { pk := pk } m) (c : L.core m = .init) (r : 6 ≤ L.room m) :
    ∃ w m, Begun' Got L pk 3 w m := by
  obtain ⟨m', t, c', kp⟩ := walks.1 _ g h L { pk := pk } m ky rfl rfl
  have b : Begun' Got L pk 0 _ m' := ⟨u (.roster 0 _) (short_roster ky) (.committee ..) a t, ⟨rfl, rfl⟩, rfl, rfl, by have := kp.1; omega, by rw [c', c]; exact
    ⟨rfl, rfl, rfl, rfl, by simp [GameState.init], by simp⟩⟩
  obtain ⟨_, _, b⟩ := b.short u ky ⟨0, by decide⟩
  obtain ⟨_, _, b⟩ := b.short u ky ⟨1, by decide⟩
  exact b.short u ky ⟨2, by decide⟩
theorem rounds_short {S : Script} {ct y} {L : Low σ S.g h} (u : Kept Got L) (F : (lap' S ct y).Fit L)
    (first : ∃ w m, (lap' S ct y).Mid L 0 ∅ w m ∧ Got 4 w m) : ∃ w m, (lap' S ct y).Mid L 27 ∅ w m ∧ Got 85 w m :=
  all_rounds (N := 27) (X := fun n D => ∃ w m, (lap' S ct y).Mid L n D w m ∧ Got (4 + 3 * n + #D) w m)
    (fun n hn D j hj ⟨w, m, d, a⟩ => by
      obtain ⟨z, w', m', l, l', t, d', -⟩ := d.step walks.2.2.1 F hn hj
      obtain ⟨A, -, q⟩ := d.1
      refine ⟨w', m', d', card_insert_of_notMem hj ▸ u (.reply j.val _ _)
        (short_reply j (common_le n _ F.nonce) (private_le n _ j fun i hi => ?_)) (.reply ..) a t⟩
      obtain ⟨l, -, -, -, -, -, s⟩ := q i
      exact ((s rfl).2 j hi.symm).2)
    (fun n hn ⟨w, m, d, a⟩ => ⟨w, m, d.next F hn, by rwa [card_univ, Fintype.card_fin] at a⟩) first 27 le_rfl
/-- The table g with a constant H. -/
def level (g : Oracles) : Oracles := fun | .h _ => Chain.full | z => g z
theorem served_level {G : Setup} {β : Type} : ∀ p : PostCommit G β, servedLog (level g) p = servedLog g p
  | .ask (.matrix _) k | .ask (.weights ..) k | .ask (.store ..) k | .ask (.report _) k => congrArg (fun y => (_ :: y.1, y.2)) (served_level (k _))
  | .ask (.spend ..) _ | .ask (.offsets ..) _ | .send .. | .done _ | .fail => rfl
theorem key_level {T B rid wd key v} (u : KeyRun g T B rid wd key v) : KeyRun (level g) T B rid wd key v := by
  simp only [KeyRun, Late', served_level]; exact u
end MoulinMajority.ByteMove.Run.OnBytes

namespace MoulinMajority.Adaptive.OnBytes.Counted.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinMajority.Adaptive.Witness (three)
open MoulinMajority.Adaptive.OnBytes.Witness MoulinMajority.Adaptive.OnBytes.Witness.Run
open MoulinMajority.ByteMove.Run (Tri)
open MoulinMajority.ByteMove.Run.OnBytes (fallen Kept begun_short rounds_short key_level first_round' lap_fit')
open MoulinMajority.Counted.Witness (Mv Short)

theorem made_short : ∃ (g : Tab kit) (pk : _) (s₀ s : (Γ kit).σ) (l : List (Σ x : ByteMove three, x.Reply)) (ms : List (Mv Tri)),
    Fair kit g ∧ (∀ y, oraTab kit g (.h y) = Chain.full) ∧ (pk, s₀) ∈ (fixed g (Hop.raise ((Γ kit).first ()))).support ∧ Path kit g s₀ l s ∧
    l.map (·.1) = ms.map fallen ∧ ms.length = 85 ∧ (∀ x ∈ ms, Short x) ∧ s.1.1.fallen = ∅ ∧ let z : Stand three := s.1.2.2
    z.falls = [] ∧ z.opened = [] ∧ z.s.stored ≠ [] ∧ ∀ (c : ℕ) a, z.w.runs[c]? = some a → a.party.val = c ∧ a.transcript.task = .keygen 0 := by
  obtain ⟨g, T, B, rid, wd, key, v, u, -⟩ := MoulinMajority.ByteMove.Run.keyValues
  replace u := key_level u
  obtain ⟨κ, A, q, ⟨pl, -⟩, wide, -⟩ := id u
  obtain ⟨σ, tab, h, L, act, mover, low, fair, ora, hr, tied, sd, co, ⟨pk, m, f, ky, c, rm⟩, s1, s2⟩ := machine _ T rid wd pl wide
  let Got (n : ℕ) (w : MoulinMajority.Wires Tri) (m' : σ) : Prop := ∃ (w' : _) (l : List (Σ x : ByteMove three, x.Reply)) (ms : List (Mv Tri)), Rel w w' ∧
    Path kit tab (({ pk := pk }, (low m).1), (low m).2) l ((w', (low m').1), (low m').2) ∧ l.map (·.1) = ms.map fallen ∧ ms.length = n ∧ ∀ x ∈ ms, Short x
  have cl : Kept Got L := by
    rintro x y y' n w m₀ w₁ m₁ short r ⟨w', l, ms, rel, e, same, len, all⟩ t
    obtain ⟨w₁', t', rel'⟩ := wiresTied σ _ h L act mover tied _ _ _ _ w m₀ w₁ m₁ w' r rel t
    exact ⟨w₁', _, ms ++ [x], rel', path_snoc e (answers_of_walk kit tab ((w', (low m₀).1), (low m₀).2) _ y' w₁' (low m₁)
      (walk_of low sd (still_answer kit _ (by cases x <;> trivial) w') t')), by simp [same], by simp [len], by simpa [or_imp, forall_and, short] using all⟩
  obtain ⟨w, m₁, b⟩ := begun_short cl ky (Got := Got) ⟨{ pk := pk }, [], [], ⟨rfl, .nil, rfl, rfl, rfl, rfl⟩, .nil _, rfl, rfl, nofun⟩ c rm
  obtain ⟨κ, A, q, p, ν, ct, ok, nu, r⟩ := first_round' u b
  obtain ⟨w, m₂, ⟨⟨A', ⟨⟨base, seats⟩, -, p'⟩, -⟩, -⟩, w', l, ms, rel, got, rest⟩ :=
    rounds_short cl (lap_fit' ct _ ok ⟨s1, s2⟩ hr nu) ⟨w, m₁, r.2.2.2.1, r.1⟩
  refine ⟨tab, pk, _, _, l, ms, fair, fun y => congrFun ora _, f, got, rest.1, rest.2.1, rest.2.2, rel.fallen, ?_⟩
  rw [co]
  refine ⟨rfl, rfl, List.ne_nil_of_mem (List.mem_map_of_mem ((p' ⟨0, by decide⟩).2 rfl)), fun c a e => ?_⟩
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 ((List.getElem?_map ..).symm.trans e)
  exact ⟨seats c x hx, congrArg (MoulinMajority.Task.up (G := three) (C := ∅)) (base.2.2.2.1 x (List.mem_of_getElem? hx))⟩
end MoulinMajority.Adaptive.OnBytes.Counted.Witness
