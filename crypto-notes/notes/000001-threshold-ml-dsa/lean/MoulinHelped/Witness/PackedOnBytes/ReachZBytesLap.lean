import MoulinHelped.Witness.PackedOnBytes.ReachZBytesDraw
import MoulinHelped.Witness.PackedOnBytes.ReachZBytesKey
import MoulinHelped.Witness.PackedOnBytes.ReachZRound
noncomputable section
namespace MoulinHelped.ByteMove.PkWit.R5.OnBytes
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Approvals (pubs hashOf Does)

variable {tab : Wit.Tab kit} {g : Oracles} {h : Bytes → Dig} {L : Low Below g h} {pk : Sit → Bytes}
def Got (tab : Wit.Tab kit) (pk : Sit → Bytes) (w : Wires Tri) (m : Below) : Prop := Wit.Reached kit tab pk ((w, m.1), m.2)
theorem path_snoc {s s' s'' l x r} (p : Wit.Path kit tab s l s') (a : Wit.Answers kit tab s' x r s'') : Wit.Path kit tab s (l ++ [⟨x, r⟩]) s'' := by
  induction p with
  | nil s => exact .cons _ _ _ _ _ _ a (.nil _)
  | cons s x r s' l s'' b _ ih => exact .cons _ _ _ _ _ _ b (ih a)
abbrev Sound (tab : Wit.Tab kit) (L : Low Below g h) : Prop :=
  ∀ q m r m', L.act q m r m' → (r, m') ∈ (fixed tab (Hop.raise (Wit.handler kit q m))).support
theorem answers (u : Sound tab L) {x w m y w' m'} (p : Plainly x) (t : L.Makes x (w, m) y (w', m')) :
    Wit.Answers kit tab ((w, m.1), m.2) x y ((w', m'.1), m'.2) :=
  Wit.answers_of_walk kit tab ((w, m.1), m.2) x y w' m' (walk_of u (still_answer kit x p w) t)
theorem Got.step (u : Sound tab L) {x w m y w' m'} (a : Got tab pk w m) (t : L.Makes x (w, m) y (w', m')) (p : Plainly x := by trivial) :
    Got tab pk w' m' :=
  let ⟨s₀, l, b, c⟩ := a; ⟨s₀, _, b, path_snoc c (answers u p t)⟩
theorem on_zero : Tri.members 0 = univ := tri_on_zero
theorem tK_ok : tK.Ok := ⟨subset_rfl, by show (Tri.members 0).Nonempty; rw [on_zero]; exact ⟨⟨0, by decide⟩, mem_univ _⟩,
  by show 3 ≤ #(Tri.members 0); rw [on_zero, card_sit]; norm_num, trivial⟩
theorem leads_zero {t : Task Tri} (e : t.holders = univ) {j : Sit} (u : t.IsLeader j) : j.val = 0 := by
  have : (univ : Finset Sit).min = some j := by simpa [Task.IsLeader, e, show Tri.corrupt = ∅ from rfl] using u
  have := min_le_of_eq (mem_univ (⟨0, by decide⟩ : Sit)) this
  exact Nat.le_zero.1 this
abbrev yOf (h : Bytes → Dig) (pk : Sit → Bytes) : Bytes := hashOf h "cohort" [rosterOf pk]
def Set' (h : Bytes → Dig) (pk : Sit → Bytes) (w : Wires Tri) : Prop := w.pk = pk ∧ w.committees = [(0, rosterOf pk, yOf h pk)]
def Begun (tab : Wit.Tab kit) (L : Low Below g h) (pk : Sit → Bytes) (n : ℕ) (w : Wires Tri) (m : Below) : Prop := let z := L.core m
  Got tab pk w m ∧ Set' h pk w ∧ w.stored = [] ∧ w.links.length = n ∧ 20 ≤ L.room m + 4 * n ∧ z.2 = GameState.init.2 ∧ z.1.tables = [] ∧ z.1.committed = [] ∧
  z.1.runs.length = n ∧ (∀ (c : ℕ) a, z.1.runs[c]? = some a → ∃ j : Sit, j.val = c ∧
    a = ⟨j, ⟨tK, []⟩, (⟨fun _ => none, 0, ∅⟩, 0), [({}, {})], (tK.plan.party tK j).cont, none⟩) ∧
  ∀ (c : ℕ) l, w.links[c]? = some l → l.party.val = c ∧ l.task = tK ∧ l.parts = keyTask (yOf h pk) ∧ l.runBelow = .inl c ∧ l.first = c ∧ l.n = 0 ∧
    l.attempts = 0 ∧ l.start = 0 ∧ l.last = {} ∧ l.isOpen ∧ l.nonce.length = 64 ∧ (∀ i ≠ l.party, (l.sent i).1.length = 1568) ∧ l.seeds = [] ∧
    l.fast = false
theorem get_snoc {α : Type} {l : List α} {a b : α} {c : ℕ} (u : (l ++ [a])[c]? = some b) : l[c]? = some b ∨ c = l.length ∧ b = a := by
  rw [List.getElem?_append] at u
  split_ifs at u with w
  · exact .inl u
  · obtain ⟨v, m⟩ := List.getElem?_eq_some_iff.1 u
    simp at v m; exact .inr ⟨by omega, m.symm⟩
theorem Begun.step (W : Walks) (u : Sound tab L) (ky : Keys pk) (j : Sit) {w m} (b : Begun tab L pk j.val w m) :
    ∃ w' m', Begun tab L pk (j.val + 1) w' m' := by
  obtain ⟨b1, ⟨rfl, b2⟩, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := b
  have lt : j.val < 5 := j.2
  have d : Does g (.start j tK) (L.core m) (.sent {}) ((L.core m).1.begun Task.plan j tK, (L.core m).2) :=
    does_start ⟨tK_ok, by simp [Task.parties, Task.receivers, on_zero, show Tri.corrupt = ∅ from rfl], by rw [b9]; show _ < 64; omega, rfl, fun l => by
      have := leads_zero (t := tK) on_zero l
      rw [List.length_eq_zero_iff.1 (b9.trans this)]; decide⟩
  obtain ⟨y, l, m', t, c, kp, r⟩ := W.2.1 _ g h L w m j _ tK _ _ ⟨ky, b2, .inl ⟨rfl, rfl⟩⟩ (fun _ => by omega) d
  refine ⟨_, m', b1.step u t, ⟨rfl, b2⟩, b3, by simp [b4], by have := kp.1; simp [Task.attempts] at this; omega, ?_⟩
  rw [c]
  refine ⟨b6, b7, b8, by simp [World.begun, b9], fun c a e => (get_snoc e).elim (b10 c a) fun e => ⟨j, (e.1.trans b9).symm, e.2⟩,
    fun c l' e => (get_snoc e).elim (b11 c l') fun ⟨e₁, e₂⟩ => ?_⟩
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, -, r13, r14, -, r15⟩ := r
  subst e₂ e₁
  exact ⟨r1 ▸ b4.symm, r2, r3, by rw [r4, b9, b4], by rw [r5, b9, b4], r6, r7, r8, r9, r10, r11, r1 ▸ r13 rfl,
    List.length_eq_zero_iff.1 (by simpa [show tK.candidates = 0 from rfl] using r14), r15⟩
theorem begun (W : Walks) (u : Sound tab L) (ky : Keys pk) {m} (a : Got tab pk { pk := pk } m) (c : L.core m = .init) (r : 20 ≤ L.room m) :
    ∃ w m, Begun tab L pk 5 w m := by
  obtain ⟨m', t, c', kp⟩ := W.1 _ g h L { pk := pk } m ky rfl rfl
  have b : Begun tab L pk 0 _ m' := ⟨a.step u t, ⟨rfl, rfl⟩, rfl, rfl, by have := kp.1; omega, by rw [c', c]; exact
    ⟨rfl, rfl, rfl, rfl, by simp [GameState.init], by simp⟩⟩
  obtain ⟨_, _, b⟩ := Begun.step W u ky ⟨0, by decide⟩ b
  obtain ⟨_, _, b⟩ := Begun.step W u ky ⟨1, by decide⟩ b
  obtain ⟨_, _, b⟩ := Begun.step W u ky ⟨2, by decide⟩ b
  obtain ⟨_, _, b⟩ := Begun.step W u ky ⟨3, by decide⟩ b
  exact Begun.step W u ky ⟨4, by decide⟩ b

variable (S : Script) (ct : Sit → Sit → Bytes) (y : Bytes)
def lap : Lap where
  t := tK
  B := S.B
  ν := S.ν
  ct := ct
  parts := keyTask y
  f := Fin.val
  c := Fin.val
  N := 31
  quiet := False
  key := S.key
  st n := n = 30
  P n D A z := Base S z ∧ Injective A ∧ ∀ j, RunAt S z j (lvl n D j) (A j) ∧ (lvl n D j = 31 → (j, S.key, S.v j) ∈ z.2.stored)
variable {S}
variable (S) in
def Round (tab : Wit.Tab kit) (L : Low Below S.g h) (pk : Sit → Bytes) (n : ℕ) (D : Finset Sit) (w : Wires Tri) (m : Below) : Prop := let y := yOf h pk
  let name := dgOf tK S.ν S.B h (keyTask y) 31
  Got tab pk w m ∧ Set' h pk w ∧ w.links.length = 5 ∧ (lap S ct y).Mid L n D w m ∧ (∀ x ∈ w.stored, x.2.1 = name ∧ x.2.2.1 = S.key) ∧
    ∀ j, lvl n D j = 31 → ∃ keys, (j, name, S.key, keys) ∈ w.stored
end MoulinHelped.ByteMove.PkWit.R5.OnBytes
