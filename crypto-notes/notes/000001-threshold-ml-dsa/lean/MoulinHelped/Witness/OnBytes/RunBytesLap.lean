import MoulinHelped.Witness.OnBytes.RunBytesDraw
import MoulinHelped.Witness.OnBytes.RunBytesKey
import MoulinHelped.Witness.OnBytes.RunRound
import MoulinHelped.Witness.Runs.KeyTop
noncomputable section
namespace MoulinHelped.ByteMove.Run.OnBytes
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
theorem on_zero : Tri.members 0 = univ := Witness.trio_on_zero
theorem tK_ok : tK.Ok := ⟨subset_rfl, by show (Tri.members 0).Nonempty; rw [on_zero]; exact ⟨⟨0, by decide⟩, mem_univ _⟩,
  by show 3 ≤ #(Tri.members 0); rw [on_zero]; exact (card_fin 3).ge, trivial⟩
theorem leads_zero {t : Task Tri} (e : t.holders = univ) {j : Sit} (u : t.IsLeader j) : j.val = 0 := by
  have : (univ : Finset Sit).min = some j := by simpa [Task.IsLeader, e, show Tri.corrupt = ∅ from rfl] using u
  have := min_le_of_eq (mem_univ (⟨0, by decide⟩ : Sit)) this
  exact Nat.le_zero.1 this
abbrev yOf (h : Bytes → Dig) (pk : Sit → Bytes) : Bytes := hashOf h "cohort" [rosterOf pk]
def Set' (h : Bytes → Dig) (pk : Sit → Bytes) (w : Wires Tri) : Prop := w.pk = pk ∧ w.committees = [(0, rosterOf pk, yOf h pk)]
def Begun (tab : Wit.Tab kit) (L : Low Below g h) (pk : Sit → Bytes) (n : ℕ) (w : Wires Tri) (m : Below) : Prop := let z := L.core m
  Got tab pk w m ∧ Set' h pk w ∧ w.stored = [] ∧ w.links.length = n ∧ 6 ≤ L.room m + 2 * n ∧ z.2 = GameState.init.2 ∧ z.1.tables = [] ∧ z.1.committed = [] ∧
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
  have lt : j.val < 3 := j.2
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
theorem begun (W : Walks) (u : Sound tab L) (ky : Keys pk) {m} (a : Got tab pk { pk := pk } m) (c : L.core m = .init) (r : 6 ≤ L.room m) :
    ∃ w m, Begun tab L pk 3 w m := by
  obtain ⟨m', t, c', kp⟩ := W.1 _ g h L { pk := pk } m ky rfl rfl
  have b : Begun tab L pk 0 _ m' := ⟨a.step u t, ⟨rfl, rfl⟩, rfl, rfl, by have := kp.1; omega, by rw [c', c]; exact
    ⟨rfl, rfl, rfl, rfl, by simp [GameState.init], by simp⟩⟩
  obtain ⟨_, _, b⟩ := Begun.step W u ky ⟨0, by decide⟩ b
  obtain ⟨_, _, b⟩ := Begun.step W u ky ⟨1, by decide⟩ b
  exact Begun.step W u ky ⟨2, by decide⟩ b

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
def Steps (L : Low Below g h) : Prop :=
  (∀ (l : Link Tri) r p m e y z, l.runBelow = .inl e → (l.task = .keygen 0 ∨ ∃ key, key.committee = 0 ∧ l.task = .batch univ key 4) → (l.n = 2 → l.seeds = []) →
    l.sid.length = 64 → (y, z) ∈ (fixed g ((StepCall.reply e r { p with named := if l.n = 1 then namedOf S.T l.party else fun _ => none } 0
      (if l.n = 23 ∧ l.task matches .keygen _ then S.wd l.party else 0)).answer (L.core m))).support →
    ∃ m', L.act (.step l r p) m y m' ∧ L.core m' = z ∧ L.Keeps 0 m m') ∧
  ∀ (l : Link Tri) r p m e y z, l.runBelow = .inr e → l.fast = false → (y, z) ∈ (fixed g ((StepCall.next e r p).answer (L.core m))).support →
    ∃ m', L.act (.step l r p) m y m' ∧ L.core m' = z ∧ L.Keeps 0 m m'
variable {S}
theorem lap_fit (ok : S.Ok) {L : Low Below S.g h} (st : Steps S L) (rid : ∀ parts, hashOf h "rid" parts = List.ofFn S.rid)
    (nu : ∀ i, (S.ν i).length = 64) : (lap S ct y).Fit L := by
  refine ⟨.inl rfl, show 31 < 32 + 0 by decide, nu, Fin.val_injective, fun n hn D j hj A l m ⟨b, inj, p⟩ wt la sd => ?_,
    fun n _ A z ⟨b, inj, p⟩ => ⟨b, inj, fun j => lvl_next n j ▸ p j⟩, fun h => (h rfl).elim⟩
  have got : (lap S ct y).got h n = S.got n := by simp only [Lap.got, lap, ridOf, rid]; rfl
  obtain ⟨w1, w2, -, w4, -, -, -, w8, w9⟩ := wt
  have w2 : l.task = tK := w2
  have u := (p j).1; rw [lvl_out hj] at u
  have fin (z' : GameState Tri) (a : ℕ ⊕ ℕ) (b' : Base S z') (f : Frame (A j) (L.core m) z') (r : RunAt S z' j (n + 1) a)
      (new : a = A j ∨ a = .inr (L.core m).2.runs.length) (s : n = 30 → (j, S.key, S.v j) ∈ z'.2.stored) :
      (lap S ct y).P n (insert j D) (update A j a) z' := by
    refine ⟨b', ?_, fun i => ?_⟩
    · rcases new with rfl | rfl
      · rwa [update_eq_self]
      · have new (i) (e : A i = .inr (L.core m).2.runs.length) : False := by
          have := (p i).1; rw [e] at this
          obtain ⟨-, x, hx, -⟩ := this
          exact lt_irrefl _ (List.getElem?_eq_some_iff.1 hx).1
        intro a b e
        by_cases ea : a = j <;> by_cases eb : b = j <;> simp only [ea, eb, update_self, update_of_ne, ne_eq, not_false_eq_true] at e ⊢
        exacts [(new _ e.symm).elim, (new _ e).elim, inj e]
    · by_cases e : i = j
      · subst e; rw [lvl_self, update_self]; exact ⟨r, fun e => s (by omega)⟩
      · rw [lvl_other e, update_of_ne e]; exact ⟨(p i).1.frame f (inj.ne (Ne.symm e)), fun e => f.2.2 ((p i).2 e)⟩
  rw [got]
  rcases e : A j with c | c <;> rw [e] at u la
  · obtain ⟨z', s, b', f, rc, r⟩ := early_step ok b u
    have n22 : n < 23 := u.1
    have e1 (a b : Sit → Option (PairStreams × PairStreams)) : (if l.n = 1 then a else b) = if n = 0 then a else b :=
      if_congr (by rw [show l.n = n + 1 from w4]; simp) rfl rfl
    have st1 := st.1 l (S.got n) (S.mine n j) m c (.sent (S.B (n + 1) j)) z' la (.inl w2) (fun _ => sd rfl)
      (by rw [(w8 (by omega)).1, ridOf, rid]; simp)
    rw [e1, show l.party = j from w1] at st1
    obtain ⟨m', a, cm, kp⟩ := st1 (by
      rw [if_congr (P := l.n = 23 ∧ _) (Q := n = 22) (by rw [show l.n = n + 1 from w4, w2]; simp) rfl rfl]; exact s)
    refine ⟨_, m', a, kp, (if_neg fun c => c.2).symm, cm ▸ ?_, cm ▸ ?_⟩
    · rw [e]; exact fin z' _ b' (e ▸ f) r (by split_ifs <;> simp [e]) (by omega)
    · rw [if_neg (show ¬ (lap S ct y).st n from show ¬ n = 30 by omega), rc]
  · obtain ⟨z', s, b', f, ln, rc, r⟩ := late_step ok hn b u
    obtain ⟨m', a, cm, kp⟩ := st.2 l (S.got n) (S.mine n j) m c _ z' la w9 s
    refine ⟨_, m', a, kp, (if_neg fun c => c.2).symm, cm ▸ ?_, cm ▸ ?_⟩
    · rw [if_neg (by omega), e]; exact fin z' _ b' (e ▸ f) r (.inl e.symm) fun e => by simp [rc, e]
    · split_ifs with e' <;> simp [pubs, rc, show (n = 30) = (lap S ct y).st n from rfl, e'] <;> rfl
variable (S) in
def Round (tab : Wit.Tab kit) (L : Low Below S.g h) (pk : Sit → Bytes) (n : ℕ) (D : Finset Sit) (w : Wires Tri) (m : Below) : Prop := let y := yOf h pk
  let name := dgOf tK S.ν S.B h (keyTask y) 31
  Got tab pk w m ∧ Set' h pk w ∧ w.links.length = 3 ∧ (lap S ct y).Mid L n D w m ∧ (∀ x ∈ w.stored, x.2.1 = name ∧ x.2.2.1 = S.key) ∧
    ∀ j, lvl n D j = 31 → ∃ keys, (j, name, S.key, keys) ∈ w.stored
theorem rounds (W : Walks) {L : Low Below S.g h} (u : Sound tab L) (F : (lap S ct (yOf h pk)).Fit L)
    (first : ∃ w m, Round S ct tab L pk 0 ∅ w m) : ∀ n ≤ 31, ∃ w m, Round S ct tab L pk n ∅ w m :=
  all_rounds (X := fun n D => ∃ w m, Round S ct tab L pk n D w m) (fun n hn D j hj ⟨w, m, a, b, c, d, e, f⟩ => by
    obtain ⟨y, w', m', l, l', t, d', -, p1, p2, -, p3, -, -, p4⟩ := d.step W.2.2.1 F hn hj
    refine ⟨w', m', a.step u t, ⟨p1.trans b.1, p2.trans b.2⟩, by simp [p3, c], d', fun x mx => ?_, fun i hi => ?_⟩
    · rw [p4] at mx
      rcases List.mem_append.1 mx with mx | mx
      · by_cases s : n = 30
        · subst s; rw [if_pos (show (lap S ct _).st 30 from rfl), List.mem_singleton] at mx; subst mx; exact ⟨rfl, rfl⟩
        · rw [if_neg (show ¬ (lap S ct _).st n from s)] at mx; cases mx
      · exact e x mx
    · rw [p4]
      by_cases s : i = j
      · subst s; rw [lvl_self] at hi; obtain rfl : n = 30 := by omega
        exact ⟨l'.keys, List.mem_append_left _ (by rw [if_pos (show (lap S ct _).st 30 from rfl)]; exact List.mem_singleton.2 rfl)⟩
      · rw [lvl_other s] at hi; exact (f i hi).imp fun _ => List.mem_append_right _)
    (fun n hn ⟨w, m, a, b, c, d, e, f⟩ => ⟨w, m, a, b, c, d.next F hn, e, fun j => lvl_next n j ▸ f j⟩) first
end MoulinHelped.ByteMove.Run.OnBytes
