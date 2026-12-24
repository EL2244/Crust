import SeedEngine.Statement.Ideal
import Common.Tools.OracleTable
/-! The steps of the functionality: each call with its answer and the next state. -/
noncomputable section
namespace SeedEngine.Proof.Promise
open Common Finset Function Classical Setting
variable {G : Setting} [G.Chosen]

variable (G) in
/-- The table of the hash. -/
abbrev Tb := Tab (Hash.Ans G)

/-- The host of the functionality. -/
def host (X : G.Profile) (M : G.Program → G.Matching) :
    (c : G.Both) → G.Func × Tb G → PMF (Both.Ans G c × G.Func × Tb G) := (func X M).answer

/-- The first state, for the hidden streams. -/
def first (t : G.Dg → G.Stream) : G.Func :=
  ⟨t, none, fun _ _ => none, 0, fun _ => none, fun _ _ => .idle, fun _ _ => none, fun _ _ => none, fun _ => none,
    fun _ => none, fun _ _ => False, fun _ _ _ => none⟩

/-- The addresses of the outputs that a party holds. -/
def addresses (s : G.Func) (i : G.H) (g : G.Dg) (k : G.S) (o : G.Out k) : Option G.Address :=
  if s.holds i g then ((s.made g).bind (· k o)).bind (·.1) else none

/-- The record of a new name. -/
def fresh (s : G.Func) (x : G.Name) (y : G.Request) : G.Record :=
  ⟨x, y, fun k c => ((y.prog.reads k c).bind fun _ => ((s.made (y.source k c).1).bind (· k (y.source k c).2)).map (·.2)).getD 0,
    s.store.at none, fun _ => none, 0, 0, fun _ _ => none, fun _ _ => none, fun _ => none, False, none⟩

/-- The result of a run. -/
def outcome : G.Stand → Option G.Result
  | .passed out => some out
  | _ => none

/-- What a party reads out. -/
def peeked (s : G.Func) (i : G.H) (n : ℕ) (late : Bool) : Option G.Read := (s.went i n).bind fun y =>
  let t := Program.held i (s.streams y.1 y.2)
  if late then (if ∃ B, s.records y.2 = some B ∧ B.first.isSome then some (y.1.late i t) else none) else some (y.1.early i t)

/-- The record after one more round is named. -/
def named (B : G.Record) (e : G.Replies) : G.Record := { B with
  named := fun p => if B.req.prog.round p = B.stage + 1 ∧ B.req.prog.target p = none then e p else B.named p
  stage := B.stage + 1 }

/-- A call, its answer and the next state, from the state `s`. Here `T` is the table after the call. -/
inductive Move (X : G.Profile) (M : G.Program → G.Matching) (s : G.Func) (T : Tb G) :
    (c : G.Both) → Both.Ans G c → G.Func → Prop
  | store (k l v y) : Move X M s T (.inl (.store k l v y)) () { s with store := s.store.put k l v y }
  | draw (i a) : i ∉ G.corrupt → s.known.isSome → Move X M s T (.inl (.draw i)) (some a)
      { s with count := update s.count i (s.count i + 1), salt := update s.salt i (some a), stood := update s.stood i s.store }
  | noDraw (i) : ¬ (i ∉ G.corrupt ∧ s.known.isSome) → Move X M s T (.inl (.draw i)) none s
  | refuse (i x priv) : (∀ y, X.parse x = some y → ¬ y.Fits i (s.salt i) priv (addresses s i) (s.stood i)) →
      Move X M s T (.inl (.start i x priv)) none s
  | again (i x priv y rid B) : X.parse x = some y → y.Fits i (s.salt i) priv (addresses s i) (s.stood i) →
      T (.name x) = some rid → s.records rid = some B → ¬ (B.x = x ∧ B.priv i = none) →
      Move X M s T (.inl (.start i x priv)) none { s with salt := update s.salt i none }
  | start (i x priv y rid B) : X.parse x = some y → y.Fits i (s.salt i) priv (addresses s i) (s.stood i) →
      T (.name x) = some rid → (s.records rid = some B ∨ s.records rid = none ∧ B = fresh s x y) → B.x = x → B.priv i = none →
      Move X M s T (.inl (.start i x priv)) (some (rid, s.count i)) { s with
        salt := update s.salt i none
        records := update s.records rid (some { B with priv := update B.priv i (some priv) })
        stand := put s.stand i (s.count i) (.joined rid) }
  | give (i n y) : Move X M s T (.inl (.give i n y)) () { s with entry := put s.entry i n (some y) }
  | result (i n) : Move X M s T (.inl (.result i n)) (outcome (s.stand i n)) s
  | peek (i n late) : Move X M s T (.inl (.peek i n late)) (peeked s i n late) s
  | still (c : G.Adv) (a) : (∀ rid, c ≠ .spoil rid) → (∀ k, c ≠ .fix k) → Move X M s T (.inr c) a s
  | fix (k) : Move X M s T (.inr (.fix k)) () { s with known := some (s.known.getD k) }
  | go (i n rid B) : s.stand i n = .joined rid → s.records rid = some B → B.Joined → Move X M s T (.inr (.go i n)) ()
      { s with stand := put s.stand i n (.going rid 1), went := put s.went i n (some (B.req.prog, rid)) }
  | name (rid e B) : s.records rid = some B → B.Joined → B.stage < B.req.prog.span →
      Move X M s T (.inr (.name rid e)) () { s with records := update s.records rid (some (named B e)) }
  | enter (i n e offset rid r B x y u) : s.stand i n = .going rid r → (s.entry i n).isSome → s.records rid = some B →
      B.priv i = some x → i ∈ B.req.prog.preparers → r ≤ B.req.prog.depth + 1 → r ≤ B.stage + 1 →
      Move X M s T (.inr (.enter i n e offset)) (B.enter (s.streams B.req.prog rid) x i r (B.extend i r e) y offset u).1 { s with
        records := update s.records rid (some (B.enter (s.streams B.req.prog rid) x i r (B.extend i r e) y offset u).2)
        stand := put s.stand i n (.going rid (r + 1))
        entry := put s.entry i n none }
  | spoil (rid B) : s.records rid = some B → ¬ B.req.prog.Sealed → B.Joined → B.first = none →
      Move X M s T (.inr (.spoil rid)) (some ((M B.req.prog).rest (s.streams B.req.prog rid), B.car, B.priv))
        { s with records := update s.records rid (some { B with spoiled := True }) }
  | noSpoil (rid) : Move X M s T (.inr (.spoil rid)) none s
  | pass (i n g e got y rid r B x) : s.stand i n = .going rid r → s.records rid = some B → B.priv i = some x →
      B.Allows (s.streams B.req.prog rid) x e → (B.first.elim (s.made g = none) fun a => a.1 = g) →
      Move X M s T (.inr (.judge i n (some (g, e, got, y)))) () { s with
        records := update s.records rid (some { B with first := some (g, (B.first.map (·.2)).getD y) })
        stand := put s.stand i n (.passed (B.result (s.streams B.req.prog rid) x rid i g got ((B.first.map (·.2)).getD y)))
        made := update s.made g (some (B.outputs (s.streams B.req.prog rid) x rid))
        holds := fun j g' => s.holds j g' ∨ (j = i ∧ g' = g) }
  | fail (i n o) : ((∃ rid, s.stand i n = .joined rid) ∨ ∃ rid r, s.stand i n = .going rid r) →
      Move X M s T (.inr (.judge i n o)) () { s with stand := put s.stand i n .over }

variable {X : G.Profile} {M : G.Program → G.Matching}

theorem ro_keeps {z : G.Hash} {T : Tb G} {r} (hr : r ∈ (ro (Hash.law G) z T).support) :
    r.2 z = some r.1 ∧ ∀ z' a, T z' = some a → r.2 z' = some a := by
  obtain ⟨e, k⟩ := mem_ro _ hr
  refine ⟨by rw [e, update_self], fun z' a h => ?_⟩
  rw [e]
  by_cases n : z' = z
  · subst n; rw [update_self, k a h]
  · rwa [update_of_ne n]

theorem user_step (c : G.User) (s : G.Func) (T : Tb G) : ∀ r ∈ (lawWith (ro (Hash.law G)) (user X c s) T).support,
    Move X M s r.2 (.inl c) r.1.1 r.1.2 ∧ ∀ z a, T z = some a → r.2 z = some a := by
  intro r hr
  cases c with
  | store k l v y => obtain rfl := mem_lawWith_pure.1 hr; exact ⟨.store .., fun _ _ => id⟩
  | give i n y => obtain rfl := mem_lawWith_pure.1 hr; exact ⟨.give .., fun _ _ => id⟩
  | result i n =>
    obtain rfl := mem_lawWith_pure.1 hr
    refine ⟨?_, fun _ _ => id⟩
    have := Move.result (X := X) (M := M) (s := s) (T := T) i n
    revert this; dsimp only; cases s.stand i n <;> exact id
  | peek i n late => obtain rfl := mem_lawWith_pure.1 hr; exact ⟨.peek .., fun _ _ => id⟩
  | draw i =>
    simp only [user] at hr
    split_ifs at hr with h
    · obtain ⟨a, ha, rfl⟩ := mem_lawWith_map.1 hr
      exact ⟨.draw _ _ h.1 h.2, fun _ _ k => (mem_lawWith_sample.1 ha).2 ▸ k⟩
    · obtain rfl := mem_lawWith_pure.1 hr; exact ⟨.noDraw _ h, fun _ _ => id⟩
  | start i x priv =>
    simp only [user] at hr
    split at hr
    · next e => obtain rfl := mem_lawWith_pure.1 hr; exact ⟨.refuse _ _ _ fun y k => by simp [e] at k, fun _ _ => id⟩
    · next y e =>
      split_ifs at hr with h
      · obtain ⟨a, ha, hr⟩ := mem_lawWith_seq.1 hr
        rw [lawWith_call] at ha
        obtain rfl := mem_lawWith_pure.1 hr
        refine ⟨?_, (ro_keeps ha).2⟩
        have hB : s.records a.1 = some ((s.records a.1).getD (fresh s x y)) ∨
            s.records a.1 = none ∧ (s.records a.1).getD (fresh s x y) = fresh s x y := by cases s.records a.1 <;> simp
        dsimp only
        split_ifs with k
        · exact .start i x priv y a.1 _ e h (ro_keeps ha).1 hB k.1 k.2
        · rcases hB with hB | hB
          · exact .again i x priv y a.1 _ e h (ro_keeps ha).1 hB k
          · exact absurd (by rw [hB.1]; exact ⟨rfl, rfl⟩) k
      · obtain rfl := mem_lawWith_pure.1 hr
        exact ⟨.refuse _ _ _ fun y' k => by obtain rfl := Option.some.inj (k.symm.trans e); exact h, fun _ _ => id⟩

theorem adversary_step (c : G.Adv) (s : G.Func) (T : Tb G) : ∀ r ∈ (lawWith (ro (Hash.law G)) (adversary M c s) T).support,
    Move X M s r.2 (.inr c) r.1.1 r.1.2 ∧ ∀ z a, T z = some a → r.2 z = some a := by
  intro r hr
  cases c with
  | hash z =>
    obtain ⟨a, ha, rfl⟩ := mem_lawWith_map.1 hr
    rw [lawWith_call] at ha
    exact ⟨.still _ _ nofun nofun, (ro_keeps ha).2⟩
  | fix k => obtain rfl := mem_lawWith_pure.1 hr; exact ⟨.fix _, fun _ _ => id⟩
  | points => obtain rfl := mem_lawWith_pure.1 hr; exact ⟨.still _ _ nofun nofun, fun _ _ => id⟩
  | «show» rid places => obtain rfl := mem_lawWith_pure.1 hr; exact ⟨.still _ _ nofun nofun, fun _ _ => id⟩
  | go i n =>
    obtain rfl := mem_lawWith_pure.1 hr
    refine ⟨?_, fun _ _ => id⟩
    dsimp only
    split
    · next rid e =>
      split
      · next B e' => split_ifs with h; exacts [.go _ _ _ _ e e' h, .still _ _ nofun nofun]
      · exact .still _ _ nofun nofun
    · exact .still _ _ nofun nofun
  | name rid e =>
    obtain rfl := mem_lawWith_pure.1 hr
    refine ⟨?_, fun _ _ => id⟩
    dsimp only
    split
    · next B e' => split_ifs with h; exacts [.name _ _ _ e' h.1 h.2, .still _ _ nofun nofun]
    · exact .still _ _ nofun nofun
  | spoil rid =>
    obtain rfl := mem_lawWith_pure.1 hr
    refine ⟨?_, fun _ _ => id⟩
    dsimp only
    split
    · next B e' => split_ifs with h; exacts [.spoil _ _ e' h.1 h.2.1 h.2.2, .noSpoil _]
    · exact .noSpoil _
  | enter i n e offset =>
    have still : ∀ r ∈ (lawWith (ro (Hash.law G)) (pure ((0 : G.Replies), s)) T).support,
        Move X M s r.2 (.inr (.enter i n e offset)) r.1.1 r.1.2 ∧ ∀ z a, T z = some a → r.2 z = some a := fun r hr => by
      obtain rfl := mem_lawWith_pure.1 hr; exact ⟨.still _ _ nofun nofun, fun _ _ => id⟩
    simp only [adversary] at hr
    split at hr
    · next rid k y e1 e2 =>
      split at hr
      · next B e3 =>
        split at hr
        · next x e4 =>
          split_ifs at hr with h
          · obtain ⟨a, ha, rfl⟩ := mem_lawWith_map.1 hr
            exact ⟨.enter _ _ _ _ _ _ _ _ _ _ e1 (by simp [e2]) e3 e4 h.1 h.2.1 h.2.2,
              fun _ _ k => (mem_lawWith_sample.1 ha).2 ▸ k⟩
          · exact still r hr
        · exact still r hr
      · exact still r hr
    · exact still r hr
  | judge i n o =>
    obtain rfl := mem_lawWith_pure.1 hr
    refine ⟨?_, fun _ _ => id⟩
    dsimp only
    split
    · next rid k g e got y e1 =>
      split
      · next B e3 =>
        split
        · next x e4 =>
          split_ifs with h
          exacts [.pass _ _ _ _ _ _ _ _ _ _ e1 e3 e4 h.1 h.2, .fail _ _ _ (.inr ⟨_, _, e1⟩)]
        · exact .fail _ _ _ (.inr ⟨_, _, e1⟩)
      · exact .fail _ _ _ (.inr ⟨_, _, e1⟩)
    · next e1 => exact .fail _ _ _ (.inr ⟨_, _, e1⟩)
    · next e1 => exact .fail _ _ _ (.inl ⟨_, e1⟩)
    · exact .still _ _ nofun nofun

/-- **The step lemma.** Each answer of the functionality is a move, and the table only grows. -/
theorem step (c : G.Both) (s : G.Func × Tb G) : ∀ r ∈ (host X M c s).support,
    Move X M s.1 r.2.2 c r.1 r.2.1 ∧ ∀ z a, s.2 z = some a → r.2.2 z = some a := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  cases c with
  | inl c => exact user_step c _ _ y hy
  | inr c => exact adversary_step c _ _ y hy

/-- The first states. -/
theorem mem_start {s} (h : s ∈ (func X M).start.support) : ∃ t, s = (first t, fun _ => none) := by
  obtain ⟨t, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
  obtain ⟨T, hT, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hT
  exact ⟨t, rfl⟩

theorem put_self {β : Type} (s : G.H → ℕ → β) (i n b) : put s i n b i n = b := by simp [put]

theorem put_ne {β : Type} (s : G.H → ℕ → β) {i n j m} (b) (h : ¬ (j = i ∧ m = n)) : put s i n b j m = s j m := by
  unfold put
  by_cases e : j = i
  · subst e; rw [update_self, update_of_ne fun k => h ⟨rfl, k⟩]
  · rw [update_of_ne e]

theorem put_cases {β : Type} (s : G.H → ℕ → β) (i n b j m) :
    (j = i ∧ m = n ∧ put s i n b j m = b) ∨ (¬ (j = i ∧ m = n) ∧ put s i n b j m = s j m) := by
  by_cases h : j = i ∧ m = n
  · obtain ⟨rfl, rfl⟩ := h; exact .inl ⟨rfl, rfl, put_self ..⟩
  · exact .inr ⟨h, put_ne _ _ h⟩

end SeedEngine.Proof.Promise
